#!/usr/bin/env python3
"""The step contract, case by case (raftrs/roadmap.md §3 A19, the paper's "core contract for a code step").

The paper states one contract for every code step: the step invariant (StateMatch, IOMatch, LogLegal) before and
after, and the log only grows (`H ⪯ H'`). Each case writes it in its own vocabulary. This script reads the VIR
(funcs.json from parse_vir.py) and, for every entry point of a case that requires the case's invariant (a *step*),
checks that its postcondition

  - restates the invariant (`inv`),
  - states the growth of the log (`growth`: a named predicate, or vstd's `is_prefix_of` written inline),
  - states IOMatch's two halves (`send`, `recv`): a definition of that name in the closure of the postcondition's
    clauses *other than the invariant* (spec functions unfolded through their bodies, the library's opaque ones
    too: a name is what is asked), or a clause of the contract's text matching the case's `send_text` / `recv_text`.

IOMatch through the invariant. Several cases keep IOMatch as a lifetime property inside the invariant (raft-rs:
`sent_ok`, `recvd_ok` over the I/O records `sent` and `recvd`). Every step that restates the invariant reaches those
names, so until 2026-11-20 the two columns repeated the `inv` column for them and checked nothing of the step. Such
a name is now printed as `(inv) name` and does not meet the column. What a step owes depends on whether it does
I/O in that direction:
  - a step that hands messages out (`emit`) or takes them in (`take`) must state it itself: the messages it returns
    are recorded, the message it was given joins the record;
  - any other step does no I/O in that direction, and the lifetime invariant it keeps is all there is to say
    (status `no-io`, not a gap).
A case whose records are the library's (`strict_io`, raft-rs since A24) goes further: every step states each
direction, the gain (`sent_gains`, `recvd_gains`) where it does I/O and "as it was" (`sent_same`, `recvd_same`)
where it does not, so `no-io` by silence is no longer accepted there.
A case on the library's step-against-the-log forms (`log_io`, OpenRaft first; theory/contract-framework.md §8.6) goes
one further: a step that does I/O in a direction also states how its record's gain stands to what it wrote into the
log, in the library's words: equal (`sent_equal`, `recvd_equal`) or among (`sent_among`, `recvd_among`). The table
marks it after the cell (`=log` or `in log`); a step that does I/O without it is `missing-log`.
`emit` / `take` are listed per case. `io_sig` guards the lists: a step whose return type (parameters) matches it and
is not in `emit` (`take`) is a new gap. A case with no `emit` / `take` yet is unclassified: its `(inv)` cells are
listed as open gaps (`unclassified`), so the gate shows them without stopping on them.

Usage (from the repository root):
  python3 scripts/locality/step_contracts.py funcs.json            # every case: the table, then the gaps
  python3 scripts/locality/step_contracts.py funcs.json raft-rs    # one case
  python3 scripts/locality/step_contracts.py funcs.json --check    # exit 1 on a gap not listed in KNOWN_GAPS
A row's columns are the names found (or `-`). The per-case vocabulary is the table STEPS below: `inv` is a regex on
the invariant's full path (its own type's, so that another type's `wf` in a premise does not count); a step is a
`&mut self` method whose premise names it. A case whose contracts keep the invariant as an implication (Qdrant:
`old(self).node_inv() ==> final(self).node_inv()`, so that the step is total) sets `inv_form='implication'`: there
a step is a `&mut self` entry point with such a clause, and the `inv` column lists the invariants it restates so.
"""
import json
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from audit_surface import CASES, load, rel  # noqa: E402

# A case's step contract in its own words. `entries`: (module, file, extra names) as in audit_surface.CASES (the
# default), with `pub(crate) fn` counted for ports whose API is crate-visible. `inv`: the step invariant (any one,
# required before and restated after). `growth`: the growth of the log. `send` / `recv`: IOMatch's halves, reached
# from the postcondition.
STEPS = {
    # one step per call of the host: `took` says that both records gained what crossed, `silent` that nothing did
    'vsock': dict(entries=[('lib::ports::vsock::io', 'cases/firecracker-ported/src/ports/vsock/io.rs', [])],
        inv=r'::io::impl&%\d+::(ok|inv)$', growth=['log_grows'],
        send=['sent_gains', 'sent_same'], recv=['recvd_gains', 'recvd_same'],
        send_io=['sent_gains'], recv_io=['recvd_gains'], strict_io=True,
        emit=['write', 'close', 'used_rx', 'used_ev', 'store', 'hand_out'],
        take=['accept', 'connect_nonblocking', 'read', 'write', 'epoll_ctl', 'now', 'pop_tx', 'pop_ev', 'read_ev_kick', 'take_reset', 'take_in']),
    # the two drivers, one step per operation of the host; the client's growth is in `from`
    'actix': dict(entries=[(f'lib::ports::actix::{m}', f'cases/actix-http-ported/src/ports/actix/{m}.rs', []) for m in ('serve', 'ask')],
        inv=r'::(serve|ask)::impl&%\d+::ok$', growth=['log_grows', 'from'],
        send=['sent_gains', 'sent_same'], recv=['recvd_gains', 'recvd_same'],
        send_io=['sent_gains'], recv_io=['recvd_gains'], strict_io=True,
        emit=['decode', 'send', 'write', 'release'], take=['read']),
    # one step per public function of the three session objects; the journal is an argument
    'snow': dict(entries=[(f'lib::ports::snow::{m}', f'cases/snow-ported/src/ports/snow/{m}.rs', []) for m in ('handshakestate', 'transportstate', 'stateless_transportstate')],
        inv=r'::stands$', growth=['did', 'installs'],   # `did`: one call more, which `log_grows` is part of
        send=['sent_gains'], recv=['recvd_gains'], send_io=['sent_gains'], recv_io=['recvd_gains'], strict_io=True,
        emit=['write_message', 'read_message', 'set_psk'], take=['write_message', 'read_message', 'set_psk']),
    # the endpoint: every call of the host is a step, and `later` and `did` hold `log_grows`. Messages cross in `notify_input` and in `take_output`
    'restate': dict(entries=[('lib::ports::restate::endpoint', 'cases/sdk-shared-core-ported/src/ports/restate/endpoint.rs', [])],
        inv=r'endpoint::impl&%\d+::inv$', growth=['later', 'did'],
        send=['sent_gains', 'sent_same'], recv=['recvd_gains', 'recvd_same'],
        send_io=['sent_gains'], recv_io=['recvd_gains'], strict_io=True,
        emit=['take_output'], take=['notify_input']),
    # `did` (journal.rs) states both directions and the growth; `ran` holds it
    'wg': dict(entries=[(f'lib::ports::wg::{m}', f'cases/gotatun-ported/src/ports/wg/{m}.rs', []) for m in ('tunn', 'timers')],
        inv=r'::tunn::impl&%\d+::(ok|ready|taking)$', growth=['log_grows', 'ran', 'did'],
        send=['sent_gains', 'sent_same'], recv=['recvd_gains', 'recvd_same'],
        send_io=['sent_gains'], recv_io=['recvd_gains'], strict_io=True,
        emit=['handle_incoming_packet', 'handle_outgoing_packet', 'dangerously_handle_outgoing_packet', 'encapsulate_with_session',
              'decapsulate_with_session', 'next_queued_packet', 'format_handshake_initiation', 'update_timers'],
        take=['handle_incoming_packet', 'handle_outgoing_packet', 'dangerously_handle_outgoing_packet', 'encapsulate_with_session',
              'decapsulate_with_session', 'next_queued_packet', 'format_handshake_initiation', 'update_timers', 'reset',
              'set_static_private', 'set_preshared_key']),
    # the solver's public calls, and the driver that makes them; `unit_propagation`'s inner steps are private
    'pubgrub': dict(entries=[('lib::ports::pubgrub::core', 'cases/pubgrub-ported/src/ports/pubgrub/core.rs', []),
                             ('lib::ports::pubgrub::ask', 'cases/pubgrub-ported/src/ports/pubgrub/ask.rs', [])],
        # `usable` is `inv`, ready for the next call; `after_facts` and `answered` restate it. `step` is the journal's: the log grows
        # (`log_grows`), and both records gain exactly what the contract names
        inv=r'(core::impl&%\d+::(inv|usable|after_facts)|ask::impl&%\d+::answered)$', growth=['step'],
        send=['sent_gains'], recv=['recvd_gains'], send_io=['sent_gains'], recv_io=['recvd_gains'], strict_io=True,
        emit=['unit_propagation', 'pick_highest_priority_pkg', 'add_package_version_dependencies', 'add_decision', 'extract_solution', 'backtrack_package', 'ask'],
        take=['add_no_versions', 'add_unavailable', 'add_dependency', 'add_package_version_dependencies', 'add_decision', 'unit_propagation',
              'pick_highest_priority_pkg', 'extract_solution', 'backtrack_package', 'ask']),
    'kube': dict(entries=[
        ('lib::ports::kube::reflector::store', 'cases/kube-rs-ported/src/ports/kube/reflector/store.rs', ['apply_watcher_event'])],
        inv=r'::inv$', growth=['log_grows'],
        send=['sent_gains'], recv=['recvd_gains'], send_io=['sent_gains'], recv_io=['recvd_gains'], strict_io=True,
        emit=['apply_watcher_event'], take=['apply_watcher_event']),
    # one module per state of the call; `did` and `kept` (coupling.rs) state both directions and the growth
    'ureq': dict(entries=[
        (f'lib::ports::ureq::client::{m}', f'cases/ureq-proto-ported/src/ports/ureq/client/{m}.rs', [])
        for m in ('prepare', 'sendreq', 'await100', 'sendbody', 'recvresp', 'recvbody', 'redirect')],
        inv=r'::(prepared|sending|awaiting|sending_body|receiving|reading|over)$', growth=['did', 'kept'],   # each holds `log_grows`
        send=['sent_gains', 'sent_same'], recv=['recvd_gains', 'recvd_same'],
        send_io=['sent_gains'], recv_io=['recvd_gains'], strict_io=True,
        emit=['write', 'try_response', 'read'], take=['try_read_100', 'try_response', 'read']),
    # `did` (worker.rs) states both directions and the growth, through the journal's
    'sdam': dict(entries=[('lib::ports::sdam::worker', 'cases/mongo-rust-driver-ported/src/ports/sdam/worker.rs', [])],
        inv=r'::worker::impl&%\d+::inv$', growth=['log_grows'],
        send=['sent_gains', 'sent_same'], recv=['recvd_gains', 'recvd_same'], send_io=['sent_gains'], recv_io=['recvd_gains'], strict_io=True,
        emit=['select_server'], take=['update_server', 'handle', 'start']),
    'forkchoice': dict(entries=[('lib::ports::forkchoice::drive', 'cases/lighthouse-ported/src/ports/forkchoice/drive.rs', [])],
        inv=r'node::impl&%\d+::inv$', growth=['log_grows'],
        send=['sent_gains'], recv=['recvd_gains'], send_io=['sent_gains'], recv_io=['recvd_gains'], strict_io=True,
        emit=['call', 'persist'], take=['call', 'persist']),
    # one step per use of the API; `follows` holds `log_grows`
    'tuf': dict(entries=[('lib::ports::tuf::client', 'cases/tough-ported/src/ports/tuf/client.rs', [])],
        inv=r'::client::impl&%\d+::inv$', growth=['follows'],
        send=['sent_gains'], recv=['recvd_gains'], send_io=['sent_gains'], recv_io=['recvd_gains'], strict_io=True,
        emit=['step'], take=['step']),
    # the machine is the call boundary: `process` takes an input and hands outputs out, the calls about evidence do neither
    'malachite': dict(entries=[('lib::ports::malachite::machine', 'cases/malachite-ported/src/ports/malachite/machine.rs', [])],
        inv=r'::machine::impl&%\d+::ok$', growth=['log_grows'],
        send=['sent_gains', 'sent_same'], recv=['recvd_gains', 'recvd_same'],
        send_io=['sent_gains'], recv_io=['recvd_gains'], strict_io=True, emit=['process'], take=['process']),
    'pqsee': dict(entries=[
        ('lib::ports::pqsee::entries', 'src/ports/pqsee/entries.rs', ['accept','write','deliver','packet','expire','datagram','end']),
        ('lib::ports::pqsee::capture::tls', 'src/ports/pqsee/capture/tls.rs', ['handshake_data'])],
        inv=r'::(tcp_inv|tls_inv|quic_inv|dns_inv|flow_inv|ike_inv)$', growth=['grows'],
        send=['sent_gains'], recv=['recvd_gains'], send_io=['sent_gains'], recv_io=['recvd_gains'], strict_io=True, log_io=True,
        emit=['accept','write','handshake_data','deliver','packet','expire','datagram','end'],
        take=['accept','write','handshake_data','deliver','packet','expire','datagram','end']),
    # [A24] IOMatch at the step, in the library's words (`protocol/ghost_log_io.rs`): every step states, for each
    # direction, that its I/O record gained exactly what crossed (`sent_gains`, `recvd_gains`) or is as it was
    # (`sent_same`, `recvd_same`). The steps that return a `Ready` / `LightReady` must state `sent_gains`; `step` and
    # `step_checked`, which are handed a message, `recvd_gains`. The lifetime form (`sent_ok`, `recvd_ok`) stays in `wf`.
    'raft-rs': dict(inv=r'raw_node::impl&%\d+::wf$', growth=['log_grows'],
                    send=['sent_gains', 'sent_same'], recv=['recvd_gains', 'recvd_same'],
                    send_io=['sent_gains'], recv_io=['recvd_gains'], strict_io=True,
                    log_io=True,   # [§8.6] `bindings::sent_step` is the library's `sent_among`, `bindings::recv_step` its `recvd_among`
                    emit=['ready', 'advance', 'advance_append', 'advance_checked'], take=['step', 'step_checked'],
                    io_sig=dict(emit=r'\b(Ready|LightReady|Message)\b', take=r'\bMessage\b')),
    # [A24, KIO] strict (libp2p/coupling.md §21): the handler entry takes an event (`recvd_gains`) and may hand out a
    # reply; a poll hands out the requests of the queries that ran (`sent_some`: how many is decided inside it); every
    # other step states both records as they were. Until A24: `sent_ok` at `poll_k3` and `recv_ok` in `inv`, the
    # API calls' send half accepted as "messages leave only through `poll_k3`"
    'kad': dict(inv=r'behaviour::impl&%\d+::inv$', growth=['log_grows'],
                send=['sent_same', 'sent_some'], recv=['recvd_same', 'recvd_gains'],
                send_io=['sent_some'], recv_io=['recvd_gains'], strict_io=True,
                log_io=True,   # [§8.6] `io::sent_step` is the library's `sent_among`, `inputs::rx_step` its `recvd_among`
                emit=['poll_k3', 'on_connection_handler_event_k3'], take=['on_connection_handler_event_k3']),
    # [A24, §8.6] strict since 2026-11-24 (timely/roadmap.md §14): `step` hands batches to the progress transport and is
    # handed the messages it delivered; it states both records' gains, and, under the bindings' guard, `io_step`
    # (`sent_equal`, `recvd_equal` against the log's new sends and `RecvUpd`s). Until then: `outputs_ok`, `received`
    'timely': dict(inv=r'subgraph::impl&%\d+::wf$', growth=['is_prefix_of'],
                   send=['sent_gains', 'sent_same'], recv=['recvd_gains', 'recvd_same'],
                   send_io=['sent_gains'], recv_io=['recvd_gains'], strict_io=True, log_io=True,
                   emit=['step'], take=['step']),
    # the sequential host (the concurrent `CHost`'s steps are critical sections under its atomic invariant, not
    # function boundaries: outside this table)
    # [A24, TIO-3] strict (tikv/coupling.md §4.42): the arrival takes a request (`recvd_gains`, no reply); the other three
    # steps hand out replies (`replied`: the step's own reply first, then the woken commands' errors, as the send
    # record's gain) and take nothing (`recvd_same`). Until TIO-3: `io_out` / `io_in` (the history and the evidence,
    # not the records), the receive half accepted as the host contract on arrival
    'tikv': dict(entries=[('lib::ports::tikv::storage::txn::scheduler', 'src/ports/tikv/storage/txn/scheduler.rs', [])],
                 crate_visible=True, inv=r'scheduler::impl&%\d+::host_inv$', growth=['extends'],
                 send=['sent_gains', 'sent_same'], recv=['recvd_gains', 'recvd_same'],
                 send_io=['sent_gains'], recv_io=['recvd_gains'], strict_io=True,
                 log_io=True,   # [§8.6] `host_call` (every step's) holds `sent_among` (`out_rec`) and `recvd_within` (`seg_reads`)
                 emit=['run_next', 'effect', 'deadline'], take=['arrive']),
    # smoltcp [A24] (smoltcp/coupling.md §13): IOMatch at the step in the library's words, on the socket's I/O records.
    # `process` is handed a segment and returns a reply (`process_io`: `sent_gains` and `recvd_gains`), `dispatch`
    # hands `emit` a packet (`emitted`: `sent_gains` or `sent_same`; `recvd_same`); the application calls state
    # `sent_same` and `recvd_same`. Until A24 the columns named the log-level predicates (`reply_sends`, `wire_ok`,
    # `consumes_seg`, ...), and until 2026-11-20 StateMatch's `rel_send` / `rel_recv`
    'smoltcp': dict(entries=[('lib::ports::smoltcp::socket::tcp', 'src/ports/smoltcp/socket/tcp.rs', [])], crate_visible=True,
                    inv=r'tcp::impl&%\d+::node_inv$', growth=['app_recs', 'grows_by'],
                    send=['sent_gains', 'sent_same'], recv=['recvd_gains', 'recvd_same'],
                    send_io=['sent_gains'], recv_io=['recvd_gains'], strict_io=True,
                    log_io=True,   # [§8.6] send: `sent_equal` (`emitted` at `dispatch`, the reply at `process`); receive: `recvd_among` at `process`
                    emit=['process', 'dispatch'], take=['process'],
                    io_sig=dict(emit=r'\bTcpRepr\b', take=r'\bTcpRepr\b')),
    # `inv_owed`: the append path ends owing its commit step (O10-13), settled by a later call
    # a step is an Engine entry point or a method of the carrier `CoreProtocol` (openraft/coupling.md §2.6, §3)
    'openraft': dict(entries=[('lib::ports::openraft::engine::engine_impl', 'src/ports/openraft/engine/engine_impl.rs', []),
                              ('lib::ports::openraft::core::protocol', 'src/ports/openraft/core/protocol.rs',
                               ['append_membership', 'process_pending_reads', 'fail_pending_reads', 'handle_local_io',
                                'handle_state_machine_result', 'handle_tick', 'handle_tick_election'])],
                     crate_visible=True, inv=r'view::impl&%\d+::inv(_owed)?$', growth=['is_prefix_of', 'log_grows', 'log_grows_in'],
                     # [A24] both directions on the library's records (`EngineOutput::gsent`, `grecvd`), strict: every
                     # step states `sent_gains`, `sent_same`, or `sent_step` (a gain whose messages the log holds), and
                     # `recvd_gains` (with `recv_step`, every receipt one of the gain) or `recvd_same` (roadmap.md 0.10)
                     send=['sent_gains', 'sent_same', 'sent_step'], send_io=['sent_gains', 'sent_step'], strict_io=True,
                     log_io=True,   # [§8.6] `sent_step` is the library's `sent_among`, `recv_step` its `recvd_among`
                     emit=['elect', 'elect_by_leadership_transfer', 'handle_vote_req', 'handle_append_entries',
                           'handle_install_full_snapshot', 'broadcast_heartbeat'],
                     recv=['recvd_gains', 'recvd_same'], recv_io=['recvd_gains'],
                     # handed a message: the Engine's handlers and the carrier's notification entry (a Pre-Vote request
                     # stands for no message of the specification: `handle_pre_vote_req` states `recvd_same`)
                     take=['handle_vote_req', 'handle_vote_resp', 'handle_pre_vote_resp', 'handle_install_full_snapshot',
                           'append_entries', 'handle_append_entries', 'handle_notification']),
    # quinn: the core's steps (`StreamsState`, crate-visible) and the application handles (`streams/mod.rs`); the
    # coupling is stated as `coupled_live ==> coupled_live && logged_*` (it starts at `set_params`), so a step is a
    # method requiring the structural invariant (`wf`, `writing_ok`, a handle's `ok`), quinn/coupling.md §4
    'quinn': dict(entries=[('lib::ports::quinn::connection::streams::state', 'src/ports/quinn/connection/streams/state.rs',
                            ['write_control_frames']),   # `pub(in crate::connection)`
                           ('lib::ports::quinn::connection::streams', 'src/ports/quinn/connection/streams/mod.rs', []),
                           ('lib::ports::quinn::connection::streams::recv', 'src/ports/quinn/connection/streams/recv.rs', [])],
                  crate_visible=True,
                  inv=r'(streams::state::impl&%\d+::(wf|writing_ok)|streams::impl&%\d+::ok|streams::recv::impl&%\d+::inv)$',
                  growth=['logged_recv', 'logged_recv_free', 'logged_app', 'logged_stop', 'logged_emits_io', 'logged_read', 'gsame'],
                  # [A24] IOMatch at the step in the library's words, inside the growth predicates: every step states
                  # each direction (`sent_gains` / `sent_same`, `recvd_gains` / `recvd_same`)
                  send=['sent_gains', 'sent_same'], recv=['recvd_gains', 'recvd_same'],
                  send_io=['sent_gains'], recv_io=['recvd_gains'], strict_io=True,
                  log_io=True,   # [§8.6] `logged_emits_io` holds `sent_equal`, `logged_recv` / `logged_recv_free` hold `recvd_equal`
                  emit=['write_control_frames', 'write_stream_frames'],
                  take=['received', 'received_max_data', 'received_max_stream_data', 'received_max_streams', 'received_stop_sending'],
                  take_re=[r'streams::state::impl&%\d+::received_reset$'],   # not the handle's reset query (`RecvStream`)
                  io_sig=dict(emit=r'\bbuf:\s*&mut Vec<u8>', take=r'\bframe:\s*frame::(Stream|ResetStream)\b'),
                  io_sig_on=dict(emit='params', take='params')),
    # the host's apply loop and one committed entry (qdrant/host.md §3, §4): the history's invariant (StateMatch,
    # LogRefines, IOMatch) and the event log's, each kept as an implication; the responses out (`reads`, in
    # `node_inv`), the committed entries in (`entry_ops`, `spec_entry_op`)
    # [A24, QD14] strict (qdrant/host.md §8): both steps are handed committed entries and hand answers to the notifier;
    # `apply_normal_entry` states the gains for its entry (or `sent_same` when it answers none), `apply_entries` for
    # the entries of its pass, with no configuration change in range (R1). Until QD14: `reads`, `entry_ops`,
    # `spec_entry_op` (the history and the log, not the records)
    'qdrant': dict(entries=[('lib::ports::qdrant::host::entry', 'src/ports/qdrant/host/entry.rs', [])],
                   inv=r'host::impl&%\d+::(node_inv|events_inv)$', inv_form='implication', growth=['is_prefix_of'],
                   send=['sent_gains', 'sent_same'], recv=['recvd_gains', 'recvd_same'],
                   send_io=['sent_gains'], recv_io=['recvd_gains'], strict_io=True,
                   log_io=True,   # [§8.6] send: `sent_equal` against the history's new answers; receive: `rx_step` (`recvd_among` against the agreement log)
                   emit=['apply_entries', 'apply_normal_entry'], take=['apply_entries', 'apply_normal_entry']),
    # [§8.6] delta-rs: one step, a commit (`PreparedCommit::into_future_entry`; delta-rs/roadmap.md §11). It takes
    # the prepared commit by value (`by_value`: no `&mut self`), makes the two records and the log, empty, and
    # returns them, so its "invariant" is the host's premise before (`entry_ok`) and the writer's theorem after
    # (`wl_done`), and what the records gained in the call is the records (`io_step`)
    'delta-rs': dict(entries=[('lib::ports::deltars::kernel::transaction', 'src/ports/deltars/kernel/transaction/mod.rs',
                               ['into_future_entry'])],
                     by_value=True, only=['into_future_entry'],
                     inv=r'(transaction::impl&%\d+::entry_ok|coupling::writer::wl_done)$', growth=[],
                     send=['sent_gains', 'sent_same'], recv=['recvd_gains', 'recvd_same'],
                     send_io=['sent_gains'], recv_io=['recvd_gains'], strict_io=True, log_io=True,
                     emit=['into_future_entry'], take=['into_future_entry']),
}

# Gaps a reviewer has read (2026-11-06, `theory/contract-framework.md` §8.2), each with its reason. `accepted`: the
# contract holds in another form the vocabulary does not name; `open`: a real gap, tracked. `--check` fails only on a
# gap not listed here, so a new step without the contract, or a contract that loses a clause, stops the gate.
KAD_API = ['add_address', 'bootstrap', 'get_closest_peers', 'get_n_closest_peers', 'get_providers', 'get_record',
           'on_connection_handler_event_k3', 'on_dial_failure', 'on_swarm_event_k3', 'put_record', 'put_record_to',
           'remove_address', 'remove_peer', 'remove_record', 'start_providing', 'stop_providing']
OPENRAFT_STEPS = ['append_entries', 'elect', 'elect_by_leadership_transfer', 'handle_append_entries',
                  'handle_install_full_snapshot', 'handle_pre_vote_req', 'handle_pre_vote_resp', 'handle_vote_req',
                  'handle_vote_resp', 'initialize', 'on_building_snapshot_done', 'pre_elect', 'refresh_server_state',
                  'startup', 'trigger_purge_log', 'trigger_transfer_leader', 'try_purge_log']
OPENRAFT_HANDLERS = ['handle_install_full_snapshot', 'handle_pre_vote_req', 'handle_pre_vote_resp', 'handle_vote_req', 'handle_vote_resp']
# the carrier's steps (`core/protocol.rs`, openraft/coupling.md §2.6)
OPENRAFT_CARRIER = ['append_membership', 'broadcast_heartbeat', 'fail_pending_reads', 'handle_local_io', 'handle_notification',
                    'handle_state_machine_result', 'handle_tick', 'handle_tick_election', 'process_pending_reads',
                    'send_heartbeat', 'write_entries']
KNOWN_GAPS = {}
for n in ('inv', 'growth', 'send', 'recv'):
    KNOWN_GAPS[('pubgrub', 'rewind_to', n)] = ('accepted', "a method of the arena that a suspended solver left; the premise is that solver's, which is borrowed and unchanged")
# [A24, KIO] kad's send half is stated at every step (`sent_same`, or `sent_some` at the poll and the handler entry): the
# gaps accepted until 2026-11-23 as "messages leave only through `poll_k3`" are no longer listed.
for n in ['arrive', 'run_next', 'deadline']:
    KNOWN_GAPS[('tikv', n, 'growth')] = ('accepted', 'the store is unchanged (`self.e == old(self).e`), so is its log')
# [TIO-3] the receive half is stated at every step (`recvd_gains` at the arrival, `recvd_same` elsewhere): the gaps
# accepted until 2026-11-22 as "the host contract on arrival" are no longer listed. The evidence a request carries
# (`cmd_ready`) stays the arrival's premise until the run model (tikv/coupling.md §4.42, TIO-5).
# [A20-7] openraft's receive half is stated at every step: the growth says which receipts the view gained
# (`recvs_in`: none in `log_grows`, the readings of the step's parameters in `log_grows_in`).

# quinn (2026-11-06, quinn/coupling.md §8.13-§8.14): frames leave only through the two frame writers, which state the
# bytes they write (`wire_of`), and come in only through the reception handlers, which state the frame consumed
# (`recv_rec`); every other step logs records that send and consume no frame (`app_rec`, `emit_rec`'s `sent` only at
# the writers), and the application calls state their own I/O, the call's data and results (`wrote`, `read_matches`)
QUINN_EMIT = ['write_control_frames', 'write_stream_frames']
QUINN_RECV = ['received', 'received_max_data', 'received_max_stream_data', 'received_max_streams', 'received_stop_sending']
QUINN_STEPS = ['accept', 'finish', 'open', 'read', 'received_reset', 'reset', 'set_priority', 'stop', 'write', 'write_chunks',
               'next', 'poll', 'received_ack_of', 'reset_acked', 'retransmit', 'retransmit_all_for_0rtt', 'set_max_concurrent',
               'set_params', 'set_receive_window', 'set_send_window', 'zero_rtt_rejected'] + QUINN_EMIT + QUINN_RECV
# [A24] quinn's I/O columns are strict (every step states both directions in its growth predicate), so the send and
# receive gaps accepted until 2026-11-21 (frames leave only through the writers, come in only through the handlers)
# are no longer listed: a step that does no I/O says so (`sent_same`, `recvd_same`).
KNOWN_GAPS[('delta-rs', 'into_future_entry', 'growth')] = ('accepted', 'the log is made in the call, empty (`WLog::new`), and returned: '
                                                            'there is no log before the step to grow from')
KNOWN_GAPS[('quinn', 'set_params', 'growth')] = ('accepted', 'the coupling starts here: the log is created, empty, from the fresh '
                                                 'endpoint (`coupled_live` holds after, not before)')
for n in ['zero_rtt_rejected', 'retransmit_all_for_0rtt']:
    KNOWN_GAPS[('quinn', n, 'growth')] = ('open', '0-RTT is outside the coupling (quinn/coupling.md §5): the step keeps `wf` only')
KNOWN_GAPS[('quinn', 'read', 'inv')] = ('accepted', 'the handle lends itself to the `Chunks` it returns, whose invariant '
                                        '(`recv::impl::inv`) the postcondition states; `Chunks::next` restates it')

IO_HINT = re.compile(r'sent|send|recv|receiv|reply|recorded|output|outs_|wire|inbound|delivers|told|pushed|io_|iomatch', re.I)
# [§8.6] IOMatch at a step against the log, in the library's words (`protocol/ghost_log_io.rs`): the strength a step
# states of each direction it does I/O in
LOG_IO = {'send': ['sent_equal', 'sent_among'], 'recv': ['recvd_equal', 'recvd_among', 'recvd_within']}
LOG_MARK = {'sent_equal': '=log', 'recvd_equal': '=log', 'sent_among': 'in log', 'recvd_among': 'in log',
            'recvd_within': 'in record'}   # a receipt the log gained reads a message of the record (handed in by this step or earlier)

LIB_PREFIXES = ('core::', 'alloc::', 'std::', 'builtin::')


def last(p):
    return p.split('::')[-1]


def entries(case, step, by):
    """The case's entry points: the `pub fn`s (and, for a crate-visible API, `pub(crate) fn`s) of the named files,
    plus the names listed, matched to the VIR's executable functions by module and name."""
    spec = step.get('entries') or case.get('entries', [])
    pat = r'^\s*pub(?:\(crate\))? fn ([A-Za-z_][A-Za-z0-9_]*)' if step.get('crate_visible') else r'^\s*pub fn ([A-Za-z_][A-Za-z0-9_]*)'
    out = []
    for mod, path, extra in spec:
        names = set(extra)
        try:
            names |= set(re.findall(pat, open(path).read(), re.M))
        except OSError:
            pass
        for p, f in by.items():
            if f.get('module') == mod and f['mode'] == 'Exec' and last(p) in names and 'line_lo' in f:
                out.append(p)
    return sorted(set(out))


def mut_self(f, name, files):
    """Whether the function's signature takes `&mut self`: read from the source at the item, or (a method a macro
    wraps, whose span is the macro's: raft-rs's `step_contract!`) from the first signature of that name in the
    entry files."""
    def sig_at(lines, lo, hi):
        for i in range(lo, hi):
            if re.search(r'\bfn ' + re.escape(name) + r'\b', lines[i]):
                return ' '.join(lines[i:i + 3])
        return None
    try:
        lines = open(f['file']).read().split('\n')
        lo = max(0, f.get('line_lo', 1) - 1)
        sig = sig_at(lines, lo, min(len(lines), lo + 60))
    except OSError:
        sig = None
    for path in ([] if sig else files):
        try:
            ls = open(path).read().split('\n')
        except OSError:
            continue
        sig = sig_at(ls, 0, len(ls))
        if sig:
            break
    return bool(sig) and '&mut self' in sig


def contract_clauses(f, name):
    """The clauses of the function's contract, read from the source (split at top-level commas), or [] when the
    source is not found."""
    try:
        lines = open(f['file']).read().split('\n')
    except OSError:
        return []
    lo = max(0, f.get('line_lo', 1) - 1)
    start = next((i for i in range(lo, min(len(lines), lo + 60)) if re.search(r'\bfn ' + re.escape(name) + r'\b', lines[i])), None)
    if start is None:
        return []
    text = []
    for i in range(start, len(lines)):
        if re.match(r'^\s*\{\s*$', lines[i]):
            break
        text.append(re.sub(r'//.*', '', lines[i]))
    m = re.search(r'\b(requires|ensures)\b', '\n'.join(text))
    body = '\n'.join(text)[m.start():] if m else ''
    out, cur, d = [], '', 0
    for ch in body:
        if ch in '([{': d += 1
        elif ch in ')]}': d -= 1
        if ch == ',' and d == 0:
            out.append(cur); cur = ''
        else:
            cur += ch
    return out + [cur]


def kept_as_implication(clauses, inv):
    """Whether a clause reads `old(self).inv() ... ==> final(self).inv()`."""
    for c in clauses:
        if '==>' not in c:
            continue
        lhs, rhs = c.split('==>', 1)
        if re.search(r'old\(self\)\.' + inv + r'\(\)', lhs) and re.search(r'final\(self\)\.' + inv + r'\(\)', rhs):
            return True
    return False


def signature(f, name, files):
    """(parameters, return type) of the function's signature, as source text; ('', '') when not found."""
    def grab(lines, lo, hi):
        for i in range(lo, hi):
            if re.search(r'\bfn ' + re.escape(name) + r'\b', lines[i]):
                text = ''
                for j in range(i, min(len(lines), i + 12)):
                    text += ' ' + re.sub(r'//.*', '', lines[j])
                    if re.search(r'\b(requires|ensures)\b|\{\s*$', lines[j]):
                        break
                return re.split(r'\b(?:requires|ensures)\b', text)[0]
        return None
    sig = None
    try:
        lines = open(f['file']).read().split('\n')
        lo = max(0, f.get('line_lo', 1) - 1)
        sig = grab(lines, lo, min(len(lines), lo + 60))
    except OSError:
        pass
    for path in ([] if sig else files):
        try:
            ls = open(path).read().split('\n')
        except OSError:
            continue
        sig = grab(ls, 0, len(ls))
        if sig:
            break
    if not sig:
        return '', ''
    head, _, ret = sig.partition('->')
    return head, ret


def refs(f, sec):
    return [q for q in f['sections'].get(sec, []) if not q.startswith(LIB_PREFIXES)]


def closure(by, roots):
    """Every function reachable from `roots` through spec bodies (the definitions a postcondition means)."""
    seen, todo = set(), list(roots)
    while todo:
        p = todo.pop()
        if p in seen:
            continue
        seen.add(p)
        f = by.get(p)
        if f and f['mode'] == 'Spec':
            todo.extend(refs(f, 'body'))
    return seen


def audit(name, by):
    case, step = CASES.get(name, {}), STEPS[name]
    rows = []
    files = [path for _, path, _ in (step.get('entries') or case.get('entries', [])) if path]
    for p in entries(case, step, by):
        if step.get('only') and last(p) not in step['only']:
            continue
        f = by[p]
        pre, post = refs(f, 'require'), refs(f, 'ensure')
        if step.get('inv_form') == 'implication':
            cl = contract_clauses(f, last(p))
            inv = sorted({last(q) for q in post if re.search(step['inv'], q) and kept_as_implication(cl, last(q))})
            if not inv or not mut_self(f, last(p), files):
                continue                                      # not a step
        else:
            if not any(re.search(step['inv'], q) for q in pre) or not (step.get('by_value') or mut_self(f, last(p), files)):
                continue                                      # not a step: an accessor, a constructor, a check
            inv = sorted({last(q) for q in post if re.search(step['inv'], q)})
        growth = sorted({last(q) for q in post if last(q) in step['growth']})
        inv_roots = [q for q in post if re.search(step['inv'], q)]
        reach = {last(q) for q in closure(by, post)}
        own = {last(q) for q in closure(by, [q for q in post if q not in inv_roots])}
        text = ' '.join(contract_clauses(f, last(p)))
        params, ret = signature(f, last(p), files)
        cols = {}
        for col, lst in (('send', 'emit'), ('recv', 'take')):
            names = set(step[col])
            stated = sorted(names & own)
            if step.get(col + '_text') and re.search(step[col + '_text'], text):
                stated.append('(text)')
            via = sorted((names & reach) - own)
            does_io = last(p) in step.get(lst, []) or any(re.search(rx, p) for rx in step.get(lst + '_re', []))
            on = step.get('io_sig_on', {}).get(lst, 'ret' if lst == 'emit' else 'params')
            sig_io = bool(step.get('io_sig')) and bool(re.search(step['io_sig'][lst], ret if on == 'ret' else params))
            logged = sorted(set(LOG_IO[col]) & own)
            cols[col] = dict(stated=stated, via=via, does_io=does_io, sig_io=sig_io, logged=logged)
        io = sorted(n for n in reach if IO_HINT.search(n))
        rows.append(dict(name=last(p), path=p, file=rel(f['file']), line=f.get('line_lo'), inv=inv, growth=growth,
                         send=cols['send']['stated'], recv=cols['recv']['stated'], cols=cols, io=io))
    return rows


def io_status(name, r, col):
    """A step's IOMatch cell: 'ok' (stated by the step), 'no-io' (the step does no I/O in that direction and keeps the
    lifetime invariant), or a gap: 'unclassified' (the case lists no emit / take yet and the name is reached through
    the invariant only), 'unlisted' (the signature says the step does I/O, the lists do not), 'missing'."""
    step, c = STEPS[name], r['cols'][col]
    lst = 'emit' if col == 'send' else 'take'
    strict = step.get('strict_io')
    if strict is True or (strict and col in strict):
        # every step states the direction; a step that does I/O states the gain, not only "as it was"
        if c['sig_io'] and not c['does_io']:
            return 'unlisted'
        if c['does_io'] and not (set(step[col + '_io']) & set(c['stated'])):
            return 'missing'
        if not c['stated']:
            return 'missing'
        if step.get('log_io') and c['does_io'] and not c['logged']:
            return 'missing-log'
        return 'ok'
    if c['stated']:
        return 'ok'
    if lst not in step:
        return 'unclassified' if c['via'] else 'missing'
    if c['sig_io'] and not c['does_io']:
        return 'unlisted'
    if c['does_io']:
        return 'missing'
    return 'no-io' if c['via'] else 'missing'


def gaps(name, rows):
    """(case, step, column, where, status): status `new` for a gap KNOWN_GAPS does not list."""
    out = []
    for r in rows:
        for col in ('inv', 'growth'):
            if not r[col]:
                status = KNOWN_GAPS.get((name, r['name'], col), ('new', ''))[0]
                out.append((name, r['name'], col, f"{r['file']}:{r['line']}", status))
        for col in ('send', 'recv'):
            st = io_status(name, r, col)
            if st in ('ok', 'no-io'):
                continue
            known = KNOWN_GAPS.get((name, r['name'], col))
            if known:
                status = known[0]
            elif st == 'unclassified':
                status = 'open'
            else:
                status = 'new'
            out.append((name, r['name'], col, f"{r['file']}:{r['line']}", status))
    return out


UNCLASSIFIED = ('IOMatch is reached through the invariant only, and the case lists no `emit` / `take` steps yet: whether '
                'each step that does I/O states it itself has not been read (2026-11-20)')


def main():
    by = load(sys.argv[1])
    args = sys.argv[2:]
    check = '--check' in args
    names = [a for a in args if a != '--check'] or list(STEPS)
    allgaps = []
    for name in names:
        rows = audit(name, by)
        print(f'## {name}: {len(rows)} steps (vocabulary: inv `{STEPS[name]["inv"]}`, growth {STEPS[name]["growth"]}, '
              f'send {STEPS[name]["send"]}, recv {STEPS[name]["recv"]})\n')
        print('| step | inv | growth | send | recv | where |')
        print('|---|---|---|---|---|---|')
        for r in rows:
            c = lambda xs: ', '.join(f'`{x}`' for x in xs) if xs else '-'

            def io(col):
                d, st = r['cols'][col], io_status(name, r, col)
                cell = ', '.join([f'`{x}`' for x in d['stated']] + [f'(inv) `{x}`' for x in d['via']]) or '-'
                if STEPS[name].get('log_io') and d['does_io'] and d['logged']:
                    cell += ' (' + ', '.join(LOG_MARK[x] for x in d['logged']) + ')'
                return cell if st == 'ok' else f'{cell} [{st}]'
            print(f"| `{r['name']}` | {c(r['inv'])} | {c(r['growth'])} | {io('send')} | {io('recv')} | `{r['file']}:{r['line']}` |")
        ios = sorted({n for r in rows for n in r['io']})
        print(f'\nI/O-like definitions the postconditions reach: {", ".join(ios) if ios else "(none)"}\n')
        allgaps += gaps(name, rows)
    by_status = {}
    for g in allgaps:
        by_status.setdefault(g[4], []).append(g)
    for status in ('new', 'open', 'accepted'):
        gs = by_status.get(status, [])
        if not gs:
            continue
        print(f'{status} gaps: {len(gs)}')
        reasons = {}
        for case, step, col, where, _ in gs:
            why = KNOWN_GAPS.get((case, step, col), ('', UNCLASSIFIED if status == 'open' else 'not listed in KNOWN_GAPS'))[1]
            reasons.setdefault((case, col, why), []).append(step)
        for (case, col, why), steps in sorted(reasons.items()):
            print(f'  {case} {col} ({len(steps)}): {", ".join(steps)}')
            print(f'      {why}')
    if check and by_status.get('new'):
        sys.exit(1)
    if check:
        print(f'step contracts: no new gap ({sum(len(v) for v in by_status.values())} listed)')


if __name__ == '__main__':
    main()
