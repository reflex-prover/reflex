#!/usr/bin/env python3
"""No way past the I/O wrapper (theory/contract-framework.md §8.5, `protocol/ghost_log_io.rs`).

A node's I/O records (`IoRec`) say what really crossed its boundary. That holds only if the record is extended
where the messages cross and nowhere else. This lint keeps it:

  - `.cross(` (the record's one extension) is called only inside the functions a case lists as its I/O wrappers;
  - `IoRec::new(` (a fresh record) is called only inside the constructors a case lists: a record replaced by a
    fresh one would forget what crossed;
  - a field of type `IoRec` is declared only in the structures a case lists;
  - a call that hands messages to unverified code without a record of its own (`RAW`) is made only inside its
    wrapper;
  - (OpenRaft, A24 phase 2 step 3) a receipt tagged as a row's reading (`PMsg::Ann(row)`, which the agreement
    theorem takes from the named rows instead of proving it from the sender's record) is tagged so only in the
    functions listed in `ANN`, with the rows listed there: a payload reading cannot be moved to the rows unseen.
  - a crossing that is a proof function (`callers`) is called only from the functions listed for it: the place where
    the message really crosses (TiKV's concurrent host, whose records are in an atomic invariant).

The equations at the steps (`sent_gains`, `recvd_gains`, `sent_same`, `recvd_same`) are checked by
`scripts/locality/step_contracts.py`; together: a verified step cannot hand a message out or take one in without
the record saying so, and nothing else writes the record. What stays outside is the host reading a queue the
node's type leaves public (raft-rs: `RawNode::raft`, `Raft::msgs`, as upstream): a host contract.

Usage (from the repository root):  python3 scripts/io_boundary_lint.py     # exit 1 on a violation
A case in its own repository (MOUNTED) is checked only on its own, with `--case NAME`, which reads that case's
source tree instead of src/.
"""
import os
import re
import sys

LIB = 'src/protocol/ghost_log_io.rs'

# Cases kept in their own repository and mounted as submodules under cases/: case -> its source tree. Reflex's CI
# does not check them; the case's own checks run this lint with --case.
MOUNTED = {'kube': 'cases/kube-rs-ported/src', 'ureq': 'cases/ureq-proto-ported/src',
           'malachite': 'cases/malachite-ported/src',
           'actix': 'cases/actix-http-ported/src',
           'sdam': 'cases/mongo-rust-driver-ported/src',
           'snow': 'cases/snow-ported/src',
           'restate': 'cases/sdk-shared-core-ported/src',
           'forkchoice': 'cases/lighthouse-ported/src',
           'tuf': 'cases/tough-ported/src',
           'wg': 'cases/gotatun-ported/src',
           'pubgrub': 'cases/pubgrub-ported/src',
           'vsock': 'cases/firecracker-ported/src'}

# case -> file -> what may appear in it
CASES = {
    # every call of the host goes through one method of `Io`, which records what crossed; `take_in` and `hand_out` extend the records,
    # and `resume` makes them again from the log that the snapshot was taken of
    'vsock': {
        'cases/firecracker-ported/src/ports/vsock/io.rs': dict(
            wrappers=['take_in', 'hand_out', 'resume'], fresh=['new', 'resume'], fields=['Journal.input', 'Journal.output'],
            callers={'take_in': ['accept', 'connect_nonblocking', 'read', 'write', 'epoll_ctl', 'epoll_listen', 'epoll_wait', 'now', 'pop_tx', 'pop_ev', 'read_ev_kick',
                                 'take_reset', 'restart'],
                     'hand_out': ['write', 'close', 'epoll_ctl', 'epoll_listen', 'epoll_del', 'used_rx', 'used_ev', 'store']}),
    },
    'pubgrub': {
        # one place appends to the records, `act`; a copied solver's journal (`fork`) is rebuilt from the log it copies
        'cases/pubgrub-ported/src/ports/pubgrub/coupling.rs': dict(
            wrappers=['act', 'fork'], fresh=['new', 'fork'], fields=['Journal.input', 'Journal.output'],
            callers={'fork': ['clone'],
                     'act': ['record', 'merge_into', 'init', 'add_package_version_dependencies', 'add_decision', 'pick_highest_priority_pkg', 'extract_solution', 'backtrack_package', 'propagate', 'propagate_one', 'go_through', 'conflict_resolution', 'learn']}),
    },
    # a file comes in with the end of its download, a failure and a reading at once (`receive`); targets, copies and answers go
    # out in the other three
    'tuf': {
        'cases/tough-ported/src/ports/tuf/coupling.rs': dict(
            wrappers=['receive', 'answer', 'persist', 'write_out'], fresh=['new'],
            fields=['Journal.input', 'Journal.output']),
    },
    # every message, packet, key and reading crosses in `pass`, with the action that takes it or hands it out; `act_with` is for the
    # actions that give an index, and takes the generator's number behind it
    'wg': {
        'cases/gotatun-ported/src/ports/wg/journal.rs': dict(
            wrappers=['pass'], fresh=['new'], fields=['Journal.input', 'Journal.output'],
            callers={'pass': ['act', 'act_with'], 'act_with': ['handle_handshake_init', 'format_handshake_initiation'], 'act': ['new_with_rng', 'reset', 'set_static_private', 'set_preshared_key', 'encapsulate_with_session',
                             'handle_incoming_packet', 'handle_handshake_init', 'handle_handshake_response', 'handle_cookie_reply',
                             'decapsulate_with_session', 'format_handshake_initiation', 'queue_packet', 'update_timers']}),
    },
    # every call of the application (`begin`), use of the cipher (`note`) and answer crosses here; a drawn key pair (`draw`) is in the
    # host's ledger, as each use of the cipher is
    'snow': {
        'cases/snow-ported/src/ports/snow/journal.rs': dict(
            wrappers=['begin', 'note', 'answer'], fresh=['new'], fields=['Journal.input', 'Journal.output'],
            callers={'begin': ['whole', 's_begins', 'payload_begins', 'send_begins', 'rekey_begins'], 'note': ['encrypt', 'rekey'],
                     'answer': ['whole', 'write_done', 'send_ends', 'rekey_ends'], 'draw': ['write_e']}),
    },
    # the two drivers (`serve.rs`, `ask.rs`) hand octets to the codec and its results to the caller through these. The names
    # are shared by the two journals, so `callers` covers both drivers
    'actix': {
        'cases/actix-http-ported/src/ports/actix/server_log.rs': dict(
            wrappers=['receive', 'give_request', 'give_data', 'end', 'reject'], fresh=['new'],
            fields=['Journal.input', 'Journal.output'],
            callers={'receive': ['read'], 'give_request': ['give_head'], 'give_data': ['give_content', 'take_part'],
                     'reject': ['decode', 'give_up'], 'end': ['body_over', 'finish']}),
        'cases/actix-http-ported/src/ports/actix/client_log.rs': dict(
            wrappers=['receive', 'send_head', 'send_body', 'give_interim', 'give_response', 'give_data', 'end', 'report', 'reject'],
            fresh=['new'], fields=['Journal.input', 'Journal.output'],
            callers={'send_head': ['put_head'], 'send_body': ['put_out'], 'give_interim': ['take_head'],
                     'give_response': ['take_head'], 'report': ['release']}),
    },
    'kube': {
        'cases/kube-rs-ported/src/ports/kube/coupling.rs': dict(
            wrappers=['begin', 'release_ready_signal'], fresh=['new'],
            fields=['Journal.input', 'Journal.output'],
            callers={'release_ready_signal': ['finish']}),
    },
    # every octet and result crosses in one of these, called where the client's buffers are read or written
    'ureq': {
        'cases/ureq-proto-ported/src/ports/ureq/coupling.rs': dict(
            wrappers=['send_body', 'drop_interim', 'give_response', 'give_body', 'report'], fresh=['new'],
            fields=['Journal.input', 'Journal.output'],
            callers={'send_body': ['write'], 'drop_interim': ['try_read_100', 'try_response'],
                     'give_response': ['take_response'], 'give_body': ['read'], 'report': ['proceed']}),
    },
    # a reply crosses where the worker takes it in, an operation where the selection hands the server out
    'sdam': {
        'cases/mongo-rust-driver-ported/src/ports/sdam/journal.rs': dict(
            wrappers=['record_action', 'hear', 'hand_out'], fresh=['new'], fields=['Journal.input', 'Journal.output'],
            callers={'record_action': ['hear', 'hand_out', 'note'], 'hear': ['update_server'], 'hand_out': ['select_server']}),
    },
    # the endpoint hands the transport's messages to the state machine, and its output to the host, through these two
    'restate': {
        'cases/sdk-shared-core-ported/src/ports/restate/vm_log.rs': dict(
            wrappers=['hear', 'flush'], fresh=['new'], fields=['Journal.input', 'Journal.output'],
            callers={'hear': ['read_frame'], 'flush': ['take_output']}),
    },
    # every call is recorded with its answer, by the boundary function that made it
    'forkchoice': {
        'cases/lighthouse-ported/src/ports/forkchoice/journal.rs': dict(
            wrappers=['answer'], fresh=['new', 'resume'], fields=['Journal.input', 'Journal.output'],
            callers={'answer': ['start', 'resume', 'call', 'persist']}),
    },
    # every input goes in and every output comes out through one call
    'malachite': {
        'cases/malachite-ported/src/ports/malachite/machine.rs': dict(
            wrappers=['process'], fresh=['new', 'move_to_height'],
            fields=['Machine.given', 'Machine.gave']),
    },
    'pqsee': {
        'src/ports/pqsee/io.rs': dict(
            wrappers=['receive_input', 'release_output'], fresh=['new'], fields=['Channel.boundary'],
            callers={'receive_input':['accept','write','deliver','packet','expire','datagram','end','handshake_data'],
                     'release_output':['accept','write','deliver','packet','expire','datagram','end','dispatch','finish_call']}),
    },
    'raft-rs': {
        'src/ports/raftrs/raw_node.rs': dict(
            # the send wrapper (the queue leaves for the `Ready`) and the receive wrapper (the message handed to `step`)
            # [A26-1] and the application interface (`deliver`: committed entries, a snapshot)
            wrappers=['hand_out', 'step', 'deliver', 'persist_out', 'report_in', 'request_in'],   # [A26-4] and the application's requests
              # [A26-3] what a Ready hands out to persist, and the host's reports
            # a fresh node: `new`, `new_gated`, `new_from_store`
            fresh=['new_gated', 'new_from_store', 'new'],
            fields=['RawNode.sent', 'RawNode.recvd', 'RawNode.delivered', 'RawNode.stored', 'RawNode.reported', 'RawNode.requested'],
        ),
    },
    'smoltcp': {
        'src/ports/smoltcp/socket/tcp.rs': dict(
            # the send wrappers: `emit_recorded` (what `dispatch`'s `emit` took) and `process` (the reply it returns);
            # the receive wrapper: `process` (the segment it is handed)
            wrappers=['emit_recorded', 'process'],
            # a fresh socket
            fresh=['new'],
            fields=['SocketGhost.sent', 'SocketGhost.recvd'],
        ),
    },
    # [A24] quinn: frames leave through the six `send_*` wrappers (each writes one frame's encoding to the host's
    # buffer; a STREAM frame's payload is copied after its header, `write_stream_frames`); frames come in at the
    # `received_*` handlers, whose segment `couple::glog_rec` records together with the frame it consumes
    'quinn': {
        'src/ports/quinn/connection/streams/state.rs': dict(
            wrappers=['send_max_data', 'send_reset', 'send_stop', 'send_max_stream_data', 'send_max_streams', 'send_stream_meta'],
            fresh=['new', 'set_params'],   # a fresh state; the coupling (and its records) starts at `set_params`
            fields=['StreamsState.gsent', 'StreamsState.grecvd'],
        ),
        'src/ports/quinn/connection/streams/couple.rs': dict(wrappers=['glog_rec']),
    },
    # [A24, QD14] Qdrant: answers leave through `notify_operation` (it forwards to the host's notifier); the host
    # builds the manager, so no constructor of the port makes a record (qdrant/host.md §8)
    # [A24, DL8] delta-rs: a commit's request leaves through the `put_opts` shim (it forwards to the host's object
    # store, `host_put_opts`); the store's answers come in through the read, replay and put shims, and the prepared
    # snapshot at the real entry; the writer's view of the store is made by `StoreView::new` (delta-rs/roadmap.md §10)
    'deltars': {
        'src/ports/deltars/shims/object_store.rs': dict(wrappers=['put_opts']),
        'src/ports/deltars/logstore/mod.rs': dict(wrappers=['read_commit_entry', 'get_latest_version']),
        'src/ports/deltars/kernel/snapshot.rs': dict(wrappers=['try_new', 'update']),
        # [DL8-3] the real entry: the history the commit was prepared against crosses as the store's first answer
        'src/ports/deltars/kernel/transaction/mod.rs': dict(wrappers=['into_future_entry']),
        'src/ports/deltars/coupling/store.rs': dict(fresh=['new'], fields=['StoreView.puts', 'StoreView.recvd']),
        # [A26] the application channel: the outcome the commit returns crosses at `wl_finish` (the return)
        'src/ports/deltars/coupling/writer.rs': dict(wrappers=['wl_finish'], fresh=['new'], fields=['WLog.told']),
    },
    # [A24, TIO-1..4] TiKV (tikv/coupling.md §4.42): every reply to a client leaves through a reply interface
    # (`execute_recorded`, `execute_recorded_c`, `read_get`, each forwarding to the client), every request comes in at
    # an arrival
    'tikv': {
        # the sequential host: the reply interface (send) and the arrival (receive); `Host::new` makes the records.
        # [TIO-4] the concurrent host: its records are the atomic invariant's (`SchedGhost`), made in `cnew_parts`
        'src/ports/tikv/storage/txn/scheduler.rs': dict(wrappers=['execute_recorded', 'arrive', 'effect', 'on_write_finished'], fresh=['new', 'cnew_parts'],   # [TCH] `effect`: the write batch
                                                        fields=['Host.outs', 'Host.ins', 'Host.writes', 'Host.cached']),
        # [TIO-4] the concurrent host's crossings, inside the invariant: the request delivered (`ghost_store_arrive`, the
        # arrival event) and the reply handed over (`ghost_store_hand_over`, called by `execute_recorded_c` and
        # `read_get` after the hand-over)
        'src/ports/tikv/storage/txn/sched_ghost.rs': dict(wrappers=['ghost_store_arrive', 'ghost_store_cross', 'ghost_store_hand_over', 'ghost_ctx_effect', 'ghost_cache_cross'],   # [TCH-2] the write batch; [DS-W7] a commit that carries its decision
                                                         fields=['SchedGhost.outs', 'SchedGhost.ins', 'SchedGhost.writes', 'SchedGhost.refusals', 'SchedGhost.cached'],   # [TCH-3] the engine's refusals
                                                         # [TIO-4c] the two crossings are proof functions: each may be
                                                         # called only where the message really crosses
                                                         callers={'ghost_store_hand_over': ['execute_recorded_c', 'read_get'],
                                                                  'ghost_store_arrive': ['env_arrive'],
                                                                  'ghost_store_cross': ['env_arrive_decided'],   # [DS-W7]
                                                                  'ghost_ctx_effect': ['effect_c', 'effect_mem_c', 'refused_c'],
                                                                  'ghost_cache_cross': ['on_write_finished']}),   # [TCH-5] the status cache
    },
    'qdrant': {
        'src/ports/qdrant/host/state_machine.rs': dict(wrappers=['notify_operation']),
        # committed entries come in at `apply_normal_entry`, which records each with its reading at its returns
        'src/ports/qdrant/host/entry.rs': dict(wrappers=['apply_normal_entry']),
        'src/ports/qdrant/host/mod.rs': dict(fields=['ConsensusManager.responses', 'ConsensusManager.recvd']),
    },
    # [A24, TMIO] Timely (timely/roadmap.md): the progress channel. `Progcaster::send` hands a batch to the trusted
    # pusher, `Progcaster::recv` takes the delivered messages from the trusted puller; the caster holds both records.
    # (Data messages between operators are outside the progress protocol's spec: no record.)
    'timely': {
        'src/ports/timely/progress/broadcast.rs': dict(
            wrappers=['send', 'recv'], fields=['Progcaster.gsent', 'Progcaster.grecvd']),
        # [TM-CH] the scope's reports to its parent: the shared cell is written in `propagate_pointstamps` only
        'src/ports/timely/progress/subgraph.rs': dict(wrappers=['propagate_pointstamps'], fields=['Subgraph.gscope']),
    },
    # [A24] openraft (openraft/roadmap.md 0.10; the receive record since phase 2). The Engine
    # hands its messages to the host through `EngineOutput::hand_out` (a queued command) or returns them
    # (`handle_vote_req`'s reply); the carrier's `broadcast_heartbeat` hands the heartbeat events to the workers;
    # a replication stream builds its request in `next_request`, on its own record.
    'openraft': {
        'src/ports/openraft/engine/engine_output.rs': dict(
            wrappers=['hand_out', 'hand_store', 'take_requests'], fresh=['default', 'new'],   # [OCH-1/2] `hand_store`: the storage commands; [OCH-6] `take_requests`: a client write's payloads
            fields=['EngineOutput.gsent', 'EngineOutput.grecvd', 'EngineOutput.gstore', 'EngineOutput.greq']),
        # send: the two returned replies; receive (phase 2): the handlers that are handed a message
        'src/ports/openraft/engine/engine_impl.rs': dict(wrappers=['handle_vote_req', 'handle_pre_vote_req', 'handle_vote_resp',
                                                                   'handle_pre_vote_resp', 'handle_install_full_snapshot', 'append_entries']),
        # send: the heartbeats; receive: what the carrier reads of a notification
        'src/ports/openraft/core/protocol.rs': dict(wrappers=['hand_heartbeats', 'handle_notification']),
        # what the carrier reads of an AppendEntries request past the Engine's step: the commit share it learned
        # (receive), the read probe it echoed (receive) and the acknowledgement that rides the append reply (send)
        'src/ports/openraft/coupling/fcommit.rs': dict(wrappers=['ghost_learn_commit']),
        'src/ports/openraft/coupling/read.rs': dict(wrappers=['ghost_ae_echo']),
        'src/ports/openraft/replication/stream_protocol.rs': dict(
            wrappers=['next_request'], fields=['StreamProtocol.gsent']),
    },
    # [A24, KIO] Kademlia (libp2p/coupling.md §21): a message to a handler is put on a way out by `hand_out` (the
    # swarm queue) or parked for a dial (`park_recorded`, called where `poll_k3` parks it); the events a handler
    # hands in come through the one entry
    'kad': {
        'src/ports/kad/behaviour.rs': dict(
            wrappers=['hand_out', 'park_recorded', 'on_connection_handler_event_k3'],
            fresh=['with_config'], fields=['Behaviour.gsent', 'Behaviour.grecvd']),
    },
}

# Calls that hand messages to code outside the proof without touching a record: each may appear only inside the
# listed wrapper (anywhere in `src`), so the record is extended where the messages leave.
RAW = {
    'pqsee': [(r'\bctx\.handshake_message\(', 'dispatch')],
    'openraft': [(r'\.heartbeat_handle\.broadcast\(', 'hand_heartbeats')],
    # Kademlia: a request is parked for a dial only where `poll_k3` records it, and a new connection's handler is
    # given the parked requests only by `preload_new_handler` (outside the verified region: KG20)
    'kad': [(r'\.pending_rpcs\.push\(', 'poll_k3'), (r'\.on_behaviour_event\(', 'preload_new_handler')],
    # [A24, TMIO] the trusted transport's two calls, each inside the caster's wrapper only
    'timely': [(r'\.channel\.push\(', 'send'), (r'\.channel\.pull\(', 'recv')],
}

# [A24, phase 2, step 3] OpenRaft's readings that depend on the receiver's state, and their rows: file -> function ->
# rows (roadmap.md §0.10, exec_bridge.rs `ann_ok`). Every other tagged receipt is a payload reading, proved.
ANN = {
    'src/ports/openraft/coupling/recv.rs': {'snap_trx': [47], 'learn_trx': [39], 'echo_trx': [36]},
    'src/ports/openraft/coupling/fcommit.rs': {'ghost_learn_commit': [39]},
    'src/ports/openraft/coupling/read.rs': {'ghost_ae_echo': [36]},
    'src/ports/openraft/engine/engine_impl.rs': {'handle_install_full_snapshot': [47]},
    'src/ports/openraft/core/protocol.rs': {'notify_rx': [34, 44, 49], 'handle_notification': [34, 44, 49]},
}

# Cases whose I/O records are not yet `IoRec` (contract-framework §8.5, the plan's steps 1 to 3): listed, not checked.
PENDING = []


def enclosing_fn(lines, i):
    for k in range(i, -1, -1):
        # [DL8] `async fn` too (delta-rs's store shims are async)
        m = re.match(r'^\s*(?:pub(?:\([a-z:\s]+\))?\s+)?(?:open\s+|closed\s+)?(?:broadcast\s+)?(?:async\s+)?(?:proof\s+|exec\s+|spec\s+)?fn\s+([A-Za-z_][A-Za-z0-9_]*)', lines[k])
        if m:
            return m.group(1)
    return None


def enclosing_struct(lines, i):
    for k in range(i, -1, -1):
        m = re.match(r'^\s*(?:pub(?:\([a-z:\s]+\))?\s+)?(?:tracked\s+|ghost\s+)?struct\s+([A-Za-z_][A-Za-z0-9_]*)', lines[k])
        if m:
            return m.group(1)
    return None


def main():
    args = sys.argv[1:]
    case = args[args.index('--case') + 1] if '--case' in args else None
    top = MOUNTED[case] if case else 'src'
    cases = [case] if case else [c for c in CASES if c not in MOUNTED]
    allowed = {f: spec for c in cases for f, spec in CASES[c].items()}
    callers = {}
    for spec in allowed.values():
        callers.update(spec.get('callers', {}))
    bad, seen = [], dict(cross=0, fresh=0, fields=0, calls=0, raw=0, ann=0)
    for root, _, names in os.walk(top):
        for n in names:
            if not n.endswith('.rs'):
                continue
            path = os.path.join(root, n)
            if path == LIB:
                continue
            lines = open(path).read().split('\n')
            spec = allowed.get(path, {})
            for i, raw in enumerate(lines):
                line = re.sub(r'//.*', '', raw)
                # every `.cross(` is the record's: no other type in the crate has a method of that name (a field's
                # name is not looked at: quinn's records are `gsent` / `grecvd`, and a filter on the name missed them)
                if re.search(r'\.cross\(', line):
                    seen['cross'] += 1
                    fn = enclosing_fn(lines, i)
                    if fn not in spec.get('wrappers', []):
                        bad.append(f'{path}:{i + 1}: the I/O record is extended in `{fn}`, which is not a listed wrapper')
                if re.search(r'\bIoRec::(<[^>]*>::)?new\(', line):
                    seen['fresh'] += 1
                    fn = enclosing_fn(lines, i)
                    if fn not in spec.get('fresh', []):
                        bad.append(f'{path}:{i + 1}: a fresh I/O record is made in `{fn}`, which is not a listed constructor')
                for case, pats in RAW.items():
                    for pat, wrapper in pats:
                        if re.search(pat, line):
                            seen['raw'] += 1
                            fn = enclosing_fn(lines, i)
                            if fn != wrapper:
                                bad.append(f'{path}:{i + 1}: messages handed out in `{fn}` past the wrapper `{wrapper}` ({case})')
                for m in re.finditer(r'PMsg::Ann\((\d+)\)', line):
                    seen['ann'] += 1
                    fn = enclosing_fn(lines, i)
                    if int(m.group(1)) not in ANN.get(path, {}).get(fn, []):
                        bad.append(f'{path}:{i + 1}: a receipt tagged as row {m.group(1)}\'s reading in `{fn}`, which `ANN` does not list with it')
                for callee, ok in callers.items():
                    if re.search(r'\b' + callee + r'\s*\(', line) and not re.search(r'\bfn\s+' + callee + r'\b', line):
                        seen['calls'] += 1
                        fn = enclosing_fn(lines, i)
                        if fn not in ok:
                            bad.append(f'{path}:{i + 1}: the crossing `{callee}` is called in `{fn}`, which may not call it')
                # a `Tracked<..IoRec<..>>` field, or (a tracked struct's, [TIO-4]) a plain `IoRec<..>` one
                m = re.match(r'^\s*(?:pub(?:\([a-z:\s]+\))?\s+)?([a-z_][a-z0-9_]*)\s*:\s*(?:Tracked<[^>]*\b|(?:[A-Za-z_][A-Za-z0-9_]*::)*)IoRec<', line)
                if m:
                    seen['fields'] += 1
                    st = enclosing_struct(lines, i)
                    if f'{st}.{m.group(1)}' not in spec.get('fields', []):
                        bad.append(f'{path}:{i + 1}: an I/O record field `{st}.{m.group(1)}` that is not listed')
    others = [f'{r}/{n}' for r, _, ns in os.walk(top) for n in ns if n.endswith('.rs') and os.path.join(r, n) != LIB
              and re.search(r'\bfn cross\b', open(os.path.join(r, n)).read())]
    for o in others:
        bad.append(f'{o}: defines a method `cross`; the lint reads every `.cross(` as the I/O record\'s (rename it)')
    for b in bad:
        print(b)
    print(f"io boundary: {seen['fields']} record fields, {seen['cross']} extensions, {seen['fresh']} fresh records, "
          f"{seen['calls']} calls of listed crossings, {seen['raw']} raw hand-overs, {seen['ann']} row-tagged readings over "
          f"{len(cases)} case(s) ({', '.join(cases)}); not yet on IoRec: {', '.join(PENDING) or 'none'}; "
          f"{'no violation' if not bad else str(len(bad)) + ' VIOLATION(S)'}")
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
