#!/usr/bin/env python3
"""The audit surface of a case: every definition the final theorem's statement depends on (the visible closure,
spec functions unfolded, the library's opaque predicates stopped at), classified and indexed, plus the trusted
contracts of the port. Reviewers start from the index; the proofs are the machine's (raftrs/roadmap.md §3 A16).

Usage (from the repository root, with funcs.json from parse_vir.py on the commit being indexed):
  python3 scripts/locality/audit_surface.py funcs.json raft-rs  > docs/ghost-log/raftrs/audit-surface.md
  python3 scripts/locality/audit_surface.py funcs.json kad      > docs/ghost-log/libp2p/audit-surface.md
  python3 scripts/locality/audit_surface.py funcs.json timely   > docs/ghost-log/timely/audit-surface.md
  python3 scripts/locality/audit_surface.py funcs.json raft-rs --check docs/ghost-log/raftrs/audit-surface.md
The classification is by module and by a name table kept here; an item the table does not place is listed
under "other" so that it is read, not lost. --check recomputes the definition sets per category and the entry-point /
host-contract tables (names, files, requires / ensures names) and fails on any difference (A17b).
"""
import glob, json, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from analyze import load, closure  # noqa: E402

CASES = {
    'vsock': dict(
        title='Firecracker virtio-vsock device: muxer, connections, queues and snapshots', port='lib::ports::vsock',
        instance=(), spec=('lib::protocol::Vsock',), spec_generated=r'^arrow_',
        starts=lambda by: ['lib::ports::vsock::exec_bridge::theorem_exec_vsock', 'lib::protocol::Vsock::safety::theorem_device_safe',
                           'lib::protocol::Vsock::ghost_log::theorem_vsock_safe']
                          + ['lib::ports::vsock::contracts::' + f for f in (
                              'run_device', 'served_fixed', 'always_fixed', 'save_fixed', 'restore_fixed', 'rest_fixed', 'begins_fixed')],
        names=[('views', r'^view$|^state$|^octets$|^labels$|^crossed$|^flat$'),
               ('coupling', r'^(tied|state_match|ok|inv|fits|sound|knows|in_state|state_tied|octets_tied|conn_ok|tied_\w+|none_loose|holds_nothing'
                            r'|returned|shape|sane|finished|ends_well|heard|queued|rsts|marks|calm|listens|distinct|map_of|used|slot|with|none|steady|rx_served|only_in)$'),
               ('bindings', r'^io_ok$|^rx$|^tx$|^explains$|^does$|^history$')],
        modules={'io': 'coupling', 'driver': 'bindings', 'published': 'bindings', 'exec_bridge': 'bindings', 'contracts': 'bindings', 'host': 'bindings'},
        entries=[(f'lib::ports::vsock::{m}', f'cases/firecracker-ported/src/ports/vsock/{m}.rs', []) for m in ('exec_bridge', 'contracts', 'driver', 'device', 'event_handler')],
        host_traits=['lib::ports::vsock::host::Host', 'lib::ports::vsock::contracts::Machine'], instance_types=['protocol::Vsock::ghost_log::V'],
        trusted_kinds=[('platform', r'VERUS_layout_of_usize')],   # `global size_of usize == 8`, which rustc checks too
    ),
    'actix': dict(
        title='actix-http HTTP/1 codec: request parsing on the server, response bodies and reuse on the client', port='lib::ports::actix',
        instance=(), spec=('lib::protocol::Http1Conn', 'lib::protocol::Http1'), spec_generated=r'^arrow_',
        starts=lambda by: ['lib::ports::actix::exec_bridge::theorem_exec_actix',
                           'lib::protocol::Http1Conn::server::theorem_server_safe',
                           'lib::protocol::Http1Conn::client::theorem_client_safe']
                          + ['lib::ports::actix::published::' + f for f in (
                              'views_fixed', 'names_fixed', 'parser_fixed', 'grammar_fixed', 'options_fixed',
                              'server_records_fixed', 'client_records_fixed', 'streams_fixed', 'server_claim_fixed',
                              'client_clauses_fixed', 'client_claim_fixed',
                              'helpers_fixed', 'server_steps_fixed', 'client_steps_fixed', 'client_ends_fixed', 'theorem_stated', 'premise_fixed')],
        names=[('views', r'^view$|^state$|^lift$|^field$|^fields$|^name_of$|^server_grammar$|^client_heads$|^req_of$|^heads_of$'),
               ('coupling', r'^inv$|^agrees$|^state_match$|^did$|^stands$|^within$|^serves$|^ok$|^from$|^s$|^holds$|^cut$'),
               ('bindings', r'^io_ok$|^rx$|^tx$|^server_result$|^client_result$|^served_as$|^answered_as$|^asked$|^gave$')],
        modules={'server_log': 'coupling', 'client_log': 'coupling', 'serve': 'bindings', 'ask': 'bindings', 'exec_bridge': 'bindings'},
        entries=[(f'lib::ports::actix::{m}', f'cases/actix-http-ported/src/ports/actix/{m}.rs', []) for m in ('exec_bridge', 'serve', 'ask')],
        host_traits=['lib::ports::actix::h1::decoder::HeadParser'], instance_types=['protocol::Http1Conn::server::S', 'protocol::Http1Conn::client::C'], trusted_kinds=[],
    ),
    'sdam': dict(
        title='mongo-rust-driver: server discovery and monitoring, and server selection', port='lib::ports::sdam',
        instance=(), spec=('lib::protocol::Sdam',), spec_generated=r'^arrow_',
        starts=lambda by: ['lib::ports::sdam::exec_bridge::theorem_exec_sdam', 'lib::ports::sdam::exec_bridge::theorem_client',
                           'lib::ports::sdam::exec_bridge::run_client', 'lib::protocol::Sdam::system::world_is_safe',
                           'lib::protocol::Sdam::elections::late_write']
                          + ['lib::ports::sdam::published::' + f for f in (
                              'values_fixed', 'host_fixed', 'reply_fixed', 'server_fixed', 'topology_fixed', 'map_fixed', 'criteria_fixed', 'lists_fixed', 'staleness_fixed',
                              'operations_fixed', 'selection_fixed', 'history_fixed', 'copies_fixed', 'events_fixed', 'messages_fixed', 'inputs_fixed', 'start_fixed', 'worker_fixed', 'journal_fixed',
                              'results_fixed', 'network_fixed', 'runs_fixed', 'theorem_stated', 'operations_stated')],
        names=[('views', r'^view$|^views$|^state$|^text$|^texts$|^list$|^pairs$|^sets$|^nanos$|^number$|^id$|^addrs$|^keys$|^position$|^whole_number$|^topology_version$|^cluster_time$'),
               ('coupling', r'^inv$|^ok$|^filed$|^state_match$|^did$|^does$|^event$|^chooses$|^all_done$|^before$|^fixed$|^same_settings$|^looked$|^went_by$|^saw_all$|^gave$'),
               ('bindings', r'^io_ok$|^rx$|^tx$|^is$|^brings$|^replies$|^choice_of$|^hello_op$|^fixed_of$|^copies$|^has_copy$')],
        modules={'journal': 'coupling', 'worker': 'coupling', 'exec_bridge': 'bindings'},
        entries=[(f'lib::ports::sdam::{m}', f'cases/mongo-rust-driver-ported/src/ports/sdam/{m}.rs', []) for m in ('exec_bridge', 'worker', 'topology', 'server_selection')],
        host_traits=['lib::ports::sdam::types::Host', 'lib::ports::sdam::server_selection::Predicate', 'lib::ports::sdam::server_selection::ServerHandle'],
        instance_types=['protocol::Sdam::system::S'], trusted_kinds=[],
    ),
    'snow': dict(
        title='snow: a Noise session from its builder to its last message', port='lib::ports::snow',
        instance=(), spec=('lib::protocol::Noise',), spec_generated=r'^arrow_',
        starts=lambda by: ['lib::ports::snow::exec_bridge::theorem_exec_snow',
                           'lib::protocol::Noise::safety::theorem_noise_safe'],
        names=[('views', r'^view$|^arrow_Pattern_0$|^state$|^s$|^setup$|^setup_for$|^suite_for$|^refusal$|^name_of$|^modified$|^chosen$|^octets_of$|^pair_of$|^phase_held$|^wished$|^calls$|^ad_of$'),
               ('coupling', r'^inv$|^ready$|^within$|^did$|^stands$|^holds$|^ok$|^state_match$|^gained$|^recorded$|^unchanged$|^as_was$|^mid$|^keys$|^splits$'),
               ('bindings', r'^io_ok$|^rx$|^tx$|^told$|^runs$|^op_at$|^op_did$|^shows$|^replies$|^safe$|^clauses$|^octets_apart$|^seals_in$|^answers$|^unfit$|^sound$|^fits$')],
        modules={'types': 'obligations', 'resolvers': 'obligations', 'utils': 'views', 'constants': 'views', 'params': 'views', 'builder': 'views', 'handshakestate': 'coupling', 'symmetricstate': 'coupling',
                 'cipherstate': 'coupling', 'journal': 'coupling', 'write_proof': 'coupling', 'read_proof': 'coupling', 'transport_proof': 'coupling', 'drive': 'bindings', 'exec_bridge': 'bindings'},
        entries=[(f'lib::ports::snow::{m}', f'cases/snow-ported/src/ports/snow/{m}.rs', []) for m in ('exec_bridge', 'builder', 'handshakestate', 'transportstate', 'stateless_transportstate')],
        host_traits=['lib::ports::snow::types::Random', 'lib::ports::snow::types::Dh', 'lib::ports::snow::types::Cipher', 'lib::ports::snow::types::Hash',
                     'lib::ports::snow::resolvers::CryptoResolver'],
        instance_types=['protocol::Noise::session::P'], trusted_kinds=[],
    ),
    'restate': dict(
        title='restate sdk-shared-core, the state machine of one invocation: journal, replay and notifications', port='lib::ports::restate',
        instance=(), spec=('lib::protocol::Restate',), spec_generated=r'^arrow_',
        starts=lambda by: ['lib::ports::restate::exec_bridge::theorem_exec_restate',
                           'lib::ports::restate::exec_bridge::theorem_exec_attempt',
                           'lib::protocol::Restate::proto::theorem_model',
                           'lib::ports::restate::contracts::stated_attempt', 'lib::ports::restate::contracts::stated_invocation']
                          + ['lib::ports::restate::published::' + f for f in (
                              'values_fixed', 'results_fixed', 'targets_fixed', 'commands_fixed_1', 'commands_fixed_2', 'command_fixed',
                              'messages_fixed', 'futures_fixed', 'wf_fixed', 'endings_fixed', 'phase_fixed', 'parts_fixed', 'opts_fixed', 'asks_fixed', 'calls_fixed',
                              'refusals_fixed', 'answers_fixed', 'outcomes_fixed', 'log_fixed', 'journal_fixed', 'action_fixed', 'endpoint_fixed', 'frames_fixed',
                              'runs_fixed', 'premises_fixed')],
        names=[('views', r'^m$|^cmd$|^models$|^phase$|^parts$|^core$|^out$|^opts$|^tree$|^fut$|^named$|^octets$|^keys$|^signal_arg$|^target_(args|of)$|^ask_of$|^issue$|^one$|^tries$|^ending$|^state_as$'),
               ('obligations', r'^calls_ok$|^runtime_ok$|^timing_ok$|^net_ok$|^decides$|^pauses$'),
               ('coupling', r'^inv$|^wf$|^did$|^later$|^acted$|^told$|^can$'),
               ('bindings', r'^rx$|^has_sent$|^all_sent$|^senders_named$|^waiting$|^leaving$|^gained$|^all_gained$|^frames_read$|^read_as$|_it$|^read_taken$|^says_end$|^outcome_of$|^handles_of$|^refuses$|^refusal$|^reported$|^listened$|^stopped$'
                            r'|^ask_done$|^read_done$|^tells_(end|await)$|^says_over$|^ends_once$|^last_error$|^taken_as$|^rated$|(^|_)bar$|^(void|unfit)_args$|^settles_run$|^tries_with$|^executes$|^failure_metadata$|^read_ends$')],
        modules={'vm_log': 'coupling', 'endpoint': 'bindings', 'exec_bridge': 'bindings'},
        entries=[(f'lib::ports::restate::{m}', f'cases/sdk-shared-core-ported/src/ports/restate/{m}.rs', []) for m in ('exec_bridge', 'endpoint')],
        host_traits=['lib::ports::restate::runs::RetryPolicy'], instance_types=['protocol::Restate::proto::RestateP'], trusted_kinds=[],
    ),
    'wg': dict(
        title="GotaTun's WireGuard sessions: replay window, session rotation, timers and index table", port='lib::ports::wg',
        instance=(), spec=('lib::protocol::WireGuard',), spec_generated=r'^arrow_',
        starts=lambda by: ['lib::ports::wg::exec_bridge::theorem_exec_wg', 'lib::protocol::WireGuard::safety::theorem_wireguard_safe']
                          + ['lib::protocol::WireGuard::safety::' + f for f in ('stamps_increase', 'counters_once', 'counters_increase', 'offers_increase')]
                          + ['lib::ports::wg::lock::lock_views']
                          + sorted(p for p in by if p.startswith('lib::ports::wg::definitions::') and by[p]['mode'] == 'Proof')
                          + ['lib::ports::wg::published::' + f for f in (
                              'views_fixed', 'fields_fixed', 'kinds_fixed', 'errors_fixed', 'given_fixed', 'rows_fixed', 'fed_fixed', 'sending_fixed', 'timers_fixed', 'taking_fixed',
                              'answers_fixed', 'opening_fixed', 'runs_fixed', 'calls_fixed', 'apart_fixed', 'theirs_fixed', 'logs_fixed',
                              'projections_fixed', 'did_fixed', 'ran_fixed', 'indexes_fixed', 'draws_fixed', 'passed_fixed', 'history_fixed', 'chosen_fixed', 'settings_fixed',
                              'concrete_fixed', 'step_fixed', 'device_call_fixed', 'boundaries_fixed', 'send_time_fixed', 'clock_only_fixed', 'party_fixed', 'attempts_fixed', 'slots_fixed', 'times_fixed', 'counts_fixed', 'octets_fixed',
                              'safe_fixed', 'offered_fixed', 'indices_fixed', 'theorem_stated')],
        names=[('views', r'^view$|^state$|^id$|^latest$|^pending$|^trying$|^asked$|^cookie$|^at$|^sent$|^index_in$|^why$|^num$'),
               ('coupling', r'^inv$|^state_match$|^ring_ok$|^held$|^is_one$|^is$|^wf$|^ok$|^ready$|^did$|^s$|^named$|^present$|^bit$|^taking$|^timely$|^tried$|^sent_between$|^sent_at$|^round_trip$'),
               ('bindings', r'^io_ok$|^rx$|^tx$|^events$|^given$|^answers$|^fed$|^took$|^ran$')],
        modules={'journal': 'coupling', 'ring': 'coupling', 'notes': 'coupling', 'run': 'bindings', 'exec_bridge': 'bindings', 'tunn': 'bindings'},
        entries=[(f'lib::ports::wg::{m}', f'cases/gotatun-ported/src/ports/wg/{m}.rs', []) for m in ('exec_bridge', 'run', 'tunn', 'timers', 'handshake', 'index_table', 'psk')],
        host_traits=['lib::ports::wg::host::Host', 'lib::ports::wg::host::Rng'], instance_types=['protocol::WireGuard::state::T'], trusted_kinds=[],
    ),
    'pubgrub': dict(
        title='pubgrub version solver: propagation, conflict resolution, partial solution and version ranges', port='lib::ports::pubgrub',
        instance=(), spec=('lib::protocol::PubGrub',), spec_generated=r'^arrow_',
        starts=lambda by: ['lib::ports::pubgrub::exec_bridge::theorem_exec_pubgrub', 'lib::ports::pubgrub::contracts::claim']
                          + [p for p in by if p.startswith('lib::ports::pubgrub::published::') and by[p]['mode'] == 'Proof'],
        names=[('views', r'^view$|^state$|^by_field$|^root$|^records$|^views$|^picked$|^positions$|^set$|^point$|^fact$|^terms$'),
               ('coupling', r'^inv$|^state_match$|^whole$|^base$|^solved$|^indexed$|^usable$|_ok$|^ok$|^step$|^covers$|^shape$'),
               ('bindings', r'^rx$|^tx$|^gave$|^said$|^calls$|^tells$|^conflicts$|^ids_of$|^id_of$|^is_name$|^facts_in$')],
        modules={'coupling': 'coupling', 'ask': 'bindings', 'serve': 'bindings', 'exec_bridge': 'bindings', 'resolve': 'bindings'},
        entries=[(f'lib::ports::pubgrub::{m}', f'cases/pubgrub-ported/src/ports/pubgrub/{m}.rs', []) for m in ('exec_bridge', 'serve', 'resolve', 'ask', 'core', 'ranges')],
        host_traits=['lib::ports::pubgrub::version_set::VersionSet', 'lib::ports::pubgrub::version_set::Package', 'lib::ports::pubgrub::version_set::Reason', 'lib::ports::pubgrub::ranges::Version',
                     'lib::ports::pubgrub::queue::Priority', 'lib::ports::pubgrub::partial_solution::Prioritizer', 'lib::ports::pubgrub::resolve::DependencyProvider'],
        instance_types=['protocol::PubGrub::P'], trusted_kinds=[('platform', r'/token\.rs::same_object$')],
    ),
    'kube': dict(
        title='kube-rs watcher (paginated and streaming lists), watch-line decoding and reflector',
        port='lib::ports::kube',
        instance=(), spec=('lib::protocol::Kube',), spec_generated=r'^arrow_',
        starts=lambda by: ['lib::ports::kube::exec_bridge::theorem_exec_kube',
                           'lib::ports::kube::client::decode_line',
                           'lib::protocol::Kube::per_key', 'lib::protocol::Kube::relist',
                           'lib::protocol::Kube::pages::all_pages',
                           'lib::protocol::Kube::upstream::fixes_only',
                           'lib::protocol::Kube::upstream::port_is_mixed',
                           'lib::protocol::Kube::client::decode_fix_only',
                           'lib::protocol::Kube::upstream::upstream_skips_live_update',
                           'lib::protocol::Kube::upstream::upstream_publishes_incomplete_snapshot',
                           'lib::protocol::Kube::upstream::upstream_retries_gone',
                           'lib::protocol::Kube::client::upstream_misreports_undecodable'],
        names=[('views', r'^view$|^state$|^wires$|^shape$|^frame_view$'),
               ('coupling', r'^coupled$|^inv$|^sound$'),
               ('bindings', r'^io_ok$|^rx$|^tx$|^result$')],
        modules={'coupling': 'coupling', 'exec_bridge': 'bindings'},
        entries=[('lib::ports::kube::reflector::store', 'cases/kube-rs-ported/src/ports/kube/reflector/store.rs', []),
                 ('lib::ports::kube::watcher', 'cases/kube-rs-ported/src/ports/kube/watcher.rs', []),
                 ('lib::ports::kube::exec_bridge', 'cases/kube-rs-ported/src/ports/kube/exec_bridge.rs', []),
                 ('lib::ports::kube::client', 'cases/kube-rs-ported/src/ports/kube/client.rs', [])],
        host_traits=[], instance_types=['protocol::Kube::P'], trusted_kinds=[('codec', r'/kube/client\.rs::(shape|parse_event|parse_status)$')],
    ),
    'ureq': dict(
        title='ureq-proto HTTP/1.1 client: framing, interim responses and connection reuse', port='lib::ports::ureq',
        instance=(), spec=('lib::protocol::Http1',), spec_generated=r'^arrow_',
        starts=lambda by: ['lib::ports::ureq::exec_bridge::theorem_exec_ureq',
                           'lib::ports::ureq::exec_bridge::views_fixed',
                           'lib::protocol::Http1::safety::theorem_safe',
                           'lib::protocol::Http1::safety::reusable_is_clean',
                           'lib::protocol::Http1::framing::framed_unique',
                           'lib::protocol::Http1::framing::request_framing_unique',
                           'lib::protocol::Http1::chunked::complete_is_grammar',
                           'lib::protocol::Http1::chunked::decodes_grammar'],
        names=[('views', r'^view$|^state$|^lift$|^grammar$|^field$|^fields$|^name_of$'),
               ('coupling', r'^coupled$|^inv$|^holds$|^agrees$|^state_match$|^did$|^kept$|^response_step$|^completes$|^stands$|^at$|^wf$'
                            r'|^base$|^wanted$|^writes$|^asked$|^prepared$|^sending$|^awaiting$|^sending_body$|^reads$|^receiving$|^reading$|^over$|^closes$|^s$'),
               ('bindings', r'^io_ok$|^rx$|^tx$|^result$|^asks$')],
        modules={'coupling': 'coupling', 'exec_bridge': 'bindings'},
        entries=[(f'lib::ports::ureq::{m}', f'cases/ureq-proto-ported/src/ports/ureq/{m.replace("::", "/")}.rs', [])
                 for m in ('exec_bridge', 'client::prepare', 'client::sendreq', 'client::await100', 'client::sendbody',
                           'client::recvresp', 'client::recvbody', 'client::redirect')],
        host_traits=['lib::ports::ureq::parser::HeadParser'], instance_types=['protocol::Http1::P'], trusted_kinds=[],
    ),
    'forkchoice': dict(
        title="Lighthouse's fork choice against the Fulu specification", port='lib::ports::forkchoice',
        instance=(), spec=('lib::protocol::ForkChoice',), spec_generated=r'^arrow_',
        starts=lambda by: ['lib::ports::forkchoice::claim::claim', 'lib::ports::forkchoice::claim::balances_of_state', 'lib::ports::forkchoice::claim::next_call', 'lib::ports::forkchoice::claim::left_can_go_on', 'lib::ports::forkchoice::claim::next_start', 'lib::ports::forkchoice::exec_bridge::theorem_exec_forkchoice', 'lib::protocol::ForkChoice::inv::lemma_one_reply']
                          + ['lib::ports::forkchoice::published::' + f for f in (
                              'views_fixed', 'block_fixed', 'inputs_fixed', 'calls_fixed', 'premise_fixed', 'operations_fixed', 'anchor_fixed',
                              'answers_fixed', 'answers_settled', 'reasons_fixed', 'values_fixed', 'claim_fixed', 'pruned_fixed', 'failure_fixed', 'asked_fixed', 'call_fixed', 'stops_fixed', 'parts_fixed', 'node_fixed', 'kept_fixed', 'copy_fixed',
                              'heard_fixed', 'run_fixed', 'behavior_fixed', 'host_fixed', 'stopped_fixed', 'balances_fixed', 'records_fixed')]
                          + ['lib::protocol::ForkChoice::run::' + f for f in ('lemma_block_votes_count', 'lemma_import_keeps_votes')],
        names=[('views', r'^view$|^state$|^chain$|^with_state$|^nats$|^has_slashings$|^op$|^block_op$|^happenings?$|^reply$|^counted_balances$|^counted$|^is$|^now$|^actions$|_explained$|^explained$|^local_target$'),
               ('obligations', r'^local_ok$|^state_ok$|^calls_ok$|^in_registry$|^VALIDATOR_REGISTRY_LIMIT$|^DEFAULT_PRUNE_THRESHOLD$|^ok$|^failed$|^is_state_after$|^no_state$'),
               ('coupling', r'^inv$|^state_match$|^blocks_match$|^did$|^couples$|^holds$|^host_holds$|^holds_but_justified$|^same_indices$|^s$|^stands$|^keeps$|^copies$|^pruned$|^tidy$|^rises$|^short_after_prune$|^time_stopped$|^block_stopped$|^import_failed$'),
               ('bindings', r'^io_ok$|^calls$|^answers$|^says$|^refusal$|^refused_for$|^told$|^served_right$|^behaves$|^started$|^run_ok$|^run_told$|^handed_out$|^heard$|^failed_at$|^all_explained$')],
        modules={'claim': 'obligations', 'published': 'views', 'journal': 'coupling', 'node': 'bindings', 'life': 'bindings', 'drive': 'bindings', 'exec_bridge': 'bindings', 'host': 'obligations', 'weights': 'coupling', 'proto_array': 'coupling',
                 'proto_array_fork_choice': 'coupling', 'ssz_container': 'coupling', 'fork_choice': 'coupling', 'fork_choice_store': 'obligations'},
        entries=[(f'lib::ports::forkchoice::{m}', f'cases/lighthouse-ported/src/ports/forkchoice/{m}.rs', []) for m in ('exec_bridge', 'drive')],
        host_traits=['lib::ports::forkchoice::claim::HostContract', 'lib::ports::forkchoice::claim::StoreContract',
                     'lib::ports::forkchoice::host::BeaconHost', 'lib::ports::forkchoice::fork_choice_store::ForkChoiceStore'],
        instance_types=['protocol::ForkChoice::step::Fc'], trusted_kinds=[('platform', r'VERUS_layout_of_usize$')],
    ),
    'tuf': dict(
        title='tough: the client of The Update Framework', port='lib::ports::tuf',
        instance=(), spec=('lib::protocol::Tuf',), spec_generated=r'^arrow_',
        starts=lambda by: ['lib::ports::tuf::exec_bridge::theorem_exec_tuf', 'lib::ports::tuf::contracts::claim',
                           'lib::protocol::Tuf::safety::theorem_safe']
                          + [p for p in by if p.startswith('lib::ports::tuf::published::')],
        names=[('views', r'^view$|^state$|^tree$|^kids$|^roles_kids$|^stored$|^file_says$|^ids$|^names$|^entries_map$|^doc_of$|^says$|^at$'),
               ('coupling', r'^inv$|^state_match$|^follows$|^did$|^same$|^s$|^c$|^log$|^env$|^of$|^live$|^still$|^kept$|^tidy$|^plain$|^starts$|^quiet$|^root_files$'
                            r'|^role_bytes$|^bytes_of$|^reserved$|^role_file$|^hash_of$|^state_of$|^took$|^gave$|^plus$|^on_disk$'),
               ('bindings', r'^result$|^told$|^answered$|^given$|^progress$|^nothing$|^no_target$|^saved_one$|^one_saved$|^saved_as$|^more_out$|^only_files$'
                            r'|^shipped_in$|^lax_in$|^cfg_of$|^msgs$|^files_of$|^read_right$|^own_datastore$|^target_of$|^consts_in$|^allowed$')],
        modules={'coupling': 'coupling', 'exec_bridge': 'bindings', 'client': 'bindings', 'given': 'bindings'},
        entries=[(f'lib::ports::tuf::{m}', f'cases/tough-ported/src/ports/tuf/{m}.rs', []) for m in ('exec_bridge', 'client', 'repository', 'cache', 'target_name')],
        host_traits=['lib::ports::tuf::host::Host'], instance_types=['protocol::Tuf::client::P'], trusted_kinds=[],
    ),
    'malachite': dict(
        title='Malachite core-driver: Tendermint among Byzantine validators', port='lib::ports::malachite',
        instance=('lib::protocol::Tendermint::compose',), spec=('lib::protocol::Tendermint',), spec_generated=r'^arrow_',
        starts=lambda by: ['lib::ports::malachite::exec_bridge::theorem_exec_malachite',
                           'lib::protocol::Tendermint::safety::theorem_safety']
                          + sorted(p for p, f in by.items() if (f.get('module') or '') == 'lib::ports::malachite::published' and f['mode'] == 'Proof'),
        names=[('views', r'^rv$|_v$|^idv$|^stepv$|^powers$|^lower$|^lower_all$|^raise$|^raise_all$|^exactly$|_of$|^state$|^pid$|^at$'),
               ('obligations', r'^host_ok$|^law$|^in_order$|^commit_signers$|^polka_signers$'),
               ('scope', r'^plays$|^one_at_a_time$|^delivered$|^sent_before$|^took$|^took_at$|^gives$'),
               ('coupling', r'^same$|^state_match$|^wf$|^held$|^me$|^st$|^handed$|^heard$|^followed$|^live$|_in$|^justifies$|^last_ok$|^owes$|^ok$|^begun$')],
        modules={'driver': 'coupling', 'votekeeper': 'coupling', 'state_machine': 'coupling', 'map': 'coupling', 'types': 'views', 'view': 'views',
                 'machine': 'bindings', 'exec_bridge': 'bindings', 'contracts': 'bindings', 'published': 'bindings'},
        entries=[('lib::ports::malachite::machine', 'cases/malachite-ported/src/ports/malachite/machine.rs', []),
                 ('lib::ports::malachite::driver::driver', 'cases/malachite-ported/src/ports/malachite/driver/driver.rs', [])],
        host_traits=['lib::ports::malachite::types::' + t for t in ('Leaf', 'Height', 'Value', 'ValidatorSet', 'Context')],
        instance_types=['protocol::Tendermint::ghost_log::Tm', 'protocol::Tendermint::compose::TmWire', 'ports::malachite::view::Sh'], trusted_kinds=[],
    ),
    'pqsee': dict(
        title='PQSee capture streams', port='lib::ports::pqsee',
        instance=('lib::protocol::Pqsee::compose',), spec=('lib::protocol::Pqsee',), spec_generated=r'^arrow_',
        starts=lambda by: ['lib::ports::pqsee::exec_bridge::theorem_exec_pqsee',
                           'lib::protocol::Pqsee::safety::theorem_safety', 'lib::ports::pqsee::trace::chain_ok'],
        names=[('views', r'view|^as_|^read_|^data$|^cfg$'),
               ('obligations', r'^host_ok$|^source$|^runs$|^timing_ok$|^net_ok$'),
               ('coupling', r'^coupled$|^inv$|^chain_ok$'),
               ('bindings', r'^io_ok$|^rx$|^tx$|^ready$|^sent_last$|^wire')],
        modules={'record': 'bindings', 'io': 'bindings', 'trace': 'coupling', 'coupling': 'coupling',
                 'capture': 'structural', 'exec_bridge': 'bindings', 'entries': 'bindings'},
        entries=[('lib::ports::pqsee::entries', 'src/ports/pqsee/entries.rs', []),
                 ('lib::ports::pqsee::capture::tls', 'src/ports/pqsee/capture/tls.rs', ['handshake_data']),
                 ('lib::ports::pqsee::trace', 'src/ports/pqsee/trace.rs', [])],
        host_traits=['lib::ports::pqsee::capture::tls::Handler'],
        instance_types=['protocol::Pqsee::model::P'],
        trusted_kinds=[('platform', r'/capture/std_ops[.]rs::|/capture/tls[.]rs::drain$')],
    ),
    'raft-rs': dict(
        title='raft-rs', port='lib::ports::raftrs', instance=('lib::protocol::Raft::ghost_log',),
        spec=('lib::protocol::Raft',), spec_generated=r'^arrow_',
        starts=lambda by: ['lib::protocol::Raft::ghost_log_compose::theorem_compose']
            + [p for p in by if re.search(r'^lib::ports::raftrs::(surface::couple|coupling)::impl&%\d+::inv$', p)]
            + [p for p in by if p.startswith('lib::ports::raftrs_compose_bridge') and by[p]['mode'] == 'Proof']
            + [p for p in by if p == 'lib::ports::raftrs_exec_bridge::theorem_exec_raftrs'],  # [A20-4] the run model's theorem
        names=[
            ('scope', r'gate|gated|modeled_msg_type|in_gate|cs_shape|^synchronous$|store_hs_core_ok'),  # store_hs_core_ok: a gate clause's body (B42)
            ('obligations', r'propose_in_universe|persist|restart|certified|store_log_agrees|ready_matches|snap_records|start_floor|start_applied|start_commit|headroom|apply_pre|apply_ok|step_pre|prevote_refused|would_commit|read_ctx_fresh|snapshot_applied|has_ready|last_cert|singleton_persisted|window_as_handed|handed_window|handed_elem|^handed_out$|cert_as_handed|handed_cert'),
            ('bindings', r'^wire_|comps?_recorded|reads_ok|read_witness|outs_ok|local_out|taken_read|read_outs|read_answer'),
            ('structural', r'^wf$|_wf$|well_formed|bounded|sorted|no_dup|len_ok|conf_shape_ok|wf_sans_promotable|promotable_ok|^ids_ok$|^indexed$|^arrow_|^INVALID_|^is_perm$'),  # arrow_: enum accessors Verus generates; INVALID_: raft-rs's constants; is_perm: a sort's contract; the wf split around `promotable` is structural; ids_ok, indexed: [fix F9] the pending-context index
            ('coupling', r'^inv|^tie_|replay_fields|served_ids_in|coupl|frozen|append_state|conf_state_matches|snapshot_ok|conf_applied|c_bound|role_inv|durable|^certs?_ok|log_conf_free|prefix_ok|dummy_term_known|compacted_floor|served_ids_ok|^hlog_inv$'),  # served_ids_ok: [fix F9]; hlog_inv: [A21] the log handle bound to the node's constants
            ('views', r'view|rank|ids_of|my_id|codec|read_as|entry_of|conf_of|cs_of|change|payload|shape|^spec_|last_change|_g$|^base$|voters|universe|_ids$|status_at|ctx_at|^len$|same_as|key_of|^id_bytes$|^tag_at$'),  # id_bytes, tag_at: [fix F9] a request id's bytes, a request's payload
        ],
        modules={'alpha': 'views', 'rankidx': 'views', 'outputs': 'bindings', 'certs': 'coupling',
                 'views': 'views', 'scope': 'scope', 'couple': 'coupling', 'bindings': 'bindings', 'scope_gen': 'scope-generated', 'views_gen': 'views-generated',
                 '_exec_bridge': 'obligations'},  # [A20-4] the run model's premises: a fresh node, each call a wrapped step
        entries=[('lib::ports::raftrs::raw_node', 'src/ports/raftrs/raw_node.rs', [])],
        host_traits=['lib::ports::raftrs::storage::Storage'],
        instance_types=['protocol::Raft::ghost_log::RaftP'],
        # the kinds of the trusted items: raft-proto's generated accessors and the std operations reached outside
        # `shims.rs` are the platform's; the payload readings in `surface/views.rs` are the codec's
        trusted_kinds=[
            ('platform', r'/eraftpb\.rs::|/mod\.rs::VERUS_layout|/tracker\.rs::clear$|/majority\.rs::extend_from$|/util\.rs::iter$|::(cc|config)_error$'),
            ('codec', r'/surface/views\.rs::'),
        ],
    ),
    'kad': dict(
        title='libp2p-kad (node port)', port='lib::ports::kad',
        instance=('lib::protocol::Kademlia::ghost_log', 'lib::protocol::Kademlia::compose', 'lib::protocol::Kademlia::defer'),
        spec=('lib::protocol::Kademlia',), spec_generated=r'^$',
        starts=lambda by: ['lib::protocol::Kademlia::compose::theorem_compose']
            + [p for p in by if re.search(r'^lib::ports::kad::behaviour::impl&%\d+::(inv|poll_k3)$', p)]
            + [p for p in by if p.startswith('lib::ports::kad::surface::app::')],  # [IOMatch-app] the entry points' ensures
        names=[
            ('bindings', r'sent_ok|send_at|send_need|entry_need|entry_ok|queue_ok|event_ok|event_pred|event_need|out_need|recorded|found_output|providers_output|put_output_matches|put_key|ranks_of|reports_event|response_output|says|request_body|reply_body_ok|rpc_ok|is_message|carries_message|stream_rpc|proto_ttl|delivers_reply'),
            ('coupling', r'^inv$|live_ok|table_inv|touched_ok|query_inv|pq_ok|queries_view|puts_ok|waits_ok|boot_ok|announce_ok|jobs_ok|own_ok|node_view|^g[a-z]+$|^maint$|bucket_maint|pending_applied|keeps_key|walked|^zin$|^zout$|placed|^holds$|^mid0$|^sched|^class$|^pset$|cow_rec|answered_seq|waiting_ok|waiting_set|merged|^agree$|result_is|emitted|members|outcomes_ok|is_contacted|^pool$|key_order|^requests$|disabled|kg16|unread_now'),
            ('structural', r'^wf$|_wf$|well_formed|bounded|sorted|no_dup|len_ok|is_disjoint|it_disjoint|udom|uowner|NUM_BUCKETS|num_buckets|num_nodes|^cap$|has_room|^index$|^n$|^pos$|^fin$|^orig$|^remaining$|^into_iter_remaining$|^K_VALUE$|exact_len|delay_fired'),
            ('views', r'view|rank|key_of|value_of|addr|deadline|ticks|time_of|anon|model_config|peer_bytes|bucket_of|cands|seeds_of'
                      r'|^spec_|_of$|_at$|^at$|^it_|npaths|owner|path|^idx$|resp_cand|honest_key|asref_kb|dur_secs|looks_up|gnext_seq|own_snapshot|log2|dist_bit|dist_val|kb_dist|into_kb|into_key|from_spec|borrow_bytes|app_key_bytes|instant_|^own_key$'),
        ],
        modules={'view': 'views', 'views': 'views', 'views_gen': 'views-generated', 'reply': 'views', 'transport': 'bindings', 'outputs': 'bindings', 'couple': 'coupling', 'scope': 'scope',
                 'inputs': 'bindings', 'app': 'bindings', 'io': 'bindings'},  # [IOMatch-in], [IOMatch-app], [A24, KIO] the I/O records
        entries=[('lib::ports::kad::behaviour', 'src/ports/kad/behaviour.rs', ['on_connection_handler_event_k3', 'on_swarm_event_k3', 'poll_k3', 'on_dial_failure'])],
        host_traits=['lib::ports::kad::record::store::RecordStore'],
        instance_types=['protocol::Kademlia::ghost_log::KadNodeP'],
    ),
    'mako': dict(
        # Mako's core is a crate of its own (src/ports/mako/core); its VIR comes from verify.sh with
        # `--no-verify --log vir`, and the spec is the imported crate `glr` (the exported protocol/).
        title='Mako (the Raft core)', port='lib::', instance=('glr::protocol::Raft::ghost_log',),
        spec=('glr::protocol::Raft',), spec_generated=r'^arrow_',
        starts=lambda by: ['lib::coupling::theorem_mako_safety']
            + [p for p in by if re.search(r'^lib::(coupling::impl&%\d+::ginv|event::impl&%\d+::step(_checked)?|node::impl&%\d+::inv)$', p)],
        names=[
            ('scope', r'^coupled|^admits|settle_inputs_ok|^gated'),
            ('bindings', r'sends_recorded|reply_send|recorded_send|payload_|tick_send|send_count|ae_view|ae_answer|campaign_msg|send_msg|^AeView|reply_msg|vote_reply_view|request_vote_msg'
                         r'|recv|inbound|ae_comp|comp_msg|empty_msg|first_msg'),   # [A17b] the receiver's column
            ('coupling', r'^ginv$|^v2$|log_entries_ok|^fresh$|group_ok|cluster_logs'),
            ('structural', r'^inv$|inv_config|inv_peers|^wf|spec_len$|spec_has_value|sorted|spec_last_index|spec_cap|raft_index_limit'),
            ('views', r'view$|^rank$|match_of|n_view|my_rank|^spec_|at_phys|RAFT_SERVER_INVALID'),
        ],
        modules={'scope_gen': 'scope-generated', 'views_gen': 'views-generated'},
        entries=[('lib::event', '', ['step', 'step_checked'])],
        host_traits=['lib::node::InboundBatch'],
        instance_types=['protocol::Raft::ghost_log::RaftP'],
        provenance=lambda: mako_provenance(),
    ),
    'timely': dict(
        title='Timely (progress core)', port='lib::ports::timely',
        instance=('lib::protocol::Timely::ghost_log', 'lib::protocol::Timely::ghost_log_compose', 'lib::protocol::Timely::worker'),
        spec=('lib::protocol::Timely',), spec_generated=r'^$',
        starts=lambda by: ['lib::protocol::Timely::ghost_log_compose::theorem_compose_timely_t', 'lib::protocol::Timely::ghost_log_compose::theorem_frontier_output_t']
            + [p for p in by if re.search(r'^lib::ports::timely::progress::subgraph::impl&%\d+::(lemma_worker_cert_e|logs)$', p)],
        names=[
            ('scope', r'^gate$|laws_hold|acyclic|tables_ok|tables_exact|exact$|view_exact|out_flags|guarded|obeys_summary_spec|^io_bound$'),
            ('bindings', r'told|outputs_ok|scope_out|out_pending|sent|sends_of|spec_sent|received|out_view|outs_since|pushed|^io_step$'),
            ('coupling', r'logs_core|^logs$|init_ready|refines|reachable|records|init_lview|consts|replay_fields_inv'),
            ('structural', r'^wf$|_wf$|wf_at|wf_ord|well_formed|bounded|shape|frame_parts|same_view|loc_ok|^structural$|distinct_|frame_ok|source_ok|target_ok|node0_rows_empty|obeys_order_spec|^bound$|exposes|count_inv|nonzero_delta|key_in|keys_subset|^remaining$|produces|^decrease$|^batch$'),
            ('views', r'view|pconfig_of|dataflow_of|zmset_of|batch_msg|reloc|loc_index|loc_of_index|num_locations|node_offset|ext_of|worklist|pending|frontier|image|ent_img|summaries|conn|tables_of|stash|builder'
                      r'|^spec_|count_true|^dataflow$|^ext$|^inputs$|^outputs$|log_of|tracks|n0_source|n0_target'),
        ],
        modules={'alpha': 'views', 'outview': 'bindings', 'outputs': 'bindings', 'acyclic': 'scope', 'glog': 'instance',
                 'views': 'views', 'views_gen': 'views-generated', 'scope': 'scope', 'scope_gen': 'scope-generated', 'couple': 'coupling', 'bindings': 'bindings'},
        entries=[('lib::ports::timely::progress::subgraph', 'src/ports/timely/progress/subgraph.rs', [])],
        entry_trait_impls=['lib::ports::timely::progress::operate::Operate', 'lib::ports::timely::shims::scheduling::Schedule'],
        host_traits=['lib::ports::timely::progress::timestamp::Timestamp', 'lib::ports::timely::progress::timestamp::PathSummary',
                     'lib::ports::timely::order::PartialOrder', 'lib::ports::timely::progress::timestamp::refines::Refines'],
        instance_types=['protocol::Timely::ghost_log::TimelyP'],
    ),
    'tikv': dict(
        # [T0] the spec side: the node log instance, the composition (stores + the environment node), the pure-spec
        # instance. [T-slice] the port's first certificate: the roots are the Couple's lift of the commit action
        # (`lemma_commit_cert`) and the commands' `process_write` (an entry point through `WriteCommand`, whose
        # trait-level `gate`/`cert` carry the contract); the host trait is `Snapshot`. Prewrite, the point read and the
        # latch join as they land.
        title='TiKV (the transaction layer)', port='lib::ports::tikv',
        instance=('lib::protocol::TiKV::ghost_log', 'lib::protocol::TiKV::compose', 'lib::protocol::TiKV::t0_instance'),
        spec=('lib::protocol::TiKV',), spec_generated=r'^$',
        starts=lambda by: ['lib::protocol::TiKV::compose::theorem_compose_tikv', 'lib::protocol::TiKV::t0_instance::theorem_t0',
                           'lib::ports::tikv::surface::couple::lemma_commit_cert', 'lib::ports::tikv::surface::couple::lemma_prewrite_cert',
                           'lib::ports::tikv::surface::couple::lemma_read_cert',
                           'lib::ports::tikv::surface::abort::lemma_abort_cert', 'lib::ports::tikv::surface::abort::lemma_collapse_cert',
                           'lib::ports::tikv::surface::couple::lemma_store_facts',
                           # [T3b-5] the commit's freshness is read off the view and the lock order (the global freshness
                           # lemmas over the TSO tickets' uniqueness are gone); the abort side needs none (step 3c-i)
                           'lib::ports::tikv::surface::ready::lemma_commit_marked_from_view',
                           'lib::ports::tikv::surface::segments::lemma_commit_segments', 'lib::ports::tikv::surface::segments::lemma_prewrite_segments',
                           'lib::ports::tikv::surface::segments::lemma_commit_chain_stable', 'lib::ports::tikv::surface::segments::lemma_prewrite_chain_stable',
                           'lib::ports::tikv::surface::segments::lemma_commit_chain_untouched', 'lib::ports::tikv::surface::segments::lemma_prewrite_chain_untouched',
                           'lib::protocol::TiKV::compose_ext::lemma_extend', 'lib::ports::tikv::surface::drivers::theorem_run'],
        names=[
            ('scope', r'ev_ok|^supported$|env_action|gate|_fits$|_cost$|features_enabled|^rwf$|pg_gate|keys_of_m|encoded_keys|no_versions|is_perm|permuted|muts'),
            ('bindings', r'reply_ok|recorded|certificate|_outcome$|_batch$|commit_bytes|commit_record|commit_chain|prewrite_chain|prewrite_step|lock_shape|lock_type_of|long_value|_result$|newest|is_newest_data|^is_data|read_value_ok|read_lock_ok|read_label|read_ev|prewrite_ev|prewrite_label|commit_label|commit_ev'),
            ('coupling', r'^inv$|couple|partition_ok|store_ok|env_ok|stores_ok|local_cert|local_guard|local_apply|global|installs|rolls_back|store_facts|fresh_at|view_after|apply_modify|concerns|untouched|commit_view|commit_action|commit_label|commit_ev|lock_floor|lock_txn|^mine$|is_data_lock|is_data_write'),
            ('structural', r'^wf$|_wf$|well_formed|hosted|home_of|primary_home|tx_known|is_env|action_home'),
            ('views', r'view|^spec_|lower_of|gmap|gset|gpushed|^f_|lock_at|write_at|has_version|cf_of|opt_bytes_eq|opt_slice_eq|in_range|restrict|least_g|write_matches|pending_lock|appended|buffer_frame|modify_size|cf_size|kid|kof|with_ts|ts_of|user_of|is_encoded|enc_key|dec_key|lex_lt|lock_of|write_of|bytes_len|short_len|key_hash|cur_|cb_|seek_result|next_result|write_ref_is|lock_lets_through|ts_set_has|cow_lock|write_type_of_lock|lock_type_of|newest_writer|no_data_below|entry_value|pg_frame|read_of'),
        ],
        modules={'views': 'views', 'scope': 'scope', 'couple': 'coupling', 'state_match': 'coupling', 'bindings': 'bindings', 'codec': 'views'},
        entries=[('lib::ports::tikv::storage::txn::commands::commit', 'src/ports/tikv/storage/txn/commands/commit.rs', []),
                 ('lib::ports::tikv::storage::txn::commands::prewrite', 'src/ports/tikv/storage/txn/commands/prewrite.rs', []),
                 ('lib::ports::tikv::storage::mvcc::reader::point_getter', 'src/ports/tikv/storage/mvcc/reader/point_getter.rs', []),
                 ('lib::ports::tikv::storage::txn::commands::cleanup', 'src/ports/tikv/storage/txn/commands/cleanup.rs', []),
                 ('lib::ports::tikv::storage::txn::commands::check_txn_status', 'src/ports/tikv/storage/txn/commands/check_txn_status.rs', []),
                 ('lib::ports::tikv::storage::txn::commands::rollback', 'src/ports/tikv/storage/txn/commands/rollback.rs', []),
                 ('lib::ports::tikv::storage::txn::commands::resolve_lock_lite', 'src/ports/tikv/storage/txn/commands/resolve_lock_lite.rs', []),
                 ('lib::ports::tikv::storage::txn::commands::resolve_lock', 'src/ports/tikv/storage/txn/commands/resolve_lock.rs', []),
                 # [HB-4] the commands admitted since T3b-3 / T4b / HB, and the heartbeat's driver
                 ('lib::ports::tikv::storage::txn::commands::check_secondary_locks', 'src/ports/tikv/storage/txn/commands/check_secondary_locks.rs', []),
                 ('lib::ports::tikv::storage::txn::commands::acquire_pessimistic_lock', 'src/ports/tikv/storage/txn/commands/acquire_pessimistic_lock.rs', []),
                 ('lib::ports::tikv::storage::txn::commands::pessimistic_rollback', 'src/ports/tikv/storage/txn/commands/pessimistic_rollback.rs', []),
                 ('lib::ports::tikv::storage::txn::commands::txn_heart_beat', 'src/ports/tikv/storage/txn/commands/txn_heart_beat.rs', []),
                 ('lib::ports::tikv::surface::drivers', 'src/ports/tikv/surface/drivers.rs', []),
                 ('lib::ports::tikv::surface::heartbeat', 'src/ports/tikv/surface/heartbeat.rs', [])],
        entry_trait_impls=['lib::ports::tikv::storage::txn::commands::WriteCommand'],
        host_traits=['lib::ports::tikv::storage::kv::Snapshot', 'lib::ports::tikv::surface::store::Engine'],
        instance_types=['protocol::TiKV::ghost_log::TikvP'],
    ),
}

ORDER = ['views', 'views-generated', 'scope', 'scope-generated', 'obligations', 'promises', 'coupling', 'bindings', 'trusted', 'structural', 'other', 'instance', 'library', 'spec', 'spec-generated']
EXPLAIN = {
    'views': 'how the code\'s values read as the spec\'s (the meaning of every comparison the theorem makes)',
    'views-generated': 'the message and state views generated from `surface/view_schema.json`: read as the tables `views.md`, not as code',
    'scope': 'which executions the theorem covers (the gate, the laws and flags it assumes)',
    'scope-generated': 'the gate generated from `surface/gate_schema.json`: read as the table `gate.md` (one row per clause), not as code',
    'obligations': 'what the host must establish: the definitions the entry points\' `requires` and the host traits\' `ensures` unfold to (the host\'s side of the contract, assumed of every host)',
    'promises': 'the facts the proof gives the host or keeps for it (certificates, persistence, restart, the run model): named by `ensures` clauses and the theorems only, proved, not assumed',
    'coupling': 'the invariant tying the code to the log and the log to the spec (`Couple`), with its certificates',
    'bindings': 'what the code emits or consumes against what the log records (the framework\'s obligations 2 and 3)',
    'trusted': 'contracts the verifier takes on faith: `external_body` bodies and axioms of the port (shims, storage, host); the Kind column says what each one stands for',
    'structural': 'well-formedness of the data structures, pulled in by the invariant; structural, not meaning',
    'other': 'definitions the name table did not place: read them',
    'instance': 'the protocol-side log instance (labels, `action_holds`, the composition step)',
    'library': 'the common library\'s visible definitions (shared by the four cases, read once)',
    'spec': 'the protocol specification (hand-written)',
    'spec-generated': 'generated accessors of the specification (from the schema)',
}


def mako_provenance():
    """The spec Mako is proved against is the frozen export `glr` (spec/SPEC_VERSION.toml), not this checkout's
    `src/protocol/`: the index says so, and prefixes those paths."""
    try:
        m = open('src/ports/mako/spec/SPEC_VERSION.toml').read()
        base = re.search(r'^base_commit = "([0-9a-f]+)"', m, re.M).group(1)
        n = len(glob.glob('src/ports/mako/spec/patches/*.patch'))
        return (f"**Provenance.** The spec and the library this core is proved against are the frozen export `glr` = this "
                f"repository at `{base}` with {n} patches (`src/ports/mako/spec/SPEC_VERSION.toml`, rebuilt by `verify.sh`), "
                f"not the current checkout: rows marked `glr@{base[:8]}:` point into that export (`verify.sh`'s `target/spec-export/`), "
                f"and their line numbers are the export's.")
    except Exception as e:
        return f'**Provenance.** (SPEC_VERSION.toml not readable: {e})'


GLR_BASE = None
GLR_RELATIVE = False   # set for the Mako case: its frozen spec export is compiled inside its own directory, so the
                       # export's spans are relative (`src/protocol/...`) while the core's are absolute


def rel(path):
    # a case mounted under cases/ reaches the framework through #[path] = "../../..": fold the dots first
    path = os.path.normpath(path)
    if 'mako-spec/' in path or 'spec-export/' in path or (GLR_RELATIVE and not path.startswith('/')):
        global GLR_BASE
        if GLR_BASE is None:
            try:
                GLR_BASE = re.search(r'^base_commit = "([0-9a-f]+)"', open('src/ports/mako/spec/SPEC_VERSION.toml').read(), re.M).group(1)[:8]
            except Exception:
                GLR_BASE = 'frozen'
        return f'glr@{GLR_BASE}:' + ('src/' + path.split('/src/', 1)[1] if '/src/' in path else path)
    return 'src/' + path.split('/src/', 1)[1] if '/src/' in path else path


def doc_comment(f):
    try:
        lines = open(f['file']).read().split('\n')
    except OSError:
        return ''
    k = f['line_lo'] - 2
    while k >= 0 and lines[k].strip().startswith('#['):  # attributes between the comment and the item
        k -= 1
    out = []
    while k >= 0 and lines[k].strip().startswith('///'):
        out.insert(0, lines[k].strip()[3:].strip())
        k -= 1
    s = ' '.join(out)
    return (s[:157] + '...') if len(s) > 160 else s


def short(p):
    parts = p.split('::')
    return parts[-1]


def ln(f):
    # a span over 400 lines is a VIR artefact (an item's spans merged with its impl block's), counted as 0
    return f['line_hi'] - f['line_lo'] + 1 if 'line_lo' in f and f['line_hi'] - f['line_lo'] < 400 else 0


def classify(case, by, p):
    f = by[p]
    m = f.get('module') or ''
    n = short(p)
    if m.startswith('lib::protocol::ghost_log_') or m.startswith('glr::protocol::ghost_log_'):
        return 'library'
    if any(m.startswith(i) for i in case['instance']):
        return 'instance'
    if any(m.startswith(s) for s in case['spec']):
        return 'spec-generated' if re.search(case['spec_generated'], n) else 'spec'
    if m.startswith(case['port']):
        rel = m[len(case['port']):].strip(':').split('::')   # the module path below the port's root
        sub = rel[0] if rel and rel[0] else ''
        if sub == 'surface' and len(rel) > 1:
            sub = rel[1]
        if sub in case['modules'] and case['modules'][sub].endswith('-generated'):
            return case['modules'][sub]
        for cat, rx in case['names']:
            if re.search(rx, n):
                return cat
        if sub in case['modules']:
            return case['modules'][sub]
        return 'other'
    return 'other'


# What a trusted item stands for. `platform`: std / generated code Verus has no contract for (a shim). `codec`: how
# bytes read as values, left uninterpreted or stated by an axiom. `external`: an assumption about a component outside
# the verified region (host, client, transport), written as an uninterpreted predicate or an axiom. `port`: a
# function of the ported system whose body is not verified -- and every item the tables below do not place, so
# that it is read. A case may add `trusted_kinds`: (kind, regex on "<file>::<name>") pairs, tried first.
TRUSTED_KINDS = ['platform', 'codec', 'external', 'port']
TRUSTED_EXPLAIN = {
    'platform': 'std and generated code without a Verus contract (shims): a statement about the library, not the protocol',
    'codec': 'how bytes read as values: uninterpreted functions and codec axioms',
    'external': 'assumptions about components outside the verified region (host, client, transport), as uninterpreted predicates or axioms',
    'port': 'functions of the ported system whose body is not verified, and items the kind table has not placed: read them',
}
TRUSTED_DEFAULT = [
    ('platform', r'(^|/)shims(\.rs|/)'),
    ('codec', r'/surface/codec\.rs::'),
    ('external', r'::premise_'),
]


def trusted_kind(case, by, p):
    f = by[p]
    key = rel(f['file']) + '::' + short(p)
    for kind, rx in list(case.get('trusted_kinds', [])) + TRUSTED_DEFAULT:
        if re.search(rx, key):
            return kind
    return 'port'


def entry_points(case, by):
    """The public entry points of the port: the `pub fn`s of the named files (plus the names listed), matched to
    the VIR by module and name. Their contracts are the host's obligations."""
    out = []
    for mod, path, extra in case.get('entries', []):
        names = set(extra)
        try:
            names |= set(re.findall(r'^\s*pub fn ([A-Za-z_][A-Za-z0-9_]*)', open(path).read(), re.M))
        except OSError:
            pass
        for p, f in by.items():
            if f.get('module') == mod and f['mode'] == 'Exec' and p.split('::')[-1] in names and 'line_lo' in f:
                out.append(p)
    for trait in case.get('entry_trait_impls', []):   # the trait impls that are the API (Timely's `Operate`)
        for p, f in by.items():
            if 'TraitMethodImpl' in (f.get('kind') or '') and f':trait_path {trait} ' in (f.get('kind') or '') and 'line_lo' in f \
                    and any(f.get('module') == mod for mod, _, _ in case.get('entries', [])):
                out.append(p)
    return sorted(set(out))


def host_traits(case, by):
    """The method declarations of traits the host implements (`Storage`, `RecordStore`, `InboundBatch`, the
    timestamp traits): their contracts are assumed of every implementation outside the verified region."""
    out = []
    for trait in case.get('host_traits', []):
        for p, f in by.items():
            if 'TraitMethodDecl' in (f.get('kind') or '') and f':trait_path {trait} ' in (f.get('kind') or '') and 'line_lo' in f:
                out.append(p)
    return sorted(set(out))


def trait_impls(case, by):
    """[A17b] The protocol instance's trait method implementations, by the declaration they implement: when the
    closure reaches `LogProtocol::action_holds` (the library's declaration), the instance's `action_holds` (what
    `TimelyP` / `RaftP` / `KadNodeP` says a segment is) is what a reviewer must read. Matched by the `Self` type
    of the impl (`:trait_typ_args ( ( Typ Datatype ( Dt Path <type> ..`), the type named by its path's tail."""
    out = {}
    types = tuple(case.get('instance_types', []))
    for p, f in by.items():
        k = f.get('kind') or ''
        if 'TraitMethodImpl' not in k or 'line_lo' not in f:
            continue
        m = re.search(r':method \( Fun :path (\S+) \)', k)
        t = re.search(r'Dt Path (\S+)', k)
        if m and t and any(t.group(1) == ty or t.group(1).endswith('::' + ty) for ty in types):
            out.setdefault(m.group(1), []).append(p)
    return out


def row_key(p, f, name):
    """What the checked-in table says of an entry point or a host-trait method: its name, file and the names of
    its requires / ensures (a premise added or dropped changes the row)."""
    return (name, rel(f['file']), ' '.join(requires_names(f)) or '(none)', ' '.join(ensures_names(f)) or '(none)')


def requires_names(f):
    return sorted({q.split('::')[-1] for q in f['sections'].get('require', []) if not q.startswith(('vstd::', 'core::', 'alloc::', 'std::', 'builtin::'))})


def ensures_names(f):
    return sorted({q.split('::')[-1] for q in f['sections'].get('ensure', []) if not q.startswith(('vstd::', 'core::', 'alloc::', 'std::', 'builtin::'))})


def surface(case, by):
    starts = [p for p in case['starts'](by) if p in by]
    missing_roots = [p for p in case['starts'](by) if p not in by]
    entries = entry_points(case, by)
    traits = host_traits(case, by)
    roots = set(starts) | set(entries) | set(traits)
    impls = trait_impls(case, by)
    expand = lambda p, f: impls.get(p, [])   # a trait method declaration stands for the instance's implementation
    # unfold every spec function except the common library's opaque predicates (`refines`, `certs_ok_of`, ...):
    # the port's own opaque predicates (`query_inv`, `maint`, `pq_ok`) are what a reviewer must read
    lib_opaque = lambda f: bool(f.get('opaque')) and (f.get('module') or '').split('::', 1)[-1].startswith('protocol::ghost_log_')
    cl = closure(by, roots, True, stop_pred=lib_opaque, expand=expand)
    items = {}
    for p in cl:
        f = by[p]
        if f['mode'] != 'Spec' or 'line_lo' not in f:
            continue
        items.setdefault(classify(case, by, p), []).append(p)
    # [audit-split] an `obligations` item the host does not owe is a promise: the host's side is what the entry
    # points' `requires` and the host traits' `ensures` unfold to; the rest is named by `ensures` and theorems only
    owed = set()
    for p in entries:
        owed |= set(by[p]['sections'].get('require', []))
    for p in traits:
        owed |= set(by[p]['sections'].get('ensure', []))
    owed = closure(by, owed, True, stop_pred=lib_opaque, expand=expand)
    if entries or traits:
        obl = items.get('obligations', [])
        items['obligations'] = [p for p in obl if p in owed]
        kept = [p for p in obl if p not in owed]
        if kept:
            items['promises'] = kept
    trusted = [p for p, f in by.items() if (f.get('module') or '').startswith(case['port']) and f.get('external_body') and 'line_lo' in f]
    items['trusted'] = trusted
    # the trusted items' contracts are part of the surface too: unfold what they name
    cl2 = closure(by, set(trusted), True, stop_pred=lib_opaque, expand=expand) - cl
    for p in cl2:
        f = by[p]
        if f['mode'] == 'Spec' and 'line_lo' in f:
            cat = classify(case, by, p)
            if cat == 'obligations' and (entries or traits) and p not in owed:
                cat = 'promises'
            if p not in items.get(cat, []):
                items.setdefault(cat, []).append(p)
    return starts, items, missing_roots, entries, traits


def render(case, by, starts, items, missing_roots=(), entries=(), traits=()):
    out = []
    out.append(f"# The audit surface of {case['title']}")
    out.append('')
    if case.get('provenance'):
        out.append(case['provenance']())
        out.append('')
    out.append('What a human must read to trust the theorem: every definition its statement depends on (the visible closure of the')
    out.append('final theorem, the certificate and the bindings; spec functions unfolded, the library\'s opaque predicates stopped at),')
    out.append('plus the contracts the verifier takes on faith. Everything else is machine-checked. Generated by')
    out.append('`scripts/locality/audit_surface.py`; regenerate when the surface changes (`raftrs/roadmap.md` §3 A16).')
    out.append('')
    out.append('Roots: ' + ', '.join('`' + short(p) + '`' for p in starts) + (f"; **missing: {', '.join(missing_roots)}**" if missing_roots else ''))
    out.append('')
    if entries:
        out.append('## Entry points and their premises')
        out.append('')
        out.append("The port's public entry points, with the names their `requires` clauses use: what the host must establish before each call (the obligations the review of 2026-10-18 asked for), and what their `ensures` promise. The definitions named are indexed below.")
        out.append('')
        out.append('| Entry point | Where | Requires names | Ensures names |')
        out.append('|---|---|---|---|')
        for p in entries:
            f = by[p]
            out.append(f"| `{short(p)}` | `{rel(f['file'])}:{f['line_lo']}` | {', '.join('`' + n + '`' for n in requires_names(f)) or '(none)'} | {', '.join('`' + n + '`' for n in ensures_names(f)) or '(none)'} |")
        out.append('')
    if traits:
        out.append('## Host contracts: traits implemented outside the verified region')
        out.append('')
        out.append("Method declarations whose contracts every implementation the host supplies is assumed to meet (the verified implementations in this tree meet them; any other is trusted to).")
        out.append('')
        out.append('| Method | Where | Requires names | Ensures names |')
        out.append('|---|---|---|---|')
        for p in traits:
            f = by[p]
            out.append(f"| `{'::'.join(p.split('::')[-2:])}` | `{rel(f['file'])}:{f['line_lo']}` | {', '.join('`' + n + '`' for n in requires_names(f)) or '(none)'} | {', '.join('`' + n + '`' for n in ensures_names(f)) or '(none)'} |")
        out.append('')
    out.append('| Category | Items | Lines | What it is |')
    out.append('|---|---|---|---|')
    tot_own = 0
    for cat in ORDER:
        ps = items.get(cat, [])
        if not ps:
            continue
        n = len(ps); l = sum(ln(by[p]) for p in ps)
        if cat in ('views', 'scope', 'obligations', 'promises', 'coupling', 'bindings', 'trusted', 'other'):
            tot_own += l
        out.append(f'| {cat} | {n} | {l} | {EXPLAIN[cat]} |')
    out.append(f'| **the case\'s own (views + scope + obligations + promises + coupling + bindings + trusted + other)** | | **{tot_own}** | |')
    out.append('')
    tr = items.get('trusted', [])
    if tr:
        out.append('The trusted items by kind:')
        out.append('')
        out.append('| Kind | Items | Lines | What it is |')
        out.append('|---|---|---|---|')
        for kind in TRUSTED_KINDS:
            ps = [p for p in tr if trusted_kind(case, by, p) == kind]
            if ps:
                out.append(f'| trusted: {kind} | {len(ps)} | {sum(ln(by[p]) for p in ps)} | {TRUSTED_EXPLAIN[kind]} |')
        out.append('')
    for cat in ORDER:
        ps = items.get(cat, [])
        if not ps:
            continue
        out.append(f'## {cat} ({len(ps)} items, {sum(ln(by[p]) for p in ps)} lines)')
        out.append('')
        out.append(EXPLAIN[cat] + '.')
        out.append('')
        kinded = cat == 'trusted'
        out.append('| Definition | Where | Lines | Kind | Says |' if kinded else '| Definition | Where | Lines | Says |')
        out.append('|---|---|---|---|---|' if kinded else '|---|---|---|---|')
        order = (lambda p: (TRUSTED_KINDS.index(trusted_kind(case, by, p)),)) if kinded else (lambda p: ())
        for p in sorted(ps, key=lambda p: order(p) + (-ln(by[p]), short(p), rel(by[p]['file']), by[p]['line_lo'])):
            f = by[p]
            where = f"`{rel(f['file'])}:{f['line_lo']}`"
            kind = f" {trusted_kind(case, by, p)} |" if kinded else ''
            out.append(f"| `{short(p)}` | {where} | {ln(f)} |{kind} {doc_comment(f).replace('|', '\\|')} |")
        out.append('')
    return '\n'.join(out)


def summary(items, by):
    return {cat: sum(ln(by[p]) for p in items.get(cat, [])) for cat in ORDER}


def doc_items(text):
    """The (category, name, file) rows of a checked-in index, and (A17b) the rows of its entry-point and host-contract
    tables as `row_key` tuples (under the keys `_entries` / `_traits`)."""
    out = {}
    cat = None
    for l in text.split('\n'):
        m = re.match(r'^## ([a-z-]+) \(\d+ items', l)
        if m:
            cat = m.group(1); out.setdefault(cat, set()); continue
        if l.startswith('## Entry points'):
            cat = '_entries'; out.setdefault(cat, set()); continue
        if l.startswith('## Host contracts'):
            cat = '_traits'; out.setdefault(cat, set()); continue
        if l.startswith('## '):
            cat = None; continue
        if cat and l.startswith('| `'):
            cs = l.split('|')
            name, where = cs[1].strip('` '), cs[2].strip('` ').rsplit(':', 1)[0]   # drop the `:line` only (`glr@...:src/...` keeps its colon)
            if cat.startswith('_'):
                out[cat].add((name, where, ' '.join(x.strip('` ') for x in cs[3].split(',')).strip(), ' '.join(x.strip('` ') for x in cs[4].split(',')).strip()))
            else:
                out[cat].add((name, where))
    return out


def main():
    funcs, which = sys.argv[1], sys.argv[2]
    case = CASES[which]
    global GLR_RELATIVE
    GLR_RELATIVE = which == 'mako'
    by = load(funcs)
    starts, items, missing_roots, entries, traits = surface(case, by)
    if len(sys.argv) > 4 and sys.argv[3] == '--check':
        bad = []
        if missing_roots:
            bad.append('roots missing from the VIR: ' + ', '.join(missing_roots))
        if not starts:
            bad.append('no root found at all')
        old = doc_items(open(sys.argv[4]).read())
        new = {cat: {(short(p), rel(by[p]['file'])) for p in ps} for cat, ps in items.items() if ps}
        new['_entries'] = {row_key(p, by[p], short(p)) for p in entries}           # [A17b] the two tables are checked too
        new['_traits'] = {row_key(p, by[p], '::'.join(p.split('::')[-2:])) for p in traits}
        for tab in ('_entries', '_traits'):                                           # a case without the table (T0: no port yet)
            if not new[tab] and tab not in old:
                del new[tab]
        for cat in sorted(set(old) | set(new)):
            a, b = old.get(cat, set()), new.get(cat, set())
            if cat not in old:
                bad.append(f'new {"table" if cat.startswith("_") else "category"} {cat.strip("_")} ({len(b)} items) not in the index')
            elif a != b:
                added = sorted(n for n, *_ in b - a); gone = sorted(n for n, *_ in a - b)
                bad.append(f'{cat.strip("_")}: ' + (f'+{len(added)} {added[:8]}' if added else '') + (f' -{len(gone)} {gone[:8]}' if gone else ''))
        lines_old = {cat: int(m) for cat, m in re.findall(r'^\| ([a-z-]+) \| \d+ \| (\d+) \|', open(sys.argv[4]).read(), re.M)}
        deltas = [f'{cat} {lines_old.get(cat, 0)} -> {l}' for cat, l in summary(items, by).items() if l != lines_old.get(cat, 0)]
        if bad:
            print('audit surface differs from the index (regenerate it and name the change in the commit):\n  ' + '\n  '.join(bad) + ('\n  lines: ' + '; '.join(deltas) if deltas else ''), file=sys.stderr)
            sys.exit(1)
        print(f'audit surface matches the index ({sum(len(v) for v in new.values())} items, {len(starts)} roots, {len(entries)} entry points, {len(traits)} host-trait methods)')
        return
    print(render(case, by, starts, items, missing_roots, entries, traits))


if __name__ == '__main__':
    main()
