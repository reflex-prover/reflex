#!/usr/bin/env python3
"""The ghost fields of every case's port, each with its kind (theory/contract-framework.md §8.3).

A ghost field is a struct field in ghost or tracked mode (`ghost x: T`, `tracked x: T`) or of type `Ghost<..>` /
`Tracked<..>`. Structs are parsed, so a tracked function parameter is not a field. The fields of a struct that is
itself `ghost` or `tracked` are the parts of a ghost value (a view, a token's content, a step record): they are
listed with `--list` but carry no kind and are not counted.

Every other ghost field must have a kind in TABLE, or the lint fails. raft-rs keeps the stricter rule of A14 H
(docs/ghost-log/raftrs/roadmap.md §3 A14): its fields may only be the log, constants, message content and the
I/O record. A value that depends on what the node has done belongs in the replay of the log, as a spec function,
not in a field kept beside it.

usage: ghost_fields_lint.py [--list] [--report] [--root CASE=DIR ...] [--case CASE ...]
  --list    every field, with its kind
  --report  the per-case counts by kind (markdown)
  --root    read a case from another tree (a case on its own branch, exported with `git archive`)
  --case    check only these cases. A case in its own repository (MOUNTED) is checked only when named here.
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PORTS = os.path.join(HERE, '..', 'src', 'ports')
# Cases kept in their own repository and mounted as submodules under cases/. Reflex's CI does not check
# them: the case's own checks run this lint with --case.
MOUNTED = {'kube': os.path.join(HERE, '..', 'cases', 'kube-rs-ported', 'src', 'ports', 'kube'),
           'malachite': os.path.join(HERE, '..', 'cases', 'malachite-ported', 'src', 'ports', 'malachite'),
           'ureq': os.path.join(HERE, '..', 'cases', 'ureq-proto-ported', 'src', 'ports', 'ureq'),
           'actix': os.path.join(HERE, '..', 'cases', 'actix-http-ported', 'src', 'ports', 'actix'),
           'sdam': os.path.join(HERE, '..', 'cases', 'mongo-rust-driver-ported', 'src', 'ports', 'sdam'),
           'snow': os.path.join(HERE, '..', 'cases', 'snow-ported', 'src', 'ports', 'snow'),
           'restate': os.path.join(HERE, '..', 'cases', 'sdk-shared-core-ported', 'src', 'ports', 'restate'),
           'forkchoice': os.path.join(HERE, '..', 'cases', 'lighthouse-ported', 'src', 'ports', 'forkchoice'),
           'tuf': os.path.join(HERE, '..', 'cases', 'tough-ported', 'src', 'ports', 'tuf'),
           'wg': os.path.join(HERE, '..', 'cases', 'gotatun-ported', 'src', 'ports', 'wg'),
           'pubgrub': os.path.join(HERE, '..', 'cases', 'pubgrub-ported', 'src', 'ports', 'pubgrub'),
           'vsock': os.path.join(HERE, '..', 'cases', 'firecracker-ported', 'src', 'ports', 'vsock')}

CASES = ['kube', 'ureq', 'actix', 'sdam', 'snow', 'restate', 'forkchoice', 'tuf', 'wg', 'malachite', 'pubgrub', 'vsock', 'pqsee', 'raftrs', 'mako', 'openraft', 'tikv', 'smoltcp', 'kad', 'timely', 'deltars', 'quinn', 'qdrant']

KINDS = {
    'H': 'the history: the log',
    'IO': 'the I/O record IOMatch compares the log with',
    'K': 'a constant, or the state the replay starts from',
    'MSG': 'ghost content a message or snapshot carries',
    'MIRROR': 'spec state the code does not keep, kept as a field although the invariant fixes it by the log',
    'AUX': 'auxiliary state outside the log and not fixed by it',
    'LOCAL': "proof bookkeeping of the implementation's own data structure",
    'CONC': 'a concurrency resource: a token, a ghost-variable half, an invariant, a location',
    'COMP': "the model of a trusted component's state",
    'PREMISE': 'a flag the theorem is conditioned on: a premise held so far, or the coupling has started',
    'IN': "an input reading held across an entry point's helpers (a clock reading), recorded in the segments it closes",
    'DEAD': 'never written after construction',
}
STRICT = {'raftrs': {'H', 'IO', 'K', 'MSG'}}

# (case, file under the case's port, Struct.field) -> (kind, why)
TABLE = {
    ('vsock', 'io.rs', 'Journal.log'): ('H', 'what the device did, since it was first built'),
    ('vsock', 'io.rs', 'Journal.received'): ('IO', 'what reached the device'),
    ('vsock', 'io.rs', 'Journal.sent'): ('IO', 'what left it'),
    ('vsock', 'io.rs', 'Journal.input'): ('IO', 'input crossings'),
    ('vsock', 'io.rs', 'Journal.output'): ('IO', 'output crossings'),
    ('vsock', 'host.rs', 'UnixStream.id'): ('COMP', "which of the host's sockets a stream is: the host's `fds` maps it to the descriptor"),
    ('vsock', 'driver.rs', 'Node.kept'): ('MSG', 'the log that the stored snapshot was taken of'),
    ('vsock', 'driver.rs', 'Outcome.points'): ('H', 'the log and the state after each call, for the theorem'),
    ('vsock', 'contracts.rs', 'Ran.points'): ('H', 'the log and the state after each call, in the second statement of the contract'),
    # `Lonely` is a machine made to show that the host's contract can be met; it models the host
    ('vsock', 'contracts.rs', 'Lonely.was'): ('COMP', 'what had crossed when the snapshot was stored'),
    ('vsock', 'contracts.rs', 'Lonely.crossed'): ('COMP', 'what has crossed'),
    ('vsock', 'contracts.rs', 'Lonely.dry_tx'): ('COMP', 'the last look at the queue found nothing'),
    ('vsock', 'contracts.rs', 'Lonely.dry_rx'): ('COMP', 'the last look at the queue found nothing'),
    ('vsock', 'contracts.rs', 'Lonely.errors'): ('COMP', 'RX and TX invalid index counts'),
    ('vsock', 'contracts.rs', 'Lonely.broken'): ('COMP', 'a queue was found broken'),
    ('vsock', 'contracts.rs', 'Lonely.due'): ('COMP', 'the notifications that are due'),
    ('vsock', 'contracts.rs', 'Lonely.looks_tx'): ('COMP', 'how often the queue was looked at'),
    ('vsock', 'contracts.rs', 'Lonely.looks_rx'): ('COMP', 'how often the queue was looked at'),
    ('vsock', 'contracts.rs', 'Lonely.room'): ('COMP', 'the room of the receive buffer in hand'),
    ('vsock', 'contracts.rs', 'Lonely.kicks'): ('COMP', 'the notifications that were read'),
    ('actix', 'ask.rs', 'Answered.request'): ('MSG', 'the head of the request that went out, whose octets are in the output'),
    ('actix', 'server_log.rs', 'Journal.log'): ('H', 'what the server did on one connection'),
    ('actix', 'server_log.rs', 'Journal.received'): ('IO', 'octets from the client'),
    ('actix', 'server_log.rs', 'Journal.sent'): ('IO', 'requests, content and refusals for the caller'),
    ('actix', 'server_log.rs', 'Journal.input'): ('IO', 'input crossings'),
    ('actix', 'server_log.rs', 'Journal.output'): ('IO', 'output crossings'),
    ('actix', 'client_log.rs', 'Journal.log'): ('H', 'what the client did on one connection'),
    ('actix', 'client_log.rs', 'Journal.received'): ('IO', 'octets from the server'),
    ('actix', 'client_log.rs', 'Journal.sent'): ('IO', 'octets for the server and results for the caller'),
    ('actix', 'client_log.rs', 'Journal.input'): ('IO', 'input crossings'),
    ('actix', 'client_log.rs', 'Journal.output'): ('IO', 'output crossings'),
    ('snow', 'drive.rs', 'Party.journal'): ('H', 'the journal of the session (`journal.rs`): its log, the I/O records of its calls, encryptions and answers, and the ledger of what the host did'),
    ('snow', 'hosts.rs', 'ToyRandom.licence'): ('CONC', 'the token with which this host writes in the ledger of what it did (`Noise/ledger.rs`)'),
    ('snow', 'hosts.rs', 'ToyCipher.licence'): ('CONC', 'the same token'),
    ('snow', 'hosts.rs', 'ToyResolver.licence'): ('CONC', 'the same token, for the objects it makes'),
    ('restate', 'vm_log.rs', 'Journal.log'): ('H', 'every attempt the endpoint ran'),
    ('restate', 'vm_log.rs', 'Journal.received'): ('IO', 'messages from the runtime'),
    ('restate', 'vm_log.rs', 'Journal.sent'): ('IO', 'messages for the runtime'),
    ('restate', 'vm_log.rs', 'Journal.input'): ('IO', 'input crossings'),
    ('restate', 'vm_log.rs', 'Journal.output'): ('IO', 'output crossings'),
    ('restate', 'vm_log.rs', 'Journal.flushed'): ('AUX', 'how many messages of the attempt the host has taken: they are logged when written, and cross later'),
    ('wg', 'journal.rs', 'Journal.log'): ('H', 'what one tunnel did'),
    ('wg', 'journal.rs', 'Journal.received'): ('IO', "messages, packets, keys and readings taken"),
    ('wg', 'journal.rs', 'Journal.sent'): ('IO', 'messages for the network, packets for the caller, refusals'),
    ('wg', 'journal.rs', 'Journal.input'): ('IO', 'input crossings'),
    ('wg', 'journal.rs', 'Journal.output'): ('IO', 'output crossings'),
    ('wg', 'index_table.rs', 'Table.tokens'): ('CONC', 'the authority over the tokens of the indices in use, inside the lock'),
    ('wg', 'index_table.rs', 'Index.token'): ('CONC', 'the one token of this index'),
    ('wg', 'index_table.rs', 'Table.book'): ('CONC', "the authority over the numbers that each tunnel took from the generator, inside the lock"),
    ('wg', 'index_table.rs', 'Table.observed'): ('CONC', "the authority matching the caller's receipt for the complete generator history under the lock"),
    ('wg', 'journal.rs', 'Journal.page'): ('CONC', "this tunnel's part of that book: the numbers behind the indices of its actions"),
    ('wg', 'tunn.rs', 'Tunn.turn'): ('CONC', "whether the thread in a call on this tunnel holds the table's lock"),
    ('pubgrub', 'coupling.rs', 'Journal.log'): ('H', 'the actions of one solver'),
    ('pubgrub', 'coupling.rs', 'Journal.input'): ('IO', "the host's calls"),
    ('pubgrub', 'coupling.rs', 'Journal.output'): ('IO', 'the replies to the host'),
    ('pubgrub', 'core.rs', 'State.why'): ('AUX', 'the reason the host gave with each fact; the specification has no reasons, and only the leaves of a derivation tree use them'),
    ('pubgrub', 'partial_solution.rs', 'PartialSolution.trail'): ('MIRROR', 'the assignments in order; the code keeps them by package'),
    ('pubgrub', 'partial_solution.rs', 'PartialSolution.offered'): ('MIRROR', 'the packages offered and not changed since: those in neither the queue nor the outdated set'),
    ('pubgrub', 'partial_solution.rs', 'PartialSolution.waiting'): ('MIRROR', 'the packages that wait for a decision since the last offer: those in the queue'),
    ('pubgrub', 'partial_solution.rs', 'PartialSolution.stamps'): ('LOCAL', 'the global index of each assignment'),
    ('pubgrub', 'partial_solution.rs', 'PackageAssignments.at'): ('LOCAL', "where the package's derivations are in the trail"),
    ('pubgrub', 'partial_solution.rs', 'WithDecision.version'): ('LOCAL', 'the version being tried, for the terms with it'),
    ('pubgrub', 'token.rs', 'Mark.one'): ('LOCAL', "what a checkpoint's allocation holds: a resource that exists once, so its location is the allocation's identity; its value is the arena's records at the checkpoint"),
    ('pubgrub', 'arena.rs', 'Arena.given'): ('LOCAL', 'the identities of all checkpoints that the arena gave, so that a new one is none of them'),
    ('pubgrub', 'serve.rs', 'Line.marks'): ('LOCAL', "where each operation ends in the branch's log"),
    ('kube', 'coupling.rs', 'Journal.log'): ('H', 'reflector state transitions'),
    ('kube', 'coupling.rs', 'Journal.received'): ('IO', 'events delivered by the watcher'),
    ('kube', 'coupling.rs', 'Journal.sent'): ('IO', 'readiness notifications'),
    ('kube', 'coupling.rs', 'Journal.input'): ('IO', 'input crossings'),
    ('kube', 'coupling.rs', 'Journal.output'): ('IO', 'output crossings'),
    ('ureq', 'coupling.rs', 'Journal.log'): ('H', 'what the client did in one exchange'),
    ('ureq', 'coupling.rs', 'Journal.received'): ('IO', 'octets taken from the server'),
    ('ureq', 'coupling.rs', 'Journal.sent'): ('IO', 'octets for the server and results for the caller'),
    ('ureq', 'coupling.rs', 'Journal.input'): ('IO', 'input crossings'),
    ('ureq', 'coupling.rs', 'Journal.output'): ('IO', 'output crossings'),
    ('sdam', 'journal.rs', 'Journal.log'): ('H', 'what the client heard, forgot and sent'),
    ('sdam', 'journal.rs', 'Journal.received'): ('IO', 'replies of the servers'),
    ('sdam', 'journal.rs', 'Journal.sent'): ('IO', 'operations handed to a server'),
    ('sdam', 'journal.rs', 'Journal.input'): ('IO', 'input crossings'),
    ('sdam', 'journal.rs', 'Journal.output'): ('IO', 'output crossings'),
    ('sdam', 'worker.rs', 'Worker.history'): ('H', 'every operation of the worker, with what the host said during it and the description it left'),
    ('sdam', 'contracts.rs', 'Plain.told'): ('COMP', "what the example host has said: the clock's readings and its choices"),
    ('sdam', 'contracts.rs', 'Plain.questions'): ('COMP', 'how often the example host has been asked for anything'),
    ('sdam', 'server_selection.rs', 'SelectedServer.address'): ('MSG', 'the address that the selected server is filed under'),
    ('forkchoice', 'journal.rs', 'Journal.log'): ('H', 'the calls and what each did'),
    ('forkchoice', 'journal.rs', 'Journal.received'): ('IO', 'calls in the log'),
    ('forkchoice', 'journal.rs', 'Journal.sent'): ('IO', 'answers in the log'),
    ('forkchoice', 'journal.rs', 'Journal.input'): ('IO', 'input crossings since the process started'),
    ('forkchoice', 'journal.rs', 'Journal.output'): ('IO', 'output crossings since the process started'),
    ('forkchoice', 'journal.rs', 'Journal.kept'): ('K', 'the log that the process started from'),
    ('forkchoice', 'drive.rs', 'Ran.replies'): ('MSG', "the specification's reply for each answer of a run"),
    ('forkchoice', 'drive.rs', 'Ran.run'): ('MSG', 'the finished run, in the form of the run model'),
    ('forkchoice', 'drive.rs', 'Ran.ahead'): ('MSG', 'how many blocks the array held before the finalized one after each operation, read off the array'),
    ('forkchoice', 'drive.rs', 'Next.trace'): ('MSG', 'the replies, the kept log and the run so far, handed from one operation to the next'),
    ('forkchoice', 'contracts.rs', 'MemoryStore.chain'): ('K', "the memory host's configuration"),
    ('forkchoice', 'contracts.rs', 'MemoryStore.verified'): ('COMP', 'the blocks that the memory host was told of'),
    ('forkchoice', 'contracts.rs', 'MemoryHost.chain'): ('K', "the memory host's configuration"),
    ('forkchoice', 'contracts.rs', 'SavedStore.balances'): ('MSG', 'the balances of the state that a copy names'),
    ('tuf', 'coupling.rs', 'Journal.log'): ('H', 'what the client did'),
    ('tuf', 'coupling.rs', 'Journal.input'): ('IO', 'files, cut-off files, failures and readings of the clock that came in'),
    ('tuf', 'coupling.rs', 'Journal.before'): ('K', 'what the host had given before the client began'),
    ('tuf', 'coupling.rs', 'Journal.asked'): ('K', 'what the host had been asked for before the client began'),
    ('tuf', 'coupling.rs', 'Journal.put'): ('K', 'what the host had put into the caller\'s directories before the client began'),
    ('tuf', 'coupling.rs', 'Journal.output'): ('IO', 'targets, copies and answers that went out'),
    ('tuf', 'contracts.rs', 'Small.heard'): ('IO', 'what the example host has given'),
    ('tuf', 'contracts.rs', 'Small.asked'): ('IO', 'what the example host was asked for'),
    ('tuf', 'contracts.rs', 'Small.put'): ('IO', 'what the example host has put into the caller\'s directories'),
    ('tuf', 'contracts.rs', 'Flow.by'): ('K', 'the action of the log that asked for this download'),
    ('tuf', 'contracts.rs', 'Flow.on'): ('IO', 'whether the download has ended'),
    ('tuf', 'repository.rs', 'TargetStream.name'): ('K', 'the target the stream is of'),
    ('tuf', 'repository.rs', 'TargetStream.info'): ('K', 'what the metadata lists for it'),
    ('malachite', 'driver/driver.rs', 'Driver.log'): ('H', 'the rules of Algorithm 1 this process has followed at this height'),
    ('malachite', 'driver/driver.rs', 'Driver.orderly'): ('PREMISE', 'the host began a round before giving anything else; only the claim that nothing is left undone needs it'),
    ('malachite', 'machine.rs', 'Machine.run'): ('AUX', 'the calls made since the height began, with the driver at every call boundary'),
    ('malachite', 'machine.rs', 'Machine.given'): ('IO', 'the inputs the host gave'),
    ('malachite', 'machine.rs', 'Machine.gave'): ('IO', 'the outputs the host was handed'),
    ('pqsee', 'io.rs', 'Channel.host'): ('IO', 'ordered host bytes and results'),
    ('pqsee', 'io.rs', 'Channel.boundary'): ('IO', 'library crossing record'),
    ('pqsee', 'coupling.rs', 'Journal.log'): ('H', 'one closed capture log per observer epoch'),
    # raft-rs (A14 H: five fields since H3, the I/O record since A19)
    ('raftrs', 'raft.rs', 'Raft.log'): ('H', 'the ghost log'),
    ('raftrs', 'raft.rs', 'Raft.c'): ('K', 'the spec constants'),
    ('raftrs', 'raft.rs', 'Raft.universe'): ('K', 'the id universe'),
    ('raftrs', 'raft_log.rs', 'RaftLog.universe'): ('K', 'the id universe'),
    ('raftrs', 'eraftpb.rs', 'Snapshot.prefix'): ('MSG', "the prefix the spec's Snapshot message carries"),
    # [A19] the side IOMatch compares the log with, so it cannot be read from the log's replay
    ('raftrs', 'raw_node.rs', 'RawNode.sent'): ('IO', 'the messages handed to the host'),
    ('raftrs', 'raw_node.rs', 'RawNode.recvd'): ('IO', 'the messages handed to `step`'),
    ('raftrs', 'raw_node.rs', 'RawNode.recv_base'): ('IO', "where this incarnation's log began"),
    ('raftrs', 'raw_node.rs', 'RawNode.delivered'): ('IO', 'the entries and snapshots handed to the application'),
    ('raftrs', 'raw_node.rs', 'RawNode.deliver_base'): ('IO', "where this incarnation's application started"),
    ('raftrs', 'raw_node.rs', 'RawNode.stored'): ('IO', 'what the Readies handed the host to persist'),
    ('raftrs', 'raw_node.rs', 'RawNode.requested'): ('IO', 'what the application handed in: proposals, reads'),
    ('raftrs', 'raw_node.rs', 'RawNode.reported'): ('IO', 'the host\'s reports "persisted up to n"'),
    # Mako
    ('mako', 'core/src/node.rs', 'RaftCore.g_log_'): ('H', "the core's ghost log; V1-V3 are read from its replay"),
    # OpenRaft: `coupled` is replay(glog) == alpha, and alpha reads the eleven fields the code does not determine from the replay (StateMatch 1b, no mirror left)
    ('openraft', 'coupling/gstate.rs', 'GhostState.tl'): ('H', 'the ticket log: history, ledger, open tickets'),
    ('openraft', 'engine/engine_output.rs', 'EngineOutput.gsent'): ('IO', 'the components handed out (A24)'),
    ('openraft', 'engine/engine_output.rs', 'EngineOutput.gstore'): ('IO', 'the storage commands handed to the runtime, as queued (OCH-1)'),
    ('openraft', 'engine/engine_output.rs', 'EngineOutput.greq'): ('IO', 'the payloads a client write handed in (OCH-6)'),
    ('openraft', 'engine/engine_output.rs', 'EngineOutput.grecvd'): ('IO', 'the components handed in, with their senders (A24, phase 2)'),
    ('openraft', 'replication/stream_protocol.rs', 'StreamProtocol.gsent'): ('IO', "the components a replication stream's requests hand out (A24)"),
    ('openraft', 'coupling/gstate.rs', 'GhostState.c'): ('K', 'the spec constants'),
    ('openraft', 'coupling/gstate.rs', 'GhostState.universe'): ('K', 'the static node set'),
    ('openraft', 'coupling/gstate.rs', 'GhostState.next_ctx_g'):
        ('AUX', 'the next fresh read context: a counter over the history, not tied to it by the invariant'),
    ('openraft', 'coupling/gstate.rs', 'GhostState.rkeys_g'):
        ('AUX', "each read context's key: the code instant its read was queued at"),
    # TiKV: the store's history, view and run are the `Engine` trait's spec accessors (surface/store.rs), not fields
    ('tikv', 'storage/txn/scheduler.rs', 'ECell.st_half'): ('H', "the store's state, its history included (a GhostVar half)"),
    ('tikv', 'storage/txn/scheduler.rs', 'Host.outs'): ('IO', 'every reply handed to a client, with its reading (CS-3; IoRec since TIO-1)'),
    ('tikv', 'storage/txn/scheduler.rs', 'Host.glog'): ('H', "the store's history behind the library's log handle (TG-1)"),
    ('tikv', 'storage/txn/scheduler.rs', 'Host.writes'): ('IO', 'every batch handed to the engine, as it crossed (TCH)'),
    ('tikv', 'storage/txn/scheduler.rs', 'Host.cached'): ('IO', 'every status handed to the transaction status cache, as it crossed (TCH-5)'),
    ('tikv', 'storage/txn/scheduler.rs', 'Host.ins'): ('IO', 'every request handed to the host, as it came in (TIO-2; IoRec)'),
    ('tikv', 'storage/txn/scheduler.rs', 'InFlight.v'):
        ('AUX', "the snapshot's view: the state a command read, which its later certificate is computed at"),
    ('tikv', 'shims/concurrency_manager.rs', 'KeyHandleGuard.key'): ('COMP', 'the key a guard holds'),
    ('tikv', 'shims/concurrency_manager.rs', 'KeyHandleGuard.published'): ('COMP', 'the memory lock the slot holds'),
    ('tikv', 'shims/concurrency_manager.rs', 'SlotGuard.key'): ('COMP', 'the key a slot guard holds'),
    ('tikv', 'shims/concurrency_manager.rs', 'SlotGuard.max_ts_seen'): ('COMP', "the manager's max_ts as read"),
    ('tikv', 'shims/concurrency_manager.rs', 'SlotGuard.stored'): ('COMP', 'what the slot holds'),
    ('tikv', 'storage/txn/clatch.rs', 'SlotCell.half'): ('CONC', "a latch slot's GhostVar half"),
    ('tikv', 'storage/txn/clatch.rs', 'CLatches.tok_id'): ('CONC', "the token map's location"),
    ('tikv', 'storage/txn/clatch.rs', 'CLatches.var_ids'): ('CONC', "the slots' GhostVar locations"),
    ('tikv', 'storage/txn/clatch.rs', 'CLatches.empty'): ('CONC', 'an empty token of the map'),
    ('tikv', 'storage/txn/latch.rs', 'Latch.toks'): ('CONC', "the tokens of the slot's free hashes"),
    ('tikv', 'storage/txn/latch.rs', 'Latch.collected'): ('CONC', 'the hashes whose front command holds the token'),
    ('tikv', 'storage/txn/latch.rs', 'Latches.tok_id'): ('CONC', "the token map's location"),
    ('tikv', 'storage/txn/scheduler.rs', 'TaskContext.toks'): ('CONC', "the tokens of the command's owned hashes"),
    ('tikv', 'storage/txn/scheduler.rs', 'TaskContext.parked'): ('CONC', 'parked at its pending hash'),
    ('tikv', 'storage/txn/scheduler.rs', 'TaskSlotCell.half'): ('CONC', "a task slot's GhostVar half"),
    ('tikv', 'storage/txn/scheduler.rs', 'PoolCell.half'): ('CONC', "the pool's GhostVar half"),
    ('tikv', 'storage/txn/scheduler.rs', 'PoolCell.toks'): ('CONC', "the pooled commands' tokens"),
    ('tikv', 'storage/txn/scheduler.rs', 'PoolCell.ftoks'): ('CONC', "the deferred commands' Finishing tokens"),
    ('tikv', 'storage/txn/scheduler.rs', 'AllocAtomic.inv'): ('CONC', "the cid allocator's atomic invariant"),
    ('tikv', 'storage/txn/scheduler.rs', 'CParts.inv'): ('CONC', "the scheduler's invariant"),
    ('tikv', 'storage/txn/scheduler.rs', 'CTxnSchedulerInner.inv'): ('CONC', "the scheduler's invariant"),
    # smoltcp
    ('smoltcp', 'socket/tcp.rs', 'SocketGhost.log'): ('H', "the endpoint spec's ghost log"),
    ('smoltcp', 'socket/tcp.rs', 'SocketGhost.iss'): ('K', 'the initial send sequence number (offset base)'),
    ('smoltcp', 'socket/tcp.rs', 'SocketGhost.irs'): ('K', 'the initial receive sequence number (offset base)'),
    ('smoltcp', 'socket/tcp.rs', 'SocketGhost.sent'): ('IO', 'the packets the socket handed out, as they crossed (A24)'),
    ('smoltcp', 'socket/tcp.rs', 'SocketGhost.recvd'): ('IO', 'the segments the socket was handed, as they crossed (A24)'),
    # Kademlia: `inv` has replay(glog) == node_view, and node_view reads grec, gqueries, glearned
    ('kad', 'behaviour.rs', 'Behaviour.glog'): ('H', 'the ghost log'),
    ('kad', 'behaviour.rs', 'Behaviour.gcfg'): ('K', 'the model constants'),
    ('kad', 'behaviour.rs', 'Behaviour.gsent'): ('IO', 'the messages put on a way out to a handler, each with its packet (A24, KIO)'),
    ('kad', 'behaviour.rs', 'Behaviour.grecvd'): ('IO', 'the events the handlers handed in (IOMatch-in; IoRec since A24)'),
    ('kad', 'query/peers/closest/disjoint.rs', 'ClosestDisjointPeersIter.glearned'):
        ('MIRROR', "the peers the spec's union view learned from recorded replies (KAD-10)"),
    ('kad', 'behaviour.rs', 'Behaviour.gtab'):
        ('AUX', 'the code-level table at the log position: the live table runs ahead until catch_up logs it'),
    ('kad', 'surface/views.rs', 'GhostNat.v'):
        ('AUX', "as KBucket's gnow: the clock reading of the bucket's last apply_pending, which catch_up logs later"),
    # [ghost-mirrors 2026-11-09] not DEAD: every entry point that reads the clock sets it (six writes), and the
    # segments it closes carry it (KadLabel.now)
    ('kad', 'behaviour.rs', 'Behaviour.gnow'): ('IN', "the entry point's clock reading, which its segments record"),
    ('kad', 'kbucket.rs', 'ClosestBucketsIter.gyielded'): ('LOCAL', "an iterator's cursor"),
    ('kad', 'query/peers/fixed.rs', 'FixedPeersIter.gmembers'): ('LOCAL', 'the peers the iterator was built with'),
    ('kad', 'record/store/memory.rs', 'MemoryStore.gpv'): ('LOCAL', "the store's providers by class (wf_parts)"),
    # Timely
    ('timely', 'progress/subgraph.rs', 'Subgraph.log'): ('H', "the worker's log"),
    ('timely', 'progress/subgraph.rs', 'Subgraph.gscope'): ('IO', "the scope's reports to its parent through the shared cell (TM-CH)"),
    ('timely', 'progress/broadcast.rs', 'Progcaster.gsent'): ('IO', 'the batches handed to the transport (A24)'),
    ('timely', 'progress/broadcast.rs', 'Progcaster.grecvd'): ('IO', 'the messages the transport delivered (A24)'),
    ('timely', 'progress/subgraph.rs', 'Subgraph.records'): ('K', 'the initial records: where the replay starts (G15)'),
    ('timely', 'shims.rs', 'ExactFlag.flag'): ('PREMISE', "ChangeBatch: every accumulation within i64 so far (D2-1)"),
    ('timely', 'progress/reachability.rs', 'Tracker.exact'): ('PREMISE', 'every accumulation and batch exact so far'),
    ('timely', 'progress/reachability.rs', 'Tracker.guarded'): ('PREMISE', 'the operator contract G5 held so far'),
    ('timely', 'progress/reachability.rs', 'Tracker.acyclic'): ('PREMISE', 'build checked the graph acyclic (G1)'),
    ('timely', 'progress/reachability.rs', 'Tracker.tables_exact'): ('PREMISE', 'every summary composed (G3)'),
    ('timely', 'progress/subgraph.rs', 'Subgraph.exact'): ('PREMISE', 'every buffer read was exact'),
    ('timely', 'progress/subgraph.rs', 'Subgraph.tables_ok'): ('PREMISE', 'the summary table is complete (G3)'),
    # delta-rs (branch delta-rs): the case's history is the object store's version history
    ('deltars', 'coupling/store.rs', 'StoreView.h'): ('H', "the store's versions as this writer learned them"),
    ('deltars', 'coupling/store.rs', 'StoreView.me'): ('K', "the writer's transaction id"),
    ('deltars', 'coupling/store.rs', 'StoreView.puts'): ('IO', 'the PUTs this writer issued (IOMatch, output half)'),
    ('deltars', 'coupling/store.rs', 'StoreView.recvd'): ('IO', "the store's answers, each with the history the writer then knew (IOMatch, input half)"),
    # [DL7] the writer's ghost log beside the store's view
    ('deltars', 'coupling/writer.rs', 'WLog.log'): ('H', "the writer's ghost log (a node of the distributed spec)"),
    ('deltars', 'coupling/writer.rs', 'WLog.hk'): ('LOCAL', 'the bytes of the history the log last learned (its abstraction is the node\'s view)'),
    ('deltars', 'coupling/writer.rs', 'WLog.told'): ('IO', 'the outcome the commit returned to its caller (IOMatch, the application channel; DL10)'),
    # quinn-proto (branch quinn): `coupled_ghost` has g == replay(g0, glog)
    ('quinn', 'connection/streams/state.rs', 'StreamsState.glog'): ('H', 'the ghost log'),
    # [Q8] the start endpoint and the constants are the log handle's (`GLog::start`, `GLog::consts`), no longer fields
    ('quinn', 'connection/streams/state.rs', 'StreamsState.gsent'): ('IO', 'the frames written through the send interfaces'),
    ('quinn', 'connection/streams/state.rs', 'StreamsState.grecvd'): ('IO', 'the frames handed to the receive entry points'),
    ('quinn', 'connection/streams/state.rs', 'StreamsState.gon'): ('PREMISE', 'the coupling has started (set_params)'),
    ('quinn', 'range_set/btree_range_set.rs', 'Replace.m0'): ('LOCAL', 'the set the replace started from'),
    ('quinn', 'range_set/btree_range_set.rs', 'Replace.r0'): ('LOCAL', 'the range the replace started from'),
    ('quinn', 'range_set/btree_range_set.rs', 'Replace.seen'): ('LOCAL', "an iterator's cursor"),
    # Qdrant: one log since QD11; node_inv has view(storage) == run(view0, hist(events)); events_inv has hview(storage) ==
    # ereplay(h0, ev) (qdrant/host.md §3, §4)
    ('qdrant', 'host/mod.rs', 'ConsensusManager.events'): ('H', "the node's one log (paper §4: Act, Env, Close), with its start and the peer's index; the model-level history and the agreement log are readings of it (QD11)"),
    ('qdrant', 'host/mod.rs', 'ConsensusManager.responses'): ('IO', 'the results handed to the notifier (P4)'),
    ('qdrant', 'host/mod.rs', 'ConsensusManager.recvd'): ('IO', 'the committed entries handed to the operation applier, with their readings (QD14)'),
}

STRUCT = re.compile(r'\b(?:pub(?:\([^)]*\))?\s+)?(?:(ghost|tracked)\s+)?struct\s+([A-Za-z_][A-Za-z0-9_]*)[^;{(]*\{')
FIELD = re.compile(r'^\s*(?:pub(?:\([^)]*\))?\s+)?(?:(ghost|tracked)\s+)?([a-z_][a-z0-9_]*)\s*:\s*(.+?)\s*$', re.S)


def blank_comments(text):
    """`//` comments become spaces (offsets stay valid)."""
    out = []
    for line in text.split('\n'):
        in_str = False
        for i, c in enumerate(line):
            if c == '"' and (i == 0 or line[i - 1] != '\\'):
                in_str = not in_str
            if not in_str and line.startswith('//', i):
                line = line[:i] + ' ' * (len(line) - i)
                break
        out.append(line)
    return '\n'.join(out)


def fields_of(path):
    """(line, Struct.field, inside a ghost value?, type) of every ghost field in the file."""
    text = blank_comments(open(path).read())
    for m in STRUCT.finditer(text):
        smode, sname = m.group(1), m.group(2)
        depth, i = 1, m.end()
        while i < len(text) and depth:
            depth += {'{': 1, '}': -1}.get(text[i], 0)
            i += 1
        body, base = text[m.end():i - 1], m.end()
        parts, d, start = [], 0, 0
        for j, c in enumerate(body + ','):
            if c in '<([{':
                d += 1
            elif c in '>)]}':
                d -= 1
            elif c == ',' and d == 0:
                parts.append((body[start:j], base + start))
                start = j + 1
        for p, off in parts:
            q = re.sub(r'#\[[^\]]*\]', '', p)
            fm = FIELD.match(q.strip())
            if not fm:
                continue
            fmode, fname, ftype = fm.group(1), fm.group(2), ' '.join(fm.group(3).split())
            if not (smode or fmode or ftype.startswith(('Ghost<', 'Tracked<'))):
                continue
            line = text.count('\n', 0, off + q.index(fname)) + 1
            yield line, f'{sname}.{fname}', bool(smode), ftype


def scan(root):
    for dirpath, _, files in sorted(os.walk(root)):
        for fn in sorted(files):
            if fn.endswith('.rs'):
                path = os.path.join(dirpath, fn)
                rel = os.path.relpath(path, root)
                for line, name, inner, ftype in fields_of(path):
                    yield rel, line, name, inner, ftype


def main():
    args = sys.argv[1:]
    roots = {c: MOUNTED.get(c, os.path.join(PORTS, c)) for c in CASES}
    for a, b in zip(args, args[1:]):
        if a == '--root':
            case, d = b.split('=', 1)
            roots[case] = d
    named = [b for a, b in zip(args, args[1:]) if a == '--case']
    errors, counts, rows = [], {}, []
    for case in named or [c for c in CASES if c not in MOUNTED]:
        root = roots[case]
        if not os.path.isdir(root):
            continue
        counts[case] = {k: 0 for k in KINDS}
        for rel, line, name, inner, ftype in scan(root):
            if inner:
                rows.append(f'{case}/{rel}:{line}  {name}  (part of a ghost value)')
                continue
            kind, why = TABLE.get((case, rel, name), (None, None))
            if kind is None:
                errors.append(f'{case}/{rel}:{line}: ghost field {name} has no kind (add it to TABLE in {__file__})')
                continue
            if case in STRICT and kind not in STRICT[case]:
                errors.append(f'{case}/{rel}:{line}: ghost field {name} is {kind}; {case} allows only '
                              f'{sorted(STRICT[case])} (read it from the replay)')
            counts[case][kind] += 1
            rows.append(f'{case}/{rel}:{line}  {name}  {kind}: {why}')
    if '--list' in args:
        print('\n'.join(rows))
    if '--report' in args:
        cols = [k for k in KINDS if any(counts[c][k] for c in counts)]
        print('| Case | ' + ' | '.join(cols) + ' | Total | Beside H and IO |')
        print('|---|' + '---|' * (len(cols) + 2))
        for c, ks in counts.items():
            tot = sum(ks.values())
            print(f'| {c} | ' + ' | '.join(str(ks[k]) for k in cols) + f' | {tot} | {tot - ks["H"] - ks["IO"]} |')
    if errors:
        print('\n'.join(errors))
        sys.exit(1)
    n = sum(sum(ks.values()) for ks in counts.values())
    print(f'ghost fields: {n} in {len(counts)} cases, every one with a kind')


if __name__ == '__main__':
    main()
