# Qdrant CSM: the host (QD5)

The host is Qdrant's consensus thread and what it calls: the Raft loop (`src/consensus.rs`), the raft-rs `Storage`
(`consensus_manager.rs`), and the driver of the consensus state machine (`consensus_manager/state_machine.rs`). QD5
proves that the cluster metadata Qdrant keeps on disk follows the model's run of the committed operations.

## 1. The split (2026-11-09)

- **The raft side** waits: the Ready loop against raft-rs's host contracts (C2), the snapshot clause (L1), and P3
  through the raft-rs theorem. The raft-rs B45 line (branch `raftrs-b45`, at M4) lifts the gate Qdrant's leader
  breaks: it sends before it persists. R1 lifts the static universe. Both change the shared raft-rs port.
- **QD5a, the driver of the state machine,** comes first. It needs from the raft side only that committed entries
  arrive in log order. That is the raft-rs theorem's output, taken here as the interface.

## 2. QD5a: the driver

`apply_with_state_machine(op)` is one committed operation:
1. Plan on the cached state (`prepare_state_machine`: reload the cache if it was invalidated; resynchronise the
   collections marked dirty).
2. Execute the plan's actions in storage, one by one (`apply_action`, the collection and persistent-state code).
3. On an action's failure, invalidate the cache and return the error. The entry is not applied: consensus stops on a
   service error, and the entry is applied again after a restart (L6).
4. Otherwise advance the cache by the actions (`finish_state_machine`) and return the plan's result.

**What is modelled.** Storage is a ghost `ClusterState`, the state `read_cluster_state` would return. The executor
contract C1 (category 1b, the collection and persistent-state code):
- an action that succeeds changes storage as `ClusterState::apply_action` does;
- an action that fails leaves storage where the actions before it left it (actions are atomic in storage:
  `Collection::new` saves the configuration last, `port-audit.md` §1);
- `read_cluster_state` returns storage.

The dirty collections are D1's (a partial snapshot recovery); the working assumption leaves them out of scope, so
`take_dirty_collections` returns none. The debug-build comparison (`validation::compare`) reads storage and changes
nothing the theorem needs.

**The theorem.**
- *Success.* With the cache equal to storage, in the first slice, under the premises: an operation applied with
  success advances storage and the cache by the model's step (QD3-3), and keeps them equal.
- *Failure and retry.* An action's failure leaves storage at a point of the plan's trajectory and the cache
  invalidated. The next attempt reloads the cache from storage and plans again. P1 (QD4-2) makes it reach the state
  the uncrashed plan reaches, or reject only there.
- *Repeated failures.* A retry can fail too. For this, P1 is restated on the trajectory: every prefix of a replay's
  plan lands on a point of the original plan's trajectory. The replay lemmas already have this shape: a prefix that
  changes nothing at the crash point, then the rest of the original plan.

**The lock.** The cache sits behind a mutex because discovery, in async code, can invalidate it. The consensus thread
is its only other user, and an invalidation only forces a reload from storage, which the theorem allows at any point.
The port models the lock as the consensus thread's exclusive access, with invalidations as an environment step that
sets `needs_reload` (a T-ledger entry).

**QD5a-1 (2026-11-09): done.** `src/ports/qdrant/host/` (port-audit.md, QD5a-1). What changed from the design above:

- *What is compared.* The cache's actions are proved against the model only through the view, so the cache and
  storage are compared on the part the theorem needs (`couple.rs`, `hview`). That part is the model's view, the
  aliases (an operation names its collection through them) and the peers with their metadata (the premise on the
  cancellation fix reads them). On that part, one action of the first slice is a function (`hstep`). Storage in C1 and
  the cache in `ClusterState::apply_action` both follow it, so the two agree after the same actions.
- *The failed action.* C1 says it took effect whole or not at all. Upstream's comment says an action "may have
  persisted only part of its work"; on what `read_cluster_state` returns, the contract claims that the part is the
  whole action or none of it. This is the trust C1 adds over `ClusterState::apply_action`.
- *The theorem* is the driver's postcondition, `applied_one` (`host/mod.rs`). Take an operation of the first slice, a
  state where the driver's invariant holds (`host_inv`: storage is in the slice; a cache not marked for reloading
  agrees with it and carries the node's context), storage satisfying P2's invariant, and the premises holding. Then
  the invariant holds again, and:
  - on success, storage took the model's step;
  - on failure, either the plan was rejected and storage is unchanged, or an action failed: the cache is marked for
    reloading, and storage stopped after some prefix of a plan that refines the step (`crashed`).
- *Contracts* (category): C1 (1b); the node's context is fixed (1b); D1, no dirty collection (3a).

Verified with the CSM and the replay test (Qdrant's 20 modules): Verus 0.2026.10.18, default rlimit, 197 verified
(184 before), 0 errors, 0 trigger notes. The port still builds as a plain crate (`make_portcheck.sh`).

**QD5a-2 (2026-11-09): the retry, done.** Any number of attempts that crash, then one that succeeds or whose plan is
rejected, leave storage where one successful attempt from the first state leaves it. Four steps:

1. *P1 on the trajectory* (`replay.rs`). Each replay lemma of QD4-2 now also states the replay's shape
   (`replay_shaped`): a prefix that changes nothing at the crash state, then the rest of the first plan. A crash
   during such a replay therefore leaves a state an earlier crash could have left: a point of the first plan's
   trajectory (`lemma_shaped_prefix`). That makes the argument an induction over attempts. A retry from any trajectory
   point is still in scope, and it is either accepted, reaching the goal, or rejected, with the goal already reached
   (`lemma_p1_retry`, one case per operation).
2. *P1 at the machine's `plan`* (`csm/mod.rs`). The seven operations' accepted-iff conditions and state-changing
   actions, stated on the slice's plan functions in QD4-2, are now stated on `ConsensusStateMachine::plan`
   (`p1_scope`, `p1_accepts`, `p1_acts`), with the aliases and peers kept (`p1_keeps`; a deletion may drop aliases,
   and P1 for it reads none).
3. *One attempt at the driver* (`retried_one`, a second postcondition of `apply_with_state_machine`). It holds from
   any state where the driver's invariant holds, so it covers a retry, where QD3's premises, which `applied_one` takes,
   need not hold. Success: storage took the plan's state-changing actions. Rejection: storage unchanged, cache not
   marked. Crash: cache marked, storage on the trajectory of the plan's state-changing actions, aliases and peers
   kept. `plan_operation` carries P1 from the cache to storage. The two agree on everything P1 reads
   (`lemma_p1_same_hview`; a creation's limit on the number of collections reads the names, equal when the views
   are, `lemma_view_names`).
4. *The retry* (`host/retry.rs`, `apply_until_done`, verified). Starting from the driver's invariant, with the
   operation in scope and P1's premises at the first state (P2's invariant, L9, E1b, E1c, E1), the function attempts
   the operation up to n times. If an attempt succeeds or its plan is rejected, storage's view is the goal. If every
   attempt crashed, storage is on the first plan's trajectory.

A negative control: `assert(false)` on the success-after-a-crash path and on the crash-after-a-crash path both fail,
so both paths are reachable under the preconditions.

Gate on 00606c1f (QD5a-1 and QD5a-2): green, rolling 8,955 verified, 0 errors, 0 trigger notes.

**QD5a-3 (2026-11-09): the operations the model does not see.** A run of committed operations also contains
operations outside the first slice whose plans are all local (`couple.rs`, `local_op`): the peers' metadata (each peer
reports its version), the cluster's metadata, the quota, aliases, payload indexes, named vectors, a collection's
configuration (an update with no replica change), and `Nop`. A third postcondition of `apply_with_state_machine`,
`stuttered_one`, covers them. From any state where the driver's invariant holds, whatever the outcome, the invariant
holds again and storage's view is unchanged. The cache stays coupled with storage through them, aliases and peer
metadata included (`hstep` tracks `UpdateAliases` and `SetPeerMetadata`).

The plans of these operations were trusted (`external_body`, "not yet verified"). Seven are now verified with no
ported line changed except `value.is_null()` (QT6) and `key.into()` (QT14): `plan_set_quota_config`,
`plan_update_peer_metadata`, `plan_update_cluster_metadata`, `plan_create_payload_index`, `plan_drop_payload_index`,
`plan_create_named_vector` and `plan_delete_named_vector`. `plan_update_collection` (verified already) states that a
configuration change alone plans only local actions. `plan_change_aliases` stays trusted. Its iterator chains build a
`BTreeMap` and a `BTreeSet`, which verified code cannot construct. It carries the clause that its plan is local: none
or one `UpdateAliases` (QT19).

Together, `applied_one`, `retried_one` and `stuttered_one` cover every committed operation except those that leave the
slice: shard keys, resharding, peers joining or leaving (R1), and a transfer the slice does not cover (resharding,
custom shard ids).

Verified: Qdrant's 21 modules, 219 verified (210 before), 0 errors, 0 trigger notes; the port builds as a plain crate. Gate on 8eda2fc8: green, rolling 8,964 verified, 0 errors, 0 trigger notes.

**QD5b (2026-11-09): P4, the responses (IOMatch, output).** `host/entry.rs` ports `apply_normal_entry`
(`consensus_manager.rs`): decode the committed entry, refuse a peer change outside a configuration entry, apply the
operation through the driver, and hand the result to the operation's waiting clients (`notify_operation`). The
notifier, a map of broadcast senders behind a lock, stays with the host. The results it is handed form the I/O record
`responses`, a port-owned ghost field: it is the side P4 compares with storage, so it is not computed from storage.
The theorem is `responded_one`, the postcondition of `apply_normal_entry`:
- an entry that does not decode, or that carries a peer change, answers no client and changes nothing in storage
  (consensus stops on the service error);
- otherwise the operation and its result are appended to `responses`, and:
  - a success means storage took the operation (`applied_one`, `retried_one`, `stuttered_one`), the result being the
    plan's;
  - an error that is not a service error means the plan rejected the operation and storage is unchanged. This needs
    one more clause of C1: the applier reports every failure as a service error (it wraps them, `action_applier.rs`);
  - a service error claims nothing: the entry is applied again after a restart. This is lead L6, by design: Qdrant's
    own test `state_machine_service_error_notifies_and_reloads_for_replay` expects it (`findings.md` L6).

A negative control: `assert(false)` after the notification, on the success path and on the rejection path, both fail.
Verified: Qdrant's 22 modules, 219 verified, 0 errors, 0 trigger notes (`apply_normal_entry` adds one; `StorageError`'s
derived `Clone`, which Verus counted, is now written out and trusted).

The run-level IOMatch, the i-th response against the i-th applied committed entry, needs the order in which entries
are applied. That comes from the raft side (`apply_entries`, the WAL, the raft-rs theorem), with LogRefines.

**Not in QD5a.** Configuration changes (`apply_conf_change_with_state_machine`, R1), the responses to clients
(`notify_operation`, P4 and L6), and the snapshot (L1, `apply_snapshot`).

## 3. QD5c: the raft side, on main's raft-rs (2026-11-09)

The user expects the B45 line not to reach main, and asked to build on main's raft-rs. That needs no B45: on main,
B45 and B30 are host-contract rows of the raft-rs gate (`raftrs/coupling.md` §5.3), and Qdrant's host is outside both
(its leader sends `Ready.messages` before persisting; `batch_append` is on). By D2 they become P3's premises: P3 holds
for a Qdrant whose host persists before it sends, with batching off. P1, P2, QD5a and QD5b do not depend on them.

**Scope** (each a row of the case's gate table):
- B45 and B30, as above (3b since 2026-11-10: they mask raft-rs's findings, counted in raft-rs's row; 3a before);
- a fixed peer set: R1 is not lifted. Main's raft-rs takes the initial configuration to be the universe, while
  Qdrant starts from one peer and adds the others by configuration changes (3a);
- no restart: main's raft-rs does not model one (its gated constructor checks a zero hard state). A service error
  ends the run there; the retry of QD5a-2 holds per node and is not composed (3a);
- no snapshot install (L1) and no configuration-change entry after the start (R1) (3a);
- L5: every peer has the same `NodeContext` except `peer_id` (an operator's configuration, 2).

**Steps.**
1. *QD5c-1, the node.* Port `apply_entries_impl` (`consensus_manager.rs`): the loop over the unapplied range, the WAL
   read trusted (C3: it returns the entry the store appended at that index), normal entries through
   `apply_normal_entry`. Each application of a committed operation that completes (a success, or a rejection by the
   plan) appends one segment to a ghost history, `applied`: the roadmap's §4 log. The node's theorem: StateMatch,
   storage's view is the model's run of the history; LogRefines, each segment is a model step (first slice, under
   its premises) or a stutter (rejection, local operation); IOMatch, the responses of QD5b match the segments.
   **QD5c-1a (2026-11-09): the history.** `ConsensusManager::log` holds the history and its starting view;
   `apply_normal_entry` appends one segment per decoded, non-peer entry, read by `reading` (a step for an operation of
   the first slice applied with success under its premises; a stutter for an operation the model does not see, or a
   rejection by the plan; unknown otherwise). It keeps `node_inv`: StateMatch while every segment has a reading (the
   driver's invariant, and storage's view is the model's `run` of the history), LogRefines (`log_refines`: each step
   after a known prefix is one the model takes), and IOMatch (responses and segments agree, operation and outcome,
   `reads`).

   **QD5c-1b (2026-11-10): the loop.** `host/entry.rs` ports `apply_entries` and `apply_entries_impl`
   (`consensus_manager.rs`); 61 of their 87 non-blank lines are kept verbatim (70.1%). The rest are locks (QT-H1),
   anyhow's `.context(..)` (QT-H10), and the diagnostics (`Instant`, `applied_log`, QT-H2). The apply queue
   (`consensus/entry_queue.rs`) is ported and verified (`host/entry_queue.rs`). The persistent state now exposes it,
   with the state file's writes trusted (C3). The WAL is opaque and read through a trusted `entry` (C3). The applied
   cluster state reads the persistent state's other fields only, so moving the queue's cursor changes no storage.
   `apply_entries`'s postcondition:
   - the WAL and the history's starting view are unchanged, and the history only grows (the step contract's growth);
   - with no configuration change in the queued range (R1), `node_inv` is kept;
   - if it returns `Ok(false)` (every queued entry applied), the history gained the queued entries' operations, in
     index order (`entry_ops`: a non-empty normal entry that decodes to an operation other than a peer change).

   Configuration changes stay trusted (`apply_conf_change_entry`, R1). Verified: Qdrant's 23 modules, 230 verified,
   0 errors, 0 trigger notes.
2. *QD5c-2, the bridge to raft-rs* (decided 2026-11-10: the premise route, first). On main, raft-rs's
   `Ready::take_committed_entries` / `LightReady::take_committed_entries` carry no contract tying the entries to the
   node's Raft log: the raft-rs port's apply-output IOMatch is open. The user chose to take the agreement as a premise
   first. **R-Agree** (category 2 since 2026-11-10, 3a before: a correct Raft and Ready loop meet it; the open output contract would discharge it): two peers' WALs hold the same entry at
   every raft index both queued for application. It rests on raft-rs's state machine safety, which the raft-rs model
   proves (`theorem_compose_safety`), and on Qdrant's `on_ready` order: a Ready's entries go to the WAL before its
   committed entries are queued (`handle_committed_entries`). Closing the gap is a later option: an output contract
   on the Ready's committed entries in the raft-rs port, composed through `theorem_compose_safety`.
   Original plan for this step: The entries `apply_entries` reads are the node's committed entries, in log order:
   `on_ready` appends each Ready's entries to the WAL before it hands the committed ones over
   (`handle_committed_entries` sets the unapplied range from them). Stated as the raft-rs gate's host-contract rows,
   each checked against Qdrant's `on_ready` in a table; B45 and B30 are the rows it breaks.
3. *QD5c-3, P3.* Work items (2026-11-10): local "function of its inputs" specifications for the trusted alias
   computations (`aliases_of`, `plan_change_aliases`, the empty map `plan_delete_collection` builds), never
   crate-wide (the QD5b gate failure); the next compared part as a function of the compared part, the context and the
   operation (`hnext`), proved for each completed application of an operation in P3's scope (P1's seven, the local
   ones); its run over `entry_ops`; the two-peer theorem from R-Agree and L5.

   **QD5c-3 (2026-11-10): done.** `agree.rs`, `host/p3.rs`.
   - *Determinism of a plan.* `p3_next(s, ctx, o)` is the compared part after a completed application of an
     operation in P3's scope (`p3_scope`: P1's seven in P1's scope, the local operations, and, since QD12-6a, the
     five resharding operations, since QD13-1 a move's start, finish and abort, and since QD13-3 the first slice's
     operations with moves registered (`w_scope`), from a state that satisfies P2 under the refinement's premises,
     whose step is the model's). For P1's operations it
     comes from P1's contract, plus a deletion's alias effect. For the local ones it is metadata set, aliases changed
     by `plan_change_aliases`'s result, or nothing. `ConsensusStateMachine::plan` states that a completed plan has
     this effect (`hsteps`). `lemma_p3_same_hview` shows that `p3_next` depends on the compared part only.
     `lemma_p3_ctx` shows that it does not depend on `peer_id` (L5; `NodeContext::collection_config` reads the
     defaults, WAL, optimizer, HNSW and payload settings, not `peer_id`, now stated through `ctx_shared`).
   - *The alias computations* got local specifications, none crate-wide:
     - `update_aliases` is stated (remove, then set);
     - `aliases_of` is stated (the aliases that name the collection);
     - `plan_change_aliases` is a function of the aliases, the collections' names and the operation (QT19);
     - the deletion's empty map uses vstd's `BTreeMap::default`;
     - `PeerMetadata` is `Structural`, so the metadata plan's comparison means equality.
   - *The driver and the loop.* `p3_one` is a fourth postcondition of `apply_with_state_machine`, carried by
     `apply_normal_entry`. `apply_entries` gains a clause: with no configuration change in range, every queued entry
     applied (`Ok(false)`), and every operation in scope where it is applied (`p3_scoped`), the node's storage ends at
     `p3_run` of the queued entries' operations from where it started.
   - *The theorem (until QD9; removed 2026-11-17, see §5: agreement is now `theorem_exec_qdrant`).* `theorem_p3` covered two peers that applied the same queued range from the same compared part,
     with contexts that differ in `peer_id` only (L5), and whose WALs agree on the range (R-Agree). Their runs are the
     same run: the same operations, the same scope, and the same compared part after them. With `apply_entries`'s
     clause, the two peers' storage agrees on the model's view, the aliases, and the peers with their metadata.
   - A negative control: `assert(false)` at the end of a scoped full pass, and after a scoped step, both fail.
   - Verified: Qdrant's 25 modules, 247 verified, 0 errors, 0 trigger notes.

   Original plan: By raft-rs's state machine safety (`theorem_compose_safety`), two peers' committed logs agree on
   their common prefix. Two peers that applied the same committed prefix, from the same initial state, with the same
   context except `peer_id`, agree on the compared part (`hview`). This rests on the plans' determinism:
   - for the operations P1 covers, acceptance and the state-changing actions are functions of `hview` and the
     context (QD5a-2);
   - local operations leave the view unchanged. Their alias and metadata updates are functions of `hview` and the
     operation (`plan_change_aliases` would carry this as a QT19 clause);
   - `peer_id` selects only actions outside the view (L5's lemma).

## 4. QD5d: the partial snapshot recovery, with grouping (2026-11-10, the user)

**Since QD10 (2026-11-17)** the grouping below is the common library's: the event log is read as a ticket history
(`ghost_log_tickets`, through `ghost_log_tickets_env`), the case's own `grp` / `group` / `log_legal` and their lemmas
are removed, and the specification's order is the order in which the actions began (a recovery between an
operation's writes comes after the operation). `roadmap.md` §11 has the account; what follows is the record of
QD5d as it was built.

**Why there is interleaving.** A committed operation is one spec action. The driver executes its plan as several
storage writes, one `apply_action` per action, each a short critical section (`consensus_state_machine/mod.rs`:
"Applying the first N actions reproduces state left by a crash after N writes"). A partial snapshot recovery (B) runs
on an API thread, outside consensus, in a critical section of its own. It can land between two of A's writes, both
on the steady path (`finish_state_machine`'s comment: "Partial snapshot recovery may have changed collection state
during execution") and while consensus is stopped after a failed write. So A's segment is open across B's.

**What B writes** (read 2026-11-10, distributed mode): the shard's data, the collection's `payload_index_schema`, the
partial-snapshot metadata, and, on a failed restore, the local "locally disabled" mark. None of these is in the
model, so B is a stutter there; the collection is marked dirty. Its follow-up, `activate_shard`, is a consensus
proposal: a separate committed operation.

**Plan** (S4: ghost log, grouping, three obligations).
1. `host/events.rs`. Events: `Act(action)` (a storage write of the consensus thread), `Env(PartialRecovery(c))`
   (B, a one-event closed segment), and `Close(seg)` (an operation completed). `group` moves the `Env` events ahead of
   the open consensus segment. Lemmas: grouping only reorders (multiset equality), GroupValid (replay unchanged),
   and LogLegal on the grouped log (each closed segment, from the state the preceding segments leave, satisfies its
   action).
2. The driver. The executor's contract gains the environment: B may have run at each lock boundary (C4, the
   environment's writes, recorded at the boundary where the consensus thread observes them). The driver records `Env`
   and `Act` events, and `apply_normal_entry` records `Close`. StateMatch holds after every write (open segments
   included). LogLegal is proved at each `Close`.
3. D1 lifted. The dirty set may be non-empty; `collection_state` and `resync_collections` get contracts, and the
   cache stays coupled.

**QD5d (2026-11-10): done.** `host/events.rs`, the driver, `apply_normal_entry`, `apply_entries`.
- *The log.* `ConsensusManager::events` (port-owned ghost) holds the node's events and the compared part where they
  start. After each executor call the driver records the environment's writes observed at that lock boundary (`Env`,
  from C4 `env_ops`) and the write if it took effect (`Act`). `apply_normal_entry` records `Close` when the operation
  completes (a success, or the plan's rejection). After a service error the segment stays open: the entry is applied
  again after a restart, and those writes belong to the same segment.
- *Grouping and its obligations* (`events.rs`).
  - `group` moves the environment's segments ahead of the open consensus segment.
  - It only reorders: `lemma_group_perm`, multiset equality.
  - The replay is unchanged: `lemma_group_valid`, GroupValid.
  - `log_legal` checks each closed segment of the grouped log, from the state the closed segments before it leave,
    against its action: a step of the model, or a stutter.
  - At a close, `lemma_segment_bounds` places the open segment's start at the state before the operation (the
    environment's writes, moved ahead, change nothing the model keeps) and its end at the state after it.
  - The operation's theorems (`applied_one`, `stuttered_one`, the rejection clause) then make the segment legal.
- *The node's invariant over the log* (`events_inv`) holds while the log reads as the model (`ev_ok`: every write in
  the slice, every closed operation with a reading). It is the driver's invariant plus the following:
  - StateMatch: storage's compared part is the log's replay, open segments included;
  - no open segment between entries;
  - LogLegal.

  `apply_normal_entry` keeps it for a completed application. `apply_entries` keeps it for a full pass with no
  configuration change in range.
- *D1 lifted.* The ToC's collections are part of the applied state (`applied`: `spec_collections`), and
  `collection_state` returns a collection's applied state (C1). `resync_collections` keeps a cache synchronized with the
  ToC's collections (`synced_with`). `prepare_state_machine` and `finish_state_machine` keep the cache coupled after
  resynchronizing the dirty collections, so `take_dirty_collections` may return any names.
- *Negative controls.* An `assert(false)` on the close path fails, and `env_ops(..).len() == 0` in the driver's loop
  fails too: both paths are reachable, and environment events can fall inside an open segment.
- Verified: Qdrant's 26 modules, 268 verified, 0 errors, 0 trigger notes.

## 5. QD9: the agreement log and the composition (2026-11-17)

The plan and its reasons are in `roadmap.md` §10. What stands in the code:

**The machine** (`host/agreement.rs`, `QM`). P3's comparison as a deterministic machine: its state is the compared
part (`hview`), its operations the committed operations, its constant the context every peer shares
(`ctx_shared`, L5), its step `agree::p3_next` and its scope `agree::p3_scope`, both read at any cluster state with
that compared part (`lemma_machine`: by `lemma_p3_same_hview` and `lemma_p3_ctx` the choice does not matter).

**The log** (`AgreeLog`). A `GLog` over the apply layer's spec with that machine; a receive record; the flag
`live`. `apply_normal_entry`, after the application and before the notification:
- if the coupling held, the log is live, the operation is in P3's scope at the storage before, and the
  application completed (a success, or the plan's rejection), it records one `Apply` segment (`al_apply`):
  the receipt of the entry at the peer's next index, the peer's new state, the certification (the spec's `Apply`
  from the segment's start state), the answer, the close;
- otherwise the flag falls, and nothing is recorded from there on.

**The coupling** (`agree_inv`), kept by `apply_normal_entry`, `apply_entries` and every function between:
- StateMatch, while live: the driver's invariant, and storage's compared part is the log's replay;
- IOMatch, the output half: the answers the log records are the first answers the notifier was handed, in order,
  with their operations; all of them while live;
- IOMatch, the input half: the receive record is the receipts the log names;
- what the handle guarantees (the log certified from its start state, well formed, closed).

`apply_entries` also states that a full pass that left the log live added the queued entries' operations to it,
in index order (`entry_ops`): what ties the entries the log names to the WAL the driver read.

**The send interface.** `notify_operation` requires `reply_recorded`: while live, the answer for the operation
at the index the notifier's record has reached is the log's last segment's send. SB-1's condition on the
model-level history stays beside it.

**The theorem** (`host/dist_bridge.rs`, `theorem_exec_qdrant`). Premises: the committed log keeps its contract
(`committed_ok`: its log certified as the spec's committed log, the per-call guarantees); every peer's run is
made of boundaries where `agree_inv` holds, from an empty log, each call extending the log and only lowering the
flag; P1 to P3. Conclusions: the logs form a behavior of the apply layer's spec, ending at the peers' logs
replayed, with the distributed invariant; a live peer's compared part is the machine's run over the first
operations of the committed sequence, as many as it applied; two live peers that applied the same number hold
the same compared part.

**Against QD5c-3.** `theorem_p3` compared two runs under R-Agree, a premise that two peers' WALs hold the same
entries on a range. Here that premise is the committed log as one node: every peer's entries are served by it,
so they agree by the spec's invariant, and what is trusted is that node's contract (Raft's state-machine safety
through L1 to L3) and P1 to P3. The L5 premise (contexts differ in `peer_id` only) is the configuration's one
shared constant: a peer's log is bound to `ctx_shared` of its context. `theorem_p3` and the two lemmas only it
used were removed on 2026-11-17 (the user asked); `p3_run` and the driver's QD5c-3 clauses stay (a node's
storage after a scoped full pass). `theorem_exec_qdrant` is the case's agreement theorem.

**Negative controls** (`scripts/qdrant/negative_controls.py`, each must fail): an answer handed out with no
segment recorded; a segment for an operation outside the scope; a segment for an application that did not
complete; an answer recorded that is not the one handed out; `assert(false)` at the end of the theorem.

**Left as it was.** The model-level history (`NodeLog`) and the event log are guarded resources of their own
shape, not `GLog`s: their legality is conditional (a history that reads `Unknown` claims nothing after it).
After a service error the agreement log is not live again in that incarnation: the retry after a restart is P1's
and the event log's (QD5a-2, QD5d), not this log's. (Since QD18 it is this log's too, for the first slice: §12.)

## 6. QD11: one log (2026-11-17)

Since QD11 the manager keeps one ghost log, `events`; the model-level history of §3 and the agreement log of §5
are readings of it (`events::hist`, `agreement::ard`), and the fields `log` and `agree` are gone. §3 to §5 are
the record of how each was built; where they name `ConsensusManager::log`, `NodeLog`, `AgreeLog`, `al_apply` in
the driver, the flag `live` or `reply_recorded`, read `roadmap.md` §12 for what stands now. The invariants keep
their names and meaning: `node_inv`, `events_inv`, `agree_inv`, with `io_inv` (the answers handed to the notifier
are the answers the log's closes name) stated once for all of them.


## 7. Resharding and its transfers in the host (QD12, 2026-11-18)

The host's statements are in the scope that admits resharding transfers ("moves", `couple.rs`: `gate_w`,
`act_view_w`, `op_view_w`, `premises_w`, `refines_w`). What that changes:

- **The invariant** (`host_inv`, `coupled`) and C1 hold with a resharding in progress and with moves registered.
- **`applied_one`** covers the five resharding operations and a move's start, finish and abort, under their
  premises (`rs_free`), and the first slice's operations with moves registered (since QD12-5d), under one more
  premise: a deactivated or removed replica takes part in no move, or in moves (and maybe an ordinary transfer), or (a
  deactivation that aborts the resharding first) only in moves of that resharding (`touch_free`; QD12-5e to 5h).
- **`retried_one`** (P1) covers the first slice's operations where no move is registered; its scope stays calm at
  every crash point. It does not cover resharding or moves.
- **`retried_w`** (P1 with moves registered, QD17-5; a postcondition of `apply_with_state_machine` beside
  `retried_one`) covers four kinds of operation at any state where the driver's invariant holds, under the
  operation's premise on its collection (`wide.rs`, `w_scope`): the five resharding operations and a move's start,
  finish and abort, a replica-state change, and one replica removal with no
  configuration change. It is stated on crash points, not on action sequences: every state a crash can leave is
  one from which the replay is fine (`w_at`: the premise holds there; a replay that is accepted leads to the goal;
  one that is rejected is at the goal). `apply_until_done_w` (`host/retry.rs`) is the retry for it: any number of
  crashed attempts, then one that succeeds or is rejected, end where one successful attempt from the first state
  ends. The premises are those of `roadmap.md` §17: for a resharding's abort and a move's abort the key's fit; for
  a move, a shard under one key and L9's premise; for a deactivation and a removal, no ordinary transfer in the
  collection, the replica in at most one move (a deactivation of a replica in a resharding state aborts the
  resharding instead), not on the shard a scale-up fills where a move is aborted, and the cancellation fix where a
  move names the replica. The start of an ordinary transfer needs no clause here: under the first premise it is in
  the first slice (no move, no resharding), where `retried_one` covers it.
- **Agreement** (`p3_one`, the run theorems) covers the first slice's operations where no move is registered, the
  local operations, the five resharding operations, since QD13-1 a move's start, finish and abort, and since QD13-3
  the first slice's operations at a state where a move is registered or a resharding is in progress, but a
  deactivation of a replica that takes part in a move not of the resharding it aborts (`dead_plain`).

## 8. The I/O boundary on the library's records (QD14, A24 step 1, 2026-11-21)

The statements about the apply layer's messages (P4, IOMatch at the steps, the run model's network premise) are over
the node's log and its I/O records. What connects the records to what really crosses is the I/O wrapper
(`theory/contract-framework.md` §8.5): the function a message crosses in, whose contract says the record gains
exactly what crossed. This section moves Qdrant onto the library's form (`protocol/ghost_log_io.rs`: `IoRec`,
`sent_gains` / `recvd_gains` / `sent_same` / `recvd_same`, `scripts/io_boundary_lint.py`, the checker's
`strict_io`), after raft-rs (step 0), smoltcp and quinn.

### 8.1 Before (read from the code at `4a6f53fe`)

- **Out.** `apply_normal_entry` hands the result of every decoded operation that is not a peer change to its
  waiting clients through `notify_operation`. `notify_operation` is trusted (`external_body`, body
  `unimplemented!`: the notifier, a map of broadcast senders behind a lock, stays with the host). Its contract is
  the send rule (the log's last record is this application's close, with this operation and result) and an
  assumed equation: `responses` (a `GHist`) gains `(operation, result)`. `responses` is a `pub` field.
- **In.** `apply_entries` reads the committed entries the consensus thread stored in the WAL, in the apply queue's
  range, and hands each non-empty normal entry to `apply_normal_entry` (a configuration change goes elsewhere, and
  is outside the scope: R1). There is no receive record. The entries that do not decode, and peer changes, stop
  consensus with a service error and record nothing.
- **IOMatch at the steps.** `apply_normal_entry`: `responded_one` (the responses gain `(o, r)`, or are unchanged
  for an entry with no operation or a peer change). `apply_entries`: the history and the agreement log gain the
  range's operations (`entry_ops`). The checker's columns name `reads` (in `node_inv`) and `entry_ops` /
  `spec_entry_op`.
- **IOMatch over a lifetime.** `io_inv`: `responses == resps(history())`, inside `node_inv`.
- **The run model** (`dist_bridge.rs`): `sent` is the responses as far as the agreement log records them
  (`replies_sent`); `recvd` is read off the agreement log (`recv_rec(aread().log)`), tied to the WAL by
  `apply_entries`'s clause.

### 8.2 Decisions

**The send record: `responses`, an `IoRec<(ConsensusOperations, StorageResult<bool>)>`.** The element stays what
the notifier is handed: the operation, whose clients wait for it, and the result.

**The send wrapper: `notify_operation`, verified.** Its body becomes a call of a new trusted function
`host_notify(operation, result)` (`external_body`, no contract: it forwards to the host's notifier, which reaches no
ghost state), followed by the crossing. Its precondition (the send rule) is kept; its postcondition
`sent_gains(old responses, responses, seq![(operation, result)])` is proved instead of assumed. What stays trusted
is a forwarding call (§8.5's T). The function's exec text changes in port scaffolding only (the body was a
stand-in); `port-audit.md` records it. Its visibility stays (`pub`, QT-H5): a host that calls it outside the
driver, right after a close, would answer twice; that is a host contract, listed in §8.5 below.

**The receive record: `recvd`, an `IoRec<QIo>`, `QIo { entry: RaftEntry, msg: Option<QMsg> }`.** `entry` is what
crossed: the committed entry handed to the operation applier. `msg` is the apply layer's message the peer read it
as: `Some(Entry { to: me, idx: j, o })` when its agreement log took it as its `j`-th operation, `None` when it did
not (no operation, a peer change, a service error, outside P3's scope, or the reading already stopped). As with
smoltcp's segment, the reading is fixed only when the entry is applied (it depends on the outcome), and the run
model's messages are the spec's, so it is kept with the entry.

**The receive wrapper: `apply_normal_entry`, at its three returns.** It is where an entry reaches the operation
applier. It crosses at its returns because the reading depends on the result. The decode failure's
`operation_of_entry(entry)?` is spelled out as a `match`, so that the crossing can come before its return
(`port-audit.md`, T3). Empty entries (Raft's no-ops) and configuration changes, which `apply_entries` reads from the
same WAL, are consumed by the consensus layer and are no message of the apply layer's spec; they do not cross here.

**Every step, both directions** (strict):

| Step | sent | recvd |
|---|---|---|
| `apply_normal_entry` | `sent_gains(.., seq![(o, r)])` for a decoded operation that is not a peer change; `sent_same` otherwise | `recvd_gains(.., seq![QIo { entry, msg }])` |
| `apply_entries` | `sent_gains(.., the answers to the operations it applied)` | `recvd_gains(.., the entries it handed to `apply_normal_entry`, with their readings)` |

**The invariants.** `io_inv` stays as it is, inside `node_inv` (it was already an equation of the record with the
history). A new `rx_inv`: the receive record's readings, in order and without the `None`s, are the agreement log's
receipts (`rx_msgs(recvd) == recv_rec(aread().log)`). Both entry points keep it (`old.rx_inv() ==> final.rx_inv()`,
the implication form of the others). It is P3's side, beside `agree_inv`, not inside `node_inv`.

**The run model.** `p_run`'s `recvd` is read off the record (`rx_msgs`), as `sent` already is (`replies_sent`).
`p_bound` gains `rx_inv`. With it the two definitions agree at every boundary, so `node_ok`'s proof changes only in
where it reads the receipts. `theorem_exec_qdrant`'s text is unchanged; its `net_ok` premise is over what crossed.

**The checker and the lints.** `step_contracts.py`: Qdrant's row in `strict_io`, both steps in `emit` and `take`.
`io_boundary_lint.py`: wrappers `notify_operation` (send) and `apply_normal_entry` (receive), no constructor (the
host builds the manager: a host contract that both records start empty, which the run model's first boundary
states), fields `ConsensusManager.responses` and `.recvd`; Qdrant leaves `PENDING`. `ghost_fields_lint.py`: `recvd`
(IO).

**Negative controls** (`scripts/qdrant/negative_controls.py`, new `qd14-*`): the crossing in `notify_operation`
removed; `apply_normal_entry` with `sent_same` for `sent_gains`; with `recvd_same` for `recvd_gains`; `rx_inv`
weakened so that a reading is dropped; a crossing outside the wrappers (the lint must report it).

### 8.3 Plan

1. Send: `responses` as an `IoRec`, `host_notify` and the verified `notify_operation`, the steps' send statements.
2. Receive: `recvd`, `QIo`, the crossings in `apply_normal_entry`, `apply_entries`' loop invariant.
3. `rx_inv`, the run model on the records, the checker and the lints.
4. Docs (this section as built, contract-framework §8.5) and the controls.

### 8.4 As built (QD14-1 to QD14-3)

**The records.** `ConsensusManager::responses` (`IoRec<(ConsensusOperations, StorageResult<bool>)>`, was a `GHist`)
and `ConsensusManager::recvd` (`IoRec<QIo>`, new). The host builds the manager, so no constructor of the port makes a
record; the run model's first boundary has both empty as far as it reads them (`io_inv` over an empty history,
`rx_inv` over an empty agreement log).

**The host contract on the notifier, before and after.** Before, `notify_operation` was the trusted function, and
its contract assumed the equation `responses' == responses.push((operation, result))` with the frames. After, it is
verified, and the trusted part is `host_notify(operation, result)`: no contract, no ghost state, a forwarding call.

**The wrappers.**
- `notify_operation` (send):

  ```
  requires <the log's last record is this application's close, with this operation and this result>
  ensures  sent_gains(old(self).responses@@, final(self).responses@@, seq![(*operation, result)]), <frames>
  body     host_notify(operation, result); proof { self.responses.cross(seq![(*operation, result)]) }
  ```

- `apply_normal_entry` (receive), at its three returns:

  ```
  ensures recvd_gains(old(self).recvd@@, final(self).recvd@@, seq![QIo { entry: *entry, msg: rx_reading(*old(self), *final(self)) }])
  ```

  `rx_reading` is the agreement log's new operation as the apply layer's `Entry` message, if it took one. The decode
  failure's `?` is spelled out (port-audit QT-H8 (QD14)).

**Every step, both directions** (`step_contracts.py`, strict):

| Step | sent | recvd |
|---|---|---|
| `apply_normal_entry` | `sent_gains(.., seq![(o, r)])`, or `sent_same` for an entry with no operation or a peer change | `recvd_gains(.., seq![QIo { entry, rx_reading }])` |
| `apply_entries` | with no configuration change in range: `sent_gains(.., answers_since(old history, new history))` | with no configuration change in range: `recvd_gains(.., the record's new part)`; after a full pass that part's entries are `wal_handed(wal, first, last + 1)` (the range's non-empty normal entries) |

**The invariants.** `io_inv` (inside `node_inv`) is unchanged. `rx_inv`: `rx_msgs(recvd) == op_entries(me,
aread().node.ops)`; both steps keep it unconditionally (`lemma_rx_push`; the trusted configuration change keeps the
node's log and the receive record).

**The run model.** `p_run`'s `recvd` is `rx_msgs(recvd)`; `p_bound` gains `rx_inv`; `lemma_rx_recv` (from
`aread_cert`) makes it the agreement log's receipts at every boundary, so `lemma_p_node_ok` reads them as before.
`theorem_exec_qdrant`'s text is unchanged.

**Changed from §8.2, or found on the way.**
- *`apply_entries`' I/O statements hold with no configuration change in range.* `apply_conf_change_entry` is
  trusted and outside the scope (R1). Its contract now keeps `recvd` (a configuration change is the consensus
  layer's, no message of the apply layer), but it says nothing of `responses`: upstream's configuration change
  answers an `AddPeer`'s submitter itself (`on_consensus_op_apply.remove(..).send(Ok(true))` in
  `consensus_manager.rs`), not through `notify_operation`. That is a path past the send wrapper, outside the scope;
  in scope the statements hold.
- *A record that kept its start gained what follows it* (`lemma_prefix_gains`, a broadcast lemma): without it the
  growth clause failed at `apply_entries_impl`'s returns, where only the prefix was known.

**What stays trusted, and the host contracts.**
- `host_notify`: forwards to the host's notifier (no contract).
- The host calls `notify_operation` only as the driver does. It is `pub` (QT-H5); called again right after a close,
  its precondition still holds and the answer would be given twice.
- The host builds the manager with `responses` matching its history and `recvd` matching its agreement log, as the
  run model's first boundary states (`p_bound`).
- The configuration change's own answer (above), outside R1's scope.

**Controls** (`scripts/qdrant/negative_controls.py qd14-*`, on `16d56c49`, 27 minutes):

| Control | Result |
|---|---|
| `qd14-nocross`: `notify_operation` does not cross | 15/1: its two send postconditions fail |
| `qd14-sentsame`: `apply_normal_entry` states `sent_same` where it answers | 5/1: that postcondition fails (and the body goes over its rlimit) |
| `qd14-recvdsame`: `apply_normal_entry` states `recvd_same` | 4/2: that postcondition fails, and `apply_entries_impl`'s assertion on the record's entries |
| `qd14-rxdrop`: `rx_reading` always `None` | 5/1: `apply_normal_entry` goes over its rlimit (the weaker kind of rejection: the solver gives up rather than reports the clause) |
| `qd14-lint`: a crossing in `apply_entries_impl` | it verifies; `io_boundary_lint.py` reports it (exit 1) |

**Gates.** QD14-1 (`da69a7b3`): green, 10,418/0, 0 notes. After main (`269e33b6`, raft-rs's StateMatch format) was
merged in, the merged tree (`60b3ce8b`): green, 10,423/0, 0 notes, about 29 minutes; logs
`~/gate-logs/merge-qdrant-io-60b3ce8b`.

## 9. StateMatch in the one format (2026-11-22)

The format is `theory/contract-framework.md` §8.4. Qdrant was already in its shape, except for the marks. Both of
its StateMatch equations compare a view of storage with a replay, and every field of both views is read off
storage:
- `node_inv` (QD11, the model level): `known(history) ==> host_inv && view(storage) == run(view0, history)`. `view`
  gives `CState`'s two fields; each collection reads through `coll_view` (six fields).
- `events_inv` (QD5d, the node's event log): `ev_ok(ev) ==> host_inv && hview(storage) == ereplay(h0, ev) && ..`.
  `hview` is a tuple: the model's view, the aliases, the peers' addresses, the peers' metadata.

So there is no tie: the model and the host keep no state the code does not. What changed (form only):
- *Marks.* `view`, `coll_view` and `hview` give one field or part per line, each `// [code]`.
- *`replay_fields_inv(s, r)`* (`couple.rs`, beside `view`) is `true`, with the reason in its doc comment, and both
  invariants state it after their equation (rule 6: the node invariant reaches the ties only through it).
- *`host_inv` is the code's own invariant* (`code_inv` in the other cases): the first slice's gate on storage, and
  the cache coupled with storage. Its name is kept: the host's theorems name it.
- *The condition.* Both equations hold under a condition (`known(history)`, `ev_ok(ev)`): while every segment has a
  reading. This is quinn's extension (§8.4, "a condition on the equation").
- *The lint* (`scripts/statematch_lint.py`) has three rows: `qdrant` (`CState`), `qdrant-coll` (`Coll`, a nested
  record with no tie) and `qdrant-host` (`HView`, a tuple: the lint reads its parts in order, by the names the row
  gives). It rejects the four mutants tried on it: a mark removed (`hview`'s metadata, `coll_view`'s `auto`), a
  clause added to `replay_fields_inv`, a field reading the node's event log.

The field tables, generated (`python3 scripts/statematch_lint.py qdrant qdrant-coll qdrant-host --table`):

| `CState` field | Source | View reads | Tie | Clauses, when, relation |
|---|---|---|---|---|
| `collections` | code | `collections_view(s.collections@)` | | |
| `peers` | code | `s.peer_address_by_id@.dom()` | | |

| `Coll` field | Source | View reads | Tie | Clauses, when, relation |
|---|---|---|---|---|
| `shards` | code | `shards_view(st.shards@)` | | |
| `transfers` | code | `transfers_view(st.transfers@)` | | |
| `keys` | code | `keys_view(st.shards_key_mapping.shard_key_to_shard_ids@)` | | |
| `resharding` | code | `opt_reshard_view(st.resharding)` | | |
| `auto` | code | `auto(st)` | | |
| `moves` | code | `moves_view(st.transfers@)` | | |

| `HView` part | Source | View reads | Tie | Clauses, when, relation |
|---|---|---|---|---|
| `model` | code | `view(s)` | | |
| `aliases` | code | `s.aliases.0@` | | |
| `addresses` | code | `s.peer_address_by_id@` | | |
| `metadata` | code | `s.peer_metadata_by_id@` | | |

Verified: the Qdrant modules, 404 verified, 0 errors, as before (7 min 31 s against 7 min 20 s). No proof changed:
`replay_fields_inv` is `true`, and the marks and line breaks change no term.

Negative controls (each mutant, all Qdrant modules verified). With no ties, the controls are a code field of each of
the three views read wrong, and the code's own invariant weakened:

| Mutant | Result | Where it fails |
|---|---|---|
| `view`'s `peers` read as the empty set | 3 errors | `csm/state/plan.rs` (`plan_set_shard_replica_state`, `plan_start_transfer`) |
| `coll_view`'s `auto` negated | 3 errors | `couple.rs` (`lemma_new_coll`), `csm/state/plan.rs` |
| `hview`'s metadata read as the empty map | 5 errors | `replay.rs`, `couple.rs` (`lemma_same_hview`), `host/mod.rs` |
| `host_inv`'s cache coupling replaced by `true` | 2 errors | `host/state_machine.rs` |

**Gate (2026-11-22).** On `7a6bc4e7`, clean and pushed (`main` `c9981aab` is in it): format, lint, test, rolling,
mako, drift all pass; rolling 10,446 verified, 0 errors (as on `main`); 0 trigger notes. Logs in
`~/gate-logs/qdrant-statematch-7a6bc4e7`. Not merged into `main`.

## 10. IOMatch at the step, against the log, in the library's words (§8.6 of the contract framework, 2026-11-23)

The two steps (`apply_entries`, `apply_normal_entry`) stated half 1 (what each record gained) since QD14. Half 2 was
an equation for the send record at `apply_entries` only (`sent_gains(.., answers_since(h0, h1))`); for the receive
record it was in `rx_inv`, the lifetime form. Both steps now state half 2 in the library's forms.

**As built.**
- *Send, equal.* `resp_id()`: an answer of the send record is read against the history as itself. Both steps state
  `sent_equal(responses0, responses1, resp_id(), answers_since(history0, history1))`: the record's gain is the
  history's new answers, in order. At `apply_entries` under `no_conf_changes` (R1), as the gain itself is; at
  `apply_normal_entry` unconditionally (an entry with no operation and a peer change answer nothing and record
  nothing: `lemma_quiet_answer`; any other operation's answer is its segment's: `lemma_one_answer`).
- *Receive, among, and the case's equation beside it.* `rx_reads()`: an entry of the agreement log reads a record
  entry whose reading it is. `rx_step(r0, r1, me, ops0, ops1)` is `recvd_among(r0, r1, |ops0|, op_entries(me, ops1),
  rx_reads())` (every entry the agreement log gained reads an entry the record gained) and the case's own
  `rx_msgs(gain(r0, r1)) == op_entries(me, ops1).skip(|ops0|)` (the readings gained are exactly those entries, in
  order). Both steps state it under `rx_inv` before the step (and R1 at `apply_entries`); `lemma_rx_step` derives it
  from `rx_inv` before and after and the record's gain.
- *Where the proofs sit.* `apply_entries` has one exit: a proof block before it. `apply_normal_entry` has three: one
  lemma call for each half at each. `apply_entries_impl` (private) states nothing new.
- *The check.* `scripts/locality/step_contracts.py`: Qdrant is `log_io`; both steps read `=log` (send) and `in log`
  (receive).

**What the library's forms say and do not say here.**
- `recvd_equal` does not fit: its reading is one value per record entry (`map_values`), and an entry of Qdrant's
  receive record may have no reading (`QIo.msg` is `None` for an entry with no operation, a peer change, or a
  reading that is not alive). The equation that holds is over the readings with the `None`s dropped (`rx_msgs`).
  So the receive half is stated as `recvd_among`, which is weaker, with the equation kept beside it in the case's
  words. An "equal" form whose reading is partial (`spec_fn(M) -> Option<W>`, the gain's `Some`s in order) would
  say it in the library; raft-rs's or Kademlia's readings may want the same.
- `sent_equal` fits. As at smoltcp, its `new` is named by the case (`answers_since` of the two histories).
- A first try with the derivations as broadcast lemmas (triggered on the step's own `sent_gains` / `recvd_gains`
  terms) did not fire at every exit of the two large functions and ran `apply_normal_entry` out of its limit;
  explicit calls at the exits verify at the default limit.

**Controls** (`scripts/qdrant/negative_controls_step.py`, each rejected): `rx_step` without `recvd_among` (`qd8-def`:
the step check reports both steps), `apply_normal_entry` without its send statement (`qd8-step`), the readings
gained equal to the whole agreement log (`qd8-order`), `recvd_among` from the start of the log (`qd8-range`).

No executable line changed. Verified at the default rlimit: `host`, `host::agreement`, `host::entry` 90, 0 errors,
no trigger notes.

**Gate.** Green on `7fd39d30` (from `origin/iomatch-step` `84ca86d4`), six jobs: 10,600 verified, 0 errors, 0 trigger
notes; step contracts no new gap. Logs: `~/gate-logs/qdrant-iostep-7fd39d30`.

## 11. QD15: the channels other than the entries and the answers (2026-11-29, the user; raft-rs A26's kinds, `theory/contract-framework.md` §8.8)

What crosses the manager's boundary besides a committed entry coming in and an answer going out: its storage, the
queries, and its fields. The survey of 2026-11-28 found the writes already events of the node's log (`Event::Act`
after each `apply_action`, with `events_inv`), and the public surface open. No executable line changed.

**No direct access.** `ConsensusManager`'s seven fields (`persistent`, `toc`, `state_machine`, `wal`, and the ghost
`responses`, `recvd`, `events`) were `pub` (QT-H5, for the specifications). They are `pub(crate)` now: a host in
another crate reaches the manager through its entry points only. The public functions' contracts read the fields
through seven accessors (`persistent_s()`, ..., `events_s()`: `pub open(crate) spec fn`, so the crate's proofs see
through them and nothing outside does), and the open specification functions that read a field are `open(crate)`.
`apply_with_state_machine`, `invalidate_state_machine` and `notify_operation` are `pub(crate)` again (upstream:
`pub(super)`). Verus enforces the rule: a public contract that reads a field directly is rejected ("field expression
for an opaque datatype"). What this does not cover: code inside the crate (the port is a module of it), and the other
structs whose fields stay `pub` (`CachedStateMachine`, `Persistent`, `ClusterState`), which are reached through the
manager's fields only.

**Queries.** `ConsensusStateMachine::state()` and `context()` state their result (`spec_state()`, `spec_context()`),
the state the coupling reads (`couple::view`). With the manager's invariants that state is the replay's: `host_inv`
couples the cache to storage when no reload is pending, and `events_inv` says storage reads as the replay of the
node's log.

**Excluded, with the reason.**
- The reload (`read_cluster_state`, trusted, C1) and the dirty names: a refresh of the cache from storage; the theorem
  allows a reload at any point, and StateMatch covers the result. No event.
- The apply cursor (`entry_applied`, `save`, C3): not model state; a re-applied entry is the retry premise's (P1).
- Start, restart and snapshot installation: not in the port (`port-audit.md`, scope 3a).
- `apply_entries`' "stop consensus" result: it comes from the configuration-change path, out of scope (R1).
- Proposals: not in the port; an operation enters as a committed entry.
- `validation::compare`: trusted and unconstrained (QT-H6).

**Verified.** The 33 Qdrant modules: 410 verified, 0 errors. Controls: `context()` claiming the opposite of its result
is rejected; an entry's contract reading `wal` directly is rejected by the type check. The three existing controls
that patch a contract's text (`qd14-sentsame`, `qd14-recvdsame`, `qd8-step`) follow the accessor form.

**Gate.** Green on `b356338a`, six jobs: 10,626 verified, 0 errors, 0 trigger notes; the audit surfaces match; step
contracts no new gap; harness 671 lines identical; tests 2,733/0; Mako and drift pass. `qd14-sentsame` and
`qd14-recvdsame` re-run in their new form: rejected as before. Logs: `~/gate-logs/qdrant-channels-b356338a`.

## 12. QD18: the run driven by the entry point, with replays; P2 and P4 in the theorem (2026-12-14, the user)

The record is `roadmap.md` §18. What changed in the host, by file:

**`protocol/Qdrant/dist_log.rs`.** The reading `aread` has a third outcome for an application: besides taking it
as an `Apply` segment and stopping, it can wait (`ARead::pend`, `takes`, `waits`). A failed application of an
operation that may be attempted again (`Retry::retriable`) leaves the node and the log as they are and the reading
waiting for that operation; the attempt that completes is the operation's one segment. `comp` (the applications
that completed) replaces "the first applications" in `lemma_aread_first`; `lemma_aread_run` says the reading's
state is the machine's run over the operations it applied.

**`host/agreement.rs`.** `QM` is `Retry`: P1's scope and premises at the first state, not a deletion, not a local
operation. `agree_inv` is `agree_core` (opaque) of the reading, the shared context, the log's start, the driver's
invariant and storage: StateMatch as before while the reading waits for nothing, `retry_pt` while it waits, and
P2's clause (`m_pre`, `m_scoped`). `lemma_retry_step` (P1 at the reading), `lemma_p2_direct`, `lemma_p2_first`,
and `lemma_agree_step`, which `apply_normal_entry` calls once where it had its own case analysis. `cans`: the
answers that are not service errors; `lemma_ard_first` is stated on them.

**`host/state_machine.rs`.** `apply_with_state_machine` ensures two more facts: `p2_one` (for an operation P1
covers that the model reads as a step under its premises, the plan's state-changing actions lead to a state that
satisfies P2's invariant; one line in the loop's invariant and two lemma calls where the plan is returned) and
"an error that is not a service error leaves the cache unmarked" (the plan's rejection). No executable line
changed.

**`host/entry.rs`.** `apply_normal_entry`'s last agreement clause now says the reading gains the operation when
the application completed (a failed attempt leaves it waiting). `apply_entries` ensures its step contract as one
predicate, `applied_entries` (with `entries_pre`: D8 and R1), and keeps `io_inv` on its own (`lemma_io_kept`;
until QD18 only inside `node_inv`). One ghost line (`let ghost m1 = *self;`) and two proof blocks; no executable
line changed. `apply_entries_impl` (the `rlimit(60)` loop) is untouched.

**`host/dist_bridge.rs`.** `replies_sent` reads the answers that are not service errors. `p_init`, `restarted`,
`hosted`, `p_step`, `p_driven` describe a driven run; `lemma_p_driven` derives the boundaries (`p_run_ok`, the
old premise). `theorem_exec_qdrant` takes `q_exec_pre` with `p_driven` and concludes the refinement, P3 for
settled peers at the end and at every point, P1 (`retry_pt` while a peer waits), P2 and P4.

**The restart, as the driver sees one.** Qdrant stops consensus on a service error and applies the entry again
after the process restarts, from a cache rebuilt from storage. In the port `apply_entries` marks the cache for
reloading before it returns the error; the next call rebuilds it (`prepare_state_machine`), reads the same entry
(the apply queue's cursor did not move) and attempts it again. A `restarted` step between the two changes nothing
the argument reads: it keeps storage, the WAL and the queue and loses only the cache.
