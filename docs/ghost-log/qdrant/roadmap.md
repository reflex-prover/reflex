# Qdrant `ConsensusStateMachine`: roadmap

Case 10 of the OSDI '27 table (`../case-studies/selection.md` §0.1; survey: `../case-studies/survey/round8/
data-systems.md` §1 row 1 and §2.1). Written 2026-11-08 as the plan, before any port work. One numbering line for
the case: QD0–QD8.

## 0. What the case is

Qdrant is a vector database: collections of points (a vector and a JSON payload), split into shards, each shard
replicated on several peers. Point writes go to the replicas directly. **Cluster metadata goes through Raft**
(tikv/raft-rs): collections and their configuration, payload indexes, shard placement, replica states, shard
transfers, resharding, shard keys, aliases and peers.

On `dev` since 2026-10-23 (#11254), every committed metadata operation is applied through the
`ConsensusStateMachine` (CSM):
- `plan` evaluates the operation against a cached `ClusterState` without changing it, and returns ordered
  `Action`s and the response;
- storage executes the actions in order (`toc/action_applier.rs`, `block_on` into the async runtime);
- `ClusterState::apply_action` advances the cache. It "cannot fail".

The module states its own crash rule (`consensus_state_machine/mod.rs:1-19`):
- applying the first N actions reproduces the state a crash after N writes leaves;
- a partially applied operation is never rejected;
- only missing, idempotent actions are emitted, and the action that records the operation as applied comes
  last.

No release ships the CSM yet (v1.20.0 predates it), so findings are against `dev`.

## 1. Pins

| What | Pin | Note |
|---|---|---|
| qdrant | `dev` `0dc965af` (2026-11-03) | `dev` is at `ca7faee3` (2026-11-07). Since the pin, one commit touched the case's files: #11394, a host retry interval for peer metadata. The pin stays; re-check at QD8 |
| raft-rs (Qdrant's) | `aafb07c7` (2026-03-18) | an ancestor of our port's pin `ad13f3d9` (2026-05-13). The two commits between them change no protocol logic: `53cf7a5` (rand 0.9 API names, election timeout) and `ad13f3d` (shrinking the unstable entry buffer's capacity) |

## 2. Layers and scope

The end property, "every peer reaches the same `ClusterState`", needs four layers.

| Layer | What | Lines (pin) | Status |
|---|---|---|---|
| L1 Raft | our Raft spec and its safety proof, the lift theorem | — | reuse |
| L2 raft-rs | the raft-rs port refines the Raft spec (A0–A19) | — | reuse at `ad13f3d9`; the two-commit delta is argued, or Qdrant's dependency moves to our pin in the fork |
| L3 the raft host | `src/consensus.rs` (the loop: tick, step, Ready, persist, send, apply), `consensus_manager.rs` (`Storage`, `apply_entries`, snapshots), `consensus/persistent.rs`, `consensus/consensus_wal.rs` | 1,748 + 2,437 + 558 + 714 with tests (round 8: 1,123 + 1,047 code lines for the first two) | new: discharge raft-rs's host contracts |
| L4 the CSM | `consensus_state_machine/{mod, action, state/{mod, plan, apply}}.rs`, plus the glue `consensus_manager/state_machine.rs` | 3,359 with comments (round 8: 2,640 code lines); glue 341 | new: spec, port, proofs |

Qdrant uses raft-rs's synchronous `Ready` interface: `tick`, `step`, `propose`, `propose_conf_change`,
`has_ready`/`ready`, `advance`, `advance_apply`, `apply_conf_change`, `report_snapshot` and `status`. All but the two
conf-change wrappers carry the A19 step contract. The wrappers sit outside `verus!` in our port; they only encode the
change and call the verified `Raft::step` and `Raft::apply_conf_change`.

**Out of scope.** The data plane: point writes, search, the shard transfer drivers' data copying, and collection
snapshots' data. The storage executor's effects outside `ClusterState` are out too. The executor itself is a contract
(§4, C1): "executing an action changes the stored collection state as `ClusterState::apply_action` changes the
cache". Qdrant's own validation module (`consensus_manager/validation`) compares exactly this, on every entry in debug
builds and on 1% of entries in release builds.

## 3. Spec (new) and properties

**The spec** (`src/protocol/Qdrant/`) is an abstract cluster-metadata model, written by us. Its state is
`ClusterState` abstracted:
- collections, each with a configuration (abstracted to the fields plans read), shards, replicas with their
  `ReplicaState` (11 states), transfers, resharding state, the shard-key mapping and the payload index schema;
- aliases, peers and their addresses, peer and cluster metadata, the quota configuration.

One spec step is one committed operation: plan and all its actions at once, or a rejection.

| # | Property |
|---|---|
| P1 | **Replay safety** (the module's rules). For every operation and every k: apply the first k actions of its plan, then plan the operation again. The new plan is accepted, and applying it reaches the state the whole first plan reaches. A fully applied operation may be rejected; a partially applied one never is |
| P2 | **Metadata invariants after every committed operation.** Every shard keeps at least one `Active` replica. Transfers name existing shards, replicas and peers. Every shard key in the mapping has its shards. The resharding state is consistent with the shards. Aliases name existing collections |
| P3 | **Agreement**, with L1–L3. Every peer applies the same operation sequence and reaches the same `ClusterState`. Exception to decide (D1, §5): a partial snapshot recovery changes one peer's payload schema without consensus |
| P4 | **Responses** (IOMatch). A waiting client is told the result of its operation only after the operation was applied (`notify_operation`), and the result is the plan's |

**Proof cost.** P1 and P2 are per-operation lemmas over `plan` and `apply_action`. They are first-order and
case-by-case: 23 operation kinds at the top level (16 collection meta operations and 7 others), more with the
transfer and resharding sub-operations; `plan.rs` has 18 `plan_*` functions. P3 composes the CSM's determinism (plan and apply are functions of the state)
with the raft-rs theorem and L3.

## 4. Ghost log and the host

**The log.** One closed segment per committed operation, logged where its actions write. These are not logged in
`ClusterState`'s log: effects the spec cannot see, which can be placed anywhere in the log (rule ① of the 2026-11-08
analysis). They are:
- the transfer drivers and proxies: `SpawnTransferDriver`, `StopTransferDriver`, `UnproxifyShard` and
  `RevertProxyShard` are no-ops on `ClusterState` (`state/apply.rs:270-275`);
- locally disabled replicas;
- shard data.

**The one writer outside consensus.** A partial snapshot recovery overwrites the payload index schema
(`shard_holder/mod.rs:1556-1574`) and marks the collection dirty afterwards. It is logged as an environment step at
its write. No plan reads `payload_index_schema` (`plan.rs:373-400`; the only other use is the default at `:99`), so
an operation planned on a stale cache can still be placed at its own write, after the recovery: the plan's read
passes the recovery's write (rule ②, read validation). No write-write swap is needed.

**The cache.** Its coupling: the cache equals the replay of the log, except for collections in the dirty set, and
plans never read the fields a dirty mark covers.

**Contracts expected.**
- **C1, the executor (category 1b).** Each action's storage effect matches `apply_action` on the collection's
  state. A failed action leaves a prefix: the CSM is invalidated and the entry is retried after a restart
  (`apply_with_state_machine`).
- **C2, raft-rs's host contracts** (`raftrs/coupling.md` §5.3, `composition.md` §3). The store answers
  synchronously, and it returns what was persisted. Messages are sent after their `Ready` is persisted (B45).
  Committed entries are applied in log order. A snapshot's data matches its index.
- **C3, file I/O** (category 1b since 2026-11-10: Qdrant's own WAL and state-file code; 1a before). The WAL and the persistent-state file write and fsync as specified.

## 5. Evidence, leads and decisions

| Id | What | Source | Status |
|---|---|---|---|
| E1 | `replay_after_crash_converges` fails: "replay after 6 of 8 actions was rejected before reaching the goal: Shard 1 must have at least one active replica" | #10894, open (flaky proptest) | QD1-1: the replica guard is not replay-safe; the authors' own deterministic test asserts the rejection; 20,000 random cases do not hit it (`findings.md` E1) |
| K1 | removing the source replica while a transfer to an Active destination is registered leaves the shard with no Active replica (P2), with no crash | W1, 2026-11-08 | witnessed at the CSM level; reachable through the shard-snapshot recovery API (`findings.md` K1); host-level witness in QD6 |
| E2 | #10885 (replica removal during transfer abort not replay-safe), fixed by #10887; #11199 (the CSM created a missing shard key when resharding started) | closed | known; regression targets |
| L1 | `Storage::snapshot` builds its data from the applied state but labels it with `hard_state.commit` (`consensus_manager.rs:1365-1366`, two TODOs). If commit > applied, a follower that installs it skips entries | read, not run | the C2 snapshot clause; a 3-node witness |
| L2 | A partial recovery writes the schema several awaits before it marks the collection dirty (`src/common/snapshots.rs:357-361`). A `finish_state_machine` check in that window reports a divergence: a panic in debug builds, a reload in release | read 2026-11-08 | witness, low weight |
| L3 | `create_payload_index` indexes shards asynchronously (`wait=false`). A concurrent partial recovery can compute a schema without the new field and overwrite it, after which every shard has the index | read 2026-11-08 | data-plane consistency; witness |
| L4 | `apply_snapshot` invalidates the CSM (`consensus_manager.rs:691`) while transfer drivers may run | survey | check in QD5 |
| L5 | plans read node-local configuration (`NodeContext`): `max_collections`, defaults, the default transfer method | read 2026-11-08 | a P3 premise and a `peer_id` lemma (`findings.md` L5) |
| L6 | a service error is reported to the waiting client, then the entry is re-applied after a restart | read 2026-11-08 | checked 2026-11-09: by design (Qdrant's own test); P4 states it (QD5b) |
| D1 | P3 and the partial recovery: make the payload schema per-peer, or leave partial recovery out of scope | — | settled 2026-11-10 (QD5d): the recovery is in scope as an environment step that writes only what the model and the compared part do not keep (the payload schema, the data); P3 compares neither, so it holds; grouped as the paper's §4 |

## 6. Risks (checked in phase 1)

- **R1, the static universe (the largest).** The raft-rs theorem covers configuration changes among the nodes of
  the initial configuration only (B34: proposals name nodes of the universe). Qdrant starts a cluster from one peer
  (`bootstrap`: `ConfState([first_peer])`, `src/consensus.rs:607-608`) and adds every other peer with
  `AddLearnerNode`, then promotes it (`AddNode`, `:813`, `:939`). As it stands, the reused proof covers a single-peer
  cluster only. QD1-5 measures what lifting B34 takes. One option: the universe becomes a ghost superset of every
  peer that ever joins, with the initial configuration inside it, and a joining node starts with an empty
  configuration and learns it from a snapshot. If lifting costs more than a week, the case states it as category 3a
  and P3 is proved for a fixed peer set.
- **R1 and R5, assessed 2026-11-08 (QD1-5).**
  - **R1 is local to the raft-rs port.** The Raft spec already separates the universe from the initial
    configuration: `servers` and `init_config` with `init_config ⊆ servers` (`src/protocol/Raft/types.rs:143-144`).
    The composition needs only that every node has the same non-empty `init_config` (`ghost_log_compose.rs:634-636`).
    The restriction sits in the port's coupling, in 11 places:
    - `c_bound` states `init_config` equal to the universe;
    - `new_gated` builds a node whose configuration contains itself.

    Lifting it takes three changes. The universe becomes a ghost parameter that contains every peer of the run,
    with the initial configuration inside it (B34 becomes "proposals name nodes of the universe"). A joining node
    gets a constructor with an empty configuration. And that node's configuration view, before its first snapshot,
    reads as the initial configuration: in both, the node is not a voter. Estimate: three to five days, inside the
    week R1 allows.
  - **R5: Qdrant's raft configuration is outside two gates.** `batch_append: true` (`src/consensus.rs:326`) is
    outside B30. The leader's `Ready.messages` go out before the entries and the hard state are persisted
    (`on_ready`: send, then append, then `set_hard_state`), which is outside B45. `request_snapshot` comes only from
    the cluster-recovery API (`cluster_api.rs:70`), so it is scope (3a). `ReadOnlyOption` is the default `Safe`, and
    there is no read index (B33 inside).
  - **D2 (user decision).** There are two ways to bring B30 and B45 inside:
    - **lift them in the raft-rs proof.** For B30 this is the planned batching work (bundle view); for B45 it means
      certificates for a leader's eager sends;
    - **state them as P3's premises.** Then P3 holds for a Qdrant whose host persists before it sends, with
      batching off. Qdrant's consensus carries metadata only, at a low rate, so the cost on that path would not show.
      But it is a configuration Qdrant does not ship.

    P1, P2 and K1 are CSM-level results and depend on neither.
- **R2, configuration types.** `CollectionConfigInternal` and its nested parameter structs are large. They are
  abstracted to the fields plans read, with the rest opaque.
- **R3, syntax.** `plan.rs` has 53 closures, 27 iterator chains and 30 `expect`s. That means a sizeable T ledger;
  the `expect`s become proof obligations.
- **R4, collections.** The CSM uses `HashMap<String, _>`, `AHashMap`, `HashSet<ShardTransfer>` and
  `serde_json::Value` (cluster metadata). They need vstd specs or shims, as quinn's T7.
- **R5, the raft-rs gates.** Phase 1 checks that Qdrant's raft configuration is inside them: `batch_append` off
  (B30), `ReadOnlyOption::Safe` (B33), no `request_snapshot` (B14), and sends after persistence (B45).

## 7. Phase 1 (two to three days)

| Step | Work | Done when |
|---|---|---|
| QD1-1 | pin file and fetch script; build Qdrant at the pin; run the CSM tests and the proptest; seed search for E1 | E1 deterministic, or its seed space recorded. **Done 2026-11-08:** 122 + 50 tests pass at the pin; E1 characterized; K1 found and witnessed (W1) (`evidence/qd1-runs.txt`) |
| QD1-2 | boundary: the CSM's types and functions, the host's entry points, the contracts C1–C3; a port boundary table | table in `port-audit.md`. **First cut 2026-11-08** (`port-audit.md` §1–§3) |
| QD1-3 | spec draft: the state, the operations of a first slice (collections, shards and replicas, transfers), P1 and P2 stated | `src/protocol/Qdrant/` verifies, with no proof of P1/P2 yet. **Done 2026-11-08** (`spec.md`; decision S1 for the user): 0 errors, 0 trigger notes |
| QD1-4 | port first cut: `action.rs`, `state/mod.rs`, `state/apply.rs` into `verus!` (apply is total), then the first slice of `plan.rs` | verifies; T ledger started. **First part done 2026-11-08:** the actions, the state and `apply_action` verify (33/0, 0 notes); T ledger QT1–QT9, QS1–QS3 (`port-audit.md` §4); `plan.rs` is QD2 |
| QD1-5 | R1 and R5: what lifting B34 takes; Qdrant's raft configuration against the gates | a decision recorded. **Assessed 2026-11-08** (§6): R1 local to the raft-rs port, three to five days; R5 `batch_append` (B30) and eager leader sends (B45) outside; decision D2 for the user |
| QD1-6 | first witness: E1, or L1 on a 3-node cluster | witness file and evidence. **W1 and W2 (K1 and its variants) at the CSM level, 2026-11-08** |

**Stop criteria** (selection.md §0.1): the port needs a logic change; the spec proof looks longer than two weeks; the
core cannot be separated from the host without rewriting. A stop hands the slot to the backup (rumqttc).

## 8. Phase 2 (the full case)

| Step | Work | Done when |
|---|---|---|
| QD2 | the whole CSM into `verus!`, file by file, the configuration types abstracted (R2) | every CSM function inside `verus!`, its panics (the `expect`s) proved absent or logged. **2026-11-08:** the whole CSM compiles in the port; the first slice's plans and the machine are verified (93/0); 27 functions outside the first slice are still trusted (`port-audit.md` §4, batch 5) |
| QD3 | the coupling: the cache to the spec state; each operation's plan-and-apply refines one spec step; the ghost log of §4 | each entry point's contract states its spec step. **QD3-1 done 2026-11-09:** the view (`couple.rs`: `view`, `coll_view`, `act_view`), the slice's `gate`, the view lemmas. **QD3-2 done 2026-11-09:** `apply_action` refines the model's storage action for every action of the first slice (`act_view` is `Some`), and keeps the slice's `gate`. **QD3-3 done 2026-11-09:** `ConsensusStateMachine::plan` refines the model. For an accepted operation of the slice (`op_view` is `Some`), from a state in the slice that satisfies P2, under the premises (`couple.rs`, `premises`), the planned actions lie in the slice and lead where the model's step does; `apply_actions` executes them to that state. The operations: `CreateCollection` with a distribution, `DeleteCollection`, a transfer's `Start`, `Finish` and `Abort`, `SetShardReplicaState`, and `UpdateCollection` with one replica removal. The premises: the proposer's contract (`op_wf`), K1 (`k1_free`), L8 (`l8_free`), and, for a removal, the cancellation fix on every peer (scope). Diagnostics (`evidence/qd3-diagnostics.txt`): without K1 the proof fails at the removal, the abort and the replica-state change and nowhere else; without L8, at the start only. 132 verified, 0 errors, 0 trigger notes on the 14 Qdrant modules. **Gate on a56a192b green** (2026-11-09, six jobs as commit statuses; rolling 8,877 verified, 0 errors, 0 trigger notes; the test job rerun alone after the known DPOR build race). Not yet: `Restart`, `RecoveryToPartial`, batches of removals, the other operations (later slices) |
| QD4 | the spec proofs: P1 and P2 per operation | proved. **QD4-1 done 2026-11-09:** P2 for every operation of the first slice (`src/protocol/Qdrant/p2.rs`, `theorem_p2`): the guarded operations keep the sources by their guard (S1), a start keeps its source active and shares no peer with another transfer of its shard, a finish activates the destination before a move drops the source, a new collection lists a founding replica per shard. At the code (`couple.rs`, `theorem_plan_keeps_p2`): an accepted plan that refines the model keeps P2 of the cached state. Next, QD4-2: P1 (replay) at the code; it needs the plans' results on crash-intermediate states, where the model's step does not apply (a replayed `Start` finds its name registered). L9 is where it fails for `Start`: a start whose destination already is in a transfer state (for example `ManualRecovery`, which a collection snapshot recovery proposes) is accepted, and its replay after `RegisterTransfer` is rejected (witness W4). L8 witnessed too (W3: 64 peers with rebuilt transfer sets split 30/34 on one abort). **QD4-2a done 2026-11-09:** P1 for a transfer start, at the code. `src/ports/qdrant/replay.rs` ports the authors' property test `replay_after_crash_converges` into `verus!` (`replay_start`, later `replay_transfer`): plan, execute up to any crash point, plan again on the crashed state, execute; Verus proves for every input of the slice that the replay reaches the uncrashed goal or is rejected only at the goal (views compared), under premise L9. It rests on `plan_transfer`'s contract for a start at any state of the slice (when it is accepted, `start_accepts`; its state-changing actions, `start_acts`) and on a model lemma (`lemma_start_replay`). **QD4-2b done 2026-11-09:** P1 for a transfer finish and abort too: the test is now `replay_transfer` (start, finish, abort); finish and abort need no premise (the replay re-applies idempotent actions, or finds the name gone at the goal). New finding E1c (witness W6): deactivating a transfer's destination, the common path for a failing destination, is not replay-safe; it is #10885's mechanism, whose fix #10887 covered only replica removal. **QD4-2c done 2026-11-09:** P1 for `CreateCollection` (with a distribution) and `DeleteCollection` (`replay_create`, `replay_delete`). With QD4-2a/b, P1 is proved at the code for five of the slice's seven operations; 177 verified, 0 errors, 0 trigger notes on the 16 Qdrant modules. **QD4-2d done 2026-11-09:** P1 for `SetShardReplicaState` (`replay_set_state`, premises E1b and E1c) and for `UpdateCollection` with one replica removal and no configuration change (`replay_update`, premise E1, with the cancellation fix). P1 is now proved at the code for all seven operations of the first slice, each failing premise diagnosed (`evidence/qd4-diagnostics.txt`): L9 at the start, E1b and E1c at the deactivation, E1 at the removal. 184 verified, 0 errors, 0 trigger notes on the 16 Qdrant modules. **Gate on 9074553b green** (2026-11-09, six jobs as commit statuses; rolling 8,929 verified, 0 errors, 0 trigger notes) |
| QD5 | the host (L3): `apply_entries`, `Storage`, the Ready loop against C2; the snapshot clause (L1); P3 composed with the raft-rs theorem; P4 | proved, or the failing clause found and witnessed. **Split (2026-11-09).** The raft side (the Ready loop against C2, the snapshot clause, P3 through the raft-rs theorem) waits for the raft-rs B45 line (branch `raftrs-b45`, at M4) and R1, both changes to the shared raft-rs port; D2's working assumption stands meanwhile. **QD5a, first:** the CSM's driver in the host (`consensus_manager/state_machine.rs`: `apply_with_state_machine`, `prepare_state_machine`, `finish_state_machine`, `invalidate_state_machine`). Storage is a ghost `ClusterState` behind the executor contract C1: an action that succeeds applies `apply_action` to it, and one that fails leaves a state some prefix of the plan reaches. Theorem: with the cache equal to storage, an operation applied with success advances both by the model's step (QD3-3); a failure invalidates the cache, the next attempt reloads it from storage, and P1 (QD4-2) makes the retry reach the same state. Committed entries in log order are the raft side's interface, assumed here. **QD5a-1 done (2026-11-09):** the driver ported (`src/ports/qdrant/host/`, 70.0% of its lines verbatim; the locks as the consensus thread's exclusive access, QT-H1) and its single-call theorem proved (`applied_one`: success takes the model's step; a failed action leaves the cache marked for reloading and storage on the trajectory of a refining plan); the cache and storage agree on the view, the aliases and the peers (`hview`); contracts C1 (1b), D1 (3a); 197 verified, 0 errors (host.md §2). **QD5a-2 done (2026-11-09):** the retry. P1 restated on the trajectory (a replay is a prefix that changes nothing, then the rest of the first plan), lifted to `ConsensusStateMachine::plan`, carried to storage by the driver (`retried_one`), and a verified retry loop (`host/retry.rs`): any number of crashed attempts, then a success or a rejection, end at the goal of one successful attempt; no new trust (host.md §2). Gate on 00606c1f green (8,955/0, 0 notes). **QD5a-3 done (2026-11-09):** the operations the model does not see (peer and cluster metadata, quota, aliases, payload indexes, named vectors, configuration-only updates, `Nop`) keep the driver's invariant and storage's view (`stuttered_one`); seven trusted plan functions verified, `plan_change_aliases` carries a QT19 clause; gate on 8eda2fc8 green (8,964/0, 0 notes). QD5a complete. **QD5b done (2026-11-09):** P4, the responses (IOMatch, output): `apply_normal_entry` ported; the results handed to waiting clients are recorded (`responses`), and a success means storage took the operation with the plan's result, an error that is not a service error means the plan rejected it with storage unchanged, a service error claims nothing (L6, by design); host.md §2. **QD5c planned (2026-11-09), on main's raft-rs** (the user: the B45 line will not reach main): B45 and B30 as P3's premises (D2), a fixed peer set (R1 not lifted), no restart, no snapshot install; gate on 00e2f47b (QD5b) FAILED in rolling: smoltcp's `process_payload` past its rlimit, pushed there by QD5b's crate-wide spec of `Result::clone`; fixed by a Qdrant-local `clone_result` (QS9), `process_payload` verifies again; gate on 42cb6c59 (the fix and QD5c-1a) green (8,965/0, 0 notes); QD5c-1 done 2026-11-10 (the history in `apply_normal_entry`, the loop `apply_entries` ported, host.md §3); QD5c-2 decided 2026-11-10 (user): R-Agree as a premise first, the raft-rs output contract on committed entries an open gap; QD5d done 2026-11-10 (gate on 580bdaec green): the partial snapshot recovery inside an operation's segment, grouped as the paper's §4 (event log, GroupValid, LogLegal, multiset), D1 lifted (host.md §4); QD5c-3 done 2026-11-10 (gate on 60fb2f8f green): P3 (`theorem_p3`: two peers with agreeing WALs, the same context but `peer_id`, the same start, end with the same compared part; the plans' determinism in `agree.rs`); host.md §3; steps QD5c-1 (the node: `apply_entries`, a ghost history of applied operations, StateMatch/LogRefines/IOMatch), QD5c-2 (the bridge to raft-rs's committed entries), QD5c-3 (P3 by raft-rs's state machine safety and the plans' determinism); host.md §3 |
| QD6 | findings through verification: E1 and the leads as refinement failures, fixes in the port, verified | each with its witness. **2026-11-09:** every finding is a diagnosed premise of the refinement (K1, L8) or of P1 (L9, E1, E1b, E1c) and is witnessed at the CSM level (W1–W6). Fix E1c verified on branch `qdrant-fix` (584f4c83, `fixes.md`): the premise is proved, the upstream patch passes W6 and Qdrant's CSM tests. The common fix for K1, L8, E1 and E1b (what to do when a transfer's destination leaves its transfer state) and L9's fix are upstream's design choices, left open |
| QD7 | the fork (the CSM mounted into Qdrant), Qdrant's tests, performance: consensus operation latency on 3 nodes (create, update, delete collections, transfer, resharding), `vector-db-benchmark` to show the data path unchanged | tests pass; a performance table. **2026-11-09** (`perf.md`): QD7-1 the port builds as a plain crate; QD7-2 the fork builds, and Qdrant's CSM tests (122, the authors' property tests included) and storage library tests (224) pass on it. A port error was found and fixed: two version constants (QT13) were not Qdrant's. QD7-3, the CSM micro-benchmark: fork within 2% of the pin on seven of eight operations (a transfer start 7% slower, 50 ns). QD7-4, consensus operations on a local three-node cluster: within 1% on all seven. The data path is unchanged, so no vector benchmark is run (`perf.md` §4). **Gate on 69845450 green** (2026-11-09; rolling 8,928 verified, 0 errors, 0 trigger notes) |
| QD8 | the gate, the step-contract checker entry, the paper row | gate green; merge is the user's decision. **Paper row done 2026-11-10** (branch `paper-numbers` `75357c4d`, `paper/numbers/qdrant.md`): sizes at `d2f90946`, retention 77.7% (`scripts/port_diff_qdrant.py`, `5e68ac7d`), audit 625 (`audit_qdrant.py`), 6 bugs / 5 new, gate rows confirmed by the author 2026-11-10 (R-Agree 2, B45/B30 3b, C3 1b; `host.md` §3 and `port-audit.md` §3 updated). **Step-contract entry done 2026-11-10** (`d59389cb`): the checker reads the implication form (`old(self).inv() ==> final(self).inv()`); `apply_entries` and `apply_normal_entry` carry all four columns, no gap (`theory/contract-framework.md` §8.2). **Gate on `d59389cb` green** (six jobs; `src/` unchanged since `580bdaec`, 9,013 verified / 0 errors there, so scons reused it; step contracts: no new gap, 49 listed). QD8 is done. The bug count decided by the author (6 bugs, K1, L8, E1, E1b separately); the issue drafts on hold. **MERGED into `main` 2026-11-10** (the user): `773a2844` = main `aa202e1e` merged into `qdrant`, gate green (9,019 verified, 0 errors, 0 notes; step contracts no new gap; the ghost-field lint gets Qdrant's three fields) |

## 9. Schedule

Phase 1 runs 2026-11-09 to 2026-11-11, and phase 2 aims for 2026-11-24 (selection.md §0.1). Two things decide the
end date: R1, and the port of `plan.rs` (2,085 lines, R3).

## 10. QD9: the case on the current framework (planned 2026-11-17; the six obligations)

The user asked (2026-11-17) to bring Qdrant to the framework as it stands on main (`../verification-guide.md`,
"The shape of a finished case"), as quinn (Q8) and delta-rs (DL7) were.

**Where the case stood.** Obligation 1 was met at A21 (the node's history and event log are guarded resources,
the responses a `GHist`). The rest was the case's own:
- the node's history (`NodeLog`: one segment per committed operation, read as a step of the model, a stutter, or
  unknown) and its event log are not the library's log, so no segment is certified through `GLog`;
- P3 (agreement) is a theorem about two runs (`host/p3.rs`, `theorem_p3`): two peers that applied the same
  queued range from the same compared part, with WALs that agree on the range (R-Agree, a premise), end with the
  same compared part. It is stated over functions' postconditions, with no distributed spec and no composition.

**The plan.** Agreement becomes a refinement of a distributed spec, composed by the library. The model-level
history (P2's StateMatch and LogRefines) and the event log (the grouping of a partial recovery's writes, paper
§4) stay as they are: they answer other questions, and their legality is conditional (a history that reads
`Unknown` claims nothing after it), which the handle's unconditional invariant does not fit.

- **QD9-1, the distributed spec** (`protocol/Qdrant/dist.rs`, `dist_compose.rs`). The apply layer, generic in
  the machine (`Machine`: state, operations, results, a shared constant, `next`, `scope`). Node 0 is the
  committed log: it commits operations in one order and serves the operation at an index. The peers apply the
  operation at their next index when the scope admits it, and answer its clients. Safety from the invariant:
  every peer's state is the machine's run over a prefix of the committed sequence (P3), and an answer for an
  index was sent by a peer that had applied the committed operation there (P4's distributed part). It is an
  instance of `ComposeProtocol` and `RunProtocol`.
- **QD9-2, the peer's log** (`protocol/Qdrant/dist_log.rs`, `ports/qdrant/host/agreement.rs`). The manager
  keeps an agreement log: a `GLog` over the spec with the machine P3 compares (`QM`: the compared part `hview`,
  `agree::p3_next` in `agree::p3_scope`, the context the peers share). `apply_normal_entry` records one `Apply`
  segment per completed application of an operation in scope, in the send rule's order: the entry's receipt,
  the peer's new state, the certification, the answer, the close. The flag `live` (a guarded resource that only
  falls) says the log still follows storage: it falls at a service error (the entry is applied again after a
  restart) and at an operation outside the scope.
- **QD9-3, the send interface.** `notify_operation` requires, while the log is live, that the answer is the
  last segment's send for the index the notifier's record has reached (`reply_recorded`), beside SB-1's
  condition on the model-level history.
- **QD9-4, IOMatch, both halves** (`agree_inv`). The answers the log records are the first answers the notifier
  was handed, in order, and all of them while live; the receive record is the receipts the log names. While
  live, storage's compared part is the log's replay.
- **QD9-5, composition** (`ports/qdrant/host/dist_bridge.rs`). The run model's bridge; the committed log as a
  contract node, which replaces R-Agree as a premise about two WALs (what consensus gives the peers: one
  committed sequence; Raft's state-machine safety, L1 to L3); the end-to-end theorem: peers whose runs are the
  verified driver's, under P1 to P3, form a behavior of the apply layer's spec, and any two live peers that
  applied the same number of operations hold the same compared part.
- **Obligation 4 (tickets).** None: a peer applies one committed entry at a time, and an entry's application is
  recorded whole when it completed. The interleaving the case does have (a partial snapshot recovery's writes
  during an executor call) is the event log's grouping (QD5d), which is below the level of this log: those
  writes change nothing the compared part keeps.

Order: QD9-1 (the spec side, before the port is touched), QD9-2 to QD9-4 (the port), QD9-5, the negative
controls, the gate.

**Record (2026-11-17).** QD9-1 to QD9-5 done as planned (`host.md` §5 has the account). Spec side: `dist.rs`,
`dist_compose.rs`, `dist_log.rs` (16 verified). Port side: `host/agreement.rs`, `host/dist_bridge.rs`, and the
driver's contracts (`host/entry.rs`, `host/state_machine.rs`). Five negative controls
(`scripts/qdrant/negative_controls.py`), all rejected. `theorem_p3` and the two lemmas only it used removed (the
user asked): the case's agreement theorem is `theorem_exec_qdrant`. Left as it was: the model-level history and
the event log (guarded resources of their own shape); after a service error the agreement log is not live again
in that incarnation.

**Gate and merge (2026-11-17).** Green on `a5b8960d`: 6/6 in one run; rolling 10,275 verified, 0 errors, no
trigger notes; step contracts no new gap (logs `~/gate-logs/qdrant-six-a5b8960d`). Merged into main (the user
asked).

## 11. QD10: the event log on the library's tickets (2026-11-17, the user)

The user asked (2026-11-17) to connect the case's grouping proof (QD5d, `host/events.rs`) to the common
library's tickets, so that obligation 4 of the framework is met by the library here too, as in OpenRaft.

**What changed.**
- **A discipline over the ticket library** (`protocol/ghost_log_tickets_env.rs`, generic). One open action,
  with the environment's stutters between its effects. The node's action is a ticket (`th_begin`, `th_eff`,
  `th_close`); an environment write is a ticket of its own, opened and closed at once as the protocol's
  environment action (`th_env`). When the node's action closes, the tickets opened after it are the
  environment's, already certified: the library inserts the action's group at its ticket's place and asks that
  the groups above hold again, which they do from any state, being stutters. The invariant `th_ok` carries the
  four parts of the ticket map's invariant (verification guide, Step 7): the pending records are exactly the
  open ticket's; they are the action's records, in a segment's shape; the groups certified since it opened are
  the environment's; the raw replay is the action's records from the state its ticket opened at.
- **The reading of an event sequence** (same module: `Ev`, `tick`, `lemma_tick_window`, `lemma_tick_close`,
  `theorem_tick_refines`). A node that records its events in the order they happened need not keep the ticket
  history beside them: the history is a function of the events. So `ConsensusManager::events` keeps its shape
  (`Act`, `Env`, `Close`, in real order, behind its guarded resource), and every contract about its growth
  stands.
- **The port** (`host/events.rs`). `MP`: the model-level protocol the event log refines (state: the compared
  part; one field write, a storage action; labels `Step(op)`, `Stutter`, `Env`). `mevs` maps the events;
  `events_inv` says the reading is a legal ticket history with no operation open (`ev_tick_ok`, `ev_idle`) where
  it said `log_legal` and "no open segment"; `apply_normal_entry` closes the operation's ticket with
  `lemma_close_seg`. LogLegal is `theorem_events_refine`: the certified states form a behavior of `MP`.
- **Removed:** the case's own grouping, about 230 lines: `grp`, `group`, `log_legal`, `lemma_group_perm`,
  `lemma_group_valid`, `lemma_grp_append`, `lemma_segment_bounds`, `lemma_log_legal_append`, `lemma_close` and
  their helpers. What they showed is the library's: grouping only reorders (the ledger: every effect has one
  owner, nothing pending when no operation is open); the replay is unchanged (the accounting clause of
  `log_refines_from`, now named in `group_valid_hist`); LogLegal (the library's `log_legal`, the action half of
  `path_ok` over the certified groups; the names date from 2026-11-20, `verification-guide.md` §7).

**The one change of meaning: the specification's order.** QD5d moved a recovery ahead of the operation it fell
into (the order in which the segments closed). The ticket library orders actions by when they began: a recovery
that falls between an operation's writes comes after the operation; one that falls before the operation's first
write comes before it. Both orders are legal for the same reason: a recovery changes nothing the compared part
keeps (§4, rule ①), so it holds from any state. Nothing else of §4's argument moves: no plan reads what a
recovery writes.

**Conditional legality stays as it was.** The invariant is claimed while the log reads as the model (`ev_ok`:
every write in the first slice, every closed operation with a reading). The reading `tick` is total; an
`Unknown` close is read as a stutter and claims nothing, because `ev_ok` is then false.

**Verification.** The library module: 27 verified, 0 errors (stand-alone, also at a resource limit of 4). The
port: `events.rs` and `entry.rs` verify in the full crate. Negative controls
(`scripts/qdrant/negative_controls.py`, `qd10-*`), each rejected: an operation read as a stutter that moved the
model's state; an environment action that is not a stutter; `assert(false)` at the end of LogLegal.

**Left as it was.** The model-level history (`NodeLog`, one segment per operation) is not merged into the ticket
history. After a service error the operation's ticket stays open, as its segment did.

**Gate and merge (2026-11-17).** Green on `5c787677`: 6/6 in one run; rolling 10,300 verified, 0 errors, no
trigger notes; step contracts no new gap (logs `~/gate-logs/qdrant-tickets-5c787677`). Merged into main (the
user asked).

## 12. QD11: one log (2026-11-17, the user)

After QD9 and QD10 the manager held three ghost logs of the same committed operations: the model-level history
(`NodeLog`, one segment per application; P2's StateMatch and LogRefines, P4's IOMatch), the event log (the
storage writes, the environment's writes, the closes; LogLegal with the recoveries interleaved), and the
agreement log (a `GLog` over the apply layer's spec; P3). They differed in grain and in the state they compare.
The user asked (2026-11-17) to merge them. The event log is the finest, so it is the one kept; the other two are
readings of it.

**The one log** (`ConsensusManager::events`, a guarded resource: it only grows). Its events, in the order they
happened: `Act(action)`, `Env(recovery)`, `Close(seg)`. Its constants: the compared part where it starts, and
the peer's index among the nodes of the apply layer's spec. Two changes to what it records:
- a segment carries the result its waiting clients were told (`Seg::r`): the answer the log certifies;
- every application is closed, whether it completed or not. One that did not (a service error) reads `Unknown`,
  as it did in the model-level history. Before, the event log left that operation open.

**The readings.**
- **The model-level history** (`events::hist`): the log's closes. `node_inv` is stated over it as it was over
  `NodeLog`, from the model's view of the log's start. IOMatch's output half is now an equality of records
  (`io_inv`): the answers the notifier was handed are the answers the closes name.
- **The ticket history** (QD10, `events::mevs`, `tick`): unchanged.
- **The agreement log** (`agreement::ard`, over `protocol/Qdrant/dist_log.rs::aread`): the closes as the peer's
  record of applications; one `Apply` segment per application that completed and was in P3's scope, until the
  first that was not. That the reading is a certified log (legal from the peer's start state, well formed,
  closed, replaying to the reading's node, its sends the answers and its receipts the entries) is a theorem about
  the reading, for every record: `lemma_aread`, which builds the log through the handle with `al_apply`, so each
  segment is certified before its answer is recorded, by the handle's own rule. The driver keeps only StateMatch
  (`agree_inv`: while the reading is alive, storage's compared part is the reading's state).

**The send interface.** One condition, on the one log: `notify_operation` requires the log's last record to be
this application's close, with this operation and this result. The agreement log's own condition
(`reply_recorded`) is gone: that the answer is the reading's last send follows from the close
(`lemma_aread_push`).

**Removed.** The fields `log` and `agree`; `NodeLog` and its handle; `AgreeLog`, its receive record and the flag
`live` with its handle; `agree_step`; the driver's ghost block that recorded the `Apply` segment. The
configuration-change entry's trusted contract now keeps the node's log whole (it kept the history, the agreement
log and the event log's start), so the log's growth across `apply_entries` is unconditional.

**What is weaker, and what is stronger.**
- Weaker: the agreement log's receive record is no longer a record of its own; the run model reads it off the
  log. It was written in the same ghost block as the log, so it compared nothing. What ties the entries the
  log names to the entries the driver read is `apply_entries`'s clause on the WAL, as before.
- Stronger: IOMatch's output half is an equality with the host's record for every application (it was a
  per-index relation through `reads`); the agreement log's legality no longer depends on the driver having kept
  an invariant (it holds of the reading of any log).
- The same: every reading is conditional in its own way (`known` for the history, `ev_ok` for the tickets,
  `alive` for agreement), and none claims anything after a service error.

**Verification.** Spec side: `dist_log.rs` 8 verified stand-alone. Port: the host modules verify in the full
crate. Negative controls (`scripts/qdrant/negative_controls.py`), restated on the one log: an answer handed out
with no close recorded; the reading keeping a segment outside the machine's scope (the handle refuses it); the
reading keeping an application that did not complete; a close that records another result than the one handed
out; and the vacuity controls.

**Gate (2026-11-17).** Green on `a795825e`: 6/6 in one run; rolling 10,298 verified, 0 errors, no trigger notes;
step contracts no new gap (logs `~/gate-logs/qdrant-onelog-a795825e`). The eight negative controls all fail as
expected. In the controls that mutate `entry.rs`, the apply loop also exceeds its resource limit; the unmutated
module verifies alone at the default limit and at half of it, so that is the mutation's effect, not a thin
margin. Merged into main on 2026-11-18 (the user asked).


## 13. QD12: resharding (2026-11-18, the user)

The first slice (QD1–QD4) covers seven operations: collections, replicas and ordinary transfers. QD12 adds
resharding, the one remaining group of operations that interacts with transfers, replica states and shard keys
(the other operations outside the slice update one map each). The plan functions exist in the port since QD2 and
are trusted (`external_body`, `[QD2-c]`); QD12 verifies them.

**Steps.**

| Step | What | Done when |
|---|---|---|
| QD12-1 | the model: shard-key lists and the resharding in progress in a collection; the five operations (start, the two hash-ring commits, finish, abort) and five storage actions; P2 extended | the model verifies with P2 proved. **Done 2026-11-18** (`1f0ad304`): 24 verified, 0 errors stand-alone |
| QD12-2 | the coupling: the view of shard keys and the resharding state; a wider scope (`gate2`: ordinary transfers, a resharding may be in progress); `apply_action` refines the five new storage actions | `couple.rs` and `apply.rs` verify. **Done 2026-11-18** (`b6908305`): 55 verified, 0 errors on the two modules; the 49 Qdrant modules still verify (277, 0 errors, no trigger notes) |
| QD12-3 | the five plans (`plan_start_resharding`, the two commits, finish, abort, with `check_resharding_state`, `shard_ids_for_key`, `shard_belongs_to_key`, the two abort helpers) verified and proved to refine the model, with ordinary transfers only | no `external_body` left on them; the refinement theorem stated on `plan_resharding`. **Done 2026-11-18** (`931c7f66`): `reshard.rs` 14 verified, `plan.rs` 46 verified, 0 errors. Trusted still: `plan_restore_resharding_replicas` (two hash-map loops, behind the listing contract `restore_listing`; the proof shows the listed activations are the model's restore), `shard_ids_for_key`, `shard_belongs_to_key`, `other_shard_ids`, `related_transfers` (iterator chains whose results only feed node-local actions or, with ordinary transfers, are empty) |
| QD12-4 | the first slice's operations with a resharding in progress. One scope instead of two: `gate` no longer says "no resharding in progress", and `act_view` covers the five new actions, so every contract of the first slice (refinement, replay, agreement) and the host's theorems hold with a resharding in progress. Only `plan_set_shard_replica_state` reads the resharding record: deactivating a replica while a resharding is in progress aborts the resharding first. That path is behind a premise for now (`quiet_free`); QD12-4b puts the abort into the model's `SetReplicaState` | the 50 Qdrant modules verify. **QD12-4a done 2026-11-18:** 301 verified, 0 errors, no trigger notes. The resharding operations are in `op_view`, so the machine's refinement clause and the host's single-call theorem (`applied_one`) cover them. The sharding method moved into the model (R4). **QD12-4b done 2026-11-18:** the model's `SetReplicaState` aborts the resharding in progress when it deactivates a replica in a resharding state (`set_outcome`, `abort_resharding`; P2 proved), and `plan_set_shard_replica_state` refines it: its proof has two cases, with and without the abort, and the transfers of the replica are aborted from the collection the abort left. `plan_abort_resharding`'s contract is stated for any replica left out of the restore (`abort_refines`). The premise `quiet_free` is gone from the refinement; `quiet_for` stays as P1's scope for this operation. 323 verified on the Qdrant modules, 0 errors. The larger premises pushed the host's apply loop past its resource limit; the fix is that `set_keeps` and `rs_free` are opaque and revealed only in the plans' proofs (first tried: `rlimit(30)`, dropped) |
| QD12-5 | resharding transfers: the target shard and the resharding method in the model's transfers; start, finish and abort of such a transfer; the abort's loop over the related transfers | the transfer contracts hold with resharding transfers |
| QD12-6 | agreement and replay for the five operations | **QD12-6a done 2026-11-18, agreement:** each resharding plan states exactly when it accepts (`rs_coll_accepts`, a function of the view; `shard_ids_for_key`, trusted, states its count) and that it leaves the aliases and the peers alone. P3's scope gains the five operations from a state that satisfies P2 under the refinement's premises (`agree::rs_scope`); their step on the compared part is the model's step if the plan accepts and nothing if it rejects (`rs_next`). So the host's determinism clause, `p3_one` and the agreement theorem cover them. The effect comes from the refinement, not from an action list: the abort of a scale-down lists its activations in hash-map order, so the first slice's "the state-changing actions are these" has no counterpart. **QD12-6b, P1 (replay), not started:** the retry theorem (`retried_one`, `replay.rs`) does not cover the five operations |
| QD12-7 | the host: the operations enter `op_view`, so the driver, the agreement theorem and the responses cover them; negative controls; documents; gate | gate green |

**Decisions (QD12-1, mine; confirmed by the user 2026-11-18).**

- **R1, the filling shard.** A scale-up creates its new shard with one replica in state `Resharding`, which is
  neither active nor founding. P2's "every shard has a source of truth" therefore excepts the shard a running
  scale-up is filling (`filling`). The exception ends with the resharding.
- **R2, guards on the state after** (as S1). `FinishResharding` of a scale-up is accepted only if the new shard has
  a source of truth; `FinishResharding` of a scale-down and `AbortResharding` of a scale-up, which drop a shard,
  only if no registered transfer names it. Qdrant checks neither. Each is a premise of the refinement and a lead
  to confirm (`findings.md`, to be numbered when confirmed).
- **R3, what a start names.** A new scale-up names a shard that does not exist; a new scale-down names a shard on
  the ring it shrinks. Qdrant accepts a scale-up onto an existing shard (its own TODO) and a scale-down of a shard
  on another key's ring. Premises on the proposer.
- **R4, the sharding method is in the model** (revised at QD12-4). A collection is created with automatic or
  custom sharding and keeps it (`auto`). A start is accepted only if its key fits the method (a key exactly under
  custom sharding), as Qdrant checks, and P2 says so of the resharding in progress. The first version kept the
  method out and took "a resharding with a key runs on a collection with custom sharding" as a premise on the
  state; the host could not carry that premise from storage to the cache, whose configurations it does not
  compare. The price is four trusted clauses about configuration code the port does not verify: the three
  configuration updates keep the sharding method, and a new collection's is the operation's (`port-audit.md`).
- **R5, opaque identifiers.** `ShardKey` and the resharding's `Uuid` are opaque types in the port. Their view into
  the model's integers is an uninterpreted injection (one axiom, with the key-model axiom in `support_specs.rs`).

**Gate (2026-11-18), QD12-1 to QD12-4a.** Green on `01201521`: 6/6 in one run; rolling 10,333 verified, 0 errors, no
trigger notes; step contracts no new gap (logs `~/gate-logs/qdrant-resharding-01201521`). Not merged.

**Gate (2026-11-18), QD12-4b.** Green on `b1ec949b`: 6/6 in one run; rolling 10,334 verified, 0 errors, no trigger
notes; step contracts no new gap (logs `~/gate-logs/qdrant-resharding-b1ec949b`). The five QD12 negative controls
all fail as expected on `01201521` (`~/gate-logs/qdrant-resharding-01201521/negative-controls.out`). Not merged.

**Gate (2026-11-18), QD12-6a.** Green on `e71bb9c2`: 6/6 in one run; rolling 10,335 verified, 0 errors, no trigger
notes; step contracts no new gap (logs `~/gate-logs/qdrant-resharding-e71bb9c2`). All thirteen negative controls
(eight of QD9/QD10, five of QD12) fail as expected on the same commit (`negative-controls.out` there). Not merged.
Open: QD12-5 (resharding transfers), QD12-6b (P1 for the five operations), witnesses for K2, K3, L10.

**Leads confirmed (2026-11-18).** K2, K3 and L10 are witnessed at the CSM level (W7–W9) and each premise's removal
fails the plan's refinement (`findings.md`, `evidence/qd12-witnesses.txt`, `evidence/qd12-diagnostics.txt`).

### QD12-5: resharding transfers (plan, 2026-11-18; the user: do this block first)

A resharding moves points with transfers of its own: from one shard to another (`to_shard_id`), with the method
`ReshardingStreamRecords`. The first slice's proofs assume every registered transfer is ordinary.

| Step | What | Done when |
|---|---|---|
| QD12-5a | the model: a collection's resharding transfers (`moves`), apart from the ordinary ones; three operations (start, finish, abort of a move); the abort of a resharding unregisters the moves related to it; the drop guards (R2) count moves; P2 | the model verifies with P2 proved. **Done 2026-11-18:** 28 verified stand-alone. A move's start and finish are guarded like S1 (no shard loses its source of truth): Qdrant does not check that a move's destination is the resharding's own shard, and a finish after the resharding ended marks the destination `Dead` |
| QD12-5b | the port's scope: a second family of names admits moves (`gate_w`, `act_view_w`, `in_slice_w`, `refines_w`); the first family keeps its meaning (every registered transfer is ordinary), so the first slice's proofs stand; the view splits the registered transfers into the two sets; `apply_action` registers and unregisters moves | the Qdrant modules verify. **Done 2026-11-18:** 333 verified, 0 errors. `apply_entries_impl` verifies with `rlimit(60)` (the view it unfolds grew) |
| QD12-5c | the move's case in `plan_start_transfer`, `plan_finish_transfer`, `plan_abort_transfer`; the loop over the related transfers in `plan_abort_resharding` | the three operations and the abort refine the model with moves registered. **Done 2026-11-18** at the machine: the five resharding plans are stated with moves registered; `plan_abort_resharding` unregisters the related moves (its loop is proved against `related_transfers`' listing contract, trusted); a move's start, finish and abort refine `StartMove`, `FinishMove`, `AbortMove`; `ConsensusStateMachine::plan` states the wide refinement (`op_view_w`, `premises_w`, `refines_w`). 343 verified on the Qdrant modules, 0 errors, no trigger notes. **The host (done 2026-11-18):** `host_inv`, the trajectory, the event log's steps (`hstep`), C1 (the executor's contract) and the theorems are stated in the wide scope, so the driver's invariant holds across a run with moves registered and `applied_one` covers the moves' three operations and the resharding operations there. The first slice's operations are covered where no move is registered: `premises_w` (refinement) and P1's scope (`meta_p1_scope`, now calm, and calm at every crash point: `lemma_p1_acts_calm`, `lemma_calm_apply`) say so. 321 verified on the Qdrant port modules, 0 errors, no trigger notes. **Not covered:** agreement (P3) and replay (P1) for the moves' three operations (no exact acceptance condition is stated for a move's start) |
| QD12-5d | the first slice's operations with moves registered (a start's conflicts, a deactivation's or a removal's transfers) | **Done 2026-11-19, but for one case.** The refinement clauses of the first slice's plans (delete, start, finish and abort of an ordinary transfer, the replica-state change, the removal) are proved in the wide scope: `premises_w` no longer asks for a calm state. A start's conflict check with a move is a rejection, which refines anything. What is left is `touch_free`: a deactivated or removed replica takes part in no move (as a move's source, its destination, or a peer of a move out of the shard). Qdrant then aborts those moves too, and with them the resharding in progress; the model's operations do not say so. The proofs of the deactivation and the removal work in the scope of their replica (`coll_gate_at`, `lemma_at`: the transfers Qdrant's filters pick for the replica are ordinary). P1's scope stays calm |

**Gate (2026-11-18), QD12-5 (resharding transfers, the host in the wide scope).** Green on `94246e53`: 6/6 in one
run; rolling 10,357 verified, 0 errors, no trigger notes; step contracts no new gap (logs
`~/gate-logs/qdrant-resharding-94246e53`). K2, K3, L10, K4, K5 are witnessed (W7–W11). Not merged. Open: P1 and
agreement for the moves' three operations, P1 for the five resharding operations, the first slice's operations
with moves registered (QD12-5d).

**Negative controls (2026-11-18).** The thirteen QD12 controls all fail as expected on `83aeafe5` (the commit
before the host moved to the wide scope; the plans and the model are the same):
`~/gate-logs/qdrant-resharding-94246e53/negative-controls-83aeafe5.out`. The eight controls of QD9 and QD10 last
ran on `e71bb9c2`, before the host's change; they were not rerun.

**Merged into main on 2026-11-19 (the user asked):** QD12-1 to QD12-5c and QD12-6a, on the gate of `94246e53`
(only documents and witness tests changed after it). Next, on a new branch: QD12-5d, the first slice's operations
with moves registered.

**Gate (2026-11-19), QD12-5d.** Green on `47359cf9`: 6/6 in one run; rolling 10,361 verified, 0 errors, no trigger
notes; step contracts no new gap (logs `~/gate-logs/qdrant-moves-47359cf9`). The eight controls of QD9 and QD10 were
rerun on main `96489c2f`, after the host moved to the wide scope: all fail as expected
(`~/gate-logs/qdrant-resharding-96489c2f/negative-controls-qd9-qd10.out`). Branch `qdrant-moves`, not merged.

**Merged into main on 2026-11-19 (the user asked):** QD12-5d, on the gate of `47359cf9` (only this record changed
after it). Next, on a new branch: QD12-5e, a deactivation or a removal of a replica that takes part in a move
(`touch_free`).

### QD12-5e: a deactivated replica that takes part in a move (2026-11-19; the user: go on with the case left)

**What Qdrant does.** `plan_set_shard_replica_state`, for `Dead`, lists the names of every registered transfer its
filter picks for the replica, ordinary ones and moves, sorts them, and aborts them one by one on the planned state.
The abort of a move aborts the resharding in progress, which unregisters the resharding's other moves. A listed name
that is gone by its turn makes the plan fail ("missing transfer"), and the operation is rejected. So the outcome
depends on how many names there are and in which order.

**What the model says** (`set_outcome`, `abort_touching`): after the abort of a resharding the replica's state may
cause (QD12-4b), the move the replica takes part in is aborted as `AbortMove` does it; if that drops the replica's
shard, nothing is left to deactivate; otherwise the ordinary transfer is aborted and the replica set `Dead`. P2 is
proved for it (31 verified stand-alone). `RemoveReplica` has the same step in the model (`remove_outcome`).

**What the port proves.** `plan_set_shard_replica_state` gains a third case (`tm`), next to "no abort of a
resharding" and "the resharding aborted first": the replica takes part in exactly one move and in nothing else
(`touch_ok`), on a cluster with the cancellation fix. Every listed name is then the move's name; its first abort is
the model's `abort_touching`; a second abort of the same name cannot succeed, since the move is unregistered.

**Scope left** (`touch_free`, `premises`): a deactivated replica in two or more moves, in a move and an ordinary
transfer at once, or in a move while itself in a resharding state with a resharding in progress; a deactivation
that touches a move on a cluster without the cancellation fix. The removal: QD12-5f.

**Gate (2026-11-19):** green on `45e930d8` (10,365 verified, 0 errors; logs `~/gate-logs/qdrant-touch-45e930d8`).

### QD12-5f: a removed replica that takes part in a move (2026-11-19)

**What Qdrant does.** `plan_replica_changes` (the removals of `UpdateCollection`) lists, for the removed replica,
the names of its transfers and moves, aborts them one by one on the planned state, then removes the replica. A
listed name that is gone by its turn is passed over (corrected in QD12-5g: this record first said the plan fails,
as a deactivation's does).

**What the port proves.** `plan_replica_changes` gains the case `tm`: the removed replica takes part in exactly one
move and in nothing else (`touch_ok`; the cluster has the cancellation fix, as for every removal). The plan is then
the model's `remove_outcome`: the move aborted as `AbortMove` does it (`abort_touching`), then the replica dropped
if its shard is still there. `plan_update_collection` carries the plan in the wide scope (`coll_refines_w`,
`lemma_pushed_w`), since the move's abort is not an action of the narrow one.

**Scope left** (`touch_free`): a removed or deactivated replica in two or more moves, or in a move and an ordinary
transfer at once; the deactivation cases listed under QD12-5e.

**Gate (2026-11-19):** green on `0aa012c4` (10,366 verified, 0 errors; logs `~/gate-logs/qdrant-touch-0aa012c4`;
only the controls script and this record changed after it).

**Controls.** On `47359cf9`, the fourteen QD12 controls of the earlier steps all fail as expected. On `0aa012c4`:
`qd12-touch`, `qd12-touch-vacuity`, `qd12-rm-touch`, `qd12-rm-vacuity` fail as expected. `qd12-touch-two` verified
at first: it dropped the clause "in no ordinary transfer" but checked only the plan module, while the clause is
used by `lemma_touch_key` in `couple.rs`. Pointed at `ports::qdrant::couple`, it fails there (`couple.rs:636`).
The mistake was in the control, not in the proof.

**Merged into main on 2026-11-19 (the user asked):** QD12-5e and QD12-5f, on the gate of `0aa012c4`. Next, on a new
branch: QD12-5g, a deactivated or removed replica in several moves, or in a move and an ordinary transfer.

### QD12-5g: a replica in several moves; the replica a resharding fills (2026-11-19; the user: go on with the rest)

**The model** (`abort_touching`, `untouched`): a deactivation or a removal aborts *every* move the replica takes
part in, in no order: the resharding in progress is aborted once, then the replica's moves are unregistered. With
one move this is the step of QD12-5e. P2 is proved as before (31 verified stand-alone; no proof changed).

**What Qdrant does, and where the order shows.** Both plans list the names sorted and abort them on the planned
state. The first move's abort aborts the resharding in progress, which unregisters that resharding's other moves.
A later listed name may then be gone: the removal passes it over (`plan_replica_changes`: `transfer_by_key` is
`None`, `continue`); the deactivation fails (`plan_abort_transfer`'s error goes up with `?`) and the operation is
rejected. The refinement is stated for accepted plans, so nothing is assumed about the order: an accepted plan leads
where the model's step does. The rejection itself is recorded as lead L12 (`findings.md`); by the start check
(`validate_transfer`: two transfers of one source shard share no peer, and a move's destination takes a resharding
state) it needs a move left over from an earlier resharding.

**What the port proves.**
- `plan_set_shard_replica_state` and `plan_replica_changes`, case `tm`: the replica takes part in any number of
  moves and in no ordinary transfer (`touch_ok`, without "exactly one"). The loop's state after `n` names is
  `aborted_n` (`reshard.rs`); each accepted abort is the model's `AbortMove` from there (`lemma_touch_step`), a name
  passed over changes nothing (`lemma_touch_skip`, the removal only), and the whole list is the model's
  `abort_touching` (`lemma_touch_all`; the list names exactly the replica's moves, `touch_listing`).
- `plan_set_shard_replica_state`, case `rs` (the deactivated replica is in a resharding state with a resharding in
  progress, whose abort comes first): the replica may take part in moves of that resharding (`touch_related`), which
  the abort unregisters. This is the common case: the replica a scale-up fills, or a scale-down drains into, is the
  destination of the resharding's moves. Before, the case asked for a replica in no move at all.

**Scope left** (`touch_free`): a replica in a move and an ordinary transfer at once (QD12-5h); a replica in a
resharding state with a resharding in progress that also takes part in a move of another (earlier) resharding.

**Gate (2026-11-19):** green on `bad90ed8` (10,370 verified, 0 errors; logs `~/gate-logs/qdrant-multi-bad90ed8`).
**Controls** on `bad90ed8`: `qd12-touch`, `qd12-touch-two`, `qd12-touch-vacuity`, `qd12-rm-touch`,
`qd12-rm-vacuity`, `qd12-multi-listing`, `qd12-related`, `qd12-multi-vacuity` all fail as expected.

### QD12-5h: a replica in moves and in an ordinary transfer at once (2026-11-19)

**The order.** Qdrant aborts the names in sorted order, so the ordinary transfer's abort may come before, between or
after the moves'. The model aborts the moves first (`set_outcome`, `remove_outcome`). The two orders agree
(`p2::lemma_abort_commutes`, 32 verified stand-alone): the abort of an ordinary transfer and the abort of a
resharding commute. An aborted scale-up drops a shard no transfer names (R2), so not the transfer's; an aborted
scale-down gives back replicas in a resharding state, and the transfer's destination ends `Dead` or gone either way.

**What the port proves.** In both plans the case `tm` drops "in no ordinary transfer" from `touch_ok`. The loop's
state after `n` names is `mixed_n` (`reshard.rs`): the moves among them aborted (`aborted_n`), then the ordinary
transfer if its name is among them. A move's abort is the model's `AbortMove` from there (`lemma_touch_step`, with
the commutation for the first move after the transfer); the transfer's abort is the model's `abort`
(`lemma_ord_step`); it is aborted once (`lemma_ord_gone`). The whole list is the model's `abort_touching` followed
by its `abort_involving` (`lemma_touch_all`). Control `qd12-touch-two` (it dropped "in no ordinary transfer") is
gone with the clause; `qd12-mixed-wf` and `qd12-mixed-listing` are new.

**Scope left** (`touch_free`): a deactivated replica in a resharding state with a resharding in progress that also
takes part in a move of another (earlier) resharding. P1 for resharding and moves, and P3 for move operations, are
as before (not proved).

**Gate (2026-11-19):** green on `e3d2f826` (10,376 verified, 0 errors; logs `~/gate-logs/qdrant-multi-e3d2f826`;
only this record changed after it). **Controls** on `e3d2f826`: `qd12-touch`, `qd12-touch-vacuity`,
`qd12-rm-touch`, `qd12-rm-vacuity`, `qd12-multi-listing`, `qd12-related`, `qd12-multi-vacuity`, `qd12-mixed-wf`,
`qd12-mixed-listing` all fail as expected.

**Merged into main on 2026-11-19 (the user asked):** QD12-5g and QD12-5h, on the gate of `e3d2f826`.

## 14. QD13: agreement and replay for resharding and moves (2026-11-19, the user: P3 first, then probe P1)

### QD13-1: P3 for the operations on a move

**Before.** P3 (`agree.rs`, `p3_scope`) covered the first slice's operations in P1's scope, the local operations and
the five resharding operations. A move's start, finish and abort were outside it. So were, and still are, the first
slice's operations at a state where a move is registered, and a deactivation while a resharding is in progress: P3
takes them from P1's contract, whose scope asks for neither (`calm`, `quiet_for`).

**What P3 needs of a plan.** The compared part after a completed application must be a function of the compared
part, the context and the operation. The refinement (QD12-5) already says where an accepted plan leads: the model's
step. What was missing is *when* a plan is accepted, as a function of the view.

**When Qdrant accepts an operation on a move** (`reshard.rs`, `mv_accepts`): a distributed deployment, the
collection exists, and
- a start: `validate_transfer`'s checks, read on the view (`mv_start_accepts`: both shards exist and differ, both
  peers are known, the source replica serves, a registered name's destination is not in a transfer state, no
  transfer or move of the source shard shares a peer, the destination is not `Dead`, the two shards are listed under
  the same key), and a resharding in progress (it gives the destination's state);
- a finish: the name is registered;
- an abort: the name is registered, and the resharding in progress, if any, can still be aborted.
`plan_transfer` states `r is Ok <==> mv_accepts(..)` from a state that satisfies P2 (the keys clause needs "a shard
is listed under one key at most", P2's `coll_keys_ok`). `validate_transfer` states it on the code's state
(`validate_mv_ok`); `lemma_validate_mv_view` carries it to the view.

**P3.** `mv_scope`: an operation on a move, from a state that satisfies P2, under the refinement's premises.
`p3_next` there is `mv_next`: the model's step if accepted, the same view if not. The host's theorems
(`p3_one`, the run theorems) take the wider scope with no change of their own.

**Trusted, new** (`support_specs.rs`): the contract of `shard_key_of` (std `find`: a key whose list holds the
shard, or none when no list does); `opt_key_ne` for `source_key != target_key` (QT22: `ShardKey`'s derived
`PartialEq` is structural equality).

**Scope left for P3:** the first slice's operations at a state where a move is registered, and a deactivation while
a resharding is in progress. Their acceptance there is not stated on the view (a deactivation's depends on the
order of the listed names, lead L12).

**Gate (2026-11-19):** green on `e70dde57` (10,379 verified, 0 errors; logs `~/gate-logs/qdrant-p3-e70dde57`; only
records, the probe of QD13-2 and the controls script changed after it).

**Controls** on `e70dde57`: `qd13-mv-keys`, `qd13-mv-abort`, `qd13-mv-vacuity`, and `qd12-mv-start`,
`qd12-mv-finish` again, fail as expected. `qd13-mv-start` verified at first: it dropped "a resharding is in
progress" from `mv_start_accepts` but checked only the plan module, while the clause is used by
`lemma_validate_mv_view` in `reshard.rs` (the mistake of `qd12-touch-two`, a second time). It now drops the clause
from `plan_start_transfer`'s own contract, and fails there (`plan.rs:2152`, `plan.rs:2035`). Rule for the controls
from here on: mutate the contract of the verified function, or verify the module that uses the mutated clause.

### QD13-2: a probe of P1 for resharding and moves (2026-11-19)

P1 (a replay after a crash converges) is not proved for resharding or moves. Before paying for the proof, a probe on
Qdrant itself (`scripts/bench/qdrant/witness/w12_p1_probe.rs`, output in `evidence/qd13-p1-probe.txt`): for each
scenario the operation is applied from a state reached by committed operations (the goal); then, for every prefix
of its actions, the prefix is applied (the crash), the operation applied again (the replay), and the state compared
with the goal.

**Scenarios** (each with one replica per shard, and with two): the five resharding operations, up and down, with
and without a move registered; a move's start, finish and abort, up and down; a deactivation of the filled replica,
of a move's source and of a move's destination; a removal of a move's source and of its destination. 43 accepted
scenarios (6 more are rejected from their start state by the last-source guard and skipped), about 250 crash points.

**Result: no bad crash point.** No replay is rejected before the goal, none ends elsewhere. The positive control
(W5's known case, a deactivation that aborts an ordinary transfer) shows 3 bad crash points, so the probe does see
that kind of failure.

**What this says, and does not.** It is a test, not a proof: one move at a time, source and destination on one peer,
automatic sharding, no ordinary transfer next to the move. Within that, the resharding plans replay cleanly (why
was not analysed). **Decision:** P1 for resharding and moves stays out of scope, recorded here with this evidence; it is
taken up again only if a lead appears.

**Merged into main on 2026-11-19 (the user asked):** QD13-1 and QD13-2, on the gate of `e70dde57`. Next, on a new
branch: QD13-3, P3 for the first slice's operations at a state where a move is registered.

### QD13-3: P3 for the first slice's operations with moves registered or a resharding in progress (2026-11-19)

**The gap.** P3 took the first slice's seven operations from P1's contract, whose scope asks that no move be
registered anywhere (`calm`) and, for a deactivation, that no resharding be in progress (`quiet_for`). So during a
resharding P3 covered the resharding operations and the moves, and nothing else: not a creation of another
collection, not the state change that activates a filled replica.

**The way.** As for resharding and moves (QD12-6, QD13-1): the effect of an accepted plan is the model's step (the
refinement, proved with moves registered since QD12-5d), so P3 needs only *when* the plan is accepted, on the view.
`agree.rs`: `w_scope` (one of the operations below, from a state that satisfies P2, under the refinement's
premises), `w_next` (the model's step if accepted, the same view if not; a deletion takes its aliases).
`replay.rs`: `meta_w_scope`, `meta_w_accepts`.

| operation | accepted exactly when (with moves registered) | where |
|---|---|---|
| creation (proposer-placed), deletion | as before (`create_accepts`; always) | no change: their plans read no move |
| ordinary transfer: start | `start_accepts_w`: as before, and no move out of the shard shares a peer with it | `lemma_validate_view_w` |
| ordinary transfer: finish, abort | the name is registered | `lemma_registered_key` |
| replica-state change, not `Dead` | `set_accepts` | `plan_set_shard_replica_state` |
| deactivation | `set_accepts_w`: `set_accepts`, and if it aborts the resharding in progress, that abort is accepted (`stage_ok`) | scope `dead_plain`, below |
| replica removal (one, no configuration change) | `remove_accepts_w`: `remove_accepts`, and if the replica takes part in a move, `stage_ok` | `plan_replica_changes` |

**A deactivation's scope** (`dead_plain`): the replica takes part in no move, or only in moves of the resharding its
deactivation aborts first (the replica a resharding fills or drains into). Outside it, a deactivated replica that
takes part in other moves, Qdrant aborts the listed names one by one and fails on a name that is gone or registered
twice. Whether it accepts then depends on the order of the names (lead L12) and on how many records one name has;
a move's view keeps neither (two registered moves that differ only in `sync` are one move in the model). So that
acceptance is not a function of the compared part, and P3 does not cover it. The removal has no such limit: it
passes over a name that is gone.

**Also proved on the way:** every plan of these operations touches neither the aliases nor the peers
(`keeps_aliases_and_peers`), now without the narrow scope.

**Scope left for P3:** a deactivation of a replica that takes part in a move not of the resharding it aborts
(above); an `UpdateCollection` with configuration changes or several removals; the operations P1's scope already
left out (a restart of a transfer, a recovery step, the shard-key operations).

**Gate (2026-11-19):** green on `49649025` (10,382 verified, 0 errors; logs `~/gate-logs/qdrant-p3b-49649025`; only
this record changed after it). **Controls** on `49649025`: `qd13-w-start`, `qd13-w-remove`, `qd13-w-dead`,
`qd13-w-deadscope`, `qd13-w-vacuity`, and `qd13-mv-vacuity`, `qd13-mv-start`, `qd13-mv-keys` again, all fail as
expected (each mutates the verified function's own contract, or is verified in the module that uses the clause).

**Merged into main on 2026-11-19 (the user asked):** QD13-3. Main had moved (`98f5b9a7`, an OpenRaft change that
touches no Qdrant file), so main was merged into the branch and the gate run again on the merged tree: green on
`a74172db` (10,382 verified, 0 errors; logs `~/gate-logs/qdrant-p3b-a74172db`).


## 15. QD14: the I/O boundary on the library's records (2026-11-21, the user)

A24's step 1 for Qdrant (`theory/contract-framework.md` §8.5), after smoltcp and quinn: the send record `responses`
and a new receive record `recvd` as the library's `IoRec`, `notify_operation` a verified wrapper around a trusted
forwarding call (the assumed equation on `responses` becomes a proved one), `apply_normal_entry` the receive
wrapper, every step stating both directions in the library's words, and the run model reading both records.
Design: `host.md` §8. Steps QD14-1 (send), QD14-2 (receive), QD14-3 (`rx_inv`, run model, checker, lints), QD14-4
(docs, controls). Branch `qdrant-io` from origin/main `4a6f53fe`.

Status (2026-11-21): QD14-1 `da69a7b3` (gate green, 10,418/0, 0 notes), QD14-2 `f346f083`, QD14-3 `445b57c7`, the
controls `16d56c49`; host.md §8.4 is the record as built.

## 16. QD16: the P1 probe widened (2026-12-02, the user: widen the probe before deciding on the proof)

QD13-2's probe (W12) found no bad crash point, within one move at a time on one peer, automatic sharding and no
ordinary transfer beside the move. W13 (`scripts/bench/qdrant/witness/w13_p1_wide.rs`, output in
`evidence/qd16-p1-wide.txt`) drops those limits by exploring instead of picking scenarios. On Qdrant at the pin.

**The exploration.** Eight bases: one or two replicas per shard; automatic sharding or a shard key; a scale-up or a
scale-down started; three peers. From each base, every state reached by up to two accepted operations of a menu is a
context: the start and the finish of a move and of an ordinary transfer, for every shard and every pair of peers, and
the two commits. In every context every operation of the menu is probed, with the aborts of moves and transfers, the
deactivation, activation and removal of every replica, and the resharding's finish and abort. A probe is W12's: every
prefix of the operation's plan applied (the crash), the operation applied again (the replay), the state compared
with the goal.

**Size.** 1,540 contexts, 46,280 accepted probes, 194,786 crash points.

**Result: 2,832 bad crash points, every one a replay rejected; none ends in another state.** Three kinds.

| Bad points | The replay is rejected with | Needs | Reading |
|---|---|---|---|
| 1,884 | "Shard 2 of alpha not found", at a removal of a replica of the shard a scale-up is filling | the new shard has a second replica (a move or a transfer into it on another peer) | L13 (`findings.md`), known upstream since 2026-11-24 (#11696): the removal's plan aborts the resharding, the abort drops the new shard, and the replay looks for the shard |
| 820 | "Shard N is already involved in transfer A -> B", at the start of an ordinary transfer or of a move | an ordinary transfer and a move that meet at one destination replica | L9's mechanism by a new route: the destination is in a transfer state because the other kind of transfer put it there (with K4: a move starts onto any shard's replica) |
| 128 | "Cannot deactivate the last active replica" / "must have at least one active replica after removing" | an ordinary transfer and a move together, a scale-down | E1 and E1b's mechanism with a move in the picture |

**What stays clean.** Every bad point has an ordinary transfer in it or is a removal of a replica of the new shard.
Without those — any number of moves the menu reaches, between any peers, the five resharding operations, a move's
start, finish and abort, every deactivation and activation, and the removal of a replica of any other shard — there
is no bad crash point. So W12's result extends to several moves and to moves across peers.

**What this says for the proof.** P1 for resharding and moves does not hold on the code as it is: a proof needs
premises, as P1 for the first slice has (`e1_free`, `l9_free`). The probe says which: no ordinary transfer registered
while a resharding runs (or `l9_free` and `e1_free` widened to moves), and no removal of a replica of the shard
being filled while it has another replica. Under those the probe is clean at this depth. It is a test: depth two,
three peers, three shards, one resharding.

**Not decided here:** whether to prove P1 under those premises. The premises are the finding; the proof would
confirm that nothing else is needed.

**L13 followed up (2026-12-02, the user).** Witness W14 (`witness/w14_remove_filled_replica.rs`): the plan's nine
actions, the window (a crash after 4 to 7), and what the peer is left with (a registered move naming the dropped
shard; the resharding's state too after a crash at 4). The second replica can only come from a move onto another
peer; the public cluster API can issue the two operations. Upstream reported the same failure eight days earlier
(#11696, from the authors' proptest, on a state they call unreachable); W14 reaches it by accepted operations. So
all three kinds of W13's bad points are known mechanisms, and none is a new finding of ours. `findings.md`, L13.

## 17. QD17: P1 for resharding and moves, proved (2026-12-02, the user: prove it under the two premises)

P1 (a replay after a crash converges) for the operations §14 left out. §16's probe says what it needs: no premise
for the resharding's own five operations nor for a move's finish and abort; premises for a start of a move or of a
transfer beside the other kind, and for a removal or a deactivation (no ordinary transfer while a resharding runs;
no removal of a replica of the shard a scale-up fills).

**The method: the trajectory, in the plan.** The first slice's proof (`replay.rs`) reads a plan as an exact list of
model actions. The resharding plans state their effect, not their list (the abort's order follows a hash set), so
P1 is proved where the list is built:

- `reshard::rs_eff(coll, op)`: what an accepted plan does to its collection, a function of the view, at **any**
  state. The states a crash leaves satisfy no invariant, and the model's step is too strict there (a start onto a
  shard that exists is L10 for the model and exactly what a replay of a start needs), so the effect is the code's.
- `rs_does(s, c, op, acts)`: the plan does that, on its collection only.
- `rs_replay_ok(x, op, goal)`: from `x` the replay is fine: accepted, `rs_eff(x, op)` is the goal; rejected, `x` is
  the goal. `rs_traj`: every crash point of the plan (the state after each prefix of its actions) is such an `x`.
  `lemma_traj_start`, `lemma_traj_push`: one call where the plan pushes an action.
  Underneath, `traj_by(g0, c, acts, p)` for any property `p` of the crash points (`lemma_by_start`, `_push`,
  `_append`, `_weaken`): the moves and the abort that leaves a move use it with their own `p`.
- Each sub-plan ensures `rs_does` and `rs_traj`; `plan_resharding` hands them on for the operations done
  (`rs_p1_op`).
- `replay_rs.rs`: `replay_resharding`, Qdrant's `replay_after_crash_converges` verified for those operations, every
  crash point, every state in the scope (`gate_w`: ordinary transfers and moves; **no invariant asked**).

| Step | What | Status |
|---|---|---|
| QD17-1 | the method; the start, the two commits, the finish | **done 2026-12-02.** `plan_start_resharding` (a start replays onto the shard it created), `plan_commit_read_resharding`, `plan_commit_write_resharding`, `plan_finish_resharding` (`lemma_drop_again`: a shard half dropped drops to the same). No premise. No executable line changed. Verified: the four plans, `plan_resharding`, `reshard` (40), `replay_rs` (3), 0 errors. Controls, five, each rejected: the start's effect adding no shard; the finish's keeping the shard; a replay asked to find the goal reached; a crash point of the finish not shown; a start rejected at a shard that exists |
| QD17-2 | the abort | **done 2026-12-02.** `plan_abort_resharding` tracks its effect under the scope and the key's fit alone (`ok2`; it was under P2 and R2, which the states a crash leaves do not satisfy: after the drop of the new shard its moves still name it). `abort_eff`: the model's abort without its guard. Premise `rs_pre`: the resharding's key fits the sharding method (a clause of P2 no action of an abort touches, so it holds at every crash point). The trajectory in three stages, each with what a crash can leave and an "again" lemma: the drop of a scale-up's shard (`plan_abort_resharding_up` ensures its crash points, `drop_part`; `up_mid`, `lemma_up_again`), the replicas a scale-down gives back (`lemma_restore_traj` from the trusted listing; `down_mid`, `lemma_down_again`), the loop over the resharding's moves (`lemma_done_related`, `lemma_mid_without`). The state is cleared last, so every crash point before the end still has the resharding in progress and the replay is accepted. `plan_resharding` and `replay_resharding` cover the five operations. No executable line changed. Verified: all 34 Qdrant modules, 430 verified, 0 errors. Controls, eight, each rejected: the effect keeping a scale-up's shard, or giving nothing back (at the "again" lemmas); the plan stated to do nothing, or to keep the resharding's state; the key's fit dropped; an unregistered move's crash point not shown; a half-done abort losing other moves, or activating any replica. (Two controls first changed `abort_eff` and verified the plan alone: it passed, because the plan calls lemmas whose statements the change had made false and which were not re-verified. A control on a definition must verify what proves the definition's lemmas.) |
| QD17-3 | a move's start, finish, abort | **done 2026-12-02.** `mv_eff`, `mv_does`, `mv_replay_ok`, `mv_traj`: the same method for the three operations on a move. Premise `mv_pre`: a shard is listed under one key at most (`keys_single`, the half of P2's `coll_keys_ok` that reads the keys alone; the acceptance on the view reads it, and no action of these plans breaks it); for a start, the destination replica, if it is in a transfer state, is in this resharding's (QD16's finding, L9's premise for a move); for an abort, the key of the resharding in progress fits the sharding method (`rs_pre`, as for the resharding's own abort). **Start** (`plan_start_transfer`): three states, the start, the move registered, the destination set (`lemma_start_move_points`). **Finish** (`plan_finish_transfer`): the start, the destination set, the move unregistered (`lemma_finish_move_points`). **Abort** (`plan_abort_transfer_scoped`): it aborts the resharding in progress with the move left registered, then unregisters the move. `plan_abort_resharding` now tracks its crash points for any move left registered: `abort_pt(coll, k, keep)`, a half-done abort (`abort_mid`) with `keep` registered still (`kept`, `lemma_done_keeps`: the listing leaves it out), or the abort done (`abort_keep_eff`); with no move left that is QD17-2's trajectory (`lemma_pt_traj_good`). For the move, every such point is a state from which the replay of the move's abort is fine (`lemma_abort_move_traj`: while the resharding is in progress the replay is accepted and aborts to the same collection, `lemma_up_again` / `lemma_down_again`; once it is cleared the replay only unregisters the move); the record's node-local actions change nothing and its last one unregisters the move (`lemma_unreg_traj`). With no resharding in progress the abort is the unregistration alone (`lemma_abort_move_plain`). `plan_transfer` hands the three on (`mv_p1_op`); `replay_rs::replay_move` is Qdrant's `replay_after_crash_converges` for them, every crash point, every state in the scope, no invariant asked. No executable line changed. Verified: all 34 Qdrant modules, 442 verified, 0 errors; gate on `0c44a7d8` green (10,775 verified, 0 errors; logs `~/gate-logs/qd17-3-0c44a7d8`). Controls, twelve, each rejected. Start and finish (six): the start without the destination premise; a start that sets no destination; a finish that keeps the move; a crash point of the start, of the finish, not shown; the replay test without the premise. Abort (six): the crash points allowed to lose the kept move; the fit premise dropped; an abort that keeps the move; the record's crash points not shown; the crash points of the drop not shown; the listing allowed to name the kept move (at `lemma_done_keeps`; the first attempt deleted the lemma's call in the plan and passed, the solver derives that step itself, so the fact was changed instead) |
| QD17-4a | a replica-state change that aborts nothing, with moves registered | **done 2026-12-03 (gate with QD17-4d).** Premise `set_pre`: no ordinary transfer in the collection (`no_transfers`), the shard exists, and the change is no deactivation or the replica takes part in no move (`mv_untouched`) and is not in a resharding state with a resharding in progress (`set_plain`). Then Qdrant's filter lists nothing (shown from the trusted listing in `plan_set_shard_replica_state`), the plan is its one action, accepted exactly where `set_accepts` says, and its two states are good (`set_good`: the effect from the point is the goal, and the point is the goal or the plan is accepted there; `lemma_set_points`). `replay_rs::replay_set`. `rmove` narrowed to `sync: true` with `lemma_move_name` (note 4 below; all 34 modules still verify, 443). The function's rlimit 40 -> 80 (a fourth case in the loop's invariant). No executable line changed. Controls, six, each rejected: the premise without `no_transfers`, without `mv_untouched`, without the resharding-state clause, without the shard; an effect that sets nothing; a crash point not known to be accepted |
| QD17-4b | a deactivation that aborts the resharding first (the replica in a resharding state; or its shard missing and named by the resharding) | **done 2026-12-03 (gate with QD17-4d).** The resharding's abort now tracks its crash points for any replica it does not give back too: `abort_keep_eff(coll, k, skip, keep)`, `abort_pt(coll, k, skip, keep)` with `unrestored` (that replica is as it was, where its shard still exists), `lemma_again_skip`. `set_pre`, `set_eff`, `set_sure` cover three cases of a deactivation. At a missing shard the resharding names (`set_missing`): the plan is the resharding's abort; premise, its key fits (`fit`); `lemma_set_missing_traj`. Of a replica in a resharding state with a resharding in progress: the abort without that replica, then, if the shard is still there, the replica set dead; premise, the key fits and the replica's moves are the resharding's (`touch_related`), so the abort unregisters them and Qdrant's filter lists nothing afterwards; `lemma_set_abort_traj`. A crash point inside the abort is replayed by the same path, or, if the abort of a scale-up already dropped the replica's shard, by the missing-shard path, which ends in the same collection. `lemma_not_last`: a replica that is not the shard's last source of truth is not one after the abort turned other replicas active, so the replay passes Qdrant's check. Otherwise nothing is aborted (QD17-4a). Acceptance is exact in these cases (`r is Ok <==> set_sure`). `replay_set` covers the three. No executable line changed. Verified: `reshard` (70), the plan, `replay_rs` (5), 0 errors. Controls, eight, each rejected: the replica in other moves; the fit dropped (two cases); the abort allowed to give the replica back; an effect that gives it back (first set at the plan, where it passed through the lemma that states the effect; redone at that lemma); replicas changing freely in `lemma_not_last`; the missing-shard case accepted at any stage; its crash points not shown |
| QD17-4c | a deactivation of a replica in one move | **done 2026-12-03 (gate with QD17-4d).** Premise `set_one`: the replica takes part in exactly one registered move, the key of the resharding in progress fits, and the replica's shard is not the one a scale-up fills (the second premise for a deactivation; without it the move's abort drops the replica's own shard: lead L14, `findings.md`). `set_needs_fix`: where a move names the deactivated replica in any of the three ways Qdrant's two filters read, the proof takes the cancellation fix on every peer (`cancellation_fixed`; design note 2), carried in `set_good` as a parameter so every crash point keeps it. With the fix the filter lists the one move's name once (`lemma_names_once`, `lemma_one_listed`; nothing where the replica is in no move, `lemma_none_listed`), the loop aborts it, and the abort of a move now also ensures its crash points as they are (`mv_abort_eff`, `mv_abort_pt`, on `plan_abort_transfer` and `plan_abort_transfer_scoped`: those of the resharding's abort that leaves the move, then the move unregistered). `lemma_set_move_traj`: each of those points is good. A crash inside the resharding's abort replays by the same path (the move is still registered and still the replica's only one); after the move is unregistered the replay is the plain change. Acceptance stays exact: `set_sure` adds that the resharding in progress can still be aborted (`stage_ok`). `replay_set` takes the fix as a premise where `set_needs_fix` holds. No executable line changed. Verified: `reshard` (76), `plan_abort_*` (6), `plan_set_shard_replica_state` (2), `replay_rs` (5), 0 errors. Controls, eleven, each rejected: the filled shard allowed; more than one move; the listed name allowed twice; nothing listed without the fix; the fix not needed; the key's fit dropped; accepted at any stage; an effect without the abort; an abort effect that keeps the move; abort points without the start; the replay without the fix. (Five of them first passed where they were set: at a caller that assumes the lemma stating the fact, or beside an invariant that implies it. Redone at the definition, verified at the function that depends on it.) **L14 witnessed 2026-12-03 (W15,** `witness/w15_deactivate_filled_replica.rs`**):** without the last clause of `set_one` the deactivation is rejected on replay after 5, 6, 7 of 9 actions (`findings.md`, L14). |
| QD17-4d | the removal of a replica (`UpdateCollection` with one `Remove` and no configuration change) | **done 2026-12-03.** A removal never aborts the resharding first, so it has two cases, not the deactivation's three. Premise `rm_pre`, with the cancellation fix on every peer (as every removal clause before it): no ordinary transfer; the replica takes part in no move, and the plan is its one action; or in exactly one (`set_one`: the key of the resharding in progress fits, and the shard is not the one a scale-up fills, which is L13 and the second premise), and the plan is that move's abort, then the removal. Qdrant's listing for a removal may repeat a name (its trusted contract has no once-only clause); the loop passes over a name that is registered no more, and the proof follows it: every listed name is the one move's (`lemma_rm_listed`), the first is aborted, the others are skipped (`done5`). The crash points are those of the move's abort as they are (QD17-4c's `mv_abort_pt`), each good (`lemma_rm_move_traj`); `rm_good`: the point is the goal (the replay finds no replica and is rejected, leaving the goal), or the plan is accepted there and its effect from it is the goal. Acceptance is exact (`r is Ok <==> remove_accepts_w`). One more premise showed up in the proof, `rm_stable`: the abort of a scale-down turns the replicas in a resharding state `Active`, the removed replica among them (a removal does not leave it out, unlike a deactivation), so `lemma_not_last` now also covers a replica that turned `Active` itself, where it was active already (the scale-down's state) or another replica of the shard is active. What is left out is a replica in the scale-up's state, outside the shard the scale-up fills, in a shard with no active replica: a state P2 excludes. Ensured on `plan_replica_changes` and `plan_update_collection`; `replay_rs::replay_remove`. No executable line changed. Verified: `reshard` (80), `plan_replica_changes`, `plan_update_collection`, `replay_rs`, 0 errors. Gate for QD17-4a to QD17-4d on `a8cb192a` green (10,793 verified, 0 errors, 0 trigger notes; logs `~/gate-logs/qd17-4-a8cb192a`). Controls, nine, each rejected: the filled shard allowed; `rm_stable` dropped; an ordinary transfer allowed; an effect without the abort; a crash point not known to be accepted; a replica turned active with no other active one; more than one move; the replay without the fix; accepted at any stage |
| QD17-4e | the start of an ordinary transfer | **nothing to prove (2026-12-03).** Under the first premise (no ordinary transfer while a resharding runs or a move is registered) a start of an ordinary transfer happens with no move and no resharding: the first slice, where QD4-2a and the host's `retried_one` cover it. Stated in `host.md` with QD17-5 |
| QD17-5 | the host's P1 with moves registered | **done 2026-12-03.** `wide.rs`: the four kinds (a resharding operation; a move's start, finish, abort; a replica-state change; one removal) in one form. `w_view` reads a committed operation; `w_pre` is its premise on the collection, `w_eff` what an accepted plan does, `w_accepts` when it is accepted, and `w_good` what every crash point satisfies: the premise holds there, an accepted replay from there leads to the goal, a rejected one is at the goal. Each kind's own predicate (`rs_good`, `mv_good`, `set_good`, `rm_good`) implies it (`lemma_w_rs`, `lemma_w_mv`, `lemma_w_set`, `lemma_w_rm`). `ConsensusStateMachine::plan` and `plan_collection_meta` ensure it for `w_scope` (the collection exists, the premise holds); `plan_operation` carries it from the cache to storage (`lemma_w_same_hview`); `apply_with_state_machine` ensures `retried_w` beside `retried_one`: a success reaches the goal, a rejection changes nothing, a crash leaves storage at a crash point of the plan (`lemma_w_crash`), aliases and peers kept. `host/retry.rs`, `apply_until_done_w`: any number of crashed attempts, then one that succeeds or is rejected, end where one successful attempt from the first state ends; if every attempt crashed, storage is as it was or at a crash point of the first plan. The step that makes repeated crashes work is `lemma_w_retry`: at a crash point the operation is in the scope again under the same reading, and the replay's own crash points are crash points of the first plan (the predicate reads the state only through the collection, and replacing the collection twice is replacing it once). The theorem is on crash-point predicates, not on action sequences as `apply_until_done` is: a replay's actions are not a suffix of the first plan's here (an abort replays by another path). No executable line changed; no new trusted code. Verified: `wide` (7), `csm` (66), `host::state_machine` (16), `host::retry` (4), 0 errors. Controls, twelve, each rejected: a rejected replay allowed anywhere; an accepted replay allowed to lead anywhere; a crash point without the premise; a retry with the aliases changed; a plan allowed to touch the aliases; a removal without the fix; a removal accepted at any stage; a state change without its premise; a move's goal set to the start; a crash allowed to leave anything; a crash allowed to change the aliases; a success allowed to lead anywhere. (Two of them first passed at the retry loop, which takes the retry lemma's conclusion as given; redone at the lemma. A thirteenth, the scope without `is_distributed` for a resharding or a move, passed for a good reason: a single node rejects those plans and the theorem holds there too. The clause was dropped from `w_scope`.) Gate on `a84bdded` green (10,802 verified, 0 errors, 0 trigger notes; logs `~/gate-logs/qd17-5-a84bdded`). The first run, on `30f6e721`, passed with one trigger note (`wide.rs`, `lemma_w_retry`); `a84bdded` names the trigger. |

**QD17-4, what it needs beyond the two premises (2026-12-02, read from the plans before proving).** The deactivation
and the removal loop over the replica's transfers and abort each (`plan_abort_transfer` on the planned state). Three
facts about that loop are not on the view, or not order-free, so the proof takes them as premises or scope, each
recorded here:

1. **No ordinary transfer beside a resharding or a move** (the first premise, as the user set it, read for the whole
   collection: `transfers` empty where a resharding runs or a move is registered). Without moves and without a
   resharding the first slice's proof applies as it is.
2. **The cancellation fix on every peer** (`cancellation_fixed`, the refinement's premise for a replica in a move):
   without it Qdrant's filter picks other transfers than the replica's own.
3. **A replica in at most one move, where a resharding runs and the deactivation does not abort it first.** With two
   moves the plan's outcome depends on the order of the sorted list: the first abort aborts the resharding and
   unregisters its other moves, and a later name of the list that is gone is an error ("missing transfer"). The
   trusted contract of the sort says it permutes; the order is not in it. Where every move is the resharding's, two
   moves of one replica are always rejected, so the accepted cases have one. (A deactivation rejected for good in
   such a state is not a P1 matter; noted for the findings.)
4. **One registered transfer per move name.** The view keeps a set of moves; two registered transfers that differ in
   `sync` only have one name, the list names it twice, and the second abort is an error. Qdrant builds a resharding
   transfer with `sync: true` (`src/common/collections.rs`), so the scope's `rmove` is narrowed to that: then a
   move's name determines its transfer.

The acceptance of the replay is not characterised exactly either (it would need the order): a crash point is good
when the plan's effect from it is the goal and either it is the goal or the plan is sure to be accepted there
(`sure(x)`, a sufficient condition on the view, with `sure ==> Ok` ensured by the plan).


## 18. QD18: one theorem for the four properties (2026-12-14, the user: join them in `theorem_exec_qdrant`)

Until QD18 the case proved its four properties in five statements that nothing joined
(`verification-summary.md` §1): the run theorem took the peers' boundaries as a premise and concluded the
refinement and P3; P1 was a statement about a loop nothing called, and the run had no restart; P2 was a theorem
of the model; P4 was a postcondition for one entry. QD18 makes `theorem_exec_qdrant` (`host/dist_bridge.rs`) the
one statement: its premise is a run driven by the entry point, and its conclusion carries the refinement, P3, P1,
P2 and P4. No specification changed (`dist.rs`, `model.rs`, `safety.rs` are as they were), no library file
changed, no executable line changed, no trusted item was added.

**The run, driven** (`p_driven`). A peer's run is the manager as the host builds it (`p_init`: an empty log and
empty records, its index, the configuration's start as the log's and as storage's compared part, the shared
context, a cache coupled with storage) followed by steps (`p_step`), each one of three:

- a call of `apply_entries` in scope (`entry::entries_pre`: D8 and no configuration change in the queued range),
  by its contract `entry::applied_entries`, which the function now ensures as one predicate: the context and the
  log's constants stay, the log grows, and `agree_inv`, `io_inv`, `rx_inv` hold again. It holds whatever the call
  returns, so a call that fails with a service error in the middle of an entry's plan is a step;
- a restart (`restarted`): what is on disk stays (the table of contents and the persistent state, with the apply
  queue's cursor; the WAL), the log and the records are history, and the cache is rebuilt from storage
  (`CachedStateMachine::new`) or marked for it;
- the host's bookkeeping between calls (`hosted`): the WAL and the apply queue change, nothing else.

`lemma_p_driven` gives the boundaries the old premise asked for (`p_run_ok`: `p_bound` at every point), by
induction from `p_init` along the steps. So the theorem no longer assumes the coupling at the boundaries; it
assumes that the run is made of these steps (D3), and reads the coupling off the entry point's contract.

**P1 in the run: the reading waits for the replay** (`protocol/Qdrant/dist_log.rs`, `aread`). Until QD18 the
agreement log's reading stopped at the first application that did not complete. Now a failed application of an
operation that may be attempted again leaves the reading waiting for that operation (`ARead::pend`): the node's
state and the log stay; a further failed attempt of the same operation keeps it waiting; the attempt that completes
is the operation's one `Apply` segment, certified at the node state where the first attempt began (the handle's
`certify`, as before: `lemma_aread`). An application of another operation while it waits, or a failure where no
replay is covered, ends the reading as before. The spec has no action for a failed attempt and none was added: a
failed attempt is no step, and the operation is applied once.

Where a replay is covered (`Retry::retriable`, for the machine `QM` in `host/agreement.rs`): P1's scope and
premises at the state where the first attempt begins (`replay.rs`: `p1_scope`, `p1_premises`, which exclude L9,
E1, E1b, E1c and ask P2's invariant there), for an operation that is not a deletion and not one the model does
not see.

The coupling (`agree_inv`, now `agree_core` of the reading, the shared context, the log's start, the driver's
invariant and storage; opaque, so the driver's code carries it whole) says, while the reading is alive: the
driver's invariant holds; if the reading waits for nothing, storage's compared part is the reading's state; if it
waits for `o`, storage is where failed attempts of `o` leave it (`retry_pt`: the compared part where the first
attempt began, or a point on the trajectory of the first attempt's plan with the aliases and the peers kept: the
invariant of `retry::apply_until_done`'s loop).

`lemma_retry_step` is P1 at the reading: from such a storage one more attempt either completes, and then storage's
compared part is the machine's step from the state where the first attempt began (`rp::lemma_p1_retry`: the replay
reaches the goal, or is rejected because the crash had reached it), or fails again, and storage is again such a
point (`rp::lemma_shaped_prefix`). `lemma_agree_step` is the coupling over one application of
`apply_normal_entry`, from `apply_with_state_machine`'s postconditions (`applied_one`, `retried_one`,
`stuttered_one`, `p3_one`, and the two new ones below). In the theorem, a peer is *settled* when its reading is
alive and waits for nothing; P3 is concluded for settled peers, at the end against the committed sequence and at
every point of the run against the operations the peer applied, so a peer that crashed in the middle of a plan,
restarted and replayed is in the conclusion with one application of the operation.

`retry::apply_until_done` itself is still called by nothing: it is the same argument as a loop over one manager,
and the run uses its lemmas, not the function.

**P2 along the run.** `m_pre(h, o)`: the refinement's premises for a committed operation at a compared part (the
model does not see it, or reads it as a step whose premises hold: `premises_w`). `m_scoped(c, s0, ops)`: `s0`
satisfies P2's invariant and every operation of `ops` meets `m_pre` where it is applied. The coupling's second
clause: while the reading is alive, if the operations it applied are `m_scoped`, its state satisfies `safety::inv`;
and if it waits for `o` and `o` meets `m_pre`, so will the state after `o`. It is kept by `lemma_p2_direct` (a
completed application: the model's step by `applied_one` and `theorem_p2_step`, a stutter by `stuttered_one`, a
rejection) and `lemma_p2_first` (a first failure: the goal of the replay satisfies the invariant). The second
needs a fact the driver did not state: `p2_one`, a new postcondition of `apply_with_state_machine`, says that for
an operation P1 covers that the model reads as a step under its premises, the plan's state-changing actions lead
to a state that satisfies the invariant (the plan refines the step: one more line in the loop's invariant, proved
where the plan is returned). The theorem concludes, for every point of every peer's run: the operations applied
are a prefix of the committed sequence, and if the peer is settled and they are `m_scoped`, the model's view of
its storage satisfies `inv`. `m_scoped` is a condition in the conclusion, not a premise of the theorem: the
theorem still has no premise about operations.

**P4 along the run.** Three conclusions. At every point of every peer's run the answers handed to the notifier
are the results of the applications the log closed, in order (`io_inv`). At the end, a peer's `j`-th answer that
is not a service error is the answer to the `j`-th committed operation with the result of the peer's application
of it, and it is in the network of the spec's last state (`lemma_sent_in_net`: a send a log records joined the
network when its segment ran); every such answer is one of these while the reading is alive. And at every point of
the behavior an answer in the network names the committed operation at its index and its sender had applied it
(`theorem_apply_safety` at every state of the behavior, not only the last).

**The message reading changed (T3, out).** `replies_sent` read the `j`-th answer of the send record as the
peer's answer for its `j`-th operation. With replays the record also holds the service errors the failed attempts
were answered with, so the reading is now: the `j`-th answer that is not a service error (`agreement::cans`). A
service error is no message of the spec. This is what `responded_one` already said of one entry (a service error
makes no claim; the entry is applied again); Qdrant does tell the client of the error before any application
completed, and P4 does not cover that answer.

| Step | What | Status |
|---|---|---|
| QD18-1 | the reading with replays (`aread`, `takes`, `waits`, `comp`; `lemma_aread_run`), the coupling (`agree_core`, `retry_pt`), `lemma_retry_step`, `lemma_agree_step` | done 2026-12-14 |
| QD18-2 | P2 at the reading (`m_pre`, `m_scoped`, `lemma_p2_direct`, `lemma_p2_first`); `p2_one` and "a rejection leaves the cache unmarked" as postconditions of `apply_with_state_machine` | done 2026-12-14 |
| QD18-3 | the step contract `applied_entries` ensured by `apply_entries`; `p_init`, `restarted`, `hosted`, `p_step`, `p_driven`; `lemma_p_driven` | done 2026-12-14 |
| QD18-4 | the theorem: the old conclusions for settled peers, P3 and P1 along the run, P2 along the run, P4 (three conclusions) | done 2026-12-14 |
| QD18-5 | the twenty iterator chains verified as loops against their contracts (`iter_chains.rs`, `plan.rs`; `port-audit.md` QT23), none found false; `apply_entries_impl` at the default resource limit; `plan_set_shard_replica_state` from `rlimit(80)` to the default too (its loop's invariant and its postcondition opaque, the plan's end in `lemma_set_dead` and `lemma_set_live`; `port-audit.md` QD18); one trusted axiom added (`axiom_string_ord`) | done 2026-12-15; no function of the port is above the default resource limit |

**What is not joined, and why.**

- *A failed attempt outside the first slice's P1* ends the peer's reading, as every failure did before. Not
  covered: a deletion (P1 states the view; the aliases a replayed deletion leaves are not proved equal to those
  one deletion leaves, which P3's compared part needs); the operations of `wide.rs` (resharding, moves, and the
  first slice's with moves registered: `retried_w` and `apply_until_done_w` prove the replay on the collection's
  view under `w_pre`, and what is missing is the lemma that takes `w_end` to the machine's step `p3_next` and
  the trajectory's crash points to a `retry_pt` of their own).
- *The event log's refinement* (`theorem_events_refine`) is not a conclusion: the model-level reading of the log
  (`hist`, `node_inv`, `events_inv`) reads a failed attempt as `Unknown` and claims nothing after it, and
  `apply_entries` keeps `events_inv` only when it returns `Ok`. P2 does not go through it any more (it goes through
  the agreement log's reading), so nothing in the theorem depends on it.
- *The restart is a model of one.* The port has no constructor and no start-up code; `restarted` says what a
  restart keeps and loses, and that Qdrant's restart is that is D3.
- *A crash that is not a failed call* (the process dies between two actions of a plan, with no error returned, no
  close recorded and no answer) is not a step of the run: the run's points are the returns of calls.

**Negative controls** (`scripts/qdrant/negative_controls.py`, `qd18-*`; each must fail): a replay without P1's
premises; a replayed deletion; the reading taking another operation while it waits; a service error's answer read
as an answer of the spec; P2 without the premises on the operations; a restart that does not keep storage; a start
whose storage is not the configuration's; `assert(false)` in the branch of a crash during a replay. The anchors of
`qd9-noscope` and `qd9-incomplete` moved with the reading.

**What ran (2026-12-14).** Code of commit `0f56f3d2`, Verus 0.2026.12.11 with `--cfg vstd_hash_wf`, default
resource limit, whole crate: 13,294 verified, 0 errors, exit 0, no trigger notes. The four lints pass. The eight
`qd18-*` controls and `qd9-noscope`, `qd9-incomplete`, `qd9-vacuity` were run on `0f56f3d2` (module runs) and all
fail. `qd9-vacuity` (`assert(false)` at the end of `theorem_exec_qdrant`) fails by exceeding the resource limit,
not by a failed assertion, so it is weaker evidence than the others; `qd18-vacuity` fails by a failed assertion.
The other controls of the script were not rerun; `qd12-vacuity` and `qd12-mv-vacuity` had lost their anchors in
`plan.rs` before this step.

## 19. QD19: the shard-key and peer operations (2026-12-15/16, the user: bring the five trusted plans in)

Five plans were trusted since QD2-c and outside every theorem: `plan_create_shard_key`, `plan_drop_shard_key`,
`plan_add_peer`, `plan_remove_peer`, `plan_remove_peer_from_collection`. QD19 gives the model their four
operations (approved by the user; `spec.md` §6), verifies the five plans, and proves for each that an accepted plan
is the model's step under stated premises, and so keeps P2. It does not bring them into the run of
`theorem_exec_qdrant`.

**Step 1: what Qdrant checks** (`findings.md`, "Findings from the shard-key and peer operations"). Read at the pin
and probed with two tests on the unmodified pin (W16, W17; both fail on their intended P2 assertion):

- `RemovePeer` removes the peer's replicas with no check for a shard's last source of truth (K6, witnessed at the
  CSM level). The API handler refuses a peer that holds shards unless `force` is given, and `force` is documented
  to do this: an observation, not a bug. A race between that check and the apply was read, not witnessed.
- `DropShardKey` leaves the ordinary transfers of the dropped shards registered (K7, witnessed at the CSM level;
  the proposer does not check it either). K3's shape.
- `CreateShardKey` accepts an empty replica list (L15; Qdrant's TODO; the proposer never builds one), replicas in
  `Partial` (L16; intended), and picks ids from the keys' lists, not from the shards (L17; shown on a constructed
  state).

**The model** (`model.rs`, `actions.rs`, `p2.rs`; `spec.md` §6). `CreateShardKey`, `DropShardKey`, `AddPeer`,
`RemovePeer`, each with the guard P2 needs (new ids, non-empty lists and a source-giving state; no transfer names a
dropped shard; no shard loses its last source). Four storage actions were added to the action alphabet
(`PutShards`, `RemoveKey`, `AddPeer`, `RemovePeer`), and `op_coll` covers the two peer operations. No existing
operation, guard or invariant changed, and no state field was added. `theorem_p2_step` covers the four.

**The coupling** (`couple.rs`). `CreateAndRegisterShards` with any number of shards and `RemoveShardKey` are now
read as model actions (`PutShards`, `RemoveKey`; before, the first was read only with one shard and the second not
at all). `AddPeer` and `RemovePeer` change the peers, which the compared part keeps as addresses that `hstep`
leaves alone; so they are read at a level of their own (`act_view_p`, `refines_p`, `theorem_plan_keeps_p2_p`) and
the `_w` names and the compared-part machinery keep their meaning. `apply_action` proves the view after each of
the four actions (a new postcondition for the peers' reading; proof text in the arms of `CreateAndRegisterShards`,
`RemoveShardKey`, `AddPeer`, `RemovePeer`; no executable line changed).

**The plans** (`csm/state/plan.rs`, `keys.rs`, `iter_chains.rs`; rewrites in `port-audit.md`, QD19). All five are
verified at the default resource limit, with no `assume`, no `admit` and no resource-limit attribute. Eight
trusted helpers were added (`port-audit.md`): five error constructors, the URI parse, the comparison of two shard
keys, and `shard_id_add` for Qdrant's unchecked sum of shard ids.

| plan | contract | premises of the refinement |
|---|---|---|
| `plan_add_peer` | an accepted plan refines `AddPeer` (`refines_p`); it is empty or one `AddPeer`; an error is a service error | none |
| `plan_create_shard_key` | an accepted plan is one `CreateAndRegisterShards` and refines `CreateShardKey` as `create_key_view` reads it (the collection resolved, the ids from `key_base`, the default state from the node's `is_distributed` and the peers' versions) | `create_key_pre`: the ids fit `u32`; every placement entry lists a peer (L15); the state is a source of truth (L16); no shard has one of the new ids (L17) |
| `plan_drop_shard_key` | an accepted plan refines `DropShardKey`; its actions create and drop no collection | `gate_w` and `drop_key_pre`: no resharding of the key's ring in progress; no transfer or move names a shard of the key (K7) |
| `plan_remove_peer_from_collection` | with the peer idle in the collection, the actions are in the scope and lead to the model's `without_peer`; they create and drop no collection | `gate_w` and `peer_idle` |
| `plan_remove_peer` | an accepted plan refines `RemovePeer` (`refines_p`) and ends with the `RemovePeer` action | `gate_w` and `remove_peer_pre`: in every collection the peer is idle and no shard loses its last source (K6) |

`ConsensusStateMachine::plan` states them together (`keys::keys_refines`), and `keys::theorem_keys_p2` concludes
P2 for one plan: from a state that satisfies the invariant, under the premises, the plan's actions lead to a state
that satisfies it.

**Not done, and why.**

- *The run theorem.* The four operations are not in `m_pre` / `m_scoped`, `p3_scope` or the P1 scopes, so
  `theorem_exec_qdrant` says nothing of a run that applies one (a peer's reading ends there, as before). For the
  peer operations this is structural: Qdrant applies them through configuration-change entries only, the port's
  handler of those is trusted, and the run excludes them (`no_conf_changes`). For the shard-key operations three
  things are missing: the model's reading of `CreateShardKey` depends on the node's `is_distributed`, which
  `op_view_w(s, o)` and `m_pre` do not carry; `p3_next` (the compared part after the operation, as a function) is
  not defined for them; and the compared-part step `hstep` would have to be checked for `PutShards` and
  `RemoveKey` along P3's proof.
- *P1* (a replay after a crash) for the four operations: not attempted. `CreateShardKey` replayed after its one
  action finds the key present and is rejected with a bad request (read in the plan, not run), which a replay
  would have to read as done; that reading was not built.
- *Forced aborts.* `DropShardKey` with a resharding of the key's ring in progress, and `RemovePeer` of a peer that
  drives a resharding, call `plan_abort_resharding` with `force`, for which that function has no contract. The
  plans' bodies are verified on those paths; their refinement is not. The model has the forced abort
  (`abort_resharding_forced`) and P2 is proved for it.
- *A peer in transfers or moves.* The model's `RemovePeer` aborts them; the plan's loop over the peer's transfers
  is verified to run but not proved to refine the model (the premise `peer_idle` excludes it).
- The witnesses are at the CSM level; none was run on a cluster or through the API. K6's race was not witnessed.
- The VIR dump behind two figures of `verification-summary.md` was not redone (§5 there).

**Controls** (`scripts/qdrant/negative_controls.py`, eight `qd19-*`): the model's P2 proof fails without each of
the four guards in bold in `spec.md` §6 (empty replica list, state, a named shard, the last source); the
refinements fail without the premises on new ids, on named shards and on the last source; `assert(false)` at the
end of `RemovePeer`'s refinement lemma fails.

**What ran (2026-12-16).** Code of commit `a40d2347` (branch `qdrant-ops`, with `origin/main` 14e50287 merged in),
Verus 0.2026.12.11 with `--cfg vstd_hash_wf`, default resource limit, whole crate
(`verus --crate-type=dylib --expand-errors --cfg vstd_hash_wf src/lib.rs`): 13,482 verified, 0 errors, exit 0, no
trigger notes (14e50287 alone: 13,435). The four lints and `trust_loc.py qdrant --groups` exit 0. The eight
`qd19-*` controls were run on `a40d2347` (module runs) and all fail, seven by a failed assertion or precondition
at the place the mutation aims at (`evidence/qd19-controls.txt`). In the run of `qd19-drop-pre` the intended
assertion in `plan_drop_shard_key` fails, and `plan_set_shard_replica_state`, which the mutation does not touch,
also exceeded the resource limit once; it verifies on the unmutated tree (three runs: one module run, two
whole-crate runs), so its margin under the default limit is small. The other controls of the script were not
rerun.

