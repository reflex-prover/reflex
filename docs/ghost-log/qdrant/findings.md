# Qdrant CSM: findings

Bugs and leads of the Qdrant case (`roadmap.md` §5), with their witnesses. A witness is a test appended to a CSM test
module of an experiment tree at the pin (`scripts/bench/qdrant/witness/run.sh`); its output is in
`evidence/qd1-runs.txt`. None is reported upstream.

| Id | Property | Affected | Status | Kind |
|---|---|---|---|---|
| E1 | P1 (a partially applied operation is never rejected) | the pin | #10894 open (flaky proptest); the authors' own test asserts the rejection | known |
| E1b | P1 | the pin | #10894 covers replica removal only, and the authors' test exempts only that | E1's mechanism on `SetShardReplicaState(Dead)`; witnessed at the CSM level (W5) |
| E1c | P1 | the pin | #10885's mechanism; its fix (#10887) covers replica removal only; no report found (2026-11-09) | witnessed at the CSM level (W6) |
| K1 | P2 (every shard keeps an Active replica) | the pin | no report found (2026-11-08 searches) | lead, witnessed at the CSM level (W1); host-level witness pending |
| L8 | P2 (one transfer per name), P3 (agreement) | the pin | no report found (2026-11-09 searches) | witnessed at the CSM level (W3); a premise of the refinement |
| L9 | P1 (a partially applied operation is never rejected) | the pin | no report found (2026-11-09 searches) | witnessed at the CSM level (W4) |
| K2 | P2 (every shard has a source of truth) | the pin | not searched yet | from QD12 (resharding); witnessed at the CSM level (W7); a premise of the refinement (R2), whose removal fails the proof |
| K3 | P2 (transfers name existing shards) | the pin | not searched yet | from QD12; witnessed at the CSM level (W8, the finished scale-down); a premise of the refinement (R2), whose removal fails the proof |
| L10 | P2 (shard keys), data | the pin | not searched yet; Qdrant's own TODO | from QD12; witnessed at the CSM level (W9); a premise of the refinement (R3), whose removal fails the proof |
| L11 | availability | the pin | Qdrant's own TODOs | read, low priority; the panics are logged in the port (QT21) |
| K4 | P2 (every shard has a source of truth) | the pin | not searched yet | from QD12-5 (moves); witnessed at the CSM level (W10); a premise of the refinement |
| K5 | P2 (every shard has a source of truth) | the pin | not searched yet | from QD12-5; witnessed at the CSM level (W11); a premise of the refinement |
| L12 | availability (a deactivation rejected) | the pin | not searched yet | from QD12-5g; read, no witness; needs a move left over from an earlier resharding (K3, K5); low priority |
| L13 | P1 (a partially applied operation is never rejected) | the pin | #11696, opened 2026-11-24 (the authors' proptest, on a state they say a real cluster cannot reach) | known upstream; from QD16 (the widened probe W13, 1,884 crash points) eight days later; W14 reaches it by accepted operations only |
| L14 | P1 (a partially applied operation is never rejected) | the pin | not searched yet (same mechanism as #11696) | from QD17-4c (the proof's premise `set_one`); **witnessed 2026-12-03 (W15)**: rejected on replay after 5, 6, 7 of 9 actions ("Not found: shard 2"); L13's mechanism through `SetShardReplicaState` |
| K6 | P2 (every shard has a source of truth) | the pin | documented: the API refuses unless `force` is given | from QD19; witnessed at the CSM level (W16); with `force` it is Qdrant's documented behaviour, so an observation, not a bug; without `force` only a race between the handler's check and the apply could reach it (read, not witnessed); a premise of the refinement, whose removal fails the proof |
| K7 | P2 (transfers name existing shards) | the pin | not searched yet | from QD19; witnessed at the CSM level (W17a); the proposer does not check it either (read); K3's shape through `DropShardKey`; a premise of the refinement, whose removal fails the proof |
| L15 | P2 (every shard has a source of truth) | the pin | Qdrant's own TODO | from QD19; witnessed at the CSM level (W17b); the proposer never builds such an operation (read): a proposer's duty; a premise of the refinement |
| L16 | P2 (every shard has a source of truth) | the pin | by design (the API allows `Partial`; Qdrant's own test uses it) | from QD19; observed at the CSM level (W17c); an intended deviation from P2 as the model states it; a premise of the refinement |
| L17 | P2 (shard keys), data | the pin | not searched yet | from QD19; observed at the CSM level on a constructed state (W17d); reachability by accepted operations not searched; a premise of the refinement |
| L5 | P3 (agreement) | the pin | by design (`NodeContext` doc) | premise to state |
| L6 | P4 (responses) | the pin | — | checked: by design (Qdrant's own test); P4 states it |

**Upstream drafts (2026-11-09, not posted).** `reports/upstream-drafts/qdrant/`: 01 E1c (with the verified patch), 02
K1 with L8 and E1b (one cause, three consequences; no patch), 03 L9. Their tests fail on `dev` 2cf6695c5, where the
code is unchanged since the pin; 01's passes with its patch (`evidence/qd6-upstream-drafts.txt`).

## E1: a replay after a crash rejects a partially applied replica removal (#10894)

`plan_replica_changes` (`state/plan.rs:201-290`) validates each replica removal against the collection's state
when the operation is planned. The plan then aborts the transfers that involve the removed replica, and the abort
marks the transfer's destination `Dead` (a sync transfer) or removes it (a move). After a crash past the abort and
before the removal, the replay validates again. The destination no longer counts as Active, so the removed replica is
now "the last source of truth", and the replay is rejected. This breaks the module's first rule.

**What the authors know.** `tests/replay.rs` exempts this case (`replica_removal_guard_may_reject`, "until
validation is fixed in both implementations"). `ops/update_collection.rs`'s
`update_collection_replica_change_guard_rejects_partial_replay_case` asserts exactly three partial rejections on the
state below.

**Run.** With the exemption off, 20,000 proptest cases pass (`e1/run.sh guard 20000`). The case needs a transfer
whose destination is Active, which the generator rarely builds, so random search does not find it. The authors'
deterministic test covers it.

**In the proof (QD4-2d).** P1 for one replica removal is proved at the code under premise `e1_free` (`replay.rs`,
`replay_update`). Without it, the proof fails at one place: after a crash past the abort's discard, the replay must be
accepted (`evidence/qd4-diagnostics.txt`).

## E1b: a replayed deactivation of a transfer's source is rejected (E1 through `SetShardReplicaState`)

`plan_set_shard_replica_state` has E1's shape. It checks "is this the last active replica" on the state before the
operation; then, for `Dead`, it aborts the transfers the replica takes part in, and an abort marks the destination
`Dead`. When the destination was Active, a crash after the abort leaves a state in which the replica is the last
active one, and the replay is rejected. The authors' test exempts only the removal (`replica_removal_guard_may_reject`
matches `UpdateCollection`), so this case breaks their own property.

**Witness W5** (`witness/w5_deactivate_replay_rejected.rs`, on the pin, `evidence/qd4-witnesses.txt`). Shard 0: 42
Active; 43 the destination of a sync transfer from 42, set Active; 44 `Initializing`, a founding replica, so the
uncrashed result keeps a source of truth and K1's premise holds. Then `SetShardReplicaState(42, Dead, from
Active)`:

```
W5 goal: replicas={43: Dead, 42: Dead, 44: Initializing}
W5 replay after 2 of 5 actions: ok=false, reached_goal=false, error: Wrong input: Cannot deactivate the last active replica 42 of shard 0
W5 replay after 4 of 5 actions: ok=false, reached_goal=false, error: Wrong input: Cannot deactivate the last active replica 42 of shard 0
```

**In the proof (QD4-2d).** P1 for `SetShardReplicaState` is proved at the code under premises `e1b_free` and
`e1c_free` (`replay.rs`, `replay_set_state`). Without `e1b_free`, the proof fails at one place: after a crash past the
abort's discard, the replay must be accepted (`evidence/qd4-diagnostics.txt`).

After the crash at 4, the transfer is aborted and 43 is `Dead`, but 42 stays `Active`. Qdrant proposes `Dead` for
a replica that failed to apply updates, so a replica that missed updates keeps serving.

## E1c: a replayed deactivation of a transfer's destination is rejected (#10885 on `SetShardReplicaState`)

A transfer's destination that fails to apply updates is deactivated: its peer proposes `SetShardReplicaState(dest,
Dead, from Partial)`. The plan aborts the transfer, whose first state change discards the destination itself (`Dead`
for a sync transfer, removed for a move), and only then unregisters it; the operation's own `SetReplicaState(dest,
Dead)` comes last. After a crash past the discard, the replay checks `from_state` against a replica that is no longer
`Partial`, and rejects. The transfer stays registered, its driver already stopped.

This is the mechanism of #10885 (closed): there, a replica removal aborted a transfer that removed the same replica
before unregistering it. Its fix, #10887, added `AbortTransferScope::skip_replica`, so that the removal's abort
leaves the removed replica alone. `plan_set_shard_replica_state` still calls `plan_abort_transfer` with the default
scope, so the deactivated replica is discarded by the abort.

**Witness W6** (`witness/w6_deactivate_destination_replay.rs`, on the pin). A stream-records transfer from 42 to 43
(43 `Partial`), then `SetShardReplicaState(43, Dead, from Partial)`:

```
W6 sync=true: replay after 2 of 5 actions: ok=false, reached_goal=false, transfers before replay=1, error: Wrong input: Replica 43 of shard 0 has state Some(Dead), but expected Some(Partial)
W6 sync=false: replay after 3 of 6 actions: ok=false, reached_goal=false, transfers before replay=1, error: Wrong input: Replica 43 of shard 0 has state None, but expected Some(Partial)
W6 sync=false: replay after 5 of 6 actions: ok=false, reached_goal=false, transfers before replay=0, error: Wrong input: Replica 43 of shard 0 has state None, but expected Some(Partial)
```

**In the proof (QD4-2d).** Premise `e1c_free` of `replay_set_state`. Without it, the proof fails at the same place as
without `e1b_free`, through the `from_state` check (`evidence/qd4-diagnostics.txt`).

Unlike K1, L8, E1 and E1b, this needs no unusual state: a running transfer whose destination fails is enough.
The authors' generator has not produced it, or the failure would show in `replay_after_crash_converges`.

## One enabling step behind K1, L8, E1 and E1b

Each needs a transfer's destination to leave its transfer state while the transfer stays registered, which
`SetShardReplicaState` allows at any time (`activate_shard` after a shard snapshot recovery proposes it). K1 and E1/E1b
need the destination Active; L8 needs it out of a transfer state. A plan that ends or aborts the transfer when its
destination is set to anything but its running state would close all four. This is a direction for the report, not
a fix we have verified.

## K1: removing the source replica during a transfer to an Active destination leaves no Active replica

**The input.** The suite's own two-peer state (`transfer_state`: shard 0 Active on peer 42, peers 42 and 43 at
1.18.0) and three committed operations:
1. A transfer of shard 0 from 42 to 43 starts; 43 becomes `Partial`.
2. `SetShardReplicaState(43, Active, from Partial)` is accepted. `plan_set_shard_replica_state`
   (`state/plan.rs:1524-1653`) does not look at registered transfers.
3. `UpdateCollection` removes 42's replica. The guard sees two Active replicas and accepts.

**What happens.** The plan of step 3 aborts the transfer, which marks 43 `Dead` (sync) or removes it (move). Then it
removes 42. Shard 0 ends with no Active replica: `{43: Dead}`, or no replica at all.

**Witness W1** (`witness/w1_remove_source_during_transfer.rs`), on the pin:

```
W1 sync=true:  ... before remove: replicas={43: Active, 42: Active}, transfers=1 | remove ok=true | after: replicas=Some({43: Dead}), transfers=0, active replicas=0
W1 sync=false: ... before remove: replicas={43: Active, 42: Active}, transfers=1 | remove ok=true | after: replicas=Some({}), transfers=0, active replicas=0
```

This is the state of the authors' E1 test, reached by operations. The authors' test runs it with crashes and
asserts that the uncrashed plan "should be accepted". With no crash, the result breaks P2.

**Two variants (witness W2, `witness/w2_k1_variants.rs`, on the pin).** Each starts the same way (a sync
transfer from 42 to 43, then 43 set Active) and takes the source away differently:
- **(b)** `SetShardReplicaState(42, Dead, from Active)`. This is what Qdrant proposes when a replica fails updates. 42
  is not the last active replica, so the guard passes. Deactivating 42 aborts its transfers, which marks 43 `Dead`.
  The result is `{42: Dead, 43: Dead}`.
- **(c)** `SetShardReplicaState(42, Partial, from Active)`, then `AbortTransfer`, which is what a failed transfer
  driver proposes. The abort marks 43 `Dead` and has no guard. The result is `{43: Dead, 42: Partial}`.

```
W2 (b) deactivate the source: ok=true -> replicas={42: Dead, 43: Dead}, source of truth=false
W2 (c) source to Partial ok=true, then abort ok=true -> replicas={43: Dead, 42: Partial}, source of truth=false
```

All three share one root cause. A transfer abort discards its destination's copy without asking whether that copy
is the shard's last source of truth, and the guards before it look at the state before the abort. In the model
(`spec.md` §2, decision S1), the guard is stated of the state after, so every one of the three operations is
rejected there.

**Reachability outside the CSM (read, not run).** Step 2 has a real proposer. After a shard snapshot recovery on a
peer, `activate_shard` (`content_manager/snapshots/recover.rs:28-55`) proposes this peer's replica `Active` with
`from_state: None`. It is reached from the public shard-snapshot recovery API (`src/common/snapshots.rs:389-399`),
always for a partial recovery. So the sequence is:
1. replicate or move a shard from A to B;
2. recover a shard snapshot on B while the transfer runs;
3. remove A's replica.

All three steps are operator actions. A host-level witness on a 3-node cluster is QD6 work.

**Upstream (2026-11-08).** No issue or PR found: searches for "remove replica transfer active", "last active
replica", "no active replica", "drop replica during transfer" and "is_last_source_of_truth". Related: #10885 (closed;
a replay-safety failure of replica removal during a transfer abort), and the TODO at `state/plan.rs:209-212` (a batch
of removals is each checked against the initial set). K1 is a single removal.

**In the refinement (QD3-3, 2026-11-09).** K1 is where the plans and the model part. The refinement of
`ConsensusStateMachine::plan` holds under premise `k1_free` (`couple.rs`): the abort, the deactivation or the removal
leaves every shard a source of truth, which is the model's guard. Without the premise, the proof fails at the three
operations and nowhere else (`evidence/qd3-diagnostics.txt`).

## L8: a second start under a registered transfer's name adds a second record

`validate_transfer` (`state/plan.rs:1937`) accepts a `Start` whose name (shard, source, destination) is already
registered, if the destination replica is not in a transfer state (`:1984`). The proposer-side copy explains why
(`collection/src/shards/transfer/helpers.rs:113-121`): this re-applies the same start after a crash. The check
cannot tell a re-application from a different transfer with the same name. `RegisterTransfer` inserts the new
`ShardTransfer` into a `HashSet`, so when the new start differs in `sync`, `method` or `filter`, the set holds two
records under one name.

Every later lookup by name (`transfer_by_key`, `:1865`) then takes whichever record the set's iteration finds first.
The set is std's `HashSet` (`collection_state.rs:25`), whose iteration order is random per process, so peers can
take different records. An abort reads the found record's `sync` (`plan_abort_transfer_record`, `:1486`): one peer
would mark the destination `Dead` while another removes it.

**How the state arises.** The destination must leave its transfer state while the transfer stays registered. That
is K1's step 2: `SetShardReplicaState(destination, Active)`, which `activate_shard` proposes after a shard snapshot
recovery. A second move or replication request for the same shard and peers, with another method or the other kind,
follows.

**In the refinement.** The model's `StartTransfer` requires that the name is not registered (one record per name is
part of P2). The refinement takes this as premise `l8_free`. Without it, the proof fails at the start and nowhere
else (`evidence/qd3-diagnostics.txt`).

**Witness W3** (`witness/w3_two_records_one_name.rs`, on the pin, `evidence/qd4-witnesses.txt`). Steps 1 to 3 as
above (a sync stream-records transfer, the destination set Active, then a snapshot move under the same name). Then
the abort by name runs on 64 copies of the state whose transfer set was rebuilt with a fresh `RandomState`, as a
peer that loads the collection has:

```
W3 second start under the same name: ok=true, records under the name=2
W3 abort on 64 peers with rebuilt transfer sets: replica 43 afterwards -> {"None": 30, "Some(Dead)": 34}
```

The same committed operation removes the replica on some peers and marks it `Dead` on others, so the peers' cluster
states diverge (P3). A cluster witness is QD6 work.

## L9: a start whose destination already is in a transfer state is rejected on replay

P1, the module's first rule, says that a partially applied operation is never rejected on replay. `validate_transfer`
checks the destination's state only when the transfer's name is registered (`state/plan.rs:1984`), so a start to a
destination that already is `Partial`, `Recovery` or `ManualRecovery` is accepted. Its plan is `RegisterTransfer`,
then the destination's `SetReplicaState`, then the driver. After a crash past `RegisterTransfer`, the replay finds
the name registered and the destination in a transfer state, and rejects the start as "already involved". The
transfer stays registered: its destination never reaches the running state, and no driver is spawned.

**Witness W4** (`witness/w4_start_replay_rejected.rs`, on the pin). Variant (a): 43 set `ManualRecovery`, then a
stream-records start (running state `Partial`). Variant (b): 43 set `Partial`, then a snapshot start (running state
`Recovery`).

```
W4 ManualRecovery/StreamRecords: replay after 1 of 3 actions: ok=false, reached_goal=false, error: Bad request: Shard 0 is already involved in transfer 42 -> 43
W4 Partial/Snapshot: replay after 1 of 3 actions: ok=false, reached_goal=false, error: Bad request: Shard 0 is already involved in transfer 42 -> 43
```

The authors' `replay_after_crash_converges` checks exactly this, and does not exempt `Start`. Its generator does not
build a destination in a transfer state without a transfer.

**How the destination gets there.** A collection snapshot recovery on a peer proposes `ManualRecovery` for the
peer's replicas (`Partial` when some peer runs a version before 1.16.4, `snapshots/recover.rs:243-275`) while it recovers. A start to that peer
in this window is accepted.

**In the proof (QD4-2a).** P1 for a start is proved at the code under premise `l9_free` (`replay.rs`,
`replay_start`, since QD4-2b `replay_transfer`: the authors' test, verified). Without the premise, the proof fails at one place: the replay after
`RegisterTransfer` must be accepted (`evidence/qd4-diagnostics.txt`).

## L5: plans read node-local configuration

`NodeContext` (`consensus_state_machine/mod.rs`) says: "These come from this node's config, not from consensus, so
two peers can read different values for the same operation". Plans read:
- `max_collections`, which can reject `CreateCollection` on one peer only;
- the collection defaults and the WAL, optimizer and HNSW defaults, which go into the new collection's configuration;
- the default transfer method, which goes into the registered transfer;
- `is_distributed`;
- `peer_id`.

P3 therefore needs a premise: every peer has the same `NodeContext` except `peer_id`. **Settled (QD5c-3, 2026-11-10):** the premise is `ctx_shared`
equality in `theorem_p3` (since QD9, 2026-11-17: the shared constant of `theorem_exec_qdrant`'s configuration). The plans read `peer_id` nowhere in what the compared part keeps (`p3_next` does not
mention it; `collection_config` does not read it). It also needs a lemma: `peer_id`
only selects actions that do not change `ClusterState` (the drivers, proxies and local shards: `state/apply.rs:128,
225, 270-275`).

## L6: a service error is reported to the client before the entry is retried

`apply_normal_entry` (`consensus_manager.rs:603-618`) notifies the waiting client with the result, error included.
On a service error, `apply_entries_impl` then stops consensus (`:438-442`). The entry stays unapplied, and is applied
again after a restart. A client can be told that an operation failed when it is applied later. This is to check
against P4.

**Checked (QD5b, 2026-11-09): by design, not a finding.** Qdrant's own test
`state_machine_service_error_notifies_and_reloads_for_replay` (`consensus_manager.rs`) asserts exactly this: the
waiting client receives the service error, the entry stays unapplied, and the replay applies it. A service error is
Qdrant's "outcome unknown". P4 is stated accordingly (`host.md` §2, `responded_one`): a success and an error that is
not a service error carry their meaning; a service error carries none.

## L7: a transfer without a method stops every peer's consensus (read, low priority)

`resolve_transfer_method` (`state/plan.rs`) returns a **service error** when a `Start` transfer carries no method
and every known peer runs 1.18 or later. A service error stops consensus (`consensus_manager.rs:438-442`). The entry
stays unapplied and is retried, with the same result, after every restart, so one such committed entry would stall
every peer. Qdrant's own proposers set the method: `collection/mod.rs:955`, `shard_transfer.rs:960`,
`transfer/mod.rs:217`, `helpers.rs:241`, `shard_holder/mod.rs:564`. An older peer's proposal during a rolling
upgrade makes `all_peers_at_version(1.18)` false, which takes the fallback branch. So the lead looks unreachable. To
be settled in QD3, by checking every path that builds `ShardTransferOperations::Start`.


## Findings from resharding (QD12, 2026-11-18)

The four below came out of stating P2 for the resharding operations and proving the plans refine them
(`roadmap.md` §13). Each is where the proof needed a premise the code does not check. None was searched for
upstream yet.

**Order of discovery.** I read the missing checks in the code while writing the model's guards, and wrote the
premises before any proof failed. The verifier confirmed them afterwards: with each premise dropped, the plan's
refinement fails at the operation's final assertion (`evidence/qd12-diagnostics.txt`: K2 and K3 at the finish,
K3 at the abort, L10 at the start), and without the model's guard for K2, P2 itself fails (control `qd12-noguard`).

**Witnesses** (`scripts/bench/qdrant/witness/w7`–`w9`, output in `evidence/qd12-witnesses.txt`): committed
operations only, on Qdrant at the pin, appended to the suite's `tests/ops/resharding.rs`.
- W7 (K2): start a scale-up, commit read, commit write, finish, all accepted; shard 1 is left with one replica,
  `Resharding`, and no resharding in progress.
- W8 (K3): a replication of shard 1 is registered; a scale-down of shard 1 is started, committed and finished,
  all accepted; shard 1 is gone and the transfer still names it. The aborted scale-up's case is not witnessed.
- W9 (L10): `CreateShardKey` north takes shard 1, `CreateShardKey` south takes shard 2; a scale-up of north onto
  shard 2 is accepted, and so is its abort, which drops shard 2 and leaves it listed under south.
L11 has no witness (low priority).

### K2: a finished scale-up can leave its new shard with no source of truth

`plan_start_resharding` creates the new shard with one replica in state `Resharding`. That state is neither active
nor founding. The replica becomes `Active` through a separate `SetShardReplicaState(Resharding -> Active)`, which
the API proposes on request (`src/common/collections.rs`, "finish migrating points"). `plan_finish_resharding`
checks the resharding's key and its stage (`WriteHashRingCommitted`) and nothing about the replicas. If the
activation was never proposed, or was rejected, the finish clears the resharding record and the shard stays with
only a `Resharding` replica. The API's `FinishResharding` handler requires only that a resharding is in progress.
In the model, `FinishResharding` of a scale-up is accepted only if the new shard has a source of truth (decision
R2), and the refinement takes that as a premise (`finish_wf`).

### K3: a dropped shard can still be named by a registered transfer

A finished scale-down and an aborted scale-up drop a shard (`DropShard`). `plan_abort_resharding` unregisters the
transfers related to the resharding, which are the ones with the resharding method; `plan_finish_resharding`
unregisters none. An ordinary transfer of the dropped shard (a replication between two of its peers, started while
the resharding ran) stays registered and names a shard that no longer exists. A later finish or abort of that
transfer finds no shard and only removes the record, so the CSM recovers; what the transfer's driver does on the
peer meanwhile is outside the CSM. In the model both operations are accepted only if no transfer names the shard
(R2; `finish_wf`, `abort_wf`).

### L10: a scale-up can start onto a shard that exists

The API picks a scale-up's shard id as the largest existing id plus one, on the proposing peer, at proposal time
(`src/common/collections.rs`, `StartResharding`). `plan_start_resharding` does not check that the shard is new: if
it exists, the plan skips `CreateAndRegisterShards` and records the resharding. An operation that creates a shard
with that id between the proposal and its application makes this happen: `plan_create_shard_key` takes the ids
after the largest listed one at the time it is applied, so a `CreateShardKey` committed in between can take the
id the start was proposed with. (Read from the two functions; the interleaving was not run.) The existing shard is then the resharding's target: an abort drops it (`plan_abort_resharding_up`), and takes
it off the resharding's key's list only, which is not the list it is on. Qdrant's own TODO in
`plan_abort_resharding_up` asks for the start to validate the target. A scale-down's shard is likewise not checked
to be on the ring the resharding shrinks. In the model a new scale-up names a shard that does not exist and a new
scale-down a shard on its key's ring (R3; `start_wf`).

### L11: shard ids that panic the plan (low priority)

Three `expect`s on the shard number: a scale-up of shard id `u32::MAX` under auto sharding (start), and shard id 0
under auto sharding at a scale-down's finish and at a scale-up's abort. A committed entry that reaches one panics
every peer that applies it. The API cannot produce these ids from a well-formed collection (a scale-up's id is at
least 1; a scale-down needs two shards, so its id is at least 1 when ids are contiguous); a malformed entry can.
Qdrant's TODOs name the last two. The port keeps the three expressions in trusted helpers (QT21) and logs the
panics instead of proving them absent.

## Findings from resharding transfers (QD12-5, 2026-11-18)

Found the same way as K2, K3 and L10: the model's guard on a move's start and finish ("no shard loses its source
of truth") has no counterpart in the code, so the refinement takes it as a premise (`rs_free`); I wrote the
premise from reading the code, before any proof failed. Witnesses (`scripts/bench/qdrant/witness/w10`, `w11`;
`evidence/qd12-witnesses.txt`), committed operations only, on Qdrant at the pin:
- W10 (K4): with a scale-up to shard 2 in progress, a resharding transfer from shard 0 to shard 1 is accepted, and
  shard 1's only replica goes from `Active` to `Resharding`.
- W11 (K5): a scale-down of shard 1 with a resharding transfer from shard 1 to shard 0 is finished while the
  transfer is still registered; finishing the transfer afterwards is accepted and marks shard 0's only replica
  `Dead`.
The premise-dropping controls are `qd12-mv-start` and `qd12-mv-finish` (`scripts/qdrant/negative_controls.py`).

### K4: a move can start onto any shard's replica

`plan_start_transfer` sets the destination replica of a resharding transfer to the resharding's state
(`Resharding` for a scale-up). `validate_transfer` checks that the target shard exists, differs from the source,
is on the same ring, and that the destination replica is not `Dead`. It does not check that the target is the
shard the scale-up is filling. A move into another shard turns that shard's replica, possibly its only active
one, into `Resharding`, which is neither active nor founding.

### K5: a move finished after its resharding ended marks the destination `Dead`

`plan_finish_transfer` sets the destination of a resharding transfer to the state of the resharding in progress,
and to `Dead` when none is in progress. `plan_finish_resharding` does not unregister the resharding's moves (K3),
so a move can outlive its resharding; finishing it then marks its destination replica `Dead`. For a scale-down the
destinations are the replicas of the ring's other shards.

### L12: a deactivation is rejected when an abort unregisters a later listed move (read, low priority)

`plan_set_shard_replica_state`, for `Dead`, lists the names of the replica's transfers and moves on the planned
state, sorts them, and aborts them one by one with `plan_abort_transfer(..)?`. The abort of a move aborts the
resharding in progress, which unregisters every move of that resharding. If a later listed name was one of them,
its abort fails ("missing transfer") and the whole operation is rejected: the replica cannot be marked `Dead`.
`plan_replica_changes`, which runs the same loop for a removal, passes such a name over (`transfer_by_key` is
`None`, `continue`). The two loops differ in nothing else.

Reach, from reading: the start check (`validate_transfer`) lets a replica be the source of one move at most (two
transfers of one source shard share no peer), and a move's destination takes a resharding state, so its
deactivation aborts the resharding before the list is made. The rejection therefore needs a listed move that is not
of the resharding in progress, before a listed move that is: a move left registered by an earlier resharding (K3,
K5). Not witnessed. The model accepts the deactivation (it aborts all the moves, in no order); the refinement is
stated for accepted plans, so this lead is no premise of it.

## Findings from the widened replay probe (QD16, 2026-12-02)

`roadmap.md` §16; output in `evidence/qd16-p1-wide.txt`.

### L13: removing a replica of the shard a scale-up is filling is rejected on replay

P1 again: a partially applied operation is never rejected on replay. During a scale-up the new shard can have a
second replica (a move or a transfer into it on a peer other than the resharding's). Removing one of its replicas
(`UpdateCollection` with a `Remove` change) is accepted; the plan has nine actions: it aborts what the replica takes
part in, and with it the resharding, and the abort of a scale-up drops the new shard. After a crash past that action
and before the plan's end (after 4 to 7 of the 9 actions), the replay looks the shard up, does not find it, and is
rejected: "Shard 2 of alpha not found". The rest of the plan is never applied on that peer.

Smallest context W13 reports: a scale-up started; `move start 0@42->2@43`; then `remove 2@43`.

```
W13 [one replica, auto, up]: in [start; move start 0@42->2@43] op [remove 2@43]: crash after 4 of 9: REJECTED (Bad request: Shard 2 of alpha not found) | crash after 5 of 9: ... | crash after 6 of 9: ... | crash after 7 of 9: ...
```

It is E1's shape (a replica removal that undoes its own guard) with another guard: the shard's existence, not the
last source of truth.

**Witness W14** (`witness/w14_remove_filled_replica.rs`, on the pin; output in
`evidence/qd16-w14-remove-filled-replica.txt`). The plan, and what the peer holds after each rejected replay:

```
before: shards 0[42:Active] 1[42:Active] 2[42:Resharding,43:Resharding] | transfers [0@42->2@43] | resharding Up/MigratingPoints | shard_number 3
action 1: InvalidateCleanLocalShards    action 2: RevertHashRing    action 3: SetShardNumber 2
action 4: DropShard 2                   action 5: SetReshardingState None
action 6: StopTransferDriver            action 7: RevertProxyShard 0
action 8: UnregisterTransfer (Abort)    action 9: RemoveReplica 2@43
goal:   shards 0[42:Active] 1[42:Active] | transfers [] | resharding none | shard_number 2
crash after 4: REJECTED; left: shards 0 1 | transfers [0@42->2@43] | resharding Up/MigratingPoints | shard_number 2
crash after 5, 6, 7: REJECTED; left: shards 0 1 | transfers [0@42->2@43] | resharding none | shard_number 2
```

So the peer keeps a registered move that names a shard it dropped (K3's state), after a crash at 4 the resharding's
state too, and up to action 7 the proxy on the move's source shard. The other peers reach the goal: the peer that
crashed disagrees with them (P3) until some later operation clears it.

**How the new shard gets a second replica.** Only by a move into it on another peer. During a scale-up the new
shard's replica stays `Resharding` through all three stages, and an ordinary transfer of the new shard is rejected
("Shard 2 is not active on peer 42") at each of them (W14, case d). A move whose destination peer has no replica of
the new shard creates one, in `Resharding`. With only the resharding's own replica, the removal is rejected at the
start ("must have at least one active replica"; case c), so there is nothing to replay.

**Who can issue it.** Two calls of the public cluster API (`src/common/collections.rs`, `do_update_collection_cluster`):
`replicate_shard` with `to_shard_id` and the resharding method (checked there: the shard and the two peers exist),
then `drop_replica` (checked there: the shard and the peer exist). The start of a resharding is behind
`is_resharding_enabled`. What Qdrant's own orchestration of a resharding issues is not in the open tree at the pin
(the driver is not there), so whether it ever fills a second replica of the new shard was not determined.

**Upstream.** #11696, "Consensus replay rejected after resharding-up abort drops the shard during replica removal",
opened 2026-11-24 by a maintainer from a seed of `replay_after_crash_converges`: the same plan (eight actions there,
no proxy to revert), the same crash point, the same message, the same leftover. The issue says its generated state
cannot occur in a real cluster (a resharding transfer with no target shard) and that "a valid resharding transfer"
could reach the same path; W14's case (a) is one, built from accepted operations. It proposes to refuse the removal
of a replica of the shard a scale-up targets (A), or to tolerate the missing shard on replay (B), and says the open
#11679 does not cover the case. Found there eight days before this probe: it counts as known, not as ours.

One more thing W14 shows, not a P1 matter: with the second replica present, removing the resharding's **own** replica
(`remove 2@42`) is accepted with a one-action plan and does not abort the resharding, which goes on naming peer 42.
Read, not followed up.

### L9 and E1b by new routes

- **L9** (a start whose destination already is in a transfer state is rejected on replay): the destination needs no
  snapshot recovery to be in a transfer state. A move into a replica, then an ordinary transfer to the same replica
  (or the other way round), does it: 820 bad crash points, e.g. `move start 0@42->1@43` then `transfer start
  1@42->43`, rejected after 1 of 3 actions with "Shard 1 is already involved in transfer 42 -> 43".
- **E1 / E1b** (a replayed removal or deactivation of a transfer's source is rejected): with a move beside the
  ordinary transfer in a scale-down, 128 bad crash points, e.g. `transfer start 0@42->43; move start 1@42->0@43` then
  `deactivate 0@42`, rejected after 2 to 4 of 5 actions.

## Findings from the proof of P1 with moves registered (QD17, 2026-12-03)

`roadmap.md` §17.

### L14: deactivating a replica of the shard a scale-up is filling, where the replica is in a move

L13's mechanism reached through `SetShardReplicaState` instead of a removal. A deactivation aborts the resharding
first only when the replica **is in a resharding state**. A replica of the new shard that a move names and that is
in another state (for example the move's destination after a later state change that aborts nothing) is deactivated
by the other path: Qdrant lists the replica's transfers and aborts each; the move's abort aborts the resharding in
progress, and the abort of a scale-up drops the new shard, the replica's own. After a crash past the drop and the
`SetReshardingState None` action and before the plan's end, the replay finds neither the shard nor a resharding that
names it, and is rejected ("Shard ... not found"), as in L13. The plan's last action, which sets the replica's
state, also names a shard the plan itself dropped.

Where it shows in the proof: QD17-4c proves a deactivation that aborts the replica's one move only where the
replica's shard is not the one a scale-up fills (`set_one`, last clause). Without the clause the crash points after
the drop do not satisfy `set_good`. This is the second premise (no removal of a replica of the shard a scale-up
fills) stated for a deactivation.

**Witness W15** (`witness/w15_deactivate_filled_replica.rs`, on the pin; output in
`evidence/qd17-w15-deactivate-filled-replica.txt`). A scale-up started, `move start 0@42->2@43` (the new shard's
second replica, in `Resharding`), one state change of that replica that aborts nothing, then `deactivate 2@43`. The
state change was tried with every replica state; each is accepted with a one-action plan.

```
before: shards 0[42:Active] 1[42:Active] 2[42:Resharding,43:Partial] | transfers [0@42->2@43] | resharding Up/MigratingPoints | shard_number 3
action 1: InvalidateCleanLocalShards    action 2: RevertHashRing    action 3: SetShardNumber 2
action 4: DropShard 2                   action 5: SetReshardingState None
action 6: StopTransferDriver            action 7: RevertProxyShard 0
action 8: UnregisterTransfer (Abort)    action 9: SetReplicaState 2@43 Dead
goal:   shards 0[42:Active] 1[42:Active] | transfers [] | resharding none | shard_number 2
crash after 5, 6, 7: REJECTED (Not found: shard 2); left: shards 0 1 | transfers [0@42->2@43] | resharding none | shard_number 2
```

- **Bad with the replica in** `Partial`, `PartialSnapshot`, `Recovery`, `ActiveRead`, `ManualRecovery`: three crash
  points each, the same plan and the same leftover as L13 (a registered move that names a dropped shard).
- **Not accepted with the replica in** `Active`, `Initializing`, `Listener`, `ReshardingScaleDown`: "Cannot
  deactivate the last active replica 43 of shard 2" (the resharding's own replica, in `Resharding`, does not count
  as a source of truth). Nothing to replay.
- **Control, the replica still in** `Resharding`: the deactivation aborts the resharding first (eight actions,
  `SetReshardingState None` last); no crash point is bad.
- **One crash point fewer than L13.** After action 4 the shard is gone and the resharding still names it; the
  deactivation has a branch for exactly that (shard missing, new state `Dead`, the resharding in progress fills the
  shard: replan the abort), so the replay is accepted. A removal has no such branch (W14: bad after 4 as well).
  After action 5 the resharding is gone too and the branch no longer applies.
- Action 9 sets the state of a replica of the shard action 4 dropped.

Not run on the pin; no upstream search beyond #11696, which covers the removal.

A separate note, not a P1 matter: a deactivation of a replica in **two** registered moves is always rejected where a
resharding is in progress. The first move's abort aborts the resharding, which unregisters the second move; the
second listed name is then not found (L12's mechanism, here on every order). QD17-4c's premise is one move.

## Findings from the shard-key and peer operations (QD19, 2026-12-15)

`roadmap.md` §19. The four operations were read and probed before they were modelled. Two tests on the unmodified
pin (0dc965afc), appended to Qdrant's own CSM test modules by `scripts/bench/qdrant/witness/run.sh`, print what
the planner accepts and what state it leaves, and end with one assertion of P2. Both fail on that assertion (cargo
exits 101 because the assertion panics, not for a build error or another panic); the printed lines before it are
the evidence for the other items.

### K6: removing a peer removes the last source of truth of a shard

`plan_remove_peer_from_collection` aborts the peer's resharding and its transfers, then lists `RemoveReplica` for
every shard that holds the peer. Neither the plan nor the applier asks whether another replica of the shard is a
source of truth. What stands in the way is outside the CSM:

- the REST handler (`src/actix/api/cluster_api.rs:91-96`) refuses the removal when `toc.peer_has_shards(peer_id)`,
  unless the request's `force` is set; the OpenAPI text documents it ("If true - removes peer even if it has
  shards/replicas on it");
- the gRPC path by which a joining peer replaces an old peer with its URI (`src/tonic/api/raft_api.rs`, about lines
  105 to 127) makes the same check, then proposes `RemovePeer`;
- the proposal becomes a raft configuration change (`src/consensus.rs:822`), applied through `plan_operations` with
  no further check (`consensus_manager/state_machine.rs`, about lines 170 to 235); an ordinary entry that carries
  `AddPeer` or `RemovePeer` is refused (`consensus_manager.rs:596-612`).

So with `force` the loss is reachable through the API and is what the flag is documented to do: an observation, an
intended deviation from P2, not a bug. Without `force` the handler's check and the apply are not atomic (a replica
may land on the peer between them); that was read, not witnessed, and is not claimed.

**Witness W16** (`witness/w16_remove_peer_last_replica.rs`, appended to `tests/ops/peer.rs`; output in
`evidence/qd19-w16-remove-peer-last-replica.txt`). (a) Shard 0's only replica is on peer 43, `Active`:
`RemovePeer(43)` is accepted, plans `[RemoveReplica {0, 43}, RemovePeer {43}]`, and leaves shard 0 with no replica.
(b) Shard 0 has 42 `Active` and 43 `Partial`, the destination of a replication from 42: `RemovePeer(42)` is accepted,
aborts the transfer (43 becomes `Dead`), removes 42's replica, and leaves `[43: Dead]`. The test's assertion "P2: an
accepted RemovePeer left a shard without a source of truth" fails.

**In the model and the proof.** `RemovePeer` is rejected when a shard would lose its last source
(`model.rs`, `remove_peer_step`: `keeps_sources`); the plan's refinement takes it as a premise (`keys.rs`,
`remove_peer_pre`). Without the guard the model's P2 proof fails (control `qd19-remove-source`); without the
premise the refinement fails (`qd19-remove-pre`).

### K7: a dropped shard key leaves transfers that name its shards

`plan_drop_shard_key` aborts a resharding of the key's ring (with `force`), then removes the key and drops its
shards. It does not abort or check the ordinary transfers of those shards, nor the moves that name them from another
ring. The proposer (`src/common/collections.rs`, about lines 622 to 650) checks only that the collection uses custom
sharding and that the key exists; the collection-level code before the CSM (`lib/collection/src/collection/
sharding_keys.rs:251-295`) aborts only the key's resharding too. This is K3's state reached by one accepted API
operation while a transfer of the key's shard runs.

**Witness W17 (a)** (`witness/w17_shard_key_ops.rs`, appended to `tests/ops/shard_key.rs`; output in
`evidence/qd19-w17-shard-key-ops.txt`). Key "north" lists shard 1 on peers 42 and 43; a replication of shard 1 from
42 to 43 is started (accepted); `DropShardKey("north")` is accepted and plans `[InvalidateCleanLocalShards,
RemoveShardKey, DropShard {1}]`; afterwards the collection has no shard and the transfer `1@42→43` is still
registered. The test's final assertion, "P2: an accepted DropShardKey dropped a shard that a registered transfer
still names", fails. What the transfer's driver does on the peer meanwhile is outside the CSM, as in K3.

**In the model and the proof.** `DropShardKey` is rejected when a registered transfer or move names a shard of the
key (`key_unnamed`, R2's form); premise `drop_key_pre`. Controls `qd19-drop-named`, `qd19-drop-pre`.

### L15, L16, L17: what `CreateShardKey` accepts

- **L15, an empty replica list** (W17 b). A placement `[[]]` is accepted and creates shard `1` with no replica. The
  plan carries Qdrant's TODO ("Check that nested *replica* placement lists are not empty"). The proposer never builds
  one: `src/common/collections.rs:521-620` takes the placement from the request or from `generate_even_placement`
  (lines 140 to 165), with a non-zero shard number and replication factor and a non-empty pool, and
  `src/migrations/single_to_cluster.rs:120-140` builds it from existing replicas. It is a proposer's duty (it joins
  D9 when the operation enters the run theorem); the CSM alone does not enforce it.
- **L16, `initial_state: Partial`** (W17 c). Accepted: the new shard's replicas are all `Partial`, none a source of
  truth as P2 reads it. The API restricts the state to `Active` or `Partial`, and Qdrant's own test
  `create_shard_key` uses `Partial` (the key is filled by a later transfer or by the user): intended. The model
  accepts the states that give a source (`active` or `founding`), so `Partial` is a premise, not a bug.
- **L17, the new ids** (W17 d). The first new id is one past the largest id **a key lists**, not the largest shard
  id. On a state where shard 1 exists under no key, constructed for the test, the plan picks id 1 and the applier
  replaces the shard (`1[43: Active]` becomes `1[42: Initializing]`). Whether accepted operations can reach such a state
  under custom sharding was not searched, so it is an observation. The sum itself is unchecked `u32` arithmetic (`max_id + 1`, `base_id + idx`):
  the port keeps it (QT21) and the refinement takes "the ids fit" as a premise.

The model's guard asks for new ids, non-empty lists and a source-giving state; the premises are `create_key_pre`.
Controls `qd19-create-empty`, `qd19-create-state`, `qd19-create-fresh`.
