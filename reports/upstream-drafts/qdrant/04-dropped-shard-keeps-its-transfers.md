# Consensus: dropping a shard leaves its transfers registered (`DropShardKey`, resharding finish and abort)

Three plans drop a shard: `DropShardKey`, the finish of a scale-down, and the abort of a scale-up. None of them
aborts, or checks for, the registered transfers that name the shard. The transfer record stays in the collection
state and names a shard that no longer exists.

Replica removal does handle this: `plan_replica_changes` aborts the transfers of the replica it removes (the logic
that #7792 corrected).
The whole-shard drops do not. `plan_set_shard_replica_state` already notes one of these cases in a comment ("an
ordinary transfer of the dropped shard is not related to resharding, so the resharding abort leaves it registered",
from #11528) and works around it for that operation only.

The record is cleaned up when the transfer's driver later reports a failure, because an abort or a finish of a
transfer whose shard is missing only unregisters it. Two things can go wrong before that:

1. **The shard id is taken again.** `plan_create_shard_key` numbers new shards from the largest id the remaining
   keys list, so a key created after the drop can get the dropped shard's id. A scale-up after a scale-down
   always does. The old record then names the new shard, and the old transfer's abort or finish is applied to it:
   an abort marks the destination peer's replica of the new shard `Dead` (or removes it, for a move), with no check
   that another Active replica exists.
2. **A resharding transfer is left behind by a finished scale-down.** `plan_finish_transfer` gives the destination
   of a resharding transfer the state of the resharding in progress, and `Dead` when there is none. Finishing the
   leftover transfer therefore marks its destination `Dead`. The destination is a replica of a shard that stays.

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying the consensus
state machine (`content_manager/consensus_state_machine`) with [Verus](https://github.com/verus-lang/verus), against a
model of the cluster metadata. The model keeps the rule that every registered transfer names existing shards. The
proof that these three plans refine the model went through only with the premise that no transfer names the shard
being dropped; without the premise the verifier fails at each plan's last step. The tests below reproduce it on
`dev`.

**Verified version.** The verified port of Qdrant's consensus state machine and its proof are public in [ReFlex](https://github.com/reflex-prover/reflex): [`src/ports/qdrant`](https://github.com/reflex-prover/reflex/tree/main/src/ports/qdrant), with a [summary of what is proved and what is trusted](https://github.com/reflex-prover/reflex/blob/main/docs/ghost-log/qdrant/verification-summary.md). The method is described in [the paper](https://arxiv.org/abs/2612.17672).

**LLM disclosure:** LLM tools helped us write the proof annotations, the tests and this text. The findings come from
the verifier.

**Where.** `dev` 8c84cd48c (2026-12-16). `master` f3b7a4fba (1.20.4) has the same code in these functions (read,
not run). All in `lib/storage/src/content_manager/consensus_state_machine/state/plan.rs`:

- `plan_drop_shard_key` (line 526): aborts a resharding of the key, then emits `RemoveShardKey` and one `DropShard`
  per shard. Nothing about transfers. The API handler (`src/common/collections.rs`, line 623) checks the sharding
  method and that the key exists. `Collection::drop_shard_key` (`lib/collection/src/collection/sharding_keys.rs`,
  line 251) has the same order.
- `plan_finish_resharding` (line 811): for a scale-down, `DropShard` at line 855, then `SetReshardingState(None)`.
  It unregisters no transfer, neither ordinary ones nor the resharding's own.
- `plan_abort_resharding` (line 871) unregisters the transfers for which `is_related_to_resharding` holds (line 926),
  which are resharding transfers only; `plan_abort_resharding_up` (line 1018) drops the new shard.
- `plan_finish_transfer` (line 1311), lines 1338–1343: `None => ReplicaState::Dead`.
- `plan_abort_transfer_record` (line 1505), lines 1528–1553: the destination is marked `Dead` or removed if the
  destination shard exists and has a replica on that peer. The record carries nothing that tells the new shard from
  the dropped one.

**Reproduction.** Four tests at the state-machine level, each applying operations that `dev` accepts:

```
dropping_shard_key_leaves_no_transfer_of_its_shards
(a) replication 1@42 -> 1@43 start ok=true; drop of its key ok=true; shards=[]; transfers of missing shards=["1@42 -> 1@43"]
(b) filtered transfer 1@42 -> 2@42 start ok=true; drop of the destination's key ok=true; shards=["1[42:Active]"]; transfers of missing shards=["1@42 -> 2@42"]

aborting_transfer_of_dropped_shard_leaves_new_shard_alone
create of a new key ok=true; shards=["1[43:Active]"]; abort of the old transfer ok=true; shards=["1[43:Dead]"]

finishing_scale_down_leaves_no_transfer_of_its_shard
(a) scale-down of shard 1 finished; shards=["0[42:Active]"]; transfers of missing shards=["1@42 -> 1@43"]
(b) scale-down of shard 1 finished; shards=["0[42:ReshardingScaleDown]"]; transfers of missing shards=["1@42 -> 0@42"]; finish of that transfer ok=true; shards=["0[42:Dead]"]

aborting_scale_up_leaves_no_transfer_of_its_shard
replication 2@42 -> 2@43 start ok=true; abort of the scale-up ok=true; shards=["0[42:Active]", "1[42:Active]"]; transfers of missing shards=["2@42 -> 2@43"]
```

To run: append the tests to `lib/storage/src/content_manager/consensus_state_machine/tests/ops/transfer.rs` (they use
that module's helpers) and run `cargo test -p storage --lib NAME -- --nocapture`. All four fail on `dev`.

<details><summary>Tests</summary>

```rust
// Operations that drop a shard (`DropShardKey`, the finish of a scale-down) and the transfers of that shard. Each
// test takes steps that dev accepts and checks that no registered transfer names a shard that no longer exists, or
// what a later operation on such a transfer does.
fn issue04_op(op: CollectionMetaOperations) -> ConsensusOperations {
    collection_meta_op(op)
}

fn issue04_transfer(shard_id: ShardId, to_shard_id: Option<ShardId>, from: PeerId, to: PeerId, sync: bool, method: ShardTransferMethod) -> ShardTransfer {
    ShardTransfer { shard_id, to_shard_id, from, to, sync, method: Some(method), filter: None }
}

fn issue04_start(transfer: &ShardTransfer) -> ConsensusOperations {
    issue04_op(CollectionMetaOperations::TransferShard(COLLECTION.into(), ShardTransferOperations::Start(transfer.clone())))
}

fn issue04_resharding(operation: ReshardingOperation) -> ConsensusOperations {
    issue04_op(CollectionMetaOperations::Resharding(COLLECTION.into(), operation))
}

fn issue04_create_key(key: &str, placement: Vec<Vec<PeerId>>) -> ConsensusOperations {
    issue04_op(CollectionMetaOperations::CreateShardKey(CreateShardKey {
        collection_name: COLLECTION.into(),
        shard_key: ShardKey::from(key),
        placement,
        initial_state: Some(ReplicaState::Active),
    }))
}

// Registered transfers whose source or destination shard does not exist.
fn issue04_transfers_of_missing_shards(machine: &ConsensusStateMachine) -> Vec<String> {
    let collection = machine.state().collection(COLLECTION).expect("collection");
    let mut out: Vec<String> = collection
        .transfers
        .iter()
        .filter(|t| !collection.shards.contains_key(&t.shard_id) || t.to_shard_id.is_some_and(|id| !collection.shards.contains_key(&id)))
        .map(|t| format!("{}@{} -> {}@{}", t.shard_id, t.from, t.to_shard_id.unwrap_or(t.shard_id), t.to))
        .collect();
    out.sort();
    out
}

fn issue04_shards(machine: &ConsensusStateMachine) -> Vec<String> {
    let collection = machine.state().collection(COLLECTION).expect("collection");
    let mut out: Vec<String> = collection
        .shards
        .iter()
        .map(|(id, shard)| {
            let mut replicas: Vec<String> = shard.replicas.iter().map(|(peer, state)| format!("{peer}:{state:?}")).collect();
            replicas.sort();
            format!("{id}[{}]", replicas.join(","))
        })
        .collect();
    out.sort();
    out
}

fn issue04_custom_state() -> ClusterState {
    let mut state = custom_sharding_state();
    add_peer(&mut state, PEER_ID, Some("1.18.0"));
    add_peer(&mut state, OTHER_PEER_ID, Some("1.18.0"));
    state
}

// `DropShardKey` while a transfer of the key's shard is registered. (a) a replication of the key's shard between two
// peers; (b) a filtered transfer from another key's shard into the key's shard, as `replicate_points` starts.
// Fails on dev: the drop is accepted, the shard is gone, and the transfer stays registered.
#[test]
fn dropping_shard_key_leaves_no_transfer_of_its_shards() {
    // (a)
    let mut state = issue04_custom_state();
    add_shard_key(&mut state, ShardKey::from("north"), &[1]);
    let mut machine = state_machine(state);
    let replication = issue04_transfer(1, None, PEER_ID, OTHER_PEER_ID, true, ShardTransferMethod::StreamRecords);
    let start = machine.apply(&issue04_start(&replication));
    let drop = machine.apply(&drop_shard_key_op(ShardKey::from("north")));
    let left_a = issue04_transfers_of_missing_shards(&machine);
    println!(
        "(a) replication 1@42 -> 1@43 start ok={}; drop of its key ok={}; shards={:?}; transfers of missing shards={left_a:?}",
        start.is_ok(), drop.is_ok(), issue04_shards(&machine),
    );

    // (b)
    let mut state = issue04_custom_state();
    add_shard_key(&mut state, ShardKey::from("shared"), &[1]);
    add_shard_key(&mut state, ShardKey::from("tenant"), &[2]);
    let mut machine = state_machine(state);
    let mut points = issue04_transfer(1, Some(2), PEER_ID, PEER_ID, true, ShardTransferMethod::StreamRecords);
    points.filter = Some(Filter::default());
    let start = machine.apply(&issue04_start(&points));
    let drop = machine.apply(&drop_shard_key_op(ShardKey::from("tenant")));
    let left_b = issue04_transfers_of_missing_shards(&machine);
    println!(
        "(b) filtered transfer 1@42 -> 2@42 start ok={}; drop of the destination's key ok={}; shards={:?}; transfers of missing shards={left_b:?}",
        start.is_ok(), drop.is_ok(), issue04_shards(&machine),
    );

    assert!(left_a.is_empty() && left_b.is_empty(), "a registered transfer names a dropped shard");
}

// What the leftover does when the shard id is taken again. The key's shard 1 is being replicated from 42 to 43; the
// key is dropped; a new key is created on 43 and gets shard id 1 (ids are counted from the keys that remain); then
// the transfer is aborted, as its driver proposes once it fails on the missing shard.
// Fails on dev: the abort is accepted and marks the new shard's only replica Dead.
#[test]
fn aborting_transfer_of_dropped_shard_leaves_new_shard_alone() {
    let mut state = issue04_custom_state();
    add_shard_key(&mut state, ShardKey::from("north"), &[1]);
    let mut machine = state_machine(state);
    let replication = issue04_transfer(1, None, PEER_ID, OTHER_PEER_ID, true, ShardTransferMethod::StreamRecords);
    machine.apply(&issue04_start(&replication)).expect("start");
    machine.apply(&drop_shard_key_op(ShardKey::from("north"))).expect("drop");
    let create = machine.apply(&issue04_create_key("south", vec![vec![OTHER_PEER_ID]]));
    let before = issue04_shards(&machine);
    let abort = machine.apply(&issue04_op(CollectionMetaOperations::TransferShard(
        COLLECTION.into(),
        ShardTransferOperations::Abort { transfer: replication.key(), reason: "transfer failed".into() },
    )));
    let after = issue04_shards(&machine);
    println!("create of a new key ok={}; shards={before:?}; abort of the old transfer ok={}; shards={after:?}", create.is_ok(), abort.is_ok());
    let collection = machine.state().collection(COLLECTION).expect("collection");
    assert!(
        collection.shards.values().all(|shard| shard.replicas.values().any(|state| state.is_active())),
        "the abort of a transfer of the dropped shard left the new shard with no Active replica",
    );
}

// The finish of a scale-down drops its shard. (a) a replication of that shard between two peers is registered;
// (b) a resharding transfer out of that shard is still registered when the scale-down is finished, and is finished
// afterwards. Fails on dev: (a) the transfer stays registered; (b) so does the resharding transfer, and finishing it
// marks its destination, shard 0's only replica, Dead.
#[test]
fn finishing_scale_down_leaves_no_transfer_of_its_shard() {
    // (a)
    let mut state = auto_resharding_state(2);
    add_peer(&mut state, PEER_ID, Some("1.18.0"));
    add_peer(&mut state, OTHER_PEER_ID, Some("1.18.0"));
    let mut machine = state_machine(state.clone());
    let key = resharding_key(ReshardingDirection::Down, 1);
    let replication = issue04_transfer(1, None, PEER_ID, OTHER_PEER_ID, true, ShardTransferMethod::StreamRecords);
    machine.apply(&issue04_start(&replication)).expect("replication start");
    for operation in [
        ReshardingOperation::Start(key.clone()),
        ReshardingOperation::CommitRead(key.clone()),
        ReshardingOperation::CommitWrite(key.clone()),
        ReshardingOperation::Finish(key.clone()),
    ] {
        machine.apply(&issue04_resharding(operation)).expect("resharding step");
    }
    let left_a = issue04_transfers_of_missing_shards(&machine);
    println!("(a) scale-down of shard 1 finished; shards={:?}; transfers of missing shards={left_a:?}", issue04_shards(&machine));

    // (b)
    let mut machine = state_machine(state);
    let migration = issue04_transfer(1, Some(0), PEER_ID, PEER_ID, true, ShardTransferMethod::ReshardingStreamRecords);
    machine.apply(&issue04_resharding(ReshardingOperation::Start(key.clone()))).expect("resharding start");
    machine.apply(&issue04_start(&migration)).expect("resharding transfer start");
    for operation in [
        ReshardingOperation::CommitRead(key.clone()),
        ReshardingOperation::CommitWrite(key.clone()),
        ReshardingOperation::Finish(key),
    ] {
        machine.apply(&issue04_resharding(operation)).expect("resharding step");
    }
    let left_b = issue04_transfers_of_missing_shards(&machine);
    let before = issue04_shards(&machine);
    let finish = machine.apply(&issue04_op(CollectionMetaOperations::TransferShard(
        COLLECTION.into(),
        ShardTransferOperations::Finish(migration),
    )));
    println!(
        "(b) scale-down of shard 1 finished; shards={before:?}; transfers of missing shards={left_b:?}; finish of that transfer ok={}; shards={:?}",
        finish.is_ok(), issue04_shards(&machine),
    );
    let collection = machine.state().collection(COLLECTION).expect("collection");
    assert!(left_a.is_empty() && left_b.is_empty(), "a registered transfer names the shard the scale-down dropped");
    assert!(collection.shards[&0].replicas.values().any(|state| state.is_active()), "no Active replica left on shard 0");
}

// The abort of a scale-up drops the shard it created. The new shard's replica has been set Active
// (`finish_migrating_points`) and is being replicated to a second peer when the scale-up is aborted.
// Fails on dev: the abort is accepted, the shard is gone, and the replication stays registered.
#[test]
fn aborting_scale_up_leaves_no_transfer_of_its_shard() {
    let mut state = auto_resharding_state(2);
    add_peer(&mut state, PEER_ID, Some("1.18.0"));
    add_peer(&mut state, OTHER_PEER_ID, Some("1.18.0"));
    let mut machine = state_machine(state);
    let key = resharding_key(ReshardingDirection::Up, 2);
    machine.apply(&issue04_resharding(ReshardingOperation::Start(key.clone()))).expect("scale-up start");
    machine
        .apply(&set_replica_state_op(2, PEER_ID, ReplicaState::Active, Some(ReplicaState::Resharding)))
        .expect("new replica set Active");
    let replication = issue04_transfer(2, None, PEER_ID, OTHER_PEER_ID, true, ShardTransferMethod::StreamRecords);
    let start = machine.apply(&issue04_start(&replication));
    let abort = machine.apply(&issue04_resharding(ReshardingOperation::Abort(key)));
    let left = issue04_transfers_of_missing_shards(&machine);
    println!(
        "replication 2@42 -> 2@43 start ok={}; abort of the scale-up ok={}; shards={:?}; transfers of missing shards={left:?}",
        start.is_ok(), abort.is_ok(), issue04_shards(&machine),
    );
    assert!(left.is_empty(), "a registered transfer names the shard the aborted scale-up dropped");
}
```
</details>

**How a cluster gets there.** We ran the tests above at the state-machine level only. The rest of this section is
from reading the proposing code, not from a cluster run.

- *`DropShardKey` with a transfer in progress.* Needs no resharding and no race: `drop_sharding_key` through the
  collection cluster API while a transfer of one of the key's shards runs. The transfer can be a `replicate_shard`
  or `move_shard`, the automatic recovery of a `Dead` replica, or a `replicate_points` into or out of the key
  (case b above). A transfer of a large shard runs for a long time, so the overlap is easy to hit.
- *The id is taken again.* After the drop, the source peer's driver fails on the missing shard ("Shard 1 is not
  found", `shards/transfer/stream_batches.rs`), retries (`MAX_RETRY_COUNT` 3, with 1 s and 2 s delays,
  `shards/transfer/driver.rs`), and then proposes the abort. A
  `create_sharding_key` committed inside that window gets the dropped id when the dropped key held the largest
  ids, which is the case for the most recently created key. This is a race of a few seconds; a client that drops a
  key and creates one right away can hit it.
- *Resharding.* The scale-down and scale-up cases need `cluster.resharding_enabled`, which is off by default (the
  API answers "resharding is only supported in Qdrant Cloud"). The resharding driver in the open tree is commented
  out, so the steps come from whoever calls the cluster API. Case (a) of the scale-down test needs an ordinary
  transfer of the shard being removed to be running when `finish_resharding` is applied, and the scale-up test an
  ordinary replication of the new shard to be running when `abort_resharding` is applied
  (`test_resharding_abort_with_replicas` replicates the new shard before it aborts). Case (b) of the scale-down
  test needs `finish_resharding` to be called while a resharding transfer is still registered, which a caller that
  waits for its transfers does not do; the handler has no check for it.

**Expected.** After a plan drops a shard, no registered transfer names it. A later abort or finish of an old transfer
does not change a replica of a shard that was created afterwards, and a transfer's finish does not mark its
destination `Dead`.

**Actual.** The transfers stay registered. An abort or a finish that arrives later is applied to whatever shard has
the id at that time.

**Impact.** In the plain case the leftover is a record that a later abort or finish removes, with the transfer's
driver still running against a dropped shard in between (not examined). If the source peer is down, nothing proposes
that abort and the record stays. The two cases with an effect on data availability are the id reuse (a healthy
replica of the new shard marked `Dead` or removed; with a single replica, no Active replica) and the resharding
transfer finished after its scale-down (the destination marked `Dead`). We have not reproduced either on a running
cluster.

**What to change.** We did not write a patch. A possible direction, untested:
- in `plan_drop_shard_key`, `plan_finish_resharding` (scale-down) and `plan_abort_resharding_up`, abort every
  registered transfer whose source or destination shard is being dropped, before `DropShard`, as
  `plan_replica_changes` does for a replica (`plan_abort_transfer_record` gives the actions); the same in
  `Collection::drop_shard_key`;
- for the resharding's own transfers, either reject `Finish` while one is registered or unregister them in the
  finish; and in `plan_finish_transfer`, do not write `Dead` to the destination of a resharding transfer whose
  resharding is over.

Related, different problems in the same functions: #11618 (the order of `RemoveShardKey` and `DropShard`), #11696 (a
replay rejected after a scale-up abort dropped the shard).
