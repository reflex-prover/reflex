# Consensus: a resharding transfer is not checked to go into the scale-up's new shard; the finish is not checked for an Active replica

Two resharding steps are accepted in a state where they leave a shard with no Active replica. Both need the caller of
the cluster API to issue a step that the usual sequence does not contain, so this is a request for two validations,
in the spirit of #11784, #11916 and the target check of #11623, not a report of a failure seen in a cluster.

1. **A resharding transfer into a shard the scale-up is not creating.** `validate_transfer` checks that the
   destination shard exists, differs from the source, has the source's shard key, and that the destination replica
   is `Active`, `Resharding` or `ReshardingScaleDown` (`check_resharding_destination`, #11784 and #11916). It does not
   check that the destination shard is the one the scale-up is creating. `plan_start_transfer` then sets the
   destination replica to `Resharding`, which is neither active nor readable. If that was the shard's only Active
   replica, the shard has none. The rest of the code assumes the check: `is_related_to_resharding` says "Resharding
   up: all related transfers target the resharding shard ID", so `abort_resharding` neither unregisters this transfer
   nor restores the replica, and after the abort `finish_migrating_points` answers "resharding is not in progress".
2. **A scale-up finished before its new replica is Active.** `plan_finish_resharding` checks the key and the stage
   (`WriteHashRingCommitted`) and nothing about replicas. The new shard's replica becomes Active through a separate
   call (`finish_migrating_points`, a `SetShardReplicaState` from `Resharding` to `Active`). If the finish is applied
   before it, the resharding is over, the hash ring routes to the new shard, and its only replica is still
   `Resharding`. `finish_migrating_points` then answers "resharding is not in progress", so the cluster API has no
   call left that activates it.

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying the consensus
state machine (`content_manager/consensus_state_machine`) with [Verus](https://github.com/verus-lang/verus), against a
model of the cluster metadata in which every shard keeps an Active replica (or one in an initial state). The proof
that the two plans refine the model went through only with these two conditions as premises. The tests below
reproduce both on `dev`.

**Verified version.** The verified port of Qdrant's consensus state machine and its proof are public in [ReFlex](https://github.com/reflex-prover/reflex): [`src/ports/qdrant`](https://github.com/reflex-prover/reflex/tree/main/src/ports/qdrant), with a [summary of what is proved and what is trusted](https://github.com/reflex-prover/reflex/blob/main/docs/ghost-log/qdrant/verification-summary.md). The method is described in [the paper](https://arxiv.org/abs/2612.17672).

**LLM disclosure:** LLM tools helped us write the proof annotations, the tests and this text. The findings come from
the verifier.

**Where.** `dev` 8c84cd48c (2026-12-16); `master` f3b7a4fba (1.20.4) has the same `plan_finish_resharding`, and its
`validate_transfer` has no check of the destination shard either (read, not run).

- `lib/storage/src/content_manager/consensus_state_machine/state/plan.rs`, `validate_transfer` (line 2104), the call
  of `check_resharding_destination` at line 2227; `lib/collection/src/shards/transfer/helpers.rs`,
  `check_resharding_destination` (line 74) and the API-side `validate_transfer` (line 120), which calls it at line 229.
- `plan.rs`, `plan_finish_resharding` (line 811). The API handlers are in `src/common/collections.rs`:
  `FinishResharding` (line 855) requires only that a resharding is in progress; `FinishMigratingPoints` (line 876).

**Reproduction.**

```
resharding_transfer_into_other_shard_keeps_it_active
scale-up creates shard 2; resharding transfer 0@42 -> 1@42 start ok=true; shard 1 replicas before={42: Active} after={42: Resharding}
abort of the scale-up ok=true; resharding in progress=false; transfers=1; shard 1 replicas={42: Resharding}

finishing_scale_up_leaves_new_shard_active
finish ok=true; resharding in progress=false; shard 1 replicas={42: Resharding}
```

To run: append the tests to `lib/storage/src/content_manager/consensus_state_machine/tests/ops/transfer.rs` and run
`cargo test -p storage --lib NAME -- --nocapture`. Both fail on `dev`.

<details><summary>Tests</summary>

```rust
// Two resharding steps that dev accepts and that leave a shard with no Active replica. Both start from shards that
// are Active on 42 only, with auto sharding.
fn issue06_has_active_replica(machine: &ConsensusStateMachine, shard_id: ShardId) -> bool {
    machine.state().collection(COLLECTION).expect("collection").shards[&shard_id].replicas.values().any(|state| state.is_active())
}

// A scale-up creates shard 2. A resharding transfer from shard 0 into shard 1, which is not the shard the scale-up
// creates, is started. Fails on dev: the start is accepted and sets shard 1's only replica from Active to
// `Resharding`; aborting the scale-up afterwards leaves it `Resharding` and the transfer registered.
#[test]
fn resharding_transfer_into_other_shard_keeps_it_active() {
    let mut state = auto_resharding_state(2);
    add_peer(&mut state, PEER_ID, Some("1.18.0"));
    let mut machine = state_machine(state);
    let key = resharding_key(ReshardingDirection::Up, 2);
    machine
        .apply(&collection_meta_op(CollectionMetaOperations::Resharding(COLLECTION.into(), ReshardingOperation::Start(key.clone()))))
        .expect("scale-up start");
    let transfer = ShardTransfer {
        shard_id: 0,
        to_shard_id: Some(1),
        from: PEER_ID,
        to: PEER_ID,
        sync: true,
        method: Some(ShardTransferMethod::ReshardingStreamRecords),
        filter: None,
    };
    let before = machine.state().collection(COLLECTION).expect("collection").shards[&1].replicas.clone();
    let start = machine.apply(&collection_meta_op(CollectionMetaOperations::TransferShard(
        COLLECTION.into(),
        ShardTransferOperations::Start(transfer),
    )));
    let after = machine.state().collection(COLLECTION).expect("collection").shards[&1].replicas.clone();
    println!("scale-up creates shard 2; resharding transfer 0@42 -> 1@42 start ok={}; shard 1 replicas before={before:?} after={after:?}", start.is_ok());
    let lost = start.is_ok() && !issue06_has_active_replica(&machine, 1);
    // Aborting the scale-up afterwards: the transfer is not one into the shard the scale-up creates, so the abort
    // neither unregisters it nor restores the replica.
    let abort = machine.apply(&collection_meta_op(CollectionMetaOperations::Resharding(COLLECTION.into(), ReshardingOperation::Abort(key))));
    let collection = machine.state().collection(COLLECTION).expect("collection");
    println!(
        "abort of the scale-up ok={}; resharding in progress={}; transfers={}; shard 1 replicas={:?}",
        abort.is_ok(), collection.resharding.is_some(), collection.transfers.len(), collection.shards[&1].replicas,
    );
    assert!(!lost, "no Active replica left on shard 1");
}

// A scale-up creates shard 1 with one replica, `Resharding`. The hash rings are committed and the scale-up is
// finished, without the replica having been set Active (`finish_migrating_points`). Fails on dev: the finish is
// accepted, the resharding is over, and shard 1 has only a `Resharding` replica.
#[test]
fn finishing_scale_up_leaves_new_shard_active() {
    let key = resharding_key(ReshardingDirection::Up, 1);
    let mut machine = state_machine(auto_resharding_state(1));
    for operation in [
        ReshardingOperation::Start(key.clone()),
        ReshardingOperation::CommitRead(key.clone()),
        ReshardingOperation::CommitWrite(key.clone()),
    ] {
        machine
            .apply(&collection_meta_op(CollectionMetaOperations::Resharding(COLLECTION.into(), operation)))
            .expect("resharding step");
    }
    let finish = machine.apply(&collection_meta_op(CollectionMetaOperations::Resharding(
        COLLECTION.into(),
        ReshardingOperation::Finish(key),
    )));
    let collection = machine.state().collection(COLLECTION).expect("collection");
    println!(
        "finish ok={}; resharding in progress={}; shard 1 replicas={:?}",
        finish.is_ok(), collection.resharding.is_some(), collection.shards[&1].replicas,
    );
    assert!(!finish.is_ok() || issue06_has_active_replica(&machine, 1), "no Active replica left on shard 1");
}
```
</details>

**How a cluster gets there.** Only through the caller of the cluster API. We ran the tests at the state-machine level
only; the following is from reading the code.

- Resharding needs `cluster.resharding_enabled`, off by default (the API answers "resharding is only supported in
  Qdrant Cloud"). The resharding driver in the open tree is commented out (`Collection::start_resharding`), so each
  step is a call of the collection cluster API by an operator or a control plane.
- Case 1 is a `replicate_shard` with `method: resharding_stream_records` and a `to_shard_id` that is not the
  resharding's shard. The handler (`src/common/collections.rs`, line 340) checks that the source shard and the two
  peers exist. A caller that takes the target from the resharding's state never sends it.
- Case 2 is `finish_resharding` without a `finish_migrating_points` before it. Your own
  `test_resharding_state_transitions` issues exactly this sequence (start, commit read, commit write, finish, on a
  collection without points) and expects each call to succeed, so the stage-only check may be intended for the stage
  machine. `CommitReadHashRing` and `CommitWriteHashRing` carry a `TODO(resharding): Add precondition checks?`.

We found no interleaving of correct calls that produces either state, and no race.

**Expected.** A resharding transfer is accepted only into the shard the scale-up in progress is creating (and, for a
scale-down, only out of the shard it removes). A scale-up is finished only when its new shard has an Active replica,
or the finish activates it.

**Actual.** Both are accepted, and the shard is left with only a `Resharding` replica.

**Impact.** Low: an API caller's mistake is accepted instead of refused. The result is hard to undo through the same
API: `Resharding` is not readable, and `finish_migrating_points` works only while a resharding is in progress.

**What to change.** We did not write a patch. Untested:
- in `check_resharding_destination` (or beside it in both `validate_transfer`s), take the resharding's key and reject
  a resharding transfer whose destination shard (scale-up) or source shard (scale-down) is not the resharding's;
- in `plan_finish_resharding`, for a scale-up, reject the finish unless the new shard has an Active replica. If the
  stage-only finish is intended, the commit of the read hash ring is the earlier place for the same check, because
  from then on reads are routed to the new shard.

Both change what the planner accepts, so they would need a version gate like the one #11700 proposed.
