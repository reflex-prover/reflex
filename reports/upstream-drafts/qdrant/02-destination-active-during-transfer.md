# Consensus: a transfer's destination set Active while the transfer is registered breaks three invariants

`SetShardReplicaState` accepts any new state for a replica that is the destination of a registered transfer.
`activate_shard` proposes exactly that after a shard snapshot recovery on the destination's peer
(`lib/storage/src/content_manager/snapshots/recover.rs`, line 46: `Active`, `from_state: None`). After it, the
transfer stays registered while its destination is Active, and three things go wrong:

1. **No Active replica.** Removing the source replica (`UpdateCollection`), deactivating it, or setting it `Partial`
   and then aborting the transfer is accepted, because the destination counts as Active. Each plan then aborts the
   transfer, which discards the destination. The shard is left with no Active replica.
2. **A second record under one name.** `validate_transfer` (`state/plan.rs`, line 2151) accepts a start under a
   registered name when the destination is not in a transfer state, so as to re-apply a start after a crash. A start
   with another method or the other kind is accepted the same way and inserted into the transfer `HashSet` as a
   second record. `transfer_by_key` returns whichever record the iteration finds first. Peers that load the
   collection build the set with their own hasher, so they can find different records: an abort by name then marks
   the destination `Dead` on some peers and removes it on others.
3. **A deactivation that is not replay-safe.** Deactivating the source is accepted, and its plan aborts the
   transfer, which discards the Active destination. A crash after that makes the replay find the source the last
   active replica and reject. The source, which was being deactivated because it failed updates, stays Active. Here
   the shard keeps a source of truth throughout (a third replica is `Initializing`), so this is a replay failure
   only. It is the shape of the failure in #10894, through `SetShardReplicaState`, which
   `replica_removal_guard_may_reject` does not exempt.

The state that #10894's test asserts is reached by operations (`update_collection_replica_change_guard_rejects_partial_replay_case`) is the
state of case 1. Without a crash, its plan is accepted and leaves no Active replica.

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying the consensus
state machine (`content_manager/consensus_state_machine`) with [Verus](https://github.com/verus-lang/verus), against a
model of the cluster metadata.
Our model states the rule your error messages state ("must have at least one active replica
after removing") of the state after the operation, and keeps one transfer per name. The proof that the plans refine
the model failed at the removal, the deactivation and the abort for case 1 (the model rejects them), and at the start
for case 2. The replay proof failed at the deactivation for case 3. Each test below reproduces one of them on `dev`.

**Verified version.** The verified port of Qdrant's consensus state machine and its proof are public in [ReFlex](https://github.com/reflex-prover/reflex): [`src/ports/qdrant`](https://github.com/reflex-prover/reflex/tree/main/src/ports/qdrant), with a [summary of what is proved and what is trusted](https://github.com/reflex-prover/reflex/blob/main/docs/ghost-log/qdrant/verification-summary.md). The method is described in [the paper](https://arxiv.org/abs/2612.17672).

**LLM disclosure:** LLM tools helped us write the proof annotations, the tests and this text. The findings come from
the verifier.

**Reproduction** (`dev` 8c84cd48c, 2026-12-16):

```
removing_transfer_source_keeps_an_active_replica:     sync=true: removal accepted=true, replicas={43: Dead}
deactivating_transfer_source_keeps_an_active_replica: deactivation accepted=true      -> no Active replica left
aborting_transfer_keeps_an_active_replica:            abort accepted=true             -> no Active replica left
second_start_under_registered_name_is_one_record:     records under the name: 2; destination after the abort on 64 rebuilt copies: {"None", "Some(Dead)"}
deactivating_transfer_source_is_replay_safe:          replay after 2 of 5 actions: ok=false, reached_goal=false
    replay rejected before the goal: Some(BadInput { description: "Cannot deactivate the last active replica 42 of shard 0" })
```

<details><summary>Tests (append to <code>tests/ops/transfer.rs</code>)</summary>

```rust
// A transfer's destination set Active while the transfer is registered (`activate_shard` proposes this after a shard
// snapshot recovery, with `from_state: None`). Shard 0 is Active on 42; a transfer from 42 to 43 starts (43 Partial);
// then 43 is set Active. Each test then takes a step that dev accepts, and checks the outcome.
fn destination_active_state(sync: bool) -> ClusterState {
    let mut machine = state_machine(transfer_state());
    machine
        .apply(&collection_meta_op(CollectionMetaOperations::TransferShard(
            COLLECTION.into(),
            ShardTransferOperations::Start(shard_transfer(PEER_ID, OTHER_PEER_ID, sync, ShardTransferMethod::StreamRecords)),
        )))
        .expect("start");
    machine.apply(&set_replica_state_op(0, OTHER_PEER_ID, ReplicaState::Active, None)).expect("activate the destination");
    machine.state().clone()
}

fn shard_has_active_replica(machine: &ConsensusStateMachine) -> bool {
    machine.state().collection(COLLECTION).expect("collection").shards[&0].replicas.values().any(|r| r.is_active())
}

// Removing the source replica (`UpdateCollection`): 43 counts as Active, so the removal is accepted; its plan aborts
// the transfer, which discards 43, then removes 42. Fails on dev: the shard is left with no Active replica.
#[test]
fn removing_transfer_source_keeps_an_active_replica() {
    for sync in [true, false] {
        let mut machine = state_machine(destination_active_state(sync));
        let mut remove = UpdateCollectionOperation::new_empty(COLLECTION.into());
        remove.set_shard_replica_changes(vec![collection::shards::replica_set::Change::Remove(0, PEER_ID)]);
        let accepted = machine.apply(&collection_meta_op(CollectionMetaOperations::UpdateCollection(remove))).is_ok();
        let replicas = machine.state().collection(COLLECTION).expect("collection").shards[&0].replicas.clone();
        println!("sync={sync}: removal accepted={accepted}, replicas={replicas:?}");
        assert!(!accepted || shard_has_active_replica(&machine), "no Active replica left");
    }
}

// Deactivating the source (`SetShardReplicaState(42, Dead)`): accepted, aborts the transfer (43 discarded), then marks
// 42 Dead. Fails on dev: no Active replica left.
#[test]
fn deactivating_transfer_source_keeps_an_active_replica() {
    let mut machine = state_machine(destination_active_state(true));
    let accepted = machine.apply(&set_replica_state_op(0, PEER_ID, ReplicaState::Dead, Some(ReplicaState::Active))).is_ok();
    println!("deactivation accepted={accepted}");
    assert!(!accepted || shard_has_active_replica(&machine), "no Active replica left");
}

// The source set Partial (accepted: 43 is Active), then the transfer aborted, as a failed driver proposes. Fails on
// dev: the abort discards 43 and leaves no Active replica.
#[test]
fn aborting_transfer_keeps_an_active_replica() {
    let transfer = shard_transfer(PEER_ID, OTHER_PEER_ID, true, ShardTransferMethod::StreamRecords);
    let mut machine = state_machine(destination_active_state(true));
    machine.apply(&set_replica_state_op(0, PEER_ID, ReplicaState::Partial, Some(ReplicaState::Active))).expect("source Partial");
    let accepted = machine
        .apply(&collection_meta_op(CollectionMetaOperations::TransferShard(
            COLLECTION.into(),
            ShardTransferOperations::Abort { transfer: transfer.key(), reason: "driver failed".into() },
        )))
        .is_ok();
    println!("abort accepted={accepted}");
    assert!(!accepted || shard_has_active_replica(&machine), "no Active replica left");
}

// A second start under the registered transfer's name, as a move with another method: accepted, because the
// destination is not in a transfer state, and registered as a second record. Peers that load the collection build
// their transfer set with their own hasher, so an abort by name can read either record. Fails on dev: two records,
// and copies of the state with rebuilt sets disagree on the destination after the abort.
#[test]
fn second_start_under_registered_name_is_one_record() {
    let first = shard_transfer(PEER_ID, OTHER_PEER_ID, true, ShardTransferMethod::StreamRecords);
    let mut machine = state_machine(destination_active_state(true));
    let _ = machine.apply(&collection_meta_op(CollectionMetaOperations::TransferShard(
        COLLECTION.into(),
        ShardTransferOperations::Start(shard_transfer(PEER_ID, OTHER_PEER_ID, false, ShardTransferMethod::Snapshot)),
    )));
    let records = machine.state().collection(COLLECTION).expect("collection").transfers.iter()
        .filter(|t| t.key() == first.key())
        .count();
    let mut outcomes = std::collections::BTreeSet::new();
    for _ in 0..64 {
        let mut state = machine.state().clone();
        let collection = state.collections.get_mut(COLLECTION).expect("collection");
        collection.transfers = collection.transfers.iter().cloned().collect();
        let mut peer = state_machine(state);
        let _ = peer.apply(&collection_meta_op(CollectionMetaOperations::TransferShard(
            COLLECTION.into(),
            ShardTransferOperations::Abort { transfer: first.key(), reason: "abort".into() },
        )));
        outcomes.insert(format!("{:?}", peer.state().collection(COLLECTION).expect("collection").shards[&0].replicas.get(&OTHER_PEER_ID)));
    }
    println!("records under the name: {records}; destination after the abort on 64 rebuilt copies: {outcomes:?}");
    assert!(records <= 1 && outcomes.len() == 1, "two records under one name, and the copies disagree");
}

// Replay safety of deactivating the source when a third replica (Initializing) keeps the shard a source of truth:
// after a crash past the abort's discard of 43, the replay finds 42 the last active replica and rejects. Fails on
// dev: 42 stays Active although it was being deactivated.
#[test]
fn deactivating_transfer_source_is_replay_safe() {
    const THIRD_PEER_ID: PeerId = 44;
    let mut state = transfer_state();
    add_peer(&mut state, THIRD_PEER_ID, Some("1.18.0"));
    let mut setup = state_machine(state);
    setup.apply(&set_replica_state_op(0, THIRD_PEER_ID, ReplicaState::Initializing, None)).expect("44 initializing");
    setup
        .apply(&collection_meta_op(CollectionMetaOperations::TransferShard(
            COLLECTION.into(),
            ShardTransferOperations::Start(shard_transfer(PEER_ID, OTHER_PEER_ID, true, ShardTransferMethod::StreamRecords)),
        )))
        .expect("start");
    setup.apply(&set_replica_state_op(0, OTHER_PEER_ID, ReplicaState::Active, None)).expect("activate the destination");
    let state = setup.state().clone();
    let operation = set_replica_state_op(0, PEER_ID, ReplicaState::Dead, Some(ReplicaState::Active));
    let mut uncrashed = state_machine(state.clone());
    let Plan { actions, .. } = uncrashed.apply(&operation).expect("deactivation accepted");
    let goal = uncrashed.state().clone();
    for crash_after in 0..=actions.len() {
        let mut crashed = state.clone();
        for action in &actions[..crash_after] {
            crashed.apply_action(action);
        }
        let reached_goal = crashed == goal;
        let replay = state_machine(crashed).apply(&operation);
        println!("replay after {crash_after} of {} actions: ok={}, reached_goal={reached_goal}", actions.len(), replay.is_ok());
        assert!(replay.is_ok() || reached_goal, "replay rejected before the goal: {:?}", replay.err());
    }
}
```
</details>

**Related.** #11601 and PR #11679 are about the removal of a transfer's source too, but in another state: there the
destination is still in its transfer state, and the damage is an entry rejected on replay. Here the destination was
set Active, and the accepted removal leaves no Active replica.

**What to change.** We did not write a patch, because the choice is about the recovery flow. Two directions close all
three cases:
- when a transfer's destination is set to a state outside the transfer (anything but `Dead`, which already aborts),
  abort the transfer as part of the same operation, leaving the replica to the operation;
- or reject such a change while the transfer is registered, so that the recovery has to abort the transfer first.

Each of the three cases needs a registered transfer whose destination is outside its transfer state, and either
direction rules that state out. This is our reading of the code; we have not verified a patch for it.
