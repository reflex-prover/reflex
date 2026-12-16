
// Replay safety of `SetShardReplicaState(Dead)` for a replica of the shard a scale-up is creating, where the replica
// is the destination of a resharding transfer and is not in the `Resharding` state. Shards 0 and 1 are Active on 42;
// a scale-up creates shard 2 on 42; a resharding transfer from 0@42 to 2@43 creates a second replica of shard 2 on
// 43 (`Resharding`); 43's replica is then set to another state (here each state that a recovery or a transfer
// proposes); then it is deactivated. The deactivation aborts the transfer, which aborts the scale-up, which drops
// shard 2. After a crash at any point of the plan, replaying the operation must either be accepted and reach the
// uncrashed result, or find that result already reached. Fails on dev: after the shard is dropped and the resharding
// state is cleared, the replay is rejected ("Not found: shard 2") and the transfer stays registered.
#[test]
fn deactivating_scale_up_target_replica_in_transfer_is_replay_safe() {
    let mut base = auto_resharding_state(2);
    add_peer(&mut base, PEER_ID, Some("1.18.0"));
    add_peer(&mut base, OTHER_PEER_ID, Some("1.18.0"));
    let key = resharding_key(ReshardingDirection::Up, 2);
    let migration = ShardTransfer {
        shard_id: 0,
        to_shard_id: Some(2),
        from: PEER_ID,
        to: OTHER_PEER_ID,
        sync: true,
        method: Some(ShardTransferMethod::ReshardingStreamRecords),
        filter: None,
    };
    let mut rejected = Vec::new();
    for before in [ReplicaState::Resharding, ReplicaState::Partial, ReplicaState::Recovery, ReplicaState::ManualRecovery] {
        let mut setup = state_machine(base.clone());
        setup
            .apply(&collection_meta_op(CollectionMetaOperations::Resharding(COLLECTION.into(), ReshardingOperation::Start(key.clone()))))
            .expect("scale-up start");
        setup
            .apply(&collection_meta_op(CollectionMetaOperations::TransferShard(
                COLLECTION.into(),
                ShardTransferOperations::Start(migration.clone()),
            )))
            .expect("resharding transfer start");
        if before != ReplicaState::Resharding {
            setup.apply(&set_replica_state_op(2, OTHER_PEER_ID, before, None)).expect("state change");
        }
        let state = setup.state().clone();
        let operation = set_replica_state_op(2, OTHER_PEER_ID, ReplicaState::Dead, None);
        let mut uncrashed = state_machine(state.clone());
        let Plan { actions, .. } = uncrashed.apply(&operation).expect("deactivation accepted");
        let goal = uncrashed.state().clone();
        for crash_after in 0..=actions.len() {
            let mut crashed = state.clone();
            for action in &actions[..crash_after] {
                crashed.apply_action(action);
            }
            let reached_goal = crashed == goal;
            let mut machine = state_machine(crashed);
            let replay = machine.apply(&operation);
            if replay.is_ok() && machine.state() != &goal {
                println!("2@43 {before:?}: replay after {crash_after} of {} actions accepted, but the result differs from the uncrashed one", actions.len());
                rejected.push((before, crash_after));
            }
            if let Err(err) = &replay
                && !reached_goal
            {
                let left = machine.state().collection(COLLECTION).expect("collection");
                println!(
                    "2@43 {before:?}: replay after {crash_after} of {} actions rejected: {err}; shards left={:?}, transfers left={}, resharding left={}",
                    actions.len(),
                    { let mut ids: Vec<_> = left.shards.keys().copied().collect(); ids.sort_unstable(); ids },
                    left.transfers.len(),
                    left.resharding.is_some(),
                );
                rejected.push((before, crash_after));
            }
        }
        if !rejected.iter().any(|(state, _)| *state == before) {
            println!("2@43 {before:?}: every replay accepted");
        }
    }
    assert!(rejected.is_empty(), "replay rejected, or accepted with another result, before the goal: {rejected:?}");
}
