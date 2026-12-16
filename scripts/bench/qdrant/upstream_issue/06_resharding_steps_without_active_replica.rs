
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
