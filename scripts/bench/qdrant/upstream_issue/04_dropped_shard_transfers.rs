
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
