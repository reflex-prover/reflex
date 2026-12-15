
// [QD19, witness W17] The shard-key operations at the CSM, from the suite's own custom-sharding state. Appended to
// tests/ops/shard_key.rs.
//   (a) DropShardKey of a key whose shard an ordinary transfer names: the plan aborts nothing but a resharding of
//       that key. Expected on the pin: accepted; the shard is gone and the transfer is still registered (P2:
//       a registered transfer names an existing shard; the same shape as K3/W8).
//   (b) CreateShardKey with an empty nested placement list (`[[]]`; Qdrant's own TODO in the planner).
//       Expected: accepted; a shard with no replica.
//   (c) CreateShardKey with `initial_state: Some(Partial)` (the documented use: the shard is filled by a transfer
//       before it serves). Expected: accepted; a shard whose only replica is Partial.
//   (d) CreateShardKey when a shard outside every key holds the id the planner picks (max over the key mapping
//       + 1). Expected: accepted; the existing shard's replicas are replaced.
fn w17_shards(state: &ClusterState) -> Vec<String> {
    let c = state.collection(COLLECTION).expect("collection");
    let mut out: Vec<String> = c
        .shards
        .iter()
        .map(|(id, s)| {
            let mut r: Vec<String> = s.replicas.iter().map(|(p, st)| format!("{p}:{st:?}")).collect();
            r.sort();
            format!("{id}[{}]", r.join(","))
        })
        .collect();
    out.sort();
    out
}

#[test]
fn w17_shard_key_ops() {
    use collection::shards::transfer::{ShardTransfer, ShardTransferMethod};

    // (a)
    let mut state = custom_sharding_state();
    add_peer(&mut state, PEER_ID, Some("1.18.0"));
    add_peer(&mut state, OTHER_PEER_ID, Some("1.18.0"));
    add_shard_key(&mut state, ShardKey::from("north"), &[1]);
    let mut machine = state_machine(state);
    let transfer = ShardTransfer {
        shard_id: 1,
        to_shard_id: None,
        from: PEER_ID,
        to: OTHER_PEER_ID,
        sync: true,
        method: Some(ShardTransferMethod::StreamRecords),
        filter: None,
    };
    let start = machine.apply(&collection_meta_op(CollectionMetaOperations::TransferShard(
        COLLECTION.into(),
        ShardTransferOperations::Start(transfer),
    )));
    let drop = machine.apply(&drop_shard_key_op(ShardKey::from("north")));
    let ok_a = drop.is_ok();
    if let Ok(Plan { actions, .. }) = &drop {
        for (i, a) in actions.iter().enumerate() {
            println!("W17 (a) action {}: {a:?}", i + 1);
        }
    }
    let after = machine.state().collection(COLLECTION).expect("collection");
    let dangling: Vec<_> =
        after.transfers.iter().filter(|t| !after.shards.contains_key(&t.shard_id)).map(|t| t.key()).collect();
    println!(
        "W17 (a) transfer start ok={} | drop ok={ok_a} | after: shards={:?}, transfers naming a missing shard={dangling:?}",
        start.is_ok(),
        w17_shards(machine.state()),
    );
    let bad_a = ok_a && !dangling.is_empty();

    // (b)
    let mut state = custom_sharding_state();
    add_peer(&mut state, PEER_ID, Some("1.18.0"));
    let mut machine = state_machine(state);
    let outcome = machine.apply(&create_shard_key_op(ShardKey::from("east"), vec![vec![]], None));
    let ok_b = outcome.is_ok();
    println!("W17 (b) placement [[]]: accepted={ok_b} after: shards={:?}", w17_shards(machine.state()));
    let bad_b = ok_b
        && machine.state().collection(COLLECTION).expect("collection").shards.values().any(|s| s.replicas.is_empty());

    // (c)
    let mut state = custom_sharding_state();
    add_peer(&mut state, PEER_ID, Some("1.18.0"));
    let mut machine = state_machine(state);
    let outcome = machine.apply(&create_shard_key_op(
        ShardKey::from("west"),
        vec![vec![PEER_ID]],
        Some(ReplicaState::Partial),
    ));
    let ok_c = outcome.is_ok();
    println!("W17 (c) initial_state Partial: accepted={ok_c} after: shards={:?}", w17_shards(machine.state()));

    // (d)
    let mut state = custom_sharding_state();
    add_peer(&mut state, PEER_ID, Some("1.18.0"));
    add_peer(&mut state, OTHER_PEER_ID, Some("1.18.0"));
    state.collections.get_mut(COLLECTION).expect("collection").shards.insert(
        1,
        ShardInfo { replicas: HashMap::from([(OTHER_PEER_ID, ReplicaState::Active)]) },
    );
    println!("W17 (d) before: shards={:?} (shard 1 under no key)", w17_shards(&state));
    let mut machine = state_machine(state);
    let outcome = machine.apply(&create_shard_key_op(ShardKey::from("south"), vec![vec![PEER_ID]], None));
    println!("W17 (d) accepted={} after: shards={:?}", outcome.is_ok(), w17_shards(machine.state()));

    assert!(!bad_a, "P2: an accepted DropShardKey dropped a shard that a registered transfer still names");
    assert!(!bad_b, "P2: an accepted CreateShardKey created a shard with no replica");
}
