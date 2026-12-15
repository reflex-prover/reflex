
// [QD19, witness W16; observation O1] `RemovePeer` at the CSM: the planner emits `RemoveReplica` for every shard
// that holds the peer, with no check for the shard's last source of truth, and nothing in `apply_action` stops it.
// The only guard upstream is the REST handler's `peer_has_shards` check before the proposal, which `force=true`
// skips ("If true - removes peer even if it has shards/replicas on it"). Appended to tests/ops/peer.rs.
//   (a) one shard whose only replica (Active) is on the removed peer;
//   (b) a replication 42 -> 43 in progress (43 Partial), the source peer 42 removed: the abort marks 43 Dead,
//       then 42's replica goes: the shard is left with a Dead replica only.
// Expected on the pin: both accepted; (a) leaves shard 0 with no replica, (b) with one Dead replica.
fn w16_sources(state: &ClusterState) -> Vec<String> {
    let c = state.collection(COLLECTION).expect("collection");
    let mut out: Vec<String> = c
        .shards
        .iter()
        .map(|(id, s)| {
            let mut r: Vec<String> = s.replicas.iter().map(|(p, st)| format!("{p}:{st:?}")).collect();
            r.sort();
            let sourced = s.replicas.values().any(|st| st.is_active())
                || s.replicas.values().any(|st| matches!(st, ReplicaState::Initializing | ReplicaState::Listener));
            format!("shard {id} [{}] source={sourced}", r.join(","))
        })
        .collect();
    out.sort();
    out
}

#[test]
fn w16_remove_peer_last_replica() {
    // (a)
    let mut state = auto_resharding_state(1);
    add_peer(&mut state, OTHER_PEER_ID, Some("1.18.0"));
    state.collections.get_mut(COLLECTION).expect("collection").shards.get_mut(&0).expect("shard").replicas =
        HashMap::from([(OTHER_PEER_ID, ReplicaState::Active)]);
    println!("W16 (a) before: {:?}", w16_sources(&state));
    let mut machine = state_machine(state);
    let outcome = machine.apply(&ConsensusOperations::RemovePeer(OTHER_PEER_ID));
    let ok_a = outcome.is_ok();
    if let Ok(Plan { actions, .. }) = &outcome {
        for (i, a) in actions.iter().enumerate() {
            println!("W16 (a) action {}: {a:?}", i + 1);
        }
    }
    let after_a = w16_sources(machine.state());
    println!("W16 (a) accepted={ok_a} after: {after_a:?}");

    // (b)
    let mut state = transfer_state();
    let transfer = shard_transfer(PEER_ID, OTHER_PEER_ID, true, ShardTransferMethod::StreamRecords);
    let collection = state.collections.get_mut(COLLECTION).expect("collection");
    collection.shards.get_mut(&0).expect("shard").replicas =
        HashMap::from([(PEER_ID, ReplicaState::Active), (OTHER_PEER_ID, ReplicaState::Partial)]);
    collection.transfers.insert(transfer);
    println!("W16 (b) before: {:?}", w16_sources(&state));
    let mut machine = state_machine(state);
    let outcome = machine.apply(&ConsensusOperations::RemovePeer(PEER_ID));
    let ok_b = outcome.is_ok();
    if let Ok(Plan { actions, .. }) = &outcome {
        for (i, a) in actions.iter().enumerate() {
            println!("W16 (b) action {}: {}", i + 1, format!("{a:?}").chars().take(160).collect::<String>());
        }
    }
    let after_b = w16_sources(machine.state());
    println!("W16 (b) accepted={ok_b} after: {after_b:?}");

    let lost = |v: &Vec<String>| v.iter().any(|s| s.ends_with("source=false"));
    assert!(
        !((ok_a && lost(&after_a)) || (ok_b && lost(&after_b))),
        "P2: an accepted RemovePeer left a shard without a source of truth",
    );
}
