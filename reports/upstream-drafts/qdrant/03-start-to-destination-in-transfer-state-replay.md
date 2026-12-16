# Consensus: a transfer start to a replica already in a transfer state is not replay-safe

`validate_transfer` checks the destination's state only when the transfer's name is already registered
(`state/plan.rs`, line 2151). A start whose destination is not registered yet, but already is `ManualRecovery`,
`Partial` or `Recovery`, is accepted. Its plan registers the transfer first, then sets the destination's state, then
spawns the driver. After a crash past `RegisterTransfer`, the replay finds the name registered and the destination in a
transfer state, and rejects the start as "already involved in transfer". The transfer stays registered, its
destination never reaches the transfer's state, and no driver runs.

A destination gets there through a collection snapshot recovery on its peer, which proposes `ManualRecovery` for the
peer's replicas (`Partial` with peers before 1.16.4) while it recovers (`snapshots/recover.rs`, lines 281–289). A move
or replication to that peer in that window is accepted.

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying the consensus
state machine (`content_manager/consensus_state_machine`) with [Verus](https://github.com/verus-lang/verus), against a
model of the cluster metadata. The replay proof for a start went through only with the
premise that the destination is not in a transfer state when the start is planned. Without it, the verifier fails
at one place, where the replay after `RegisterTransfer` must be accepted. The test below reproduces it on `dev`.

**Verified version.** The verified port of Qdrant's consensus state machine and its proof are public in [ReFlex](https://github.com/reflex-prover/reflex): [`src/ports/qdrant`](https://github.com/reflex-prover/reflex/tree/main/src/ports/qdrant), with a [summary of what is proved and what is trusted](https://github.com/reflex-prover/reflex/blob/main/docs/ghost-log/qdrant/verification-summary.md). The method is described in [the paper](https://arxiv.org/abs/2612.17672).

**LLM disclosure:** LLM tools helped us write the proof annotations, the test and this text. The finding comes from
the verifier.

**Reproduction** (`dev` 8c84cd48c, 2026-12-16):

```
ManualRecovery/StreamRecords: replay after 0 of 3: ok=true, reached_goal=false
ManualRecovery/StreamRecords: replay after 1 of 3: ok=false, reached_goal=false
replay rejected before the goal: Some(BadRequest { description: "Shard 0 is already involved in transfer 42 -> 43" })
```

<details><summary>Test (append to <code>tests/ops/transfer.rs</code>)</summary>

```rust
// Replay safety of a transfer start whose destination already is in a transfer state: 43 set ManualRecovery (as a
// collection snapshot recovery does on its peer), then a stream-records start from 42 to 43; and 43 set Partial,
// then a snapshot start. After a crash past `RegisterTransfer`, the replay finds the name registered and the
// destination in a transfer state. Fails on dev: the replay is rejected as "already involved" before the
// destination reaches the transfer's state, and the transfer stays registered with no driver.
#[test]
fn start_to_destination_in_transfer_state_is_replay_safe() {
    for (before, method) in [
        (ReplicaState::ManualRecovery, ShardTransferMethod::StreamRecords),
        (ReplicaState::Partial, ShardTransferMethod::Snapshot),
    ] {
        let mut setup = state_machine(transfer_state());
        setup.apply(&set_replica_state_op(0, OTHER_PEER_ID, before, None)).expect("destination state");
        let state = setup.state().clone();
        let operation = collection_meta_op(CollectionMetaOperations::TransferShard(
            COLLECTION.into(),
            ShardTransferOperations::Start(shard_transfer(PEER_ID, OTHER_PEER_ID, true, method)),
        ));
        let mut uncrashed = state_machine(state.clone());
        let Ok(Plan { actions, .. }) = uncrashed.apply(&operation) else {
            continue;
        };
        let goal = uncrashed.state().clone();
        for crash_after in 0..=actions.len() {
            let mut crashed = state.clone();
            for action in &actions[..crash_after] {
                crashed.apply_action(action);
            }
            let reached_goal = crashed == goal;
            let replay = state_machine(crashed).apply(&operation);
            println!("{before:?}/{method:?}: replay after {crash_after} of {}: ok={}, reached_goal={reached_goal}", actions.len(), replay.is_ok());
            assert!(replay.is_ok() || reached_goal, "replay rejected before the goal: {:?}", replay.err());
        }
    }
}
```
</details>

**What to change.** We did not write a patch. Either `validate_transfer` rejects a start whose destination already is
in a transfer state (the replay check then agrees with the first check), or a replay recognises its own registration
(the registered record equals the operation's, and the destination is not yet in the transfer's state).
