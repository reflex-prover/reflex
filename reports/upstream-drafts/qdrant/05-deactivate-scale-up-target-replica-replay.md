# Comment on #11696: `SetShardReplicaState(Dead)` reaches the same replay rejection

*To post as a comment on #11696 (open), not as a new issue: it is the same mechanism through another operation, and
the fix chosen there should cover it. If #11696 is closed by a change to replica removal only, post it as an issue
with the title "Consensus: deactivating a replica of the scale-up's new shard is rejected on replay after the abort
drops the shard".*

---

The same drop-then-replay failure is reachable through `SetShardReplicaState(Dead)`, which neither #11700 nor #11709
touches (both change `plan_replica_changes` only).

`plan_set_shard_replica_state` aborts the resharding first only when the replica **is in a resharding state**
(`current_state.is_resharding()`). A replica of the new shard that is the destination of a resharding transfer but is
in another state takes the second path: its transfers are listed and aborted one by one, the abort of the resharding
transfer aborts the scale-up, and the abort of a scale-up drops the new shard, which is the replica's own shard. The
plan on `dev`:

| # | Action |
|---|---|
| 1 | `InvalidateCleanLocalShards` |
| 2 | `RevertHashRing` |
| 3 | `SetShardNumber(2)` |
| 4 | **`DropShard(2)`** |
| 5 | **`SetReshardingState(None)`** |
| 6 | `StopTransferDriver` |
| 7 | `RevertProxyShard(0)` |
| 8 | `UnregisterTransfer` |

After a crash past action 4, the replay does not find the shard. The function has a branch for that at its top
(shard missing, new state `Dead`, the resharding in progress targets the shard: plan the resharding abort again), so
the replay after action 4 is accepted. After action 5 the resharding state is gone too, the branch no longer applies,
and the replay is rejected with `Not found: shard 2`. Actions 6 to 8 never run on that node: the resharding transfer
stays registered for a shard that no longer exists, and the proxy on its source shard is not reverted.

**Where.** `dev` 8c84cd48c (2026-12-16),
`lib/storage/src/content_manager/consensus_state_machine/state/plan.rs`, `plan_set_shard_replica_state` (line 1571):
the missing-shard branch at lines 1587–1604, the resharding-state test at line 1633, the transfer loop at line 1685.

**Reproduction.** Shards 0 and 1 are Active on 42. A scale-up creates shard 2 on 42. A resharding transfer from 0@42
to 2@43 creates a second replica of shard 2, on 43, in `Resharding`. That replica is set to another state, and then
set `Dead`. The test crashes the deactivation after each action and replays it:

```
2@43 Resharding: every replay accepted
2@43 Partial: replay after 5 of 8 actions rejected: Not found: shard 2; shards left=[0, 1], transfers left=1, resharding left=false
2@43 Partial: replay after 6 of 8 actions rejected: Not found: shard 2; shards left=[0, 1], transfers left=1, resharding left=false
2@43 Partial: replay after 7 of 8 actions rejected: Not found: shard 2; shards left=[0, 1], transfers left=1, resharding left=false
2@43 Recovery: replay after 5 of 8 actions rejected: Not found: shard 2; shards left=[0, 1], transfers left=1, resharding left=false
...
2@43 ManualRecovery: replay after 7 of 8 actions rejected: Not found: shard 2; shards left=[0, 1], transfers left=1, resharding left=false
```

The first line is the control: with the replica still in `Resharding`, the plan aborts the resharding first and
clears the resharding state last, and every replay is accepted. To run: append the test to
`lib/storage/src/content_manager/consensus_state_machine/tests/ops/transfer.rs` and run
`cargo test -p storage --lib deactivating_scale_up_target_replica_in_transfer_is_replay_safe -- --nocapture`.

<details><summary>Test</summary>

```rust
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
```
</details>

**How a cluster gets there.** Like the case in this issue, it is narrow. We ran it at the state-machine level only;
the following is from reading the proposing code. It needs resharding (`cluster.resharding_enabled`, off by
default), a second replica of the new shard made by a resharding transfer to a peer other than the resharding's own
(`replicate_shard` with `to_shard_id` and `resharding_stream_records`), a state change of that replica out of
`Resharding` while the transfer is registered (`SetShardReplicaState` accepts any; a snapshot recovery on that peer
proposes `ManualRecovery`), a deactivation of it, and a crash of a node between two actions of the apply. In the
flow of `tests/consensus_tests/test_resharding.py` the resharding transfers go into the resharding's own replica,
which stays in `Resharding`, and that path is the control line above. So we do not expect this in a cluster that
follows that flow; it is a gap that `replay_after_crash_converges` can also hit.

**For the fix.** Of the two options in the issue: (A), refusing the operation while the scale-up can still be
aborted, would have to cover a deactivation as well as a removal, and a deactivation is what peers propose when a
replica fails an update, so refusing it has a cost. (B), tolerating the missing shard on replay, needs one more
branch here. We tried it: when the shard is missing, the new state is `Dead`, and a transfer of this replica is still
registered, abort those transfers and return, as the existing branch does while the resharding state is still
there. With it the test above passes, every replay reaches the uncrashed result, and the state machine's own tests
pass (154, the same as without it). It changes the consensus state machine only, not `Collection::set_shard_replica_state`,
and it has not been run in a cluster.

<details><summary>Patch tried (consensus state machine only)</summary>

```diff
diff --git a/lib/storage/src/content_manager/consensus_state_machine/state/plan.rs b/lib/storage/src/content_manager/consensus_state_machine/state/plan.rs
index 50a89c141..bdec81b1a 100644
--- a/lib/storage/src/content_manager/consensus_state_machine/state/plan.rs
+++ b/lib/storage/src/content_manager/consensus_state_machine/state/plan.rs
@@ -1614,6 +1614,42 @@ impl ClusterState {
                 return Ok(abort);
             }
 
+            // The shard is gone and no resharding names it, but a transfer of this replica is
+            // still registered: a crash interrupted this operation after a transfer abort
+            // aborted a scale-up, which dropped the shard and cleared the resharding state.
+            // Finish the cleanup: abort what is left of the replica's transfers.
+            // The final `Dead` write is skipped, as it is when the shard is dropped below.
+            if new_state == ReplicaState::Dead {
+                let mut transfers: Vec<_> = state
+                    .transfers
+                    .iter()
+                    .filter(|transfer| transfer.is_source_or_target(peer_id, shard_id))
+                    .map(ShardTransfer::key)
+                    .collect();
+
+                if !transfers.is_empty() {
+                    transfers.sort_by_key(|&key| transfer_sort_key(key));
+
+                    let mut planned = self.clone();
+                    let mut actions = Actions::new();
+
+                    for key in transfers {
+                        let abort = planned.plan_abort_transfer_scoped(
+                            context,
+                            collection.clone(),
+                            key,
+                            AbortTransferScope {
+                                skip_replica: Some((shard_id, peer_id)),
+                            },
+                        )?;
+                        apply_actions(&mut planned, &abort);
+                        actions.extend(abort);
+                    }
+
+                    return Ok(actions);
+                }
+            }
+
             return Err(StorageError::not_found(format!("shard {shard_id}")));
         };
 
```
</details>

**How this was found.** By formal verification, not by an LLM scan: we are verifying the consensus state machine with
[Verus](https://github.com/verus-lang/verus), and the proof of the replay rule for a deactivation that aborts a
resharding transfer went through only where the replica's shard is not the one a scale-up is creating. The test
reproduces the remaining case on `dev`.

**Verified version.** The verified port of Qdrant's consensus state machine and its proof are public in [ReFlex](https://github.com/reflex-prover/reflex): [`src/ports/qdrant`](https://github.com/reflex-prover/reflex/tree/main/src/ports/qdrant), with a [summary of what is proved and what is trusted](https://github.com/reflex-prover/reflex/blob/main/docs/ghost-log/qdrant/verification-summary.md). The method is described in [the paper](https://arxiv.org/abs/2612.17672).

**LLM disclosure:** LLM tools helped us write the proof annotations, the test, the patch and this text. The finding
comes from the verifier.
