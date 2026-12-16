# engine: `LogIdList::purge` panics in debug builds when a snapshot replaces a newer term's uncommitted entries

When a follower installs a snapshot that reaches past its last log index, `LogIdList::purge` clears the log. Before
it does, it asserts that the snapshot's log id is greater than the last log id. Log ids compare by leader first. A
snapshot whose last included entry belongs to an older term can reach past an uncommitted entry of a newer term,
and then the snapshot's log id is the smaller of the two. With debug assertions enabled, the assertion fails and the
core panics. Without them, the purge clears the log, which is the intended outcome.

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying openraft's
`Engine` against an abstract Raft specification with [Verus](https://github.com/verus-lang/verus). The verifier
could not prove this assertion. We had recorded the fact it needs as a property of the protocol. When we checked
that property against Raft, it did not hold. The test below reproduces the failure on main.
**LLM disclosure:** LLM tools helped us write the proof annotations, the test and this text. The finding itself
comes from the verification.

**Where.** `openraft/src/engine/log_id_list.rs`, `LogIdList::purge`, reached from
`FollowingHandler::install_full_snapshot`. The code is from `main` a7aae613 (2026-12-16). Release v0.10.2 has the
same assertion, with the condition written as `upto_index >= self.last().next_index()`.

```rust
// When installing snapshot it may need to purge across the `last_log_id`.
if self.last().is_none_or(|last| upto_index > last.index()) {
    debug_assert!(Some(upto) > self.last());
    self.purged = Some(upto.clone());
    self.key_log_ids.clear();
    return;
}
```

`install_full_snapshot` checks only that the snapshot is above the local committed log id, at a greater index. When
the local log has no entry at the snapshot's index, nothing is truncated, and the purge takes this branch.

**Reproduction.** In a cluster of five voters, 0 to 4, a run like Figure 8 of the Raft paper leaves node 0 in this
state:
1. Node 1 leads term 4. Entries through `(4,1,9)` commit. Node 1 then appends `(4,1,10)` to `(4,1,2000)` and
   replicates them to node 3 only.
2. Node 2 wins term 5 with the votes of nodes 0, 2 and 4, whose logs end at `(4,1,9)`. It appends `(5,2,10)`, sends
   it to node 0 only, and is deposed. Node 0 is then cut off.
3. Node 3 wins term 6 with the votes of nodes 1, 3 and 4, and commits term 4's entries with an entry of its own,
   `(6,3,2001)`.
4. Node 4 receives the entries in chunks, and each request carries the commit `(6,3,2001)`. A follower commits the
   smaller of that and its last entry, so node 4 applies through `(4,1,2000)`. A snapshot is built there, before
   node 4 receives `(6,3,2001)`.
5. Node 4 leads term 7. It purges its log up to the snapshot, less `max_in_snapshot_log_to_keep` (1000 by default),
   so through index 1000.
6. Node 0 comes back. Node 4 holds no log entry at node 0's last indexes to probe with, so it sends its snapshot.

Node 0 has committed through `(4,1,9)` and holds the uncommitted `(5,2,10)`. The snapshot ends at `(4,1,2000)`:
- it is above node 0's commit;
- it lies past node 0's last index;
- its last included entry belongs to term 4, older than node 0's last entry.

The unit test below builds node 0's state and installs the snapshot. With debug assertions enabled, it panics:

```text
panicked at openraft/src/engine/log_id_list.rs:287:13:
assertion failed: Some(upto) > self.last()
```

Without debug assertions (a release build), the test passes: the snapshot replaces node 0's log, `(5,2,10)`
included. The test builds the state directly; we have not run the scenario in a cluster.

To run it:
1. Add the test to `openraft/src/engine/handler/following_handler/install_snapshot_test.rs`. It uses that file's
   imports.
2. Run `cargo test -p openraft --lib test_install_snapshot_beyond_higher_term_uncommitted_tail`.

<details><summary>Unit test</summary>

```rust
#[test]
fn test_install_snapshot_beyond_higher_term_uncommitted_tail() -> anyhow::Result<()> {
    // Five voters, 0 to 4; this node is 0. A run like Figure 8 of the Raft paper:
    // - Node 1 leads term 4. Entries through (4,1,9) commit. Node 1 then appends (4,1,10) to (4,1,2000)
    //   and replicates them to node 3 only.
    // - Node 2 wins term 5 with the votes of nodes 0, 2 and 4, appends (5,2,10), sends it to node 0
    //   only, and is deposed. Node 0 is then cut off.
    // - Node 3 wins term 6 with the votes of nodes 1, 3 and 4, and commits term 4's entries with an
    //   entry of its own, (6,3,2001).
    // - Node 4 receives the entries in chunks. Each request carries the commit (6,3,2001); a follower
    //   commits the smaller of that and its last entry, so node 4 applies through (4,1,2000) and builds
    //   a snapshot there before it receives (6,3,2001).
    // - Node 4 leads term 7 and purges its log up to the snapshot, less `max_in_snapshot_log_to_keep`.
    //   When node 0 comes back, node 4 has no log to probe it with and sends the snapshot.
    // The snapshot's last included entry belongs to an older term than node 0's last entry, and it lies
    // past node 0's last index.
    let m01234 = Membership::<u64, ()>::new_with_defaults(vec![btreeset! {0, 1, 2, 3, 4}], []);
    let mut eng = {
        let mut eng = Engine::<UTConfig>::testing_default(0);
        eng.state.enable_validation(false); // Disable validation for incomplete state

        eng.state.vote.update(
            UTConfig::<()>::now(),
            Duration::from_millis(500),
            Vote::new_committed(7, 4),
        );
        eng.state.apply_progress_mut().accept(log_id(4, 1, 9));
        eng.state.log_ids = LogIdList::new(None, vec![
            //
            log_id(1, 1, 1),
            log_id(4, 1, 9),
            log_id(5, 2, 10),
        ]);

        eng.state.snapshot_meta = SnapshotMetaOf::<UTConfig> {
            last_log_id: Some(log_id(1, 1, 1)),
            last_membership: StoredMembershipOf::<UTConfig>::new(Some(log_id(1, 1, 1)), m01234.clone()),
        };

        eng.state.server_state = eng.calc_server_state();

        eng
    };

    let cond = eng.following_handler().install_full_snapshot(SnapshotOf::<UTConfig, ()> {
        meta: SnapshotMetaOf::<UTConfig> {
            last_log_id: Some(log_id(4, 1, 2000)),
            last_membership: StoredMembershipOf::<UTConfig>::new(Some(log_id(1, 1, 1)), m01234.clone()),
        },
        snapshot: (),
    });

    // The snapshot replaces the whole log, (5,2,10) included: its log id is smaller than the last log
    // id, but it lies past the last index.
    assert_eq!(
        Some(Condition::Snapshot::<UTConfig> {
            log_id: log_id(4, 1, 2000)
        }),
        cond
    );
    assert!(eng.state.log_ids.key_log_ids().is_empty());
    assert_eq!(Some(&log_id(4, 1, 2000)), eng.state.log_ids.purged());
    assert_eq!(Some(&log_id(4, 1, 2000)), eng.state.local_committed());

    Ok(())
}
```

</details>

**Impact.** With debug assertions enabled, the follower's `RaftCore` panics while installing such a snapshot, and
the node stops. Without debug assertions we know of no effect: the purge clears the log, as intended.

The state needs all of the following:
- A leader that appended more than `max_in_snapshot_log_to_keep` entries (1000 by default) past the follower's
  stale index, and replicated them to a minority before losing leadership. A later leader then commits them.
- A follower that holds an uncommitted entry of a newer term at that index, and hears nothing from the leader that
  commits the older entries.
- A snapshot that ends among the older term's entries, sent by a leader that has purged its log past the
  follower's stale index.

**Fix.** Remove the assertion. The branch runs only when the snapshot's index is past the last index, which is the
order the purge needs. The log-id order does not hold in general: a snapshot whose last included entry belongs to an
older term can replace uncommitted entries of a newer term. The patch removes the assertion, says why in a comment,
and adds the test above as a regression test.

**Formally verified fix.** We made the same change in our Verus port. Verus now proves the purge on this path
without the assumption that the assertion needed: the purge no longer carries a precondition, and the trusted fact
we had recorded for it is gone. The rest of the snapshot-install proof is unchanged. With the assertion restored,
the verifier rejects `LogIdList::purge`. With the corresponding upstream patch, the `openraft` crate's library tests pass (`cargo test -p openraft --lib`:
1057 tests, the new one among them), and the new test also passes in a release build.

<details><summary>Patch against main a7aae613</summary>

```diff
diff --git a/openraft/src/engine/handler/following_handler/install_snapshot_test.rs b/openraft/src/engine/handler/following_handler/install_snapshot_test.rs
index 6ceffb86..766d9da6 100644
--- a/openraft/src/engine/handler/following_handler/install_snapshot_test.rs
+++ b/openraft/src/engine/handler/following_handler/install_snapshot_test.rs
@@ -781,3 +781,70 @@ fn test_install_snapshot_conflict_at_committed_index() {
         snapshot: (),
     });
 }
+
+#[test]
+fn test_install_snapshot_beyond_higher_term_uncommitted_tail() -> anyhow::Result<()> {
+    // Five voters, 0 to 4; this node is 0. A run like Figure 8 of the Raft paper:
+    // - Node 1 leads term 4. Entries through (4,1,9) commit. Node 1 then appends (4,1,10) to (4,1,2000)
+    //   and replicates them to node 3 only.
+    // - Node 2 wins term 5 with the votes of nodes 0, 2 and 4, appends (5,2,10), sends it to node 0
+    //   only, and is deposed. Node 0 is then cut off.
+    // - Node 3 wins term 6 with the votes of nodes 1, 3 and 4, and commits term 4's entries with an
+    //   entry of its own, (6,3,2001).
+    // - Node 4 receives the entries in chunks. Each request carries the commit (6,3,2001); a follower
+    //   commits the smaller of that and its last entry, so node 4 applies through (4,1,2000) and builds
+    //   a snapshot there before it receives (6,3,2001).
+    // - Node 4 leads term 7 and purges its log up to the snapshot, less `max_in_snapshot_log_to_keep`.
+    //   When node 0 comes back, node 4 has no log to probe it with and sends the snapshot.
+    // The snapshot's last included entry belongs to an older term than node 0's last entry, and it lies
+    // past node 0's last index.
+    let m01234 = Membership::<u64, ()>::new_with_defaults(vec![btreeset! {0, 1, 2, 3, 4}], []);
+    let mut eng = {
+        let mut eng = Engine::<UTConfig>::testing_default(0);
+        eng.state.enable_validation(false); // Disable validation for incomplete state
+
+        eng.state.vote.update(
+            UTConfig::<()>::now(),
+            Duration::from_millis(500),
+            Vote::new_committed(7, 4),
+        );
+        eng.state.apply_progress_mut().accept(log_id(4, 1, 9));
+        eng.state.log_ids = LogIdList::new(None, vec![
+            //
+            log_id(1, 1, 1),
+            log_id(4, 1, 9),
+            log_id(5, 2, 10),
+        ]);
+
+        eng.state.snapshot_meta = SnapshotMetaOf::<UTConfig> {
+            last_log_id: Some(log_id(1, 1, 1)),
+            last_membership: StoredMembershipOf::<UTConfig>::new(Some(log_id(1, 1, 1)), m01234.clone()),
+        };
+
+        eng.state.server_state = eng.calc_server_state();
+
+        eng
+    };
+
+    let cond = eng.following_handler().install_full_snapshot(SnapshotOf::<UTConfig, ()> {
+        meta: SnapshotMetaOf::<UTConfig> {
+            last_log_id: Some(log_id(4, 1, 2000)),
+            last_membership: StoredMembershipOf::<UTConfig>::new(Some(log_id(1, 1, 1)), m01234.clone()),
+        },
+        snapshot: (),
+    });
+
+    // The snapshot replaces the whole log, (5,2,10) included: its log id is smaller than the last log
+    // id, but it lies past the last index.
+    assert_eq!(
+        Some(Condition::Snapshot::<UTConfig> {
+            log_id: log_id(4, 1, 2000)
+        }),
+        cond
+    );
+    assert!(eng.state.log_ids.key_log_ids().is_empty());
+    assert_eq!(Some(&log_id(4, 1, 2000)), eng.state.log_ids.purged());
+    assert_eq!(Some(&log_id(4, 1, 2000)), eng.state.local_committed());
+
+    Ok(())
+}
diff --git a/openraft/src/engine/log_id_list.rs b/openraft/src/engine/log_id_list.rs
index 86a66913..5c6f8640 100644
--- a/openraft/src/engine/log_id_list.rs
+++ b/openraft/src/engine/log_id_list.rs
@@ -283,8 +283,10 @@ where CLID: RaftCommittedLeaderId
         let upto_index = upto.index();
 
         // When installing snapshot it may need to purge across the `last_log_id`.
+        //
+        // `upto` may be smaller than the last log id: a snapshot whose last included entry belongs to an
+        // older term can reach past uncommitted entries of a newer term, which it replaces.
         if self.last().is_none_or(|last| upto_index > last.index()) {
-            debug_assert!(Some(upto) > self.last());
             self.purged = Some(upto.clone());
             self.key_log_ids.clear();
             return;
```

</details>
