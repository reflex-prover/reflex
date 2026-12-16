# raft: an election timeout between `advance_append` and `advance_apply` of a snapshot panics ("error scanning unapplied entries")

Before campaigning, `hup` scans committed, unapplied entries for a configuration change, starting at
`applied + 1`. A follower that has persisted a snapshot (`advance_append`, or `advance_append_async` and
`on_persist_ready`) but not yet applied it has `applied` below the snapshot index, while its store starts after
it. The scan asks for compacted entries, `Storage::entries` returns `Compacted`, and `has_unapplied_conf_changes`
treats that as fatal. If the election timer fires in this window, the node panics.

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying raft-rs
against an abstract Raft specification with [Verus](https://github.com/verus-lang/verus). For `hup`, the verifier could
not prove that this scan starts inside the range the store holds. The test below reproduces the panic on master.

**Verified version.** The verified port of raft-rs and its proof are public in [ReFlex](https://github.com/reflex-prover/reflex): [`src/ports/raftrs`](https://github.com/reflex-prover/reflex/tree/main/src/ports/raftrs), with a [summary of what is proved and what is trusted](https://github.com/reflex-prover/reflex/blob/main/docs/ghost-log/raftrs/verification-summary.md) and [the record of the verified fixes](https://github.com/reflex-prover/reflex/blob/main/docs/ghost-log/raftrs/fixes.md). The method is described in [the paper](https://arxiv.org/abs/2612.17672).

**LLM disclosure:** LLM tools helped us write the proof annotations, the test and this text. The finding itself
comes from the verifier.

**Where.** `src/raft.rs` on master b7a2521a, `hup` (line 1622) and `has_unapplied_conf_changes` (line 1666):

```rust
// If there is a pending snapshot, its index will be returned by
// `maybe_first_index`. Note that snapshot updates configuration
// already, so as long as pending entries don't contain conf change
// it's safe to start campaign.
let low = match self.raft_log.unstable.maybe_first_index() {
    Some(idx) => idx,
    None => self.raft_log.applied + 1,
};
let high = self.raft_log.committed + 1;
let ctx = GetEntriesContext(GetEntriesFor::TransferLeader);
if self.has_unapplied_conf_changes(low, high, ctx) {
```

```rust
if let Err(err) = self.raft_log.scan(lo, hi, page_size, context, |ents| { /* ... */ }) {
    fatal!(
        self.logger,
        "error scanning unapplied entries [{}, {}): {:?}",
        lo,
        hi,
        err
    );
}
```

The comment covers only a pending snapshot. Once the snapshot is persisted, `stable_snap` removes it from
`unstable`, `maybe_first_index` returns `None`, and the scan starts at `applied + 1`, below the store's first
index until `advance_apply` runs.

**Reproduction.** Node 1 of voters {1, 2} receives a snapshot at index 5 from leader 2. The host persists the
Ready and calls `advance_append`, planning to apply the snapshot later (`applied` 0, `committed` 5). The leader
goes quiet and the election timer fires before `advance_apply`:

```
thread 'election_timeout_after_persisted_unapplied_snapshot_aborts' (2841066) panicked at src/raft.rs:1689:13:
error scanning unapplied entries [1, 6): Store(Compacted), raft_id: 1
```

A second test calls `campaign()` at the same point, with the same panic.

To run: save the module as `tests/unapplied_snapshot_campaign.rs` and run
`cargo test --test unapplied_snapshot_campaign -- --nocapture`.

<details><summary>Test module</summary>

```rust
//! A follower that persisted a snapshot through `advance_append` (the split-apply API) but has
//! not applied it yet aborts when its election timer fires or when it is asked to campaign.
//! `hup` scans the log for unapplied configuration entries from `applied + 1`, which the
//! persisted snapshot has compacted away, and the scan treats the store's `Compacted` answer
//! as fatal.
use raft::eraftpb::{ConfState, Message, MessageType, Snapshot};
use raft::storage::MemStorage;
use raft::{Config, RawNode};
use std::panic::{catch_unwind, AssertUnwindSafe};

fn logger() -> slog::Logger {
    slog::Logger::root(slog::Discard, slog::o!())
}

fn panic_text(e: Box<dyn std::any::Any + Send>) -> String {
    if let Some(s) = e.downcast_ref::<String>() { return s.clone(); }
    if let Some(s) = e.downcast_ref::<&str>() { return s.to_string(); }
    "<non-string panic payload>".to_string()
}

/// Node 1 of {1, 2} receives a snapshot at index 5 from the leader 2; the host persists the
/// Ready (snapshot, hard state) and reports it with `advance_append`, but applies later.
fn follower_with_persisted_unapplied_snapshot() -> RawNode<MemStorage> {
    let storage = MemStorage::new_with_conf_state(ConfState { voters: vec![1, 2], ..Default::default() });
    let cfg = Config::new(1);
    let mut node = RawNode::new(&cfg, storage, &logger()).unwrap();

    let mut snap = Snapshot::default();
    snap.mut_metadata().index = 5;
    snap.mut_metadata().term = 1;
    snap.mut_metadata().mut_conf_state().voters = vec![1, 2];
    let mut m = Message::default();
    m.set_msg_type(MessageType::MsgSnapshot);
    m.from = 2;
    m.to = 1;
    m.term = 1;
    m.set_snapshot(snap);
    node.step(m).unwrap();

    let rd = node.ready();
    assert!(!rd.snapshot().is_empty(), "the Ready carries the snapshot");
    node.mut_store().wl().apply_snapshot(rd.snapshot().clone()).unwrap();
    if !rd.entries().is_empty() { node.mut_store().wl().append(rd.entries()).unwrap(); }
    if let Some(hs) = rd.hs() { node.mut_store().wl().set_hardstate(hs.clone()); }
    let _light = node.advance_append(rd);
    assert_eq!(node.raft.raft_log.applied, 0, "not applied yet");
    assert_eq!(node.raft.raft_log.committed, 5);
    node
}

#[test]
fn election_timeout_after_persisted_unapplied_snapshot_aborts() {
    let mut node = follower_with_persisted_unapplied_snapshot();
    // the leader goes quiet and the election timer fires before `advance_apply`
    let r = catch_unwind(AssertUnwindSafe(|| {
        for _ in 0..100 {
            node.tick();
        }
    }));
    let msg = panic_text(r.expect_err("the election timeout after a persisted, unapplied snapshot did not abort"));
    eprintln!("panic: {msg}");
    assert!(msg.contains("error scanning unapplied entries"), "unexpected panic text: {msg}");
}

#[test]
fn campaign_after_persisted_unapplied_snapshot_aborts() {
    let mut node = follower_with_persisted_unapplied_snapshot();
    // the scan starts at applied + 1 = 1, below the store's first index 6
    let r = catch_unwind(AssertUnwindSafe(|| { let _ = node.campaign(); }));
    let msg = panic_text(r.expect_err("campaign() after a persisted, unapplied snapshot did not abort"));
    eprintln!("panic: {msg}");
    assert!(msg.contains("error scanning unapplied entries"), "unexpected panic text: {msg}");
}
```

</details>

**Impact.** The node panics. The combined `advance` has no such window, but the split API exists so hosts can
apply entries and snapshots off the raft thread, and applying a snapshot takes time. A host that keeps ticking
meanwhile hits this on an ordinary election timeout. TiKV avoids it by not ticking while a snapshot is pending
or being applied (`components/raftstore/src/store/fsm/peer.rs`, `on_raft_base_tick`: "When having pending
snapshot, if election timeout is met, it can't pass the pending conf change check because first index has been
updated to a value that is larger than last index."). Other hosts would have to know to do the same.

**Fix.** Start the scan at `max(applied + 1, first_index)`: a restored snapshot's configuration is already in
effect, which the existing comment relies on for a pending snapshot. Alternatively, decline the campaign while
`applied + 1` is below the first index, as for a pending configuration change.

**Formally verified fix.** We made the first change in our Verus port. Before, the proof needed a precondition that
a node campaigns only after applying its last snapshot. With the scan starting at the first index, Verus proves the
scan stays inside the log (the `fatal!` is unreachable) and that the election still waits for every committed
configuration entry to be applied, without that precondition.

On master b7a2521a with the patch, raft-rs's own tests pass (`cargo test --all`, 282 tests). The reproduction tests
above expect the panic, so with the patch they fail, as they should. The regression tests below assert the fixed
behaviour: the election timer and `campaign()` both start a campaign (the node becomes a candidate at term 2). Both
pass with the patch:

```
test campaign_after_persisted_unapplied_snapshot_campaigns ... ok
test election_timeout_after_persisted_unapplied_snapshot_campaigns ... ok
```

On master both panic ("error scanning unapplied entries [1, 6): Store(Compacted)"). To run: save the module as
`tests/unapplied_snapshot_campaign_fixed.rs` and run `cargo test --test unapplied_snapshot_campaign_fixed`.

<details><summary>Regression tests</summary>

```rust
//! Regression test for the fix of `hup`'s scan (it starts at `max(applied + 1, first_index)`): a
//! follower that persisted a snapshot and has not applied it yet campaigns normally when its
//! election timer fires or when it is asked to.
use raft::eraftpb::{ConfState, Message, MessageType, Snapshot};
use raft::storage::MemStorage;
use raft::{Config, RawNode, StateRole};

fn logger() -> slog::Logger {
    slog::Logger::root(slog::Discard, slog::o!())
}

/// Node 1 of {1, 2} receives a snapshot at index 5 from the leader 2; the host persists the
/// Ready (snapshot, hard state) and reports it with `advance_append`, but applies later.
fn follower_with_persisted_unapplied_snapshot() -> RawNode<MemStorage> {
    let storage = MemStorage::new_with_conf_state(ConfState { voters: vec![1, 2], ..Default::default() });
    let cfg = Config::new(1);
    let mut node = RawNode::new(&cfg, storage, &logger()).unwrap();

    let mut snap = Snapshot::default();
    snap.mut_metadata().index = 5;
    snap.mut_metadata().term = 1;
    snap.mut_metadata().mut_conf_state().voters = vec![1, 2];
    let mut m = Message::default();
    m.set_msg_type(MessageType::MsgSnapshot);
    m.from = 2;
    m.to = 1;
    m.term = 1;
    m.set_snapshot(snap);
    node.step(m).unwrap();

    let rd = node.ready();
    assert!(!rd.snapshot().is_empty(), "the Ready carries the snapshot");
    node.mut_store().wl().apply_snapshot(rd.snapshot().clone()).unwrap();
    if !rd.entries().is_empty() { node.mut_store().wl().append(rd.entries()).unwrap(); }
    if let Some(hs) = rd.hs() { node.mut_store().wl().set_hardstate(hs.clone()); }
    let _light = node.advance_append(rd);
    assert_eq!(node.raft.raft_log.applied, 0, "not applied yet");
    assert_eq!(node.raft.raft_log.committed, 5);
    node
}

#[test]
fn election_timeout_after_persisted_unapplied_snapshot_campaigns() {
    let mut node = follower_with_persisted_unapplied_snapshot();
    for _ in 0..100 {
        node.tick();
        if node.raft.state != StateRole::Follower {
            break;
        }
    }
    assert_eq!(node.raft.state, StateRole::Candidate, "the election timer started a campaign");
    assert_eq!(node.raft.term, 2);
}

#[test]
fn campaign_after_persisted_unapplied_snapshot_campaigns() {
    let mut node = follower_with_persisted_unapplied_snapshot();
    node.campaign().unwrap();
    assert_eq!(node.raft.state, StateRole::Candidate);
    assert_eq!(node.raft.term, 2);
}
```

</details>

<details><summary>Patch against master b7a2521a</summary>

```diff
--- a/src/raft.rs
+++ b/src/raft.rs
@@ -1634,10 +1634,13 @@
         // If there is a pending snapshot, its index will be returned by
         // `maybe_first_index`. Note that snapshot updates configuration
         // already, so as long as pending entries don't contain conf change
-        // it's safe to start campaign.
+        // it's safe to start campaign. Otherwise the scan starts at the applied
+        // index, but not below the first index: a snapshot that is persisted but
+        // not yet applied has compacted the entries in between, and its
+        // configuration is in effect already.
         let low = match self.raft_log.unstable.maybe_first_index() {
             Some(idx) => idx,
-            None => self.raft_log.applied + 1,
+            None => cmp::max(self.raft_log.applied + 1, self.raft_log.first_index()),
         };
         let high = self.raft_log.committed + 1;
         let ctx = GetEntriesContext(GetEntriesFor::TransferLeader);
```

</details>
