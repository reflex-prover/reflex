# raft: a removed node asked to campaign wins the election and panics in `become_leader`

`Raft::hup` does not check `promotable`, so a node that has applied its own removal can still start an election
through `RawNode::campaign()`. Voting does not check membership, so the remaining voters grant the vote when the
node's log is up to date, and the node wins. `become_leader` then unwraps the node's own progress, which the
removal deleted, and panics. etcd/raft refuses this in `hup` ("%x is unpromotable and can not campaign");
raft-rs checks `promotable` only in `tick_election` and for `MsgTimeoutNow`.

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying raft-rs
against an abstract Raft specification with [Verus](https://github.com/verus-lang/verus). The specification lets only a
voter of its configuration start an election, and for `hup` the verifier could not prove that the node is one.
The test below reproduces the panic on master.

**Verified version.** The verified port of raft-rs and its proof are public in [ReFlex](https://github.com/reflex-prover/reflex): [`src/ports/raftrs`](https://github.com/reflex-prover/reflex/tree/main/src/ports/raftrs), with a [summary of what is proved and what is trusted](https://github.com/reflex-prover/reflex/blob/main/docs/ghost-log/raftrs/verification-summary.md) and [the record of the verified fixes](https://github.com/reflex-prover/reflex/blob/main/docs/ghost-log/raftrs/fixes.md). The method is described in [the paper](https://arxiv.org/abs/2612.17672).

**LLM disclosure:** LLM tools helped us write the proof annotations, the test and this text. The finding itself
comes from the verifier.

**Where.** `src/raft.rs` on master b7a2521a. `hup` (line 1622) checks only the leader role and unapplied
configuration changes before campaigning:

```rust
fn hup(&mut self, transfer_leader: bool) {
    if self.state == StateRole::Leader {
        // ...
        return;
    }
    // ... unapplied configuration changes ...
    if transfer_leader {
        self.campaign(CAMPAIGN_TRANSFER);
    } else if self.pre_vote {
        self.campaign(CAMPAIGN_PRE_ELECTION);
    } else {
        self.campaign(CAMPAIGN_ELECTION);
    }
}
```

`become_leader`, line 1339:

```rust
let id = self.id;
self.mut_prs().get_mut(id).unwrap().become_replicate();
```

**Reproduction.** Three voters, every message delivered:
1. Node 2 is elected and removes node 1. All three nodes apply the removal; node 1's `promotable()` is false.
2. The application calls `campaign()` on node 1, which becomes a candidate and asks nodes 2 and 3.
3. Both grant the vote (their logs are no longer than node 1's, and `check_quorum` is off). The second grant
   elects node 1, which panics:

```
thread 'removed_node_asked_to_campaign_aborts_on_winning' (2840675) panicked at src/raft.rs:1339:36:
called `Option::unwrap()` on a `None` value
```

To run: save the module as `tests/removed_node_campaign.rs` and run
`cargo test --test removed_node_campaign -- --nocapture`.

<details><summary>Test module</summary>

```rust
//! A node that applied its own removal can still be asked to campaign: `hup` does not check
//! `promotable`. The remaining voters grant the vote and `become_leader` unwraps the winner's
//! own progress, which the removal deleted.
use raft::eraftpb::{ConfChangeSingle, ConfChangeType, ConfChangeV2, ConfState, EntryType, Message};
use raft::storage::MemStorage;
use raft::{Config, RawNode, StateRole};
use std::collections::HashMap;
use std::panic::{catch_unwind, AssertUnwindSafe};

fn logger() -> slog::Logger {
    slog::Logger::root(slog::Discard, slog::o!())
}

fn panic_text(e: Box<dyn std::any::Any + Send>) -> String {
    if let Some(s) = e.downcast_ref::<String>() { return s.clone(); }
    if let Some(s) = e.downcast_ref::<&str>() { return s.to_string(); }
    "<non-string panic payload>".to_string()
}

fn remove_node(id: u64) -> ConfChangeV2 {
    let mut cs = ConfChangeSingle::default();
    cs.set_change_type(ConfChangeType::RemoveNode);
    cs.node_id = id;
    let mut cc = ConfChangeV2::default();
    cc.changes = vec![cs].into();
    cc
}

/// Persist what the ready carries, apply the committed configuration change (the only one this
/// test proposes is the removal of node 1), advance; return the messages to send.
fn drain(node: &mut RawNode<MemStorage>) -> Vec<Message> {
    let mut msgs = Vec::new();
    while node.has_ready() {
        let mut rd = node.ready();
        if !rd.entries().is_empty() { node.mut_store().wl().append(rd.entries()).unwrap(); }
        if let Some(hs) = rd.hs() { node.mut_store().wl().set_hardstate(hs.clone()); }
        msgs.extend(rd.take_messages());
        msgs.extend(rd.take_persisted_messages());
        let mut committed = rd.take_committed_entries();
        let mut light = node.advance(rd);
        msgs.extend(light.take_messages());
        committed.extend(light.take_committed_entries());
        for e in &committed {
            if e.get_entry_type() == EntryType::EntryConfChangeV2 {
                node.apply_conf_change(&remove_node(1)).unwrap();
            }
        }
        node.advance_apply();
    }
    msgs
}

/// Deliver messages among the three nodes until none is left. A response from a peer the
/// receiver no longer tracks is refused by `RawNode::step`; that is expected and ignored.
fn settle(nodes: &mut HashMap<u64, RawNode<MemStorage>>) {
    loop {
        let mut pending = Vec::new();
        for id in 1..=3u64 {
            pending.extend(drain(nodes.get_mut(&id).unwrap()));
        }
        if pending.is_empty() {
            return;
        }
        for m in pending {
            let _ = nodes.get_mut(&m.to).unwrap().step(m);
        }
    }
}

#[test]
fn removed_node_asked_to_campaign_aborts_on_winning() {
    let mut nodes: HashMap<u64, RawNode<MemStorage>> = (1..=3u64)
        .map(|id| {
            let storage = MemStorage::new_with_conf_state(ConfState { voters: vec![1, 2, 3], ..Default::default() });
            (id, RawNode::new(&Config::new(id), storage, &logger()).unwrap())
        })
        .collect();

    // node 2 is elected and removes node 1; every node applies the removal
    nodes.get_mut(&2).unwrap().campaign().unwrap();
    settle(&mut nodes);
    assert_eq!(nodes[&2].raft.state, StateRole::Leader);
    nodes.get_mut(&2).unwrap().propose_conf_change(vec![], remove_node(1)).unwrap();
    settle(&mut nodes);
    assert!(nodes[&2].raft.prs().get(1).is_none(), "the leader applied the removal");
    assert!(!nodes[&1].raft.promotable(), "node 1 applied its own removal");
    assert_eq!(nodes[&1].raft.state, StateRole::Follower);

    // node 1 is asked to campaign; `hup` does not refuse it
    nodes.get_mut(&1).unwrap().campaign().unwrap();
    assert_eq!(nodes[&1].raft.state, StateRole::Candidate, "a removed node became a candidate");

    // nodes 2 and 3 grant the vote; the second grant elects node 1
    let r = catch_unwind(AssertUnwindSafe(|| settle(&mut nodes)));
    let msg = panic_text(r.expect_err("the removed node did not abort on winning"));
    eprintln!("panic: {msg}");
    assert!(msg.contains("unwrap()"), "unexpected panic text: {msg}");
}
```

</details>

**Impact.** The node panics. The election timer and leader transfer do not reach this path (both check
`promotable`); an explicit `campaign()` does, for example from a host that campaigns on its own trigger, or on a
removed node not yet shut down. With `check_quorum` on, voters ignore the request until they have not heard from
a leader for an election timeout; after that, the removed node still wins.

**TiKV campaigns on purpose on a node that is not promotable.** TiKV's unsafe recovery (force leader) turns
pre-vote off, calls `campaign()` and asserts that the peer is now a candidate
(`components/raftstore/src/store/fsm/peer.rs:1802-1813` on v8.5.8;
`components/raftstore-v2/src/operation/unsafe_recovery/force_leader.rs:110-116`). The peer may be a learner. A
learner has a progress of its own, so on master it does not reach the panic above: it becomes a candidate, and TiKV
completes the election with the vote responses it steps in itself. etcd's fix, a check of `promotable` in `hup`,
closes that path. We ran TiKV v8.5.8's integration tests with our Verus port of raft-rs, which carries that check,
as TiKV's `raft` crate. `test_force_leader_for_learner` and `test_unsafe_recovery_auto_promote_learner` then fail on
both raftstore and raftstore-v2, because the learner stays a follower. They pass on stock TiKV, and they pass with
the check switched off.

**Fix.** Refuse a node that has no progress of its own. That is the condition `become_leader` unwraps. A removed
node can no longer campaign, and a learner still can when it is asked to, as TiKV's force leader needs:

```rust
if self.prs().get(self.id).is_none() {
    warn!(self.logger, "is not in the configuration and can not campaign");
    return;
}
```

With this check in place of ours, the four TiKV tests above pass in the same build. etcd's check also fixes the
panic, but it stops learners from campaigning, so TiKV's unsafe recovery would have to change with it:

```rust
if !self.promotable {
    warn!(self.logger, "is unpromotable and can not campaign");
    return;
}
```

**Formally verified fix.** We made etcd's change in our Verus port. Before, the proof needed a precondition that kept
`campaign()` away from a node that is not promotable. With the check in `hup`, Verus proves the path without it: the
node never panics here, and every election it starts is one the specification allows (by a voter of its
configuration). We have not verified the narrower check. Our specification lets only a voter start an election, so
a learner's campaign is outside it. Its effect on the panic is direct, though: it requires the progress that
`become_leader` unwraps.

On master b7a2521a with either patch, raft-rs's own tests pass (`cargo test --all`, 282 tests). The reproduction
above expects the panic, so with a patch it fails, as it should: node 1 stays a follower. The regression test below
asserts the fixed behaviour: node 1 stays a follower after `campaign()`, starts no election, and node 2 stays
leader. It passes with either patch:

```
test removed_node_asked_to_campaign_stays_follower ... ok
```

On master it fails: node 1 becomes a candidate. To run: save the module as `tests/removed_node_campaign_fixed.rs`
and run `cargo test --test removed_node_campaign_fixed`.

<details><summary>Regression test</summary>

```rust
//! Regression test for the fix of `hup` (it checks `promotable`): a node that applied its own
//! removal and is asked to campaign stays a follower, and the cluster is undisturbed.
use raft::eraftpb::{ConfChangeSingle, ConfChangeType, ConfChangeV2, ConfState, EntryType, Message};
use raft::storage::MemStorage;
use raft::{Config, RawNode, StateRole};
use std::collections::HashMap;

fn logger() -> slog::Logger {
    slog::Logger::root(slog::Discard, slog::o!())
}

fn remove_node(id: u64) -> ConfChangeV2 {
    let mut cs = ConfChangeSingle::default();
    cs.set_change_type(ConfChangeType::RemoveNode);
    cs.node_id = id;
    let mut cc = ConfChangeV2::default();
    cc.changes = vec![cs].into();
    cc
}

/// Persist what the ready carries, apply the committed configuration change (the only one this
/// test proposes is the removal of node 1), advance; return the messages to send.
fn drain(node: &mut RawNode<MemStorage>) -> Vec<Message> {
    let mut msgs = Vec::new();
    while node.has_ready() {
        let mut rd = node.ready();
        if !rd.entries().is_empty() { node.mut_store().wl().append(rd.entries()).unwrap(); }
        if let Some(hs) = rd.hs() { node.mut_store().wl().set_hardstate(hs.clone()); }
        msgs.extend(rd.take_messages());
        msgs.extend(rd.take_persisted_messages());
        let mut committed = rd.take_committed_entries();
        let mut light = node.advance(rd);
        msgs.extend(light.take_messages());
        committed.extend(light.take_committed_entries());
        for e in &committed {
            if e.get_entry_type() == EntryType::EntryConfChangeV2 {
                node.apply_conf_change(&remove_node(1)).unwrap();
            }
        }
        node.advance_apply();
    }
    msgs
}

/// Deliver messages among the three nodes until none is left. A response from a peer the
/// receiver no longer tracks is refused by `RawNode::step`; that is expected and ignored.
fn settle(nodes: &mut HashMap<u64, RawNode<MemStorage>>) {
    loop {
        let mut pending = Vec::new();
        for id in 1..=3u64 {
            pending.extend(drain(nodes.get_mut(&id).unwrap()));
        }
        if pending.is_empty() {
            return;
        }
        for m in pending {
            let _ = nodes.get_mut(&m.to).unwrap().step(m);
        }
    }
}

#[test]
fn removed_node_asked_to_campaign_stays_follower() {
    let mut nodes: HashMap<u64, RawNode<MemStorage>> = (1..=3u64)
        .map(|id| {
            let storage = MemStorage::new_with_conf_state(ConfState { voters: vec![1, 2, 3], ..Default::default() });
            (id, RawNode::new(&Config::new(id), storage, &logger()).unwrap())
        })
        .collect();

    // node 2 is elected and removes node 1; every node applies the removal
    nodes.get_mut(&2).unwrap().campaign().unwrap();
    settle(&mut nodes);
    assert_eq!(nodes[&2].raft.state, StateRole::Leader);
    nodes.get_mut(&2).unwrap().propose_conf_change(vec![], remove_node(1)).unwrap();
    settle(&mut nodes);
    assert!(!nodes[&1].raft.promotable(), "node 1 applied its own removal");
    let term = nodes[&1].raft.term;

    // node 1 is asked to campaign: it does not
    nodes.get_mut(&1).unwrap().campaign().unwrap();
    assert_eq!(nodes[&1].raft.state, StateRole::Follower, "a node that is not promotable does not campaign");
    settle(&mut nodes);
    assert_eq!(nodes[&1].raft.term, term, "no election was started");
    assert_eq!(nodes[&2].raft.state, StateRole::Leader, "the leader is undisturbed");
}
```

</details>

<details><summary>Patch against master b7a2521a (the narrower check)</summary>

```diff
--- a/src/raft.rs
+++ b/src/raft.rs
@@ -1628,6 +1628,13 @@
             return;
         }
 
+        // A node with no progress of its own (one that applied its own removal) cannot be elected
+        // without aborting in `become_leader`. A learner keeps its progress and may still be asked.
+        if self.prs().get(self.id).is_none() {
+            warn!(self.logger, "is not in the configuration and can not campaign");
+            return;
+        }
+
         // Scan all unapplied committed entries to find a config change.
         // Paginate the scan, to avoid a potentially unlimited memory spike.
         //
```

</details>

<details><summary>Patch against master b7a2521a (etcd's check, the one we verified)</summary>

```diff
--- a/src/raft.rs
+++ b/src/raft.rs
@@ -1628,6 +1628,11 @@
             return;
         }
 
+        if !self.promotable {
+            warn!(self.logger, "is unpromotable and can not campaign");
+            return;
+        }
+
         // Scan all unapplied committed entries to find a config change.
         // Paginate the scan, to avoid a potentially unlimited memory spike.
         //
```

</details>
