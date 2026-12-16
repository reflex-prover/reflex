# raft: a leader that applies its own removal panics in `maybe_commit` or `on_persist_entries`

A leader that applies a configuration change removing itself stays leader: `post_conf_change` returns early for
a node that is no longer a voter. The removal has deleted the node's own `Progress`, and two sites unwrap it, so
the node panics:
- `maybe_commit` (`src/raft.rs:960`, master b7a2521a), when an entry appended before the removal was applied
  reaches a quorum of the new configuration;
- `on_persist_entries` (`src/raft.rs:1160`), when an entry the leader accepted before applying the removal is
  reported persisted. In the loop of raft-rs's examples (apply committed entries, then `advance`), this happens
  whenever the Ready that hands out the removal also carries a new entry.

PR #584 ("step down when leader is removed from config") and PR #594 both make the leader step down in
`post_conf_change`, which removes both panics. Neither is merged, and neither mentions a panic: they describe a
removed leader that keeps sending heartbeats. This issue records the panics and their tests, and one case the
step-down should leave alone (below).

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying raft-rs
against an abstract Raft specification with [Verus](https://github.com/verus-lang/verus). Once our verified boundary
admitted a node's own removal, the verifier could not prove that the leader's progress exists at these two
`unwrap()`s. The tests below reproduce both panics on master.

**Verified version.** The verified port of raft-rs and its proof are public in [ReFlex](https://github.com/reflex-prover/reflex): [`src/ports/raftrs`](https://github.com/reflex-prover/reflex/tree/main/src/ports/raftrs), with a [summary of what is proved and what is trusted](https://github.com/reflex-prover/reflex/blob/main/docs/ghost-log/raftrs/verification-summary.md) and [the record of the verified fixes](https://github.com/reflex-prover/reflex/blob/main/docs/ghost-log/raftrs/fixes.md). The method is described in [the paper](https://arxiv.org/abs/2612.17672).

**LLM disclosure:** LLM tools helped us write the proof annotations, the tests and this text. The finding itself
comes from the verifier.

**Reproduction.** On master b7a2521a:

```
thread 'removed_leader_aborts_in_maybe_commit_on_next_quorum' panicked at src/raft.rs:960:18:
called `Option::unwrap()` on a `None` value
thread 'removed_leader_aborts_in_on_persist_entries' panicked at src/raft.rs:1160:54:
called `Option::unwrap()` on a `None` value
```

To run: save the test module below as `tests/removed_leader_aborts.rs` and run
`cargo test --test removed_leader_aborts -- --nocapture`.

**Fix.** PR #584's change to `src/raft.rs` (186842e4) steps the leader down in `post_conf_change`, before either
site. We made the same change in our Verus port. Before, the proof needed a precondition that a leader never
applies its own removal. With the step-down, Verus proves without it that neither `unwrap()` can fail and that the
step-down is a step the specification allows (a leader stepping aside at its own term). If the step-down becomes
configurable, as in etcd-io/raft#79, both paths still need handling when it is off.

**One case to keep: a demoted leader.** PR #584 steps down a leader that is removed or demoted. Both panics need
only the removed case. A demoted leader keeps its progress, as a learner, so neither `unwrap()` fails. TiKV relies
on a demoted leader staying in office. In its unsafe recovery, a region whose joint configuration demotes the force
leader finishes the change through that leader, and TiKV forces the commit index itself
(`maybe_force_forward_commit_index`, `components/raftstore/src/store/peer.rs:2314` on v8.5.8). We ran TiKV v8.5.8's
integration tests with our Verus port of raft-rs as TiKV's `raft` crate; the port steps down in both cases, as the
PR does. `test_unsafe_recovery_already_in_joint_state` then fails on both raftstore and raftstore-v2: the demotion
never completes. It passes on stock TiKV, and it passes with the step-down switched off. Stepping down only when
the leader's own progress is gone keeps both panics away and leaves the demoted case as it is on master:

```rust
if !is_voter && self.state == StateRole::Leader {
    // A removed leader has no progress of its own, which the next commit and the next persisted
    // entry unwrap: it steps down. A demoted leader keeps its progress and stays, as before.
    if self.prs().get(self.id).is_none() {
        self.become_follower(self.term, INVALID_ID);
    }
    return cs;
}
```

That is not the change we verified. Our specification has no leader outside its configuration's voters, so a
demoted leader that stays in office is outside it.

On master b7a2521a with PR #584's source change, raft-rs's own tests pass (`cargo test --all`, 282 tests; we ran
the source change, not the PR's tests), and they also pass with the narrower change above. The reproduction tests
expect the panics, so with either change they fail, as they should: the leader has stepped down before either site.
The regression tests (the second module below) assert the fixed behaviour: the removed leader steps down, and both
paths run through on the follower it has become. Both pass with either change:

```
test removed_leader_steps_down_and_persists_the_entry ... ok
test removed_leader_steps_down_and_takes_the_next_quorum ... ok
```

On master both fail: the removed node is still leader. To run: save the module as
`tests/removed_leader_steps_down.rs` and run `cargo test --test removed_leader_steps_down`.

<details><summary>Test module</summary>

```rust
//! A leader that applies its own removal stays leader without a progress of its own
//! (`post_conf_change` returns early, "TODO(tbg): step down"). It aborts on the next commit
//! (`maybe_commit`) or on persisting an entry it accepted before the removal was applied
//! (`on_persist_entries`): both unwrap the leader's own progress.
use raft::eraftpb::{ConfChangeSingle, ConfChangeType, ConfChangeV2, ConfState, Message, MessageType};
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

/// Persist what the ready carries and hand it back; return the committed entries.
fn drain(node: &mut RawNode<MemStorage>) -> Vec<raft::eraftpb::Entry> {
    let mut committed = Vec::new();
    while node.has_ready() {
        let mut rd = node.ready();
        if !rd.entries().is_empty() { node.mut_store().wl().append(rd.entries()).unwrap(); }
        if let Some(hs) = rd.hs() { node.mut_store().wl().set_hardstate(hs.clone()); }
        committed.extend(rd.take_committed_entries());
        let mut light = node.advance(rd);
        committed.extend(light.take_committed_entries());
        node.advance_apply();
    }
    committed
}

fn vote_response(from: u64, term: u64) -> Message {
    let mut m = Message::default();
    m.set_msg_type(MessageType::MsgRequestVoteResponse);
    m.from = from;
    m.to = 1;
    m.term = term;
    m.reject = false;
    m
}

fn append_response(from: u64, term: u64, index: u64) -> Message {
    let mut m = Message::default();
    m.set_msg_type(MessageType::MsgAppendResponse);
    m.from = from;
    m.to = 1;
    m.term = term;
    m.index = index;
    m
}

fn remove_self() -> ConfChangeV2 {
    let mut cs = ConfChangeSingle::default();
    cs.set_change_type(ConfChangeType::RemoveNode);
    cs.node_id = 1;
    let mut cc = ConfChangeV2::default();
    cc.changes = vec![cs].into();
    cc
}

/// The leader commits its removal (index 2) with a command (index 3) still in flight, applies the
/// removal, and aborts in `maybe_commit` when the command reaches a quorum of the new configuration.
#[test]
fn removed_leader_aborts_in_maybe_commit_on_next_quorum() {
    let storage = MemStorage::new_with_conf_state(ConfState { voters: vec![1, 2, 3], ..Default::default() });
    let cfg = Config::new(1);
    let mut node = RawNode::new(&cfg, storage, &logger()).unwrap();
    node.campaign().unwrap();
    drain(&mut node);
    let term = node.raft.term;
    node.step(vote_response(2, term)).unwrap();
    assert_eq!(node.raft.state, raft::StateRole::Leader);
    drain(&mut node); // the term's empty entry (index 1) is persisted
    node.step(append_response(2, term, 1)).unwrap();
    drain(&mut node);
    assert_eq!(node.raft.raft_log.committed, 1);

    // the leader proposes its own removal (index 2) and then a command (index 3)
    node.propose_conf_change(vec![], remove_self()).unwrap();
    node.propose(vec![], b"after".to_vec()).unwrap();
    drain(&mut node); // both persisted; the leader's own match is 3
    node.step(append_response(2, term, 2)).unwrap(); // node 2 has the removal: committed
    let committed = drain(&mut node);
    let cc_entry = committed.iter().find(|e| e.index == 2).expect("the removal entry is committed");
    assert_eq!(cc_entry.get_entry_type(), raft::eraftpb::EntryType::EntryConfChangeV2);
    // the application applies the committed change, as it must (in log order)
    let cs = node.apply_conf_change(&remove_self()).unwrap();
    assert_eq!(cs.voters, vec![2, 3]);
    assert_eq!(node.raft.state, raft::StateRole::Leader, "raft-rs keeps the removed node leader");
    assert!(!node.raft.promotable());
    drain(&mut node);

    // the command at index 3 reaches a quorum of the new configuration {2, 3}
    node.step(append_response(2, term, 3)).unwrap();
    let r = catch_unwind(AssertUnwindSafe(|| { let _ = node.step(append_response(3, term, 3)); }));
    let msg = panic_text(r.expect_err("the removed leader did not abort in maybe_commit"));
    eprintln!("panic: {msg}");
    assert!(msg.contains("unwrap()"), "unexpected panic text: {msg}");
}

/// The leader commits its removal (index 2) and accepts a command (index 3). The next Ready carries
/// entry 3 to persist and the removal to apply; the host applies it and then calls `advance`, as in
/// raft-rs's own examples, and `on_persist_entries` aborts.
#[test]
fn removed_leader_aborts_in_on_persist_entries() {
    let storage = MemStorage::new_with_conf_state(ConfState { voters: vec![1, 2, 3], ..Default::default() });
    let cfg = Config::new(1);
    let mut node = RawNode::new(&cfg, storage, &logger()).unwrap();
    node.campaign().unwrap();
    drain(&mut node);
    let term = node.raft.term;
    node.step(vote_response(2, term)).unwrap();
    assert_eq!(node.raft.state, raft::StateRole::Leader);
    drain(&mut node); // the term's empty entry (index 1) is persisted
    node.step(append_response(2, term, 1)).unwrap();
    drain(&mut node);
    assert_eq!(node.raft.raft_log.committed, 1);

    // the leader proposes its own removal (index 2); node 2's answer commits it
    node.propose_conf_change(vec![], remove_self()).unwrap();
    drain(&mut node);
    node.step(append_response(2, term, 2)).unwrap();
    assert_eq!(node.raft.raft_log.committed, 2);
    // a command arrives before the removal is applied, and is accepted (index 3)
    node.propose(vec![], b"after".to_vec()).unwrap();

    // one Ready: entry 3 to persist, the removal to apply
    let mut rd = node.ready();
    assert_eq!(rd.entries().last().map(|e| e.index), Some(3));
    node.mut_store().wl().append(rd.entries()).unwrap();
    if let Some(hs) = rd.hs() { node.mut_store().wl().set_hardstate(hs.clone()); }
    let committed = rd.take_committed_entries();
    let cc_entry = committed.iter().find(|e| e.index == 2).expect("the removal entry is handed out");
    assert_eq!(cc_entry.get_entry_type(), raft::eraftpb::EntryType::EntryConfChangeV2);
    let cs = node.apply_conf_change(&remove_self()).unwrap();
    assert_eq!(cs.voters, vec![2, 3]);
    assert_eq!(node.raft.state, raft::StateRole::Leader, "raft-rs keeps the removed node leader");

    // `advance` reports entry 3 persisted
    let r = catch_unwind(AssertUnwindSafe(|| { let _ = node.advance(rd); }));
    let msg = panic_text(r.expect_err("the removed leader did not abort in on_persist_entries"));
    eprintln!("panic: {msg}");
    assert!(msg.contains("unwrap()"), "unexpected panic text: {msg}");
}
```

</details>

<details><summary>Regression tests</summary>

```rust
//! Regression test for the fix of `post_conf_change` (a removed or demoted leader steps down): the
//! two paths that used to panic -- the next commit and persisting an entry accepted before the
//! removal was applied -- run through on the follower it has become.
use raft::eraftpb::{ConfChangeSingle, ConfChangeType, ConfChangeV2, ConfState, Message, MessageType};
use raft::storage::MemStorage;
use raft::{Config, RawNode};

fn logger() -> slog::Logger {
    slog::Logger::root(slog::Discard, slog::o!())
}

/// Persist what the ready carries and hand it back; return the committed entries.
fn drain(node: &mut RawNode<MemStorage>) -> Vec<raft::eraftpb::Entry> {
    let mut committed = Vec::new();
    while node.has_ready() {
        let mut rd = node.ready();
        if !rd.entries().is_empty() { node.mut_store().wl().append(rd.entries()).unwrap(); }
        if let Some(hs) = rd.hs() { node.mut_store().wl().set_hardstate(hs.clone()); }
        committed.extend(rd.take_committed_entries());
        let mut light = node.advance(rd);
        committed.extend(light.take_committed_entries());
        node.advance_apply();
    }
    committed
}

fn vote_response(from: u64, term: u64) -> Message {
    let mut m = Message::default();
    m.set_msg_type(MessageType::MsgRequestVoteResponse);
    m.from = from;
    m.to = 1;
    m.term = term;
    m.reject = false;
    m
}

fn append_response(from: u64, term: u64, index: u64) -> Message {
    let mut m = Message::default();
    m.set_msg_type(MessageType::MsgAppendResponse);
    m.from = from;
    m.to = 1;
    m.term = term;
    m.index = index;
    m
}

fn remove_self() -> ConfChangeV2 {
    let mut cs = ConfChangeSingle::default();
    cs.set_change_type(ConfChangeType::RemoveNode);
    cs.node_id = 1;
    let mut cc = ConfChangeV2::default();
    cc.changes = vec![cs].into();
    cc
}

/// The leader commits its removal (index 2) with a command (index 3) still in flight and applies the
/// removal: it steps down, and the acknowledgements for index 3 arrive at the follower it is now.
#[test]
fn removed_leader_steps_down_and_takes_the_next_quorum() {
    let storage = MemStorage::new_with_conf_state(ConfState { voters: vec![1, 2, 3], ..Default::default() });
    let cfg = Config::new(1);
    let mut node = RawNode::new(&cfg, storage, &logger()).unwrap();
    node.campaign().unwrap();
    drain(&mut node);
    let term = node.raft.term;
    node.step(vote_response(2, term)).unwrap();
    assert_eq!(node.raft.state, raft::StateRole::Leader);
    drain(&mut node);
    node.step(append_response(2, term, 1)).unwrap();
    drain(&mut node);

    node.propose_conf_change(vec![], remove_self()).unwrap();
    node.propose(vec![], b"after".to_vec()).unwrap();
    drain(&mut node);
    node.step(append_response(2, term, 2)).unwrap();
    let committed = drain(&mut node);
    assert!(committed.iter().any(|e| e.index == 2));
    let cs = node.apply_conf_change(&remove_self()).unwrap();
    assert_eq!(cs.voters, vec![2, 3]);
    assert_eq!(node.raft.state, raft::StateRole::Follower, "the removed leader steps down");
    drain(&mut node);

    // the acknowledgements that used to abort the leader in `maybe_commit`
    let _ = node.step(append_response(2, term, 3));
    let _ = node.step(append_response(3, term, 3));
    drain(&mut node);
    assert_eq!(node.raft.state, raft::StateRole::Follower);
}

/// The leader commits its removal (index 2) and accepts a command (index 3); the next Ready carries
/// entry 3 to persist and the removal to apply. The host applies it, the leader steps down, and the
/// `advance` that used to abort in `on_persist_entries` goes through.
#[test]
fn removed_leader_steps_down_and_persists_the_entry() {
    let storage = MemStorage::new_with_conf_state(ConfState { voters: vec![1, 2, 3], ..Default::default() });
    let cfg = Config::new(1);
    let mut node = RawNode::new(&cfg, storage, &logger()).unwrap();
    node.campaign().unwrap();
    drain(&mut node);
    let term = node.raft.term;
    node.step(vote_response(2, term)).unwrap();
    drain(&mut node);
    node.step(append_response(2, term, 1)).unwrap();
    drain(&mut node);

    node.propose_conf_change(vec![], remove_self()).unwrap();
    drain(&mut node);
    node.step(append_response(2, term, 2)).unwrap();
    node.propose(vec![], b"after".to_vec()).unwrap();

    let mut rd = node.ready();
    assert_eq!(rd.entries().last().map(|e| e.index), Some(3));
    node.mut_store().wl().append(rd.entries()).unwrap();
    if let Some(hs) = rd.hs() { node.mut_store().wl().set_hardstate(hs.clone()); }
    let committed = rd.take_committed_entries();
    assert!(committed.iter().any(|e| e.index == 2));
    node.apply_conf_change(&remove_self()).unwrap();
    assert_eq!(node.raft.state, raft::StateRole::Follower, "the removed leader steps down");

    let _light = node.advance(rd);
    drain(&mut node);
    assert_eq!(node.raft.state, raft::StateRole::Follower);
    assert_eq!(node.raft.raft_log.persisted, 3, "entry 3 is reported persisted");
}
```

</details>
