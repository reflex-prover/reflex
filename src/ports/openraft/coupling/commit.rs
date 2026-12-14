//! [O4-3] V2 and the commit rule: what the leader's progress says against the spec's `match_index`, and the quorum
//! the progress accepts as the spec's `commit_quorum_ok`.

use vstd::prelude::*;
use crate::ports::openraft::coupling::rank::*;
use crate::ports::openraft::coupling::view::*;
use crate::ports::openraft::coupling::quorum::{p_ge, lemma_vp_facts_log_id, members_of};
use crate::ports::openraft::quorum_set::{VecProgressEntry, QuorumSet};
use crate::ports::openraft::engine::Engine;
use crate::ports::openraft::raft_state::RaftState;
use crate::ports::openraft::type_config::alias::LogIdOf;
use crate::ports::openraft::engine::{EngineConfig, EngineOutput};
use crate::ports::openraft::proposer::{Leader, LeaderQuorumSet};
use crate::ports::openraft::coupling::gstate::GhostState;
use crate::ports::openraft::coupling::segment::*;
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::{LHandleAppendResponse, LAdvanceCommitIndex, u64_inc, commit_quorum_ok, replicator_set, voters_of};
use crate::protocol::RaftOR::ghost_log::{Entry, LogField, LogValue, ActionLabel, replay, apply_set, fully_closed};

verus! {

broadcast use {crate::ports::openraft::coupling::grows::group_log_grows, crate::protocol::ghost_log_exec::group_grows}; // [O11] the step contract's growth, chained; [OCH-5] the storage record's growth through the output frame


/// A log id of the log stays one as the log grows (a leader's appends: the purged id, the held leaders and the term
/// are kept).
pub proof fn lemma_lid_in_grow(pre: RaftState, post: RaftState, m: LogIdOf)
    requires
        pre.lid_in(m),
        post.log_ids.purged == pre.log_ids.purged,
        post.log_ids.last_index_view() >= pre.log_ids.last_index_view(),
        post.log_ids.keeps_leaders(pre.log_ids),
        post.term_view() == pre.term_view(),
        post.universe() == pre.universe(),
    ensures
        post.lid_in(m),
{
    if post.log_ids.holds_index(m.index as int) {
        assert(pre.log_ids.holds_index(m.index as int));
    }
}

impl Engine {
    /// [O4-3] The Engine a leader's handler sees: its four parts, no candidate. The handlers receive the Engine's fields
    /// one by one (TO3), so their contracts state the invariant of this Engine; `lemma_inv_of_leader` and
    /// `lemma_inv_from_leader` move between it and the real one.
    pub(crate) open spec fn of_leader(config: EngineConfig, leader: Leader<LeaderQuorumSet>, state: RaftState, output: EngineOutput) -> Engine {
        Engine { config, state, seen_greater_log: None, leader: Some(Box::new(leader)), candidate: None, pre_candidate: None, output }
    }

    pub(crate) proof fn lemma_inv_of_leader(&self)
        requires self.inv(), self.leader is Some,
        ensures Engine::of_leader(self.config, *self.leader.unwrap(), self.state, self.output).inv(), self.candidate is None,
    {
        reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf);
        let e = Engine::of_leader(self.config, *self.leader.unwrap(), self.state, self.output);
        assert(self.candidate is None);
        assert(e.alpha() == self.alpha());
    }

    pub(crate) proof fn lemma_inv_from_leader(&self, config: EngineConfig, leader: Leader<LeaderQuorumSet>, state: RaftState, output: EngineOutput)
        requires
            Engine::of_leader(config, leader, state, output).inv(),
            self.config == config, self.state == state, self.output == output,
            self.leader == Some(Box::new(leader)), self.candidate is None,
            Engine::pre_candidate_wf(self.pre_candidate),
        ensures self.inv(),
    {
        reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf);
        let e = Engine::of_leader(config, leader, state, output);
        assert(e.alpha() == self.alpha());
        assert(e.wire_ok());
        assert forall|i: int| 0 <= i < self.output.commands@.len() implies
            cmd_ok(self.state.universe(), self.state.glog(), #[trigger] self.output.commands@[i]) by {
            assert(e.output.commands@[i] == self.output.commands@[i]);
        }
    }
}

impl Engine {
    /// A new leader's progress (its voters match nothing) satisfies V2: nothing matched, and the accepted value is the
    /// bottom (no voter is at or above anything else, and the universe is no quorum of nobody).
    pub(crate) proof fn lemma_fresh_leader_ok(&self)
        requires
            self.leader is Some,
            self.leader.unwrap().progress.inv(),
            crate::ports::openraft::coupling::member::mem_wf(self.state.universe(), crate::ports::openraft::coupling::member::qs_mem(self.leader.unwrap().progress.quorum_set)),   // [O8-3c] a membership (was static voters)
            self.state.universe().finite(),
            self.state.universe().contains(self.config.id),
            forall|j: int| 0 <= j < self.leader.unwrap().progress.entries@.len() ==> (#[trigger] self.leader.unwrap().progress.entries@[j]).matching is None,   // [O8-3d] the learners too
        ensures
            self.leader_ok(self.state.gview()),
    {
        let vp = self.leader.unwrap().progress;
        let u = self.state.universe();
        lemma_vp_facts_log_id();
        if vp.quorum_accepted is Some {
            let q = vp.quorum_accepted;
            assert(!p_ge(None::<LogIdOf>, q));
            assert(vp.voters_ge_with(-1, q, q) =~= Set::<u64>::empty()) by {
                broadcast use vstd::set::Set::lemma_map_contains, vstd::set::lemma_set_filter;
                assert(Set::<int>::range(0, vp.voter_count as int).filter(|j: int| p_ge(vp.pw(-1, q, j), q)) =~= Set::<int>::empty()) by {
                    assert forall|j: int| 0 <= j < vp.voter_count implies !p_ge(#[trigger] vp.pw(-1, q, j), q) by {
                        assert(vp.entries@[j].matching is None);
                    }
                }
            }
            // [O8-3c] no quorum of a membership is empty
            if vp.quorum_set.is_quorum_spec(Set::<u64>::empty()) { crate::ports::openraft::coupling::member::lemma_mem_quorum_any(u, crate::ports::openraft::coupling::member::qs_mem(vp.quorum_set), Set::<u64>::empty()); }
            assert(!vp.quorum_set.is_quorum_spec(vp.voters_ge_with(-1, q, q)));
            assert(false);
        }
    }
}


/// The AppendResponse a leader's replication progress stands for (K row 34): success, at the leader's term.
pub open spec fn ack_msg(s: LState, f: int, mi: int) -> LRaftMessage {
    LRaftMessage::AppendResponse { term: s.current_term, success: true, match_index: mi, follower: f, read_ctx: 0 }
}

pub open spec fn ack_sets(s: LState, f: int, mi: int) -> Seq<(LogField, LogValue)> {
    seq![
        (LogField::MatchIndex, LogValue::VU64Map(s.match_index.insert(f as u64, mi as u64))),
        (LogField::NextIndex, LogValue::VU64Map(s.next_index.insert(f as u64, u64_inc(mi as u64)))),
    ]
}

pub open spec fn ack_label(s: LState, f: int, mi: int) -> ActionLabel {
    ActionLabel::HandleAppendResponse { resp_term: s.current_term, resp_success: true, resp_match_index: mi, resp_follower: f,
        follower: f as u64, new_match_index: mi as u64 }
}

pub open spec fn ack_post(s: LState, f: int, mi: int) -> LState {
    LState { match_index: s.match_index.insert(f as u64, mi as u64), next_index: s.next_index.insert(f as u64, u64_inc(mi as u64)), ..s }
}

/// [A20-7] What a stream's result for `target` is read as: a match is the follower's acknowledgement, anything else
/// records no receipt.
pub(crate) open spec fn progress_reads(st: RaftState, target: u64, repl_res: Result<crate::ports::openraft::replication::response::ReplicationResult, String>) -> Set<(int, LRaftMessage)> {
    match repl_res {
        Ok(p) => match p.0 { Ok(m) => ack_reads(st, target, m), Err(_) => Set::empty() },
        Err(_) => Set::empty(),
    }
}

/// [A20-7] What a report of follower `node_id`'s progress to `log_id` is read as: its successful `AppendResponse` at
/// the leader's term (the host's stream received it; the report names the follower and the matching id).
pub open spec fn ack_reads(st: RaftState, node_id: u64, log_id: Option<crate::ports::openraft::type_config::alias::LogIdOf>) -> Set<(int, LRaftMessage)> {
    let f = crate::ports::openraft::coupling::rank::rank(st.universe(), node_id);
    set![(f, ack_msg(replay(st.glog()), f, if log_id is Some { log_id.unwrap().index as int } else { 0 }))]
}

impl RaftState {
    /// [O4-3] A success acknowledgement from follower `f` up to `mi`, if `cond`: `LHandleAppendResponse`.
    pub fn ghost_append_resp(&mut self, Ghost(cond): Ghost<bool>, Ghost(f): Ghost<int>, Ghost(mi): Ghost<int>)
        requires
            old(self).log_ok(),
            fully_closed(old(self).glog()),
            cond ==> replay(old(self).glog()).role is Leader && old(self).gc().servers.contains(f) && 0 <= f <= u64::MAX
                && 0 <= mi <= replay(old(self).glog()).log.len() && mi <= u64::MAX - 1,
        ensures
            crate::ports::openraft::raft_state::RaftState::log_grows_in(old(self), self, set![(f, ack_msg(replay(old(self).glog()), f, mi))]), // [O11] the log only grows; [A20-7] its receipt reads the message
            !cond ==> crate::ports::openraft::raft_state::RaftState::log_grows(old(self), self),   // [A20-7] no recording, no receipt
            RaftState::raw_grows(old(self), self), RaftState::bounds_kept(old(self), self),   // [O10-13]
            self.log_ok(),
            fully_closed(self.glog()),
            old(self).glog().is_prefix_of(self.glog()),
            replay(self.glog()) == if cond { ack_post(replay(old(self).glog()), f, mi) } else { replay(old(self).glog()) },
            *self == (RaftState { gs: GhostState {
                tl: self.gs.tl,
                ..old(self).gs }, ..*old(self) }),
    {
        let ghost s = replay(self.glog());
        let ghost c = self.gc();
        let ghost sets = ack_sets(s, f, mi);
        let ghost no_sends = Seq::<(int, LRaftMessage)>::empty();
        let ghost label = ack_label(s, f, mi);
        let ghost opener = Entry::Recv(f, ack_msg(s, f, mi));
        proof {
            if cond {
                assert(sets.take(2) =~= sets);
                crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, sets, 0);
                crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, sets, 1);
                crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, sets, 2);
                lemma_apply_sets_empty(s);
                assert(apply_sets(s, sets) == ack_post(s, f, mi));
                assert(LHandleAppendResponse(s, apply_sets(s, sets), c, s.current_term, true, mi, f, f as u64, mi as u64, send_msgs(no_sends)));
                assert(segment_ok(s, c, opener, sets, no_sends, label));
            }
        }
        self.record_segment_if(Ghost(cond), Ghost(opener), Ghost(sets), Ghost(no_sends), Ghost(label), Ghost(None));
        proof { let ghost xs = set![(opener->Recv_0, opener->Recv_1)]; crate::ports::openraft::coupling::grows::lemma_opener_reads_sub(cond, opener, xs); crate::ports::openraft::coupling::grows::lemma_log_grows_in_widen(*old(self), *self, crate::ports::openraft::coupling::segment::opener_reads(cond, opener), xs); }   // [A20-7]
        proof { reveal(RaftState::tick_post); }   // [O10-13]
        let ghost g0 = self.gs;
    }

    /// [O4-3] The leader commits up to `n`, if `cond`: `LAdvanceCommitIndex` (the caller shows the guard).
    pub fn ghost_advance_commit(&mut self, Ghost(cond): Ghost<bool>, Ghost(n): Ghost<int>, Ghost(cc): Ghost<int>)
        requires
            old(self).log_ok(),
            fully_closed(old(self).glog()),
            cond ==> LAdvanceCommitIndex(replay(old(self).glog()), LState { commit_index: n, conf_committed: cc, ..replay(old(self).glog()) }, old(self).gc(), n, Seq::<LRaftMessage>::empty()),
        ensures
            crate::ports::openraft::raft_state::RaftState::log_grows(old(self), self), // [O11] the log only grows
            RaftState::raw_grows(old(self), self), RaftState::bounds_kept(old(self), self),   // [O10-13]
            self.log_ok(),
            fully_closed(self.glog()),
            old(self).glog().is_prefix_of(self.glog()),
            replay(self.glog()) == if cond { LState { commit_index: n, conf_committed: cc, ..replay(old(self).glog()) } } else { replay(old(self).glog()) },
            *self == (RaftState { gs: GhostState { tl: self.gs.tl, ..old(self).gs }, ..*old(self) }),
    {
        let ghost s = replay(self.glog());
        let ghost c = self.gc();
        let ghost sets = seq![(LogField::CommitIndex, LogValue::VInt(n)), (LogField::ConfCommitted, LogValue::VInt(cc))];   // [S9 §4f]
        let ghost no_sends = Seq::<(int, LRaftMessage)>::empty();
        let ghost label = ActionLabel::AdvanceCommitIndex { new_commit_index: n };
        proof {
            if cond {
                crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, sets, 0);
                crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, sets, 1);
                crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, sets, 2);
                assert(sets.take(2) =~= sets);
                lemma_apply_sets_empty(s);
                assert(apply_sets(s, sets) == LState { commit_index: n, conf_committed: cc, ..s });
                assert(segment_ok(s, c, Entry::Tick, sets, no_sends, label));
            }
        }
        self.record_segment_if(Ghost(cond), Ghost(Entry::Tick), Ghost(sets), Ghost(no_sends), Ghost(label), Ghost(None));
        proof { reveal(RaftState::tick_post); }   // [O10-13]
    }
}


/// A log id at or above the leader's own (`g`, of the current vote) in the log-id order, and a log id of the log (its
/// leader at most the vote's): its index is at least `g`'s (the leaders agree; a greater leader would be above the vote).
pub proof fn lemma_ge_index(st: RaftState, m: LogIdOf, g: LogIdOf)
    requires
        st.lid_in(m),
        st.universe().finite(),
        st.universe().contains(st.vote.data.leader_id.node_id),
        g.leader_id == st.vote.data.leader_id,
        g.leader_id.term > 0,
        p_ge(Some(m), Some(g)),
    ensures
        m.index >= g.index,
        m.leader_id == g.leader_id,
{
    broadcast use vstd::laws_cmp::group_laws_cmp;
    let u = st.universe();
    let a = m.leader_id;
    let b = g.leader_id;
    lemma_enc_order(u, b.term, b.node_id, a.term, a.node_id);
    lemma_enc_order(u, a.term, a.node_id, b.term, b.node_id);
    if !(a.term == b.term && a.node_id == b.node_id) {
        if a.term > b.term || (a.term == b.term && a.node_id > b.node_id) {
            assert(enc(u, b.term, b.node_id) < enc(u, a.term, a.node_id));
            assert(false);
        }
        assert(a.term < b.term || (a.term == b.term && a.node_id < b.node_id));
        assert(false);
    }
    assert(a == b);
}

impl Engine {
    /// [O4-3] The commit rule: the value a quorum of the leader's progress accepted, a log id of the current vote above
    /// the local committed id, is a commit the spec allows (`LAdvanceCommitIndex`): above the commit index, within the
    /// log at the current term, and replicated on a majority (the voters at or above it: this node up to its durable
    /// prefix, the others up to their `match_index`).
    pub(crate) proof fn lemma_commit_guard(&self, g: LogIdOf, cc: int)
        requires
            self.inv(),
            self.leader is Some,
            self.leader.unwrap().progress.quorum_accepted == Some(g),
            g.leader_id == self.state.vote.data.leader_id,
            match self.state.io_state.apply_progress.accepted {
                Some(l) => <LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&g, &l) == Some(core::cmp::Ordering::Greater),
                None => true,
            },
            // [S9 §4f] the known-committed entry stays, or becomes the active one when the commit reaches it
            cc == self.state.com_index() || (g.index as int >= self.state.eff_index() && cc == self.state.eff_index()),
        ensures
            LAdvanceCommitIndex(replay(self.state.glog()), LState { commit_index: g.index as int, conf_committed: cc, ..replay(self.state.glog()) },
                self.state.gc(), g.index as int, Seq::<LRaftMessage>::empty()),
            // [contract audit, B row 12] `g` is a log id of this log, at its shadow log term, above the commit
            self.state.lid_in(g),
            (g.index as int) > self.state.commit_view(),
            (g.index as int) <= replay(self.state.glog()).log.len() && replay(self.state.glog()).log[g.index - 1].term == enc(self.state.universe(), g.leader_id.term, g.leader_id.node_id),
    {
        reveal(Engine::wf); reveal(Engine::leader_wf);
        broadcast use vstd::laws_cmp::group_laws_cmp;
        lemma_vp_facts_log_id();
        let st = self.state;
        let u = st.universe();
        let s = replay(st.glog());
        let c = st.gc();
        let vp = self.leader.unwrap().progress;
        let gl = replay(st.glog()).log;
        let ids = st.log_ids;
        let n = g.index as int;
        assert(s == self.alpha());
        assert(g.leader_id.term > 0);   // roles_ok: a leader's ballot is above term 0
        assert(st.lid_in(g));
        lemma_rank_bounds(u, self.config.id);
        // the committed id is below `g`'s index
        let ghost cv = st.commit_view();
        match st.io_state.apply_progress.accepted {
            Some(l) => {
                assert(st.lid_in(l));
                crate::ports::openraft::shims::verus_glue::lemma_log_id_order(g, l);
                if n <= l.index as int {
                    // both ids are in the log, `l` held: the log's terms do not decrease, so `g`'s leader is at most `l`'s
                    assert(l.index > 0);
                    assert(ids.holds_index(l.index as int));
                    let el = enc(u, l.leader_id.term, l.leader_id.node_id);
                    let eg = enc(u, g.leader_id.term, g.leader_id.node_id);
                    assert(gl[l.index - 1].term == el);
                    if ids.holds_index(n) {
                        assert(gl[n - 1].term == eg);
                        if n < l.index as int { assert(gl[n - 1].term <= gl[l.index - 1].term); }
                    } else {
                        let p = ids.purged.unwrap();
                        assert(ids.holds_index(p.index as int));
                        assert(gl[p.index - 1].term == enc(u, p.leader_id.term, p.leader_id.node_id)) by {
                            if p.index > 0 { assert(gl[p.index - 1].term == enc(u, ids.leader_at(p.index as int).term, ids.leader_at(p.index as int).node_id)); }
                        }
                        if (p.index as int) < (l.index as int) { assert(gl[p.index - 1].term <= gl[l.index - 1].term); }
                    }
                    assert(eg <= el);
                    lemma_enc_order(u, l.leader_id.term, l.leader_id.node_id, g.leader_id.term, g.leader_id.node_id);
                    assert(false);
                }
            },
            None => {},
        }
        assert(n > s.commit_index);
        // `g` is held at the current term
        assert(ids.holds_index(n));
        assert(gl[n - 1].term == enc(u, g.leader_id.term, g.leader_id.node_id));
        assert(s.log[n - 1].term == s.current_term);
        // [O8-3c] the quorum: the voters at or above `g`, a quorum of the effective membership, in ranks a quorum of
        // the active configuration
        let q = Some(g);
        assert(!p_ge(None::<LogIdOf>, q));
        let sv = vp.voters_ge_with(-1, q, q);
        assert(vp.quorum_set.is_quorum_spec(sv));
        st.lemma_qs_conf(vp.quorum_set, st.gview());
        crate::ports::openraft::coupling::member::lemma_mem_quorum_any(u, crate::ports::openraft::coupling::member::qs_mem(vp.quorum_set), sv);
        crate::ports::openraft::coupling::member::lemma_mem_view_finite(u, crate::ports::openraft::coupling::member::qs_mem(vp.quorum_set));
        let su = sv.intersect(u);
        let r = idx_view(u, su);
        let vs = s.config.union(s.outgoing);
        crate::ports::openraft::coupling::member::lemma_quorum_restrict(r, s.config, s.outgoing);
        let rep = replicator_set(s, c, n);
        assert(r.intersect(vs).subset_of(rep)) by {
            broadcast use vstd::set::Set::lemma_map_contains, vstd::set::lemma_set_filter;
            assert forall|x: int| #[trigger] r.intersect(vs).contains(x) implies rep.contains(x) by {
                let v = choose|v: u64| #[trigger] su.contains(v) && x == rank(u, v);
                lemma_rank_bounds(u, v);
                let fs = Set::<int>::range(0, vp.voter_count as int).filter(|j: int| p_ge(vp.pw(-1, q, j), q));
                let j = choose|j: int| #[trigger] fs.contains(j) && vp.entries[j].id_spec() == v;
                let e = vp.entries@[j];
                assert(p_ge(e.matching, q));
                let m = e.matching.unwrap();
                lemma_ge_index(st, m, g);
                if v == self.config.id {
                    assert(x == c.my_id);
                } else {
                    assert(replay(st.glog()).match_index.contains_key(rank(u, v) as u64));
                }
            }
        }
        crate::ports::openraft::coupling::member::lemma_quorum_mono(r.intersect(vs), rep, s.config, s.outgoing);
        assert(commit_quorum_ok(s, c, n));
    }
}


impl Engine {
    /// [O4-3] After a success acknowledgement (`update_matching`): the updater moved one voter's matching (to `log_id`,
    /// if it moved at all), `update_at` reordered the voters and may have raised the accepted value to a voter's, and
    /// the spec's `match_index` was raised where it was below (`rec`). The invariant holds again.
    pub(crate) proof fn lemma_after_ack(e0: Engine, mid: Leader<LeaderQuorumSet>, e1: Engine, index: int, node: u64, log_id: Option<LogIdOf>, rec: bool)
        requires
            e0.inv(),
            e0.leader is Some, e0.candidate is None,
            e1.leader is Some, e1.candidate is None,
            e1.pre_candidate == e0.pre_candidate, e1.config == e0.config, e1.output == e0.output,
            // the leader's other fields are kept
            *e1.leader.unwrap() == (Leader { progress: e1.leader.unwrap().progress, ..*e0.leader.unwrap() }),
            // the updater changed entry `index` (of `node`) only
            0 <= index < e0.leader.unwrap().progress.entries.len(),
            mid.progress.entries.len() == e0.leader.unwrap().progress.entries.len(),
            forall|j: int| #![trigger mid.progress.entries@[j]] 0 <= j < mid.progress.entries.len() && j != index ==> mid.progress.entries@[j] == e0.leader.unwrap().progress.entries@[j],
            mid.progress.entries@[index].id == node,
            e0.leader.unwrap().progress.entries@[index].id == node,
            mid.progress.voter_count == e0.leader.unwrap().progress.voter_count,
            mid.progress.entries@[index].matching == e0.leader.unwrap().progress.entries@[index].matching
                || (mid.progress.entries@[index].matching == log_id && log_id is Some),
            // `update_at`
            e1.leader.unwrap().progress.inv(),
            e1.leader.unwrap().progress.wf(),
            e1.leader.unwrap().progress.voter_count == mid.progress.voter_count,
            e1.leader.unwrap().progress.entries.len() == mid.progress.entries.len(),
            e1.leader.unwrap().progress.quorum_set == e0.leader.unwrap().progress.quorum_set,
            members_of(e1.leader.unwrap().progress.entries@.take(mid.progress.voter_count as int), mid.progress.entries@.take(mid.progress.voter_count as int)),
            members_of(e1.leader.unwrap().progress.entries@, mid.progress.entries@),   // [O8-3d] every entry (a learner's too) is one of `mid`'s
            e1.leader.unwrap().ends_ok(),   // [contract audit, B row 14] the caller's
            e1.leader.unwrap().no_reversion(),   // [contract audit, S row 43] the caller's
            e1.leader.unwrap().progress.quorum_accepted == e0.leader.unwrap().progress.quorum_accepted
                || e1.leader.unwrap().progress.qa_of_voter(),
            // what the acknowledgement says (K row 34)
            log_id matches Some(m) ==> e0.state.lid_in(m),
            (node != e0.config.id && log_id is Some) ==> crate::ports::openraft::coupling::stream::held_prev(e0.state, log_id, e0.state.gview()),   // [O10-15]
            (node == e0.config.id && log_id is Some) ==> log_id.unwrap().index as int <= replay(e0.state.glog()).durable_len,
            node != e0.config.id ==> e0.state.universe().contains(node),
            // the spec's match index, raised where it was below
            rec == (mid.progress.entries@[index].matching != e0.leader.unwrap().progress.entries@[index].matching && node != e0.config.id
                && (!replay(e0.state.glog()).match_index.contains_key(rank(e0.state.universe(), node) as u64)
                    || (replay(e0.state.glog()).match_index[rank(e0.state.universe(), node) as u64] as int) < (log_id.unwrap().index as int))),
            RaftState::raw_grows(&e0.state, &e1.state), RaftState::bounds_kept(&e0.state, &e1.state),   // [O10-13] the reply binding's transport
            e1.state == (RaftState { gs: GhostState {
                tl: e1.state.gs.tl,
                ..e0.state.gs }, ..e0.state }),
            e1.state.log_ok(),
            fully_closed(e1.state.glog()),
            e0.state.glog().is_prefix_of(e1.state.glog()),
            replay(e1.state.glog()) == if rec { ack_post(replay(e0.state.glog()), rank(e0.state.universe(), node), log_id.unwrap().index as int) } else { replay(e0.state.glog()) },
        ensures
            e1.inv(),
    {
        reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf);
        let u = e0.state.universe();
        let me = e0.config.id;
        let f = rank(u, node);
        let p0 = e0.leader.unwrap().progress;
        let p1 = e1.leader.unwrap().progress;
        let vc = p0.voter_count as int;
        let g0 = e0.state.gs;
        let g1 = e1.state.gs;
        if node != me { lemma_rank_bounds(u, node); }
        RaftState::lemma_wf_gs(&e0.state, &e1.state);
        assert(e1.wf());
        assert(e1.alpha() == replay(e1.state.glog()));
        Engine::lemma_out_frame_refl(e0.output);
        Engine::lemma_wire_ok_frame(e0, e1);
        crate::ports::openraft::coupling::sends::lemma_sends_frame(e0.state.glog(), e1.state.glog(), e0.state.gc());
        // V2: every entry of the new progress is one of `mid`'s: the updated one, or one of `e0`'s
        assert forall|j: int| #![trigger p1.entries@[j]] 0 <= j < p1.entries@.len() && p1.entries@[j].matching is Some implies {
            let e = p1.entries@[j];
            let m = e.matching.unwrap();
            &&& e1.state.lid_in(m)
            &&& e.id == me ==> m.index as int <= replay(e1.state.glog()).durable_len
            &&& (e.id != me && u.contains(e.id)) ==> replay(e1.state.glog()).match_index.contains_key(rank(u, e.id) as u64) && m.index <= replay(e1.state.glog()).match_index[rank(u, e.id) as u64]
            &&& e.id != me ==> crate::ports::openraft::coupling::stream::held_prev(e1.state, Some(m), e1.state.gview())   // [O10-15]
        } by {
            let e = p1.entries@[j];
            assert(mid.progress.entries@.contains(e));
            let k = choose|k: int| 0 <= k < mid.progress.entries@.len() && mid.progress.entries@[k] == e;
            if k != index || mid.progress.entries@[index].matching == p0.entries@[index].matching {
                // an entry of `e0` (or the updated one, unchanged in what V2 reads)
                let e0k = p0.entries@[k];
                assert(e0k.matching == e.matching);
                assert(e0k.id == e.id) by { if k == index { assert(mid.progress.entries@[index].id == node); } }
                if e.id != me && u.contains(e.id) && rec && rank(u, e.id) == f {
                    lemma_rank_bounds(u, e.id);
                }
            } else {
                assert(e.matching == log_id);
                if e.id != me && u.contains(e.id) && !rec {
                    assert(p0.entries@[index].matching != mid.progress.entries@[index].matching);
                }
            }
        }
        if p1.quorum_accepted is Some && p1.quorum_accepted != p0.quorum_accepted {
            let t = choose|t: int| 0 <= t < p1.voter_count && t < p1.entries.len() && #[trigger] p1.entries@[t].progress_spec() == p1.quorum_accepted;
            assert(p1.entries@[t].matching == p1.quorum_accepted);
        }
        assert(e1.leader_ok(e1.state.gview()));
        Engine::lemma_resp_ok_kept(e0, e1);   // [O10-13]
        assert(e1.inv_g0());
    }
}


impl Engine {
    /// [O4-3] After a commit (`try_commit_quorum_accepted`): the local committed id moved to `g` (if `adv`, with
    /// `LAdvanceCommitIndex` recorded), the streams' messages were sent again, and nothing else the view reads changed.
    pub(crate) proof fn lemma_after_commit(e0: Engine, e1: Engine, g: LogIdOf, adv: bool)
        requires
            e0.inv(),
            e0.leader is Some, e0.candidate is None,
            e1.leader == e0.leader, e1.candidate is None, e1.pre_candidate == e0.pre_candidate, e1.config == e0.config,
            out_frame(e0.output, e1.output),
            RaftState::raw_grows(&e0.state, &e1.state), RaftState::bounds_kept(&e0.state, &e1.state),   // [O10-13] the reply binding's transport
            e1.state.wf(),
            e1.state.log_ids == e0.state.log_ids, e1.state.vote == e0.state.vote,
            e1.state.snapshot_meta == e0.state.snapshot_meta, e1.state.purge_upto == e0.state.purge_upto,   // [O4-5]
            e1.state.io_state.log_progress == e0.state.io_state.log_progress,   // [O4-4 (d)]
            e1.state.gs == (GhostState { tl: e1.state.gs.tl, ..e0.state.gs }),
            e1.state.io_state.apply_progress.accepted == if adv { Some(g) } else { e0.state.io_state.apply_progress.accepted },
            // [O4-4 (d)] the cluster commit: the greater of the old one and the leader's quorum value at its vote
            e1.state.io_state.cluster_committed.value == crate::ports::openraft::coupling::fcommit::cc_after(e0.state.io_state.cluster_committed.value,
                crate::ports::openraft::raft_state::io_state::log_io_id::LogIOId { committed_vote: crate::ports::openraft::vote::committed::CommittedVote { leader_id: e0.state.vote.data.leader_id }, log_id: e0.leader.unwrap().progress.quorum_accepted }),
            adv ==> e0.leader.unwrap().progress.quorum_accepted == Some(g),
            adv == crate::ports::openraft::coupling::quorum::p_gt(e0.leader.unwrap().progress.quorum_accepted, e0.state.io_state.apply_progress.accepted),   // [O4-4 (d)]
            adv ==> (g.index as int) > e0.state.commit_view(),
            e1.state.log_ok(),
            fully_closed(e1.state.glog()),
            e0.state.glog().is_prefix_of(e1.state.glog()),
            replay(e1.state.glog()) == (LState { sent_len: replay(e1.state.glog()).sent_len,
                commit_index: if adv { g.index as int } else { replay(e0.state.glog()).commit_index },
                conf_committed: e1.state.com_index(), ..replay(e0.state.glog()) }),   // [S9 §4f]
            crate::ports::openraft::coupling::sends::sends_ok(e1.state.glog(), e1.state.gc()),
            crate::ports::openraft::coupling::member::mem_frame(e0.state.membership_state, e1.state.membership_state),   // [O8-3]
        ensures
            e1.inv(),
    {
        reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf);
        assert(e1.wf());
        RaftState::lemma_mem_keep(e0.state, e1.state, e0.state.gview(), e1.state.gview());   // [O8-3]
        assert(e1.alpha() == replay(e1.state.glog()));
        Engine::lemma_wire_ok_frame(e0, e1);
        if adv {
            assert(e0.state.lid_in(g));
        }
        // [O4-4 (d)] the cluster commit: the quorum value is a log id of the log; at the leader's vote it is within
        // the commit, which moved to it if greater
        crate::ports::openraft::shims::verus_glue::lemma_total_order_log_id();
        let q = e0.leader.unwrap().progress.quorum_accepted;
        let l0 = e0.state.io_state.apply_progress.accepted;
        let l1 = e1.state.io_state.apply_progress.accepted;
        crate::ports::openraft::coupling::quorum::lemma_order(q, l0, l1);
        crate::ports::openraft::coupling::quorum::lemma_order(l0, q, l1);
        crate::ports::openraft::coupling::quorum::lemma_order(q, q, l1);
        crate::ports::openraft::coupling::quorum::lemma_order(l1, l0, q);
        crate::ports::openraft::coupling::quorum::lemma_order(l1, q, l0);
        crate::ports::openraft::coupling::quorum::lemma_order(l1, l1, l0);
        if let Some(cc) = e0.state.io_state.cluster_committed.value {
            crate::ports::openraft::coupling::quorum::lemma_order(cc.log_id, l0, l1);
            crate::ports::openraft::coupling::quorum::lemma_order(l1, l0, cc.log_id);
            crate::ports::openraft::coupling::quorum::lemma_order(cc.log_id, l1, l0);
        }
        // the leader's own cluster commit now: the replaced value is the quorum value, at most the commit
        assert(crate::ports::openraft::coupling::quorum::p_ge(l1, l0));
        if let Some(cc1) = e1.state.io_state.cluster_committed.value {
            if cc1.committed_vote.leader_id == e1.state.vote.data.leader_id {
                if Some(cc1) == e0.state.io_state.cluster_committed.value {
                    assert(!crate::ports::openraft::coupling::quorum::p_gt(cc1.log_id, l0));
                    crate::ports::openraft::coupling::quorum::lemma_order(l1, l0, cc1.log_id);
                    crate::ports::openraft::coupling::quorum::lemma_order(cc1.log_id, l1, l0);
                } else {
                    assert(cc1.log_id == q);
                }
            }
        }
        assert(e1.lead_cc_e());
        assert(e1.cc_e());
        assert(e1.acc_ok_e(e1.state.gview()));
        assert(e1.state.gate_log(e1.state.gview()));
        assert(e1.state.commit_in());
        lemma_snap_keep(e0.state, e1.state);   // [O4-5]
        Engine::lemma_resp_ok_kept(e0, e1);   // [O10-13]
        assert(e1.inv_g0());
    }
}


impl RaftState {
    /// [O4-3] The storage flushed this node's log up to `n`: `LFlush`, if beyond the durable prefix.
    pub fn ghost_flush_to(&mut self, Ghost(n): Ghost<int>)
        requires
            old(self).log_ok(),
            fully_closed(old(self).glog()),
            n <= replay(old(self).glog()).log.len(),
        ensures
            crate::ports::openraft::raft_state::RaftState::log_grows(old(self), self),   // [A20-7] a flush records no receipt
            self.log_ok(),
            fully_closed(self.glog()),
            old(self).glog().is_prefix_of(self.glog()),
            forall|t: int| old(self).glog().len() <= t < self.glog().len() ==> !crate::protocol::ghost_log_core::is_mark(#[trigger] self.glog()[t]),   // [O10-9]
            RaftState::raw_grows(old(self), self), RaftState::bounds_kept(old(self), self),   // [O10-13]
            old(self).gcert().is_prefix_of(self.gcert()),
            crate::ports::openraft::coupling::cover::flat(old(self).gs.tl@@, old(self).dep_now()) ==> crate::ports::openraft::coupling::cover::flat(self.gs.tl@@, self.dep_now()),   // [O12-2] a flush keeps the term
            replay(self.glog()) == if n > replay(old(self).glog()).durable_len { LState { durable_len: n, ..replay(old(self).glog()) } } else { replay(old(self).glog()) },
            *self == (RaftState { gs: GhostState {
                tl: self.gs.tl,
                ..old(self).gs }, ..*old(self) }),
    {
        let ghost s = replay(self.glog());
        let ghost c = self.gc();
        let ghost cond = n > s.durable_len;
        let ghost sets = seq![(LogField::DurableLen, LogValue::VInt(n))];
        let ghost no_sends = Seq::<(int, LRaftMessage)>::empty();
        let ghost label = ActionLabel::Flush { new_len: n };
        proof {
            if cond {
                assert(sets.drop_last() =~= Seq::<(LogField, LogValue)>::empty());
                lemma_apply_sets_empty(s);
                assert(apply_sets(s, sets) == LState { durable_len: n, ..s });
                assert(segment_ok(s, c, Entry::Tick, sets, no_sends, label));
            }
        }
        self.record_segment_if(Ghost(cond), Ghost(Entry::Tick), Ghost(sets), Ghost(no_sends), Ghost(label), Ghost(None));
        proof { reveal(RaftState::tick_post); }   // [O10-13]
        let ghost g0 = self.gs;
    }
}

impl Engine {
    /// [O4-3] The leader's own flush (`LFlush`) and a change of its progress entries' other data keep the invariant.
    pub(crate) proof fn lemma_after_flush(e0: Engine, e1: Engine, n: int)
        requires
            e0.inv(),
            e0.leader is Some, e0.candidate is None,
            e1.leader is Some, e1.candidate is None, e1.pre_candidate == e0.pre_candidate, e1.config == e0.config, e1.output == e0.output,
            *e1.leader.unwrap() == (Leader { progress: e1.leader.unwrap().progress, ..*e0.leader.unwrap() }),
            e1.leader.unwrap().progress.same_values(e0.leader.unwrap().progress),
            // [contract audit, B row 14] the entries' windows stay
            e1.leader.unwrap().progress.entries@.len() == e0.leader.unwrap().progress.entries@.len(),
            forall|j: int| #![trigger e1.leader.unwrap().progress.entries@[j]] 0 <= j < e1.leader.unwrap().progress.entries@.len()
                ==> e1.leader.unwrap().progress.entries@[j].data.searching_end == e0.leader.unwrap().progress.entries@[j].data.searching_end
                    && e1.leader.unwrap().progress.entries@[j].data.allow_log_reversion == e0.leader.unwrap().progress.entries@[j].data.allow_log_reversion,   // [contract audit, S row 43] and their reversion flags
            n <= replay(e0.state.glog()).log.len(),
            RaftState::raw_grows(&e0.state, &e1.state), RaftState::bounds_kept(&e0.state, &e1.state),   // [O10-13] the reply binding's transport
            e1.state == (RaftState { gs: GhostState {
                tl: e1.state.gs.tl,
                ..e0.state.gs }, ..e0.state }),
            e1.state.log_ok(),
            fully_closed(e1.state.glog()),
            e0.state.glog().is_prefix_of(e1.state.glog()),
            replay(e1.state.glog()) == if n > replay(e0.state.glog()).durable_len { LState { durable_len: n, ..replay(e0.state.glog()) } } else { replay(e0.state.glog()) },
        ensures
            e1.inv(),
    {
        reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf);
        RaftState::lemma_wf_gs(&e0.state, &e1.state);
        let p0 = e0.leader.unwrap().progress;
        let p1 = e1.leader.unwrap().progress;
        crate::ports::openraft::coupling::quorum::lemma_inv_values(p0, p1);
        crate::ports::openraft::proposer::leader::lemma_no_revert_same(p1.entries@, p0.entries@);   // [contract audit, S row 43]
        assert(e1.leader.unwrap().ends_ok()) by {   // [contract audit, B row 14]
            reveal(crate::ports::openraft::proposer::leader::ends_le);
            assert forall|j: int| #![trigger p1.entries@[j]] 0 <= j < p1.entries@.len() implies p1.entries@[j].data.searching_end <= <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&e1.leader.unwrap().last_log_id) by {
                assert(p0.entries@[j].data.searching_end <= <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&e0.leader.unwrap().last_log_id));
            }
        }
        assert(e1.wf());
        assert(e1.alpha() == replay(e1.state.glog()));
        Engine::lemma_out_frame_refl(e0.output);
        Engine::lemma_wire_ok_frame(e0, e1);
        crate::ports::openraft::coupling::sends::lemma_sends_frame(e0.state.glog(), e1.state.glog(), e0.state.gc());
        assert forall|j: int| #![trigger p1.entries@[j]] 0 <= j < p1.entries@.len() && p1.entries@[j].matching is Some implies {
            let e = p1.entries@[j];
            let m = e.matching.unwrap();
            &&& e1.state.lid_in(m)
            &&& e.id == e1.config.id ==> m.index as int <= replay(e1.state.glog()).durable_len
            &&& (e.id != e1.config.id && e1.state.universe().contains(e.id)) ==> replay(e1.state.glog()).match_index.contains_key(rank(e1.state.universe(), e.id) as u64)
                    && m.index <= replay(e1.state.glog()).match_index[rank(e1.state.universe(), e.id) as u64]
            &&& e.id != e1.config.id ==> crate::ports::openraft::coupling::stream::held_prev(e1.state, Some(m), e1.state.gview())   // [O10-15]
        } by {
            assert(p1.entries@[j].id_spec() == p0.entries@[j].id_spec());
            assert(p1.entries@[j].progress_spec() == p0.entries@[j].progress_spec());
        }
        assert(e1.leader_ok(e1.state.gview()));
        Engine::lemma_resp_ok_kept(e0, e1);   // [O10-13]
        assert(e1.inv_g0());
    }
}


impl RaftState {
    /// [O4-3, K row 34] A replication progress the host hands in: from another node of the universe, and a success
    /// names a log id this leader sent (one of its log's; the target sent the matching AppendResponse at the leader's
    /// term, `ack_msg`).
    pub(crate) open spec fn ack_ok(&self, me: u64, target: u64, res: Result<crate::ports::openraft::replication::response::ReplicationResult, String>) -> bool {
        &&& target != me
        &&& self.universe().contains(target)
        &&& (res matches Ok(p) && p.0 matches Ok(Some(m)) ==> self.lid_in(m) && crate::ports::openraft::coupling::stream::held_prev(*self, Some(m), self.gview()))   // [O10-15] stated in full: the leader sent it from its log, whose prefix does not change at one vote
    }
}

} // verus!
