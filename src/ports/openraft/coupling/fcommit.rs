//! [O4-4 (d)] The follower's commit at the carrier (coupling.md §2.9): the local commit the code computes from the
//! cluster commit and the accepted io, as the spec reads it.

use vstd::prelude::*;
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::ghost_log::{Entry, LogField, LogValue, ActionLabel, replay, fully_closed};
use crate::protocol::RaftOR::raft::LLearnCommit;
use crate::ports::openraft::coupling::rank::*;
use crate::ports::openraft::coupling::view::*;
use crate::ports::openraft::coupling::segment::*;
use crate::ports::openraft::coupling::quorum::{p_gt, p_ge, lemma_order};
use crate::ports::openraft::coupling::follow::{lemma_lid_gt, lemma_lid_here_le};
use crate::ports::openraft::engine::Engine;
use crate::ports::openraft::coupling::gstate::GhostState;
use crate::ports::openraft::raft_state::RaftState;
use crate::ports::openraft::type_config::alias::{LogIdOf, VoteOf};
use crate::ports::openraft::raft_state::IOId;
use crate::ports::openraft::raft_state::io_state::log_io_id::LogIOId;

verus! {

broadcast use crate::ports::openraft::coupling::grows::group_log_grows; // [O11] the step contract's growth, chained


/// std's `min`: the first argument unless it is the greater.
pub open spec fn min_spec(x: Option<LogIdOf>, y: Option<LogIdOf>) -> Option<LogIdOf> {
    if <Option<LogIdOf> as vstd::std_specs::cmp::OrdSpec>::cmp_spec(&x, &y) == core::cmp::Ordering::Greater { y } else { x }
}

/// `do_calculate_local_committed`: the smaller of the accepted and the cluster-committed log ids, when the accepted
/// io's vote is at least the cluster commit's; nothing otherwise.
pub open spec fn local_commit_spec(cc: Option<LogIOId>, acc: Option<IOId>) -> Option<LogIdOf> {
    match (cc, acc) {
        (Some(c), Some(IOId::Log(a))) =>
            if <crate::ports::openraft::type_config::alias::CommittedVoteOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a.committed_vote, &c.committed_vote) matches Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal) {
                min_spec(a.log_id, c.log_id)
            } else { None },
        _ => None,
    }
}

/// `MonotonicIncrease::try_update`: the greater of the current value and the new one.
pub open spec fn cc_after(cc: Option<LogIOId>, n: LogIOId) -> Option<LogIOId> {
    if <Option<LogIOId> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some(n), &cc) == Some(core::cmp::Ordering::Greater) { Some(n) } else { cc }
}



/// [O4-4 (d)] The cluster commit after an update: the old one or the new one, of a vote at least either's.
pub proof fn lemma_cc_after(cc0: Option<LogIOId>, n: LogIOId)
    ensures
        cc_after(cc0, n) is Some,
        cc_after(cc0, n) == Some(n) || cc_after(cc0, n) == cc0,
        crate::ports::openraft::shims::verus_glue::is_ge(<crate::ports::openraft::type_config::alias::LeaderIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&cc_after(cc0, n).unwrap().committed_vote.leader_id, &n.committed_vote.leader_id)),
        cc0 matches Some(y) ==> crate::ports::openraft::shims::verus_glue::is_ge(<crate::ports::openraft::type_config::alias::LeaderIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&cc_after(cc0, n).unwrap().committed_vote.leader_id, &y.committed_vote.leader_id)),
{
    broadcast use vstd::laws_cmp::group_laws_cmp;
    crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv();
    if let Some(y) = cc0 {
        crate::ports::openraft::shims::verus_glue::lemma_ref_vote_order(n.committed_vote.leader_id, true, y.committed_vote.leader_id, true);
    }
}

impl Engine {
    /// [O4-4 (d), B row 39] The carrier's commit step: the request's commit is a well-formed log id of a leader at most
    /// the request's vote's, lying in one log with the accepted log id; at a leader, so does its cluster commit (a
    /// committed id is in every later leader's log).
    pub(crate) open spec fn commit_row_ok(&self, v: VoteOf, c: Option<LogIdOf>) -> bool {
        let st = self.state;
        let u = st.universe();
        &&& match c {
                Some(x) => log_id_wf(u, Some(x))
                    && enc(u, x.leader_id.term, x.leader_id.node_id) <= enc(u, v.leader_id.term, v.leader_id.node_id)
                    && match st.acc_lid() { Some(a) => st.agree_with(a, x), None => true },
                None => true,
            }
        &&& self.leader is Some ==> match (st.acc_lid(), st.cc_lid()) { (Some(a), Some(y)) => st.agree_with(a, y), _ => true }
    }

    /// [contract audit] The commit step's conditions on the state before it.
    pub(crate) open spec fn learn_pre(pre: Engine, v: VoteOf, c: Option<LogIdOf>) -> bool {
        &&& pre.inv_owed(v)
        &&& v.committed
        &&& crate::ports::openraft::shims::verus_glue::is_le(crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(v.leader_id, true, pre.state.vote.data.leader_id, pre.state.vote.data.committed))
        &&& v.leader_id.node_id != pre.config.id
        &&& pre.state.universe().contains(v.leader_id.node_id)
        &&& pre.commit_row_ok(v, c)
    }

    /// [O4-4 (d)] The carrier's commit step: `pre` after `handle_append_entries`, `e1` after `update_committed`.
    pub(crate) open spec fn learn_req(pre: Engine, e1: Engine, v: VoteOf, c: Option<LogIdOf>) -> bool {
        let n = LogIOId { committed_vote: crate::ports::openraft::vote::committed::CommittedVote { leader_id: v.leader_id }, log_id: c };
        let lc = local_commit_spec(e1.state.io_state.cluster_committed.value, pre.state.io_state.log_progress.accepted);
        &&& Engine::learn_pre(pre, v, c)
        &&& e1.state.io_state.cluster_committed.value == cc_after(pre.state.io_state.cluster_committed.value, n)
        &&& e1.state.io_state.apply_progress.accepted == (if p_gt(lc, pre.state.io_state.apply_progress.accepted) { lc } else { pre.state.io_state.apply_progress.accepted })
        &&& e1.state.log_ids == pre.state.log_ids
        &&& e1.state.snapshot_meta == pre.state.snapshot_meta && e1.state.purge_upto == pre.state.purge_upto   // [O4-5]
        &&& e1.state.vote == pre.state.vote
        &&& e1.state.io_state.log_progress == pre.state.io_state.log_progress
        &&& e1.state.gs == pre.state.gs
        &&& !p_gt(lc, pre.state.io_state.apply_progress.accepted) ==> e1.state.membership_state == pre.state.membership_state
        &&& crate::ports::openraft::coupling::member::mem_frame(pre.state.membership_state, e1.state.membership_state)   // [O8-3] a commit keeps the effective membership
        &&& crate::ports::openraft::coupling::member::mem_commit_ok(pre.state.membership_state, e1.state.membership_state, e1.state.io_state.apply_progress.accepted)   // [S9 §4f] a committed membership becoming the effective one: the commit reached it
        &&& e1.config == pre.config && e1.leader == pre.leader && e1.candidate == pre.candidate && e1.pre_candidate == pre.pre_candidate
        &&& e1.output == pre.output
    }

    /// [contract audit, B row 21] The commit step's facts on the state before it: a new commit is the smaller of the
    /// accepted and the cluster-committed log ids (one log), a log id of this log at or above the commit, of a leader
    /// at most the current vote's (strictly below it at a leader).
    #[verifier::spinoff_prover]
    pub(crate) proof fn lemma_learn_lc(pre: Engine, v: VoteOf, c: Option<LogIdOf>)
        requires Engine::learn_pre(pre, v, c),
        ensures ({
            let st0 = pre.state;
            let u = st0.universe();
            let w = st0.vote.data.leader_id;
            let n = LogIOId { committed_vote: crate::ports::openraft::vote::committed::CommittedVote { leader_id: v.leader_id }, log_id: c };
            let cc1 = cc_after(st0.io_state.cluster_committed.value, n);
            let lc = local_commit_spec(cc1, st0.io_state.log_progress.accepted);
            p_gt(lc, st0.io_state.apply_progress.accepted) ==> {
                let l = lc.unwrap();
                let cv = cc1.unwrap().committed_vote.leader_id;
                &&& lc is Some && cc1 is Some
                &&& st0.lid_in(l)
                &&& (l.index >= 1 ==> st0.id_here(l))
                &&& (l.index as int) >= st0.commit_view()
                &&& (l.index as int == st0.commit_view() ==> l.index == 0)
                &&& enc(u, cv.term, cv.node_id) <= st0.term_view()
                &&& u.contains(cv.node_id)
                &&& (pre.leader is Some ==> enc(u, l.leader_id.term, l.leader_id.node_id) < st0.term_view())
                &&& st0.acc_lid() matches Some(a) && l.index <= a.index   // [contract audit, B row 24] the smaller of the two, by index too
            }
        }),
    {
        reveal(Engine::wf); reveal(crate::ports::openraft::raft_state::RaftState::wf); reveal(crate::ports::openraft::engine::LogIdList::wf);
        broadcast use vstd::laws_cmp::group_laws_cmp;
        crate::ports::openraft::shims::verus_glue::lemma_cmp_agrees_log_id();
        crate::ports::openraft::shims::verus_glue::lemma_total_order_log_id();
        let st0 = pre.state;
        let u = st0.universe();
        let w = st0.vote.data.leader_id;
        let wc = st0.vote.data.committed;
        let n = LogIOId { committed_vote: crate::ports::openraft::vote::committed::CommittedVote { leader_id: v.leader_id }, log_id: c };
        let cc0 = st0.io_state.cluster_committed.value;
        let cc1 = cc_after(cc0, n);
        let l0 = st0.io_state.apply_progress.accepted;
        let lc0 = local_commit_spec(cc1, st0.io_state.log_progress.accepted);
        let l1 = if p_gt(lc0, l0) { lc0 } else { l0 };
        lemma_cc_after(cc0, n);
        assert(cc1 == cc0 || cc1 == Some(n));
        assert(st0.cc_le() && st0.cc_lid_le());
        // the cluster commit's vote is at most the current one; its log id is the old one's or the request's commit
        crate::ports::openraft::shims::verus_glue::lemma_ref_vote_refl(v.leader_id, true);
        if let Some(x) = c { lemma_enc_order(u, x.leader_id.term, x.leader_id.node_id, v.leader_id.term, v.leader_id.node_id); }
        if let (Some(a), Some(y)) = (st0.acc_lid(), (match cc1 { Some(x) => x.log_id, None => None })) {
            if cc1 == cc0 {
                if pre.leader is None { assert(st0.cc_ok()); }
            }
        }
        if l1 != l0 {
            let lc = local_commit_spec(cc1, st0.io_state.log_progress.accepted);
            assert(p_gt(lc, l0) && l1 == lc);
            let cc = cc1.unwrap();
            let cv = cc.committed_vote.leader_id;
            let io = st0.io_state.log_progress.accepted.unwrap();
            let al = io->Log_0;
            let a = al.log_id.unwrap();
            let y = cc.log_id.unwrap();
            let l = l1.unwrap();
            assert(st0.acc_lid() == Some(a));
            assert(st0.agree_with(a, y));
            // the accepted id is this log's: a follower's by `acc_ok`, a leader's is its last log id
            if pre.leader is Some {
                assert(st0.lead_io_ok());
                assert(Some(a) == st0.log_ids.last_spec());
                crate::ports::openraft::coupling::view::lemma_at_view_last(st0.log_ids);
                if a.index >= 1 {
                    crate::ports::openraft::coupling::view::lemma_at_view_holds(st0.log_ids, a.index as int);
                    assert(replay(st0.glog()).log[a.index - 1].term == enc(u, st0.log_ids.leader_at(a.index as int).term, st0.log_ids.leader_at(a.index as int).node_id));
                }
                assert(log_id_wf(u, st0.log_ids.last_spec()));
                assert(st0.lid_in(a)) by { if let Some(pp) = st0.log_ids.purged { } }
            } else {
                assert(st0.acc_ok(st0.gview()));
            }
            assert(st0.lid_in(a));
            if a.index >= 1 {
                crate::ports::openraft::coupling::view::lemma_at_view_holds(st0.log_ids, a.index as int);
                assert(st0.id_here(a));
            }
            assert(log_id_wf(u, Some(a))) by {
                if a.index >= 1 { assert(replay(st0.glog()).log[a.index - 1].term >= 1); lemma_enc_order(u, a.leader_id.term, a.leader_id.node_id, a.leader_id.term, a.leader_id.node_id); }
            }
            // the cluster commit's id: its vote's leader's at most
            assert(enc(u, y.leader_id.term, y.leader_id.node_id) <= enc(u, cv.term, cv.node_id));
            crate::ports::openraft::shims::verus_glue::lemma_ref_vote_ge_leader(w, wc, cv, true);
            crate::ports::openraft::shims::verus_glue::lemma_ref_vote_order(cv, true, w, wc);
            lemma_enc_order(u, cv.term, cv.node_id, w.term, w.node_id);
            lemma_enc_order(u, w.term, w.node_id, cv.term, cv.node_id);
            assert(enc(u, cv.term, cv.node_id) <= st0.term_view());
            // the minimum in log-id order is the minimum by index (one log)
            if y.index > a.index {
                if y.index >= 1 && y.leader_id.term == 0 { lemma_enc_order(u, a.leader_id.term, a.leader_id.node_id, y.leader_id.term, y.leader_id.node_id); }
                assert(log_id_wf(u, Some(y))) by { lemma_enc_order(u, y.leader_id.term, y.leader_id.node_id, y.leader_id.term, y.leader_id.node_id); }
                lemma_lid_gt(u, y, a);
                assert(l == a);
            } else if y.index >= 1 {
                assert(st0.id_here(y));
                lemma_lid_here_le(st0, y, a);
                assert(l == y || l == a);
            } else {
                assert(l == y || l == a);
            }
            // a log id of this log
            if l.index >= 1 { assert(st0.id_here(l)); }
            // above the old commit (both this log's)
            if let Some(lo) = l0 {
                assert(st0.lid_in(lo));
                if lo.index >= 1 {
                    if let Some(pp) = st0.log_ids.purged { assert(pp.index as int <= st0.commit_view()); }
                    crate::ports::openraft::coupling::view::lemma_at_view_holds(st0.log_ids, lo.index as int);
                    assert(st0.id_here(lo));
                    if l.index <= lo.index && l.index >= 1 { lemma_lid_here_le(st0, l, lo); }
                }
            }
            if pre.leader is Some {
                // a leader's own cluster commit is within its commit: the cluster commit is an earlier vote's
                assert(pre.lead_cc_e());
                if cv == w {
                    lemma_order(y_opt_of(cc1), l0, l1);
                    assert(false);
                }
            }
        }
    }

    /// [contract audit, B row 24] The commit step under an open Pre-Vote round, at a node that is not a leader, keeps
    /// the node a member. The request was refused (an accepted one closes the round: `inv_owed`), so nothing is owed
    /// (`cc_vote_ok`): against a cluster commit of the accepted io's vote the local commit already is the smaller of
    /// the two log ids, and against one of a lower vote (the old one, or the refused request's) the accepted id is
    /// within the commit. The commit then moves at index 0 at most (the initialization entry, `lemma_member_commit_zero`).
    #[verifier::spinoff_prover]
    pub(crate) proof fn lemma_learn_round(pre: Engine, e1: Engine, v: VoteOf, c: Option<LogIdOf>)
        requires Engine::learn_req(pre, e1, v, c), pre.pre_candidate is Some, pre.leader is None,
        ensures e1.state.membership_state.contains_spec(pre.config.id) || (*e1.state.membership_state.committed).membership.is_voter_spec(pre.config.id),
    {
        let st0 = pre.state;
        let n = LogIOId { committed_vote: crate::ports::openraft::vote::committed::CommittedVote { leader_id: v.leader_id }, log_id: c };
        let cc0 = st0.io_state.cluster_committed.value;
        let cc1 = cc_after(cc0, n);
        let acc = st0.io_state.log_progress.accepted;
        let l0 = st0.io_state.apply_progress.accepted;
        let lc = local_commit_spec(cc1, acc);
        assert(pre.round_member() && st0.acc_ok(st0.gview()) && st0.mem_ok(st0.gview()) && st0.universe().finite()) by { reveal(Engine::wf); }
        assert(st0.cc_vote_ok());   // nothing owed: the request is not at the current vote
        if p_gt(lc, l0) {
            Engine::lemma_learn_lc(pre, v, c);
            let l = lc.unwrap();
            let al = acc.unwrap()->Log_0;
            let a = al.log_id.unwrap();
            assert(acc == Some(IOId::Log(al)) && al.log_id == Some(a));
            assert(a.index as int <= st0.commit_view()) by {
                Engine::lemma_learn_round_low(pre, v, c);
            }
            assert(l.index == 0);
            st0.lemma_member_commit_zero(e1.state.membership_state, l, pre.config.id, st0.gview());
        }
    }

    /// [contract audit, B row 24] `lemma_learn_round`'s order part: with nothing owed and the request not at the
    /// current vote, a commit that would move finds the accepted id within the commit.
    #[verifier::spinoff_prover]
    pub(crate) proof fn lemma_learn_round_low(pre: Engine, v: VoteOf, c: Option<LogIdOf>)
        requires
            Engine::learn_pre(pre, v, c), v != pre.state.vote.data,
            pre.state.cc_vote_ok(), pre.state.acc_ok(pre.state.gview()),
            p_gt(local_commit_spec(cc_after(pre.state.io_state.cluster_committed.value, LogIOId { committed_vote: crate::ports::openraft::vote::committed::CommittedVote { leader_id: v.leader_id }, log_id: c }), pre.state.io_state.log_progress.accepted), pre.state.io_state.apply_progress.accepted),
        ensures
            pre.state.io_state.log_progress.accepted matches Some(IOId::Log(al)) && al.log_id matches Some(a) && a.index as int <= pre.state.commit_view(),
    {
        Engine::lemma_learn_lc(pre, v, c);
        reveal(crate::ports::openraft::shims::verus_glue::io_demoted);
        broadcast use vstd::laws_cmp::group_laws_cmp;
        crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv();
        let st0 = pre.state;
        let w = st0.vote.data.leader_id;
        let wc = st0.vote.data.committed;
        let n = LogIOId { committed_vote: crate::ports::openraft::vote::committed::CommittedVote { leader_id: v.leader_id }, log_id: c };
        let cc0 = st0.io_state.cluster_committed.value;
        let cc1 = cc_after(cc0, n);
        let acc = st0.io_state.log_progress.accepted;
        lemma_cc_after(cc0, n);
        let al = acc.unwrap()->Log_0;
        let c1 = cc1.unwrap();
        assert(acc == Some(IOId::Log(al)) && cc1 == Some(c1));
        let a = al.log_id.unwrap();
        assert(al.log_id == Some(a));
        // a log io that names a log id is the current vote's, which is committed
        let x = al.committed_vote.leader_id;
        assert(x == w && wc);
        // the request's vote is below it
        crate::ports::openraft::shims::verus_glue::lemma_ref_vote_order(v.leader_id, true, w, true);
        crate::ports::openraft::shims::verus_glue::lemma_ref_vote_ge_leader(w, true, v.leader_id, true);
        assert(v.leader_id != w);
        assert(<crate::ports::openraft::type_config::alias::LeaderIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&v.leader_id, &w) == Some(core::cmp::Ordering::Less));
        if cc1 == cc0 {
            let c0 = cc0.unwrap();
            // not of the accepted io's vote (that clause: the commit already is the smaller of the two): of a lower one
            assert(c0.committed_vote.leader_id != x);
            assert(<crate::ports::openraft::type_config::alias::LeaderIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&c0.committed_vote.leader_id, &x) == Some(core::cmp::Ordering::Less));
        } else {
            assert(cc1 == Some(n));
            if let Some(c0) = cc0 {
                // the old cluster commit's vote is at most the request's, which is below the current one
                crate::ports::openraft::shims::verus_glue::lemma_leader_id_ge_trans(w, v.leader_id, c0.committed_vote.leader_id);
                assert(<crate::ports::openraft::type_config::alias::LeaderIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&c0.committed_vote.leader_id, &x) == Some(core::cmp::Ordering::Less));
            }
        }
    }

    /// [O4-4 (d)] The commit step's facts: the cluster commit after it keeps the invariant's clauses, and a new
    /// commit is the smaller of the accepted and the cluster-committed log ids (one log), a log id of this log, of a
    /// leader at most the current vote's (strictly below it at a leader).
    #[verifier::spinoff_prover]
    pub(crate) proof fn lemma_learn_facts(pre: Engine, e1: Engine, v: VoteOf, c: Option<LogIdOf>)
        requires Engine::learn_req(pre, e1, v, c),
        ensures ({
            let st0 = pre.state;
            let st1 = e1.state;
            let u = st0.universe();
            let w = st0.vote.data.leader_id;
            &&& st1.cc_le() && st1.cc_lid_le()
            &&& match (st0.acc_lid(), st1.cc_lid()) { (Some(a), Some(y)) => st0.agree_with(a, y), _ => true }
            &&& st1.io_state.apply_progress.accepted != st0.io_state.apply_progress.accepted ==> {
                    let l = st1.io_state.apply_progress.accepted.unwrap();
                    let cv = st1.io_state.cluster_committed.value.unwrap().committed_vote.leader_id;
                    &&& st1.io_state.apply_progress.accepted is Some && st1.io_state.cluster_committed.value is Some
                    &&& p_gt(st1.io_state.apply_progress.accepted, st0.io_state.apply_progress.accepted)
                    &&& st0.lid_in(l)
                    &&& (l.index >= 1 ==> st0.id_here(l))
                    &&& (l.index as int) >= st0.commit_view()
                    &&& (l.index as int == st0.commit_view() ==> l.index == 0)
                    &&& enc(u, cv.term, cv.node_id) <= st0.term_view()
                    &&& u.contains(cv.node_id)
                    &&& (pre.leader is Some ==> enc(u, l.leader_id.term, l.leader_id.node_id) < st0.term_view())
                }
        }),
    {
        reveal(Engine::wf); reveal(crate::ports::openraft::raft_state::RaftState::wf); reveal(crate::ports::openraft::engine::LogIdList::wf);
        broadcast use vstd::laws_cmp::group_laws_cmp;
        crate::ports::openraft::shims::verus_glue::lemma_cmp_agrees_log_id();
        crate::ports::openraft::shims::verus_glue::lemma_total_order_log_id();
        let st0 = pre.state;
        let st1 = e1.state;
        let u = st0.universe();
        let w = st0.vote.data.leader_id;
        let wc = st0.vote.data.committed;
        let n = LogIOId { committed_vote: crate::ports::openraft::vote::committed::CommittedVote { leader_id: v.leader_id }, log_id: c };
        let cc0 = st0.io_state.cluster_committed.value;
        let cc1 = st1.io_state.cluster_committed.value;
        let l0 = st0.io_state.apply_progress.accepted;
        let l1 = st1.io_state.apply_progress.accepted;
        assert(cc1 == cc0 || cc1 == Some(n));
        assert(st0.cc_le() && st0.cc_lid_le());
        // the cluster commit's vote is at most the current one; its log id is the old one's or the request's commit
        crate::ports::openraft::shims::verus_glue::lemma_ref_vote_refl(v.leader_id, true);
        if let Some(x) = c { lemma_enc_order(u, x.leader_id.term, x.leader_id.node_id, v.leader_id.term, v.leader_id.node_id); }
        assert(st1.cc_le() && st1.cc_lid_le());
        if let (Some(a), Some(y)) = (st0.acc_lid(), st1.cc_lid()) {
            if cc1 == cc0 {
                if pre.leader is None { assert(st0.cc_ok()); }
            }
        }
        Engine::lemma_learn_lc(pre, v, c);
        if l1 != l0 {
            let lc = local_commit_spec(cc1, st0.io_state.log_progress.accepted);
            assert(p_gt(lc, l0) && l1 == lc);
        }
    }
}

pub open spec fn y_opt_of(cc: Option<LogIOId>) -> Option<LogIdOf> { match cc { Some(x) => x.log_id, None => None } }

/// [contract audit, B rows 12 and 21] A new local commit that is a log id of this log, at its shadow log term, at or
/// above the commit obeys the commit rule (`commit_ok`): at or above the effective membership in log-id order means at
/// or above it by index. The effective membership's id is held (one log: the terms do not decrease), at or below the
/// purged id (so at or below the commit), or at index 0 (`mem_ids_in`).
pub proof fn lemma_commit_ok_here(st: RaftState, l: LogIdOf)
    requires
        st.mem_ids_in(), st.log_ids.wf(), st.log_ids_agree(st.gview()), st.log_mono(st.gview()), st.commit_in(), st.universe().finite(),
        st.lid_in(l),
        l.index >= 1 ==> (l.index as int) <= replay(st.glog()).log.len() && replay(st.glog()).log[l.index - 1].term == enc(st.universe(), l.leader_id.term, l.leader_id.node_id),
        (l.index as int) >= st.commit_view(),
    ensures st.commit_ok(Some(l)),
{
    reveal(crate::ports::openraft::engine::LogIdList::wf);
    broadcast use vstd::laws_cmp::group_laws_cmp;
    crate::ports::openraft::shims::verus_glue::lemma_cmp_agrees_log_id();
    let u = st.universe();
    let gl = replay(st.glog()).log;
    let ids = st.log_ids;
    if let Some(e) = (*st.membership_state.effective).log_id {
        crate::ports::openraft::shims::verus_glue::lemma_log_id_order(l, e);
        if l.index < e.index && p_ge(Some(l), Some(e)) {
            // not at or below the purged id: that is at or below the commit, so at or below `l`
            if let Some(p) = ids.purged { assert((p.index as int) <= st.commit_view()); }
            assert(ids.at_view(e.index as int) == Some(e));
            lemma_at_view_holds(ids, e.index as int);
            assert(gl[e.index - 1].term == enc(u, ids.leader_at(e.index as int).term, ids.leader_at(e.index as int).node_id));
            assert(log_id_wf(u, Some(e)));
            if l.index >= 1 {
                lemma_lid_here_le(st, l, e);
            } else {
                lemma_enc_order(u, l.leader_id.term, l.leader_id.node_id, e.leader_id.term, e.leader_id.node_id);
                lemma_lid_gt(u, e, l);
            }
        }
    }
}


/// [A20-7] What `ghost_learn_commit` reads: the commit share of the request's leader at the new local commit.
pub(crate) open spec fn learn_recv(pre: Engine, e1: Engine) -> (int, LRaftMessage) {
    let u = pre.state.universe();
    let l = e1.state.io_state.apply_progress.accepted.unwrap();
    let cv = e1.state.io_state.cluster_committed.value.unwrap().committed_vote.leader_id;
    (rank(u, cv.node_id), LRaftMessage::CommitInfo { term: enc(u, cv.term, cv.node_id), commit: l.index as int, commit_term: enc(u, l.leader_id.term, l.leader_id.node_id) })
}

impl Engine {
    /// [O4-4 (d)] The carrier's commit step (`update_committed` after a request): when the commit index moves,
    /// `LLearnCommit` on the share of the new commit position at the cluster commit's vote (its leader shared every
    /// committed position, `sends_ok`), then a leader's eager sends again.
    #[verifier::rlimit(120)]
    #[verifier::spinoff_prover]
    pub(crate) fn ghost_learn_commit(&mut self, Ghost(pre): Ghost<Engine>, Ghost(v): Ghost<VoteOf>, Ghost(c): Ghost<Option<LogIdOf>>)
        requires Engine::learn_req(pre, *old(self), v, c),
        ensures
            crate::ports::openraft::raft_state::RaftState::log_grows_in(&old(self).state, &self.state, set![learn_recv(pre, *old(self))]), // [O11] the log only grows; [A20-7] its receipt reads the message
            !(old(self).state.commit_view() > pre.state.commit_view()) ==> crate::ports::openraft::coupling::segment::recvs_in(self.state.glog(), old(self).state.glog().len() as int, Set::empty()),   // [A24, phase 2] no receipt when the commit did not move
            self.inv(),
            // [A24, phase 2] the receive wrapper: the share joins the receive record when the commit moved
            crate::protocol::ghost_log_io::recvd_gains(old(self).output.grecvd@@, self.output.grecvd@@, crate::ports::openraft::coupling::recv::learn_trx(pre, *old(self))),
            Engine::recv_step(*old(self), *self),
            *self == (Engine { state: RaftState { gs: self.state.gs, ..old(self).state }, output: crate::ports::openraft::engine::EngineOutput { grecvd: self.output.grecvd, ..old(self).output }, ..*old(self) }),
            self.state.gs.universe == old(self).state.gs.universe,   // [A20-7] the index space stays
    {
        hide(crate::protocol::ghost_log_core::replay);   // [StateMatch 1b] the step lemmas carry what the body needs of it
        hide(RaftState::commit_in);   // [contract audit, B row 26] carried over by `lemma_commit_in_frame` (the step changes the ghost state only)
        let ghost e1 = *self;
        let ghost st0 = pre.state;
        let ghost u = st0.universe();
        let ghost cst = st0.gc();
        let ghost s = replay(st0.glog());
        proof { Engine::lemma_learn_facts(pre, e1, v, c); reveal(Engine::wf); assert(s == pre.alpha()); }
        let ghost moved = e1.state.commit_view() > st0.commit_view();
        let ghost l = e1.state.io_state.apply_progress.accepted.unwrap();
        let ghost cv = e1.state.io_state.cluster_committed.value.unwrap().committed_vote.leader_id;
        let ghost n = l.index as int;
        let ghost ct = enc(u, l.leader_id.term, l.leader_id.node_id);
        let ghost it = enc(u, cv.term, cv.node_id);
        let ghost m = LRaftMessage::CommitInfo { term: it, commit: n, commit_term: ct };
        let ghost cc1 = e1.state.com_index();   // [S9 §4f] the known-committed entry after the commit
        let ghost sets = seq![(LogField::CommitIndex, LogValue::VInt(n)), (LogField::ConfCommitted, LogValue::VInt(cc1))];
        let ghost no_sends = Seq::<(int, LRaftMessage)>::empty();
        let ghost label = ActionLabel::LearnCommit { info_term: it, commit: n, commit_term: ct };
        proof {
            if moved {
                assert(e1.state.io_state.apply_progress.accepted != st0.io_state.apply_progress.accepted);
                crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, sets, 0);
                crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, sets, 1);
                crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, sets, 2);
                assert(sets.take(2) =~= sets);
                lemma_apply_sets_empty(s);
                assert(apply_sets(s, sets) == (LState { commit_index: n, conf_committed: cc1, ..s }));
                assert(send_msgs(no_sends) =~= Seq::<LRaftMessage>::empty());
                assert(cst.conf_eager);   // [O8-3c] a leader may learn past a configuration entry (S10 at commit only)
                // [S9 §4f] the known-committed entry stays, or becomes the active one when the commit reaches it
                assert(crate::protocol::RaftOR::raft::conf_committed_step_ok(cst, apply_sets(s, sets), s.conf_committed)) by {
                    if e1.state.membership_state.committed == st0.membership_state.committed {
                    } else {
                        assert(e1.state.membership_state.committed == st0.membership_state.effective);
                        assert(cc1 == st0.eff_index());
                        if let Some(e) = crate::ports::openraft::coupling::member::eff_of(st0.membership_state).log_id {
                            assert(n >= e.index);
                        }
                    }
                }
                assert(LLearnCommit(s, apply_sets(s, sets), cst, it, n, ct, send_msgs(no_sends)));
                assert(segment_ok(s, cst, Entry::Recv(rank(u, cv.node_id), m), sets, no_sends, label));
            }
        }
        self.state.record_segment_if(Ghost(moved), Ghost(Entry::Recv(rank(u, cv.node_id), m)), Ghost(sets), Ghost(no_sends), Ghost(label), Ghost(None));
        proof { let ghost xs = set![(rank(u, cv.node_id), m)]; crate::ports::openraft::coupling::grows::lemma_opener_reads_sub(moved, Entry::Recv(rank(u, cv.node_id), m), xs); crate::ports::openraft::coupling::grows::lemma_log_grows_in_widen(e1.state, self.state, crate::ports::openraft::coupling::segment::opener_reads(moved, Entry::Recv(rank(u, cv.node_id), m)), xs); }   // [A20-7]
        let ghost e2 = *self;
        proof {
            if moved { assert(replay(e2.state.glog()) == (LState { commit_index: n, conf_committed: cc1, ..s })); }
            RaftState::lemma_tick_grows(e1.state, e2.state);   // [O10-13]
            Engine::lemma_learn_post(pre, e1, e2, v, c);
        }
        if self.leader.is_some() {
            proof {
                crate::ports::openraft::coupling::rank::lemma_rank_bounds(self.state.universe(), self.config.id);
                assert(replay(self.state.glog()).role is Leader);
            }
            self.state.ghost_send_all();   // [O4-3] the eager sends at the new commit (coupling.md §2.7)
        }
        proof {
            let ghost xs = set![learn_recv(pre, e1)];   // [A20-7] the growth: the recording, then a leader's eager sends
            assert((rank(u, cv.node_id), m) == learn_recv(pre, e1));
            assert(crate::ports::openraft::raft_state::RaftState::log_grows_in(&e1.state, &e2.state, xs));
            if self.leader is Some {
                crate::ports::openraft::coupling::grows::lemma_log_grows_is_in(e2.state, self.state, xs);
                crate::ports::openraft::coupling::grows::lemma_log_grows_in_trans(e1.state, e2.state, self.state, xs);
            }
            Engine::lemma_wf_ghost_only(&e2, self);
            RaftState::lemma_commit_in_frame(e2.state, self.state);   // [contract audit, B row 26]
            Engine::lemma_wire_ok_frame(e2, *self);
            if self.leader is None { RaftState::lemma_moved_same(e2.state, self.state); }   // [O10-13] else `ghost_send_all` moved the history
            Engine::lemma_resp_ok_kept(e2, *self);
        }
        proof { if !moved { assert(e2.state.glog() == e1.state.glog()); } }   // [A24, phase 2]
        let ghost e_r = *self;
        proof {   // [port, A24, phase 2] the receive wrapper for the commit share the request taught: it joins the receive record when the commit moved
            self.output.grecvd.borrow_mut().cross(crate::ports::openraft::coupling::recv::learn_trx(pre, e1));
            Engine::lemma_inv_grecvd(e_r, *self);
            let lr = learn_recv(pre, e1);
            assert(crate::ports::openraft::coupling::recv::learn_trx(pre, e1) =~= (if moved { seq![(lr.0, lr.1, crate::ports::openraft::coupling::wire::PMsg::Ann(39))] } else { Seq::empty() }));
            assert(set![(lr.0, lr.1)] =~= set![lr]);
            crate::ports::openraft::coupling::recv::lemma_recv_step_if(e1, *self, moved, (lr.0, lr.1, crate::ports::openraft::coupling::wire::PMsg::Ann(39)));
        }
    }
}


impl Engine {
    /// [O4-4 (d)] After the commit step's recording: the invariant but the streams' sends (a leader's are recorded
    /// next), whose preconditions hold.
    #[verifier::spinoff_prover]
    pub(crate) proof fn lemma_learn_post(pre: Engine, e1: Engine, e2: Engine, v: VoteOf, c: Option<LogIdOf>)
        requires
            Engine::learn_req(pre, e1, v, c),
            e2 == (Engine { state: RaftState { gs: GhostState { tl: e2.state.gs.tl, ..e1.state.gs }, ..e1.state }, ..e1 }),
            RaftState::raw_grows(&e1.state, &e2.state), RaftState::bounds_kept(&e1.state, &e2.state),   // [O10-13] the reply binding's transport
            e2.state.log_ok(),
            fully_closed(e2.state.glog()),
            pre.state.glog().is_prefix_of(e2.state.glog()),
            replay(e2.state.glog()) == (if e1.state.commit_view() > pre.state.commit_view() {
                LState { commit_index: e1.state.commit_view(), conf_committed: e1.state.com_index(), ..replay(pre.state.glog()) } } else { replay(pre.state.glog()) }),
        ensures
            e2.wf(),
            e2.inv_g0(),
            e2.leader is None ==> crate::ports::openraft::coupling::sends::sends_ok(e2.state.glog(), e2.state.gc()),
            e2.leader is Some ==> {
                &&& replay(e2.state.glog()).role is Leader
                &&& e2.state.gc().servers == Set::<int>::range(0, e2.state.gs.universe@.len() as int)
                &&& 0 <= e2.state.gc().my_id < e2.state.gs.universe@.len()
                &&& 0 <= replay(e2.state.glog()).commit_index <= replay(e2.state.glog()).log.len()
                &&& e2.state.gc().conf_eager   // [O8-3c]
            },
    {
        reveal(crate::ports::openraft::shims::verus_glue::io_demoted);   // [fix, F-O2] the demoted vote's accepted io names no log id
        reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf);
        reveal(crate::ports::openraft::raft_state::RaftState::wf); reveal(crate::ports::openraft::engine::LogIdList::wf);
        Engine::lemma_learn_facts(pre, e1, v, c);
        RaftState::lemma_mem_keep(pre.state, e2.state, pre.state.gview(), e2.state.gview());   // [O8-3]
        broadcast use vstd::laws_cmp::group_laws_cmp;
        crate::ports::openraft::shims::verus_glue::lemma_total_order_log_id();
        let st0 = pre.state;
        let st2 = e2.state;
        let u = st0.universe();
        let l0 = st0.io_state.apply_progress.accepted;
        let l1 = st2.io_state.apply_progress.accepted;
        assert(replay(st0.glog()) == pre.alpha());
        assert(e2.alpha() == replay(st2.glog()));
        Engine::lemma_wire_ok_frame(pre, e2);
        // the commit is a log id of the log; the purged prefix lies within it
        if l1 != l0 {
            let l = l1.unwrap();
            assert(st2.lid_in(l));
            assert(st2.commit_in()) by { if let Some(pp) = st0.log_ids.purged { assert(pp.index as int <= st0.commit_view()); } }
            // a commit at the initialization entry: the log holds it (or is purged)
            if l.index == 0 && st0.log_ids.purged is None {
                if let Some(a) = st0.acc_lid() { }
            }
        }
        assert(st2.gate_log(st2.gview()));
        assert(st2.commit_in());
        // the cluster commit's clauses
        let n = LogIOId { committed_vote: crate::ports::openraft::vote::committed::CommittedVote { leader_id: v.leader_id }, log_id: c };
        lemma_cc_after(st0.io_state.cluster_committed.value, n);
        if e2.leader is None {
            assert(st2.cc_ok());
            assert(st0.acc_ok(st0.gview()));
            if let (Some(crate::ports::openraft::raft_state::IOId::Log(al)), Some(cc)) = (st2.io_state.log_progress.accepted, st2.io_state.cluster_committed.value) {
                let w = st0.vote.data.leader_id;
                assert(al.committed_vote.leader_id == w);
                crate::ports::openraft::shims::verus_glue::lemma_leader_id_ge_trans(cc.committed_vote.leader_id, v.leader_id, w);
                crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv();
                crate::ports::openraft::shims::verus_glue::lemma_ref_vote_order(cc.committed_vote.leader_id, true, w, true);
                if <crate::ports::openraft::type_config::alias::CommittedVoteOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&cc.committed_vote, &al.committed_vote) == Some(core::cmp::Ordering::Less) {
                    assert(<crate::ports::openraft::type_config::alias::LeaderIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&cc.committed_vote.leader_id, &w) == Some(core::cmp::Ordering::Less));
                    if v == st0.vote.data {
                        // the request's vote is the current one: the cluster commit is at least it
                        assert(crate::ports::openraft::shims::verus_glue::is_ge(<crate::ports::openraft::type_config::alias::LeaderIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&cc.committed_vote.leader_id, &v.leader_id)));
                        assert(false);
                    } else {
                        assert(st0.cc_vote_ok());
                        if let Some(cc0) = st0.io_state.cluster_committed.value {
                            crate::ports::openraft::shims::verus_glue::lemma_leader_id_ge_trans(cc.committed_vote.leader_id, cc0.committed_vote.leader_id, w);
                            crate::ports::openraft::shims::verus_glue::lemma_ref_vote_order(cc0.committed_vote.leader_id, true, w, true);
                            assert(<crate::ports::openraft::type_config::alias::CommittedVoteOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&cc0.committed_vote, &al.committed_vote) == Some(core::cmp::Ordering::Less));
                        }
                        assert(al.log_id is Some ==> al.log_id.unwrap().index as int <= st0.commit_view());
                        assert(st0.commit_view() <= st2.commit_view());
                    }
                }
            }
            assert(e2.cc_vote_e(None));
        } else {
            if let Some(cc) = st2.io_state.cluster_committed.value {
                crate::ports::openraft::coupling::quorum::lemma_order(cc.log_id, l0, l1);
                crate::ports::openraft::coupling::quorum::lemma_order(l1, l0, cc.log_id);
            }
            assert(e2.lead_cc_e());
        }
        crate::ports::openraft::coupling::view::lemma_snap_keep(pre.state, st2);   // [O4-5]
        RaftState::lemma_moved_same(pre.state, e1.state); RaftState::lemma_moved_trans(pre.state, e1.state, e2.state);   // [O10-13]
        Engine::lemma_resp_ok_kept(pre, e2);
        assert(e2.inv_g0());
        // the state's invariant: only the cluster commit and the commit moved
        assert(st2.wf());
        if e2.candidate is Some {
            // a candidate's io is its vote's: no log id, so no commit
            assert(st0.acc_ok(st0.gview()));
            assert(e1.state.membership_state == st0.membership_state);
        }
        assert(Engine::leader_wf(e2.leader, st2) && Engine::candidate_wf(e2.candidate, st2, e2.config.id) && Engine::pre_candidate_wf(e2.pre_candidate));
        if pre.pre_candidate is Some && pre.leader is None { Engine::lemma_learn_round(pre, e1, v, c); }   // [contract audit, B row 24] an open round's node stays a member
        assert(e2.round_member());
        assert(e2.wf());
        if e2.leader is Some {
            crate::ports::openraft::coupling::rank::lemma_rank_bounds(u, e2.config.id);
            let rs = replay(st2.glog());
            assert(rs.log == replay(st2.glog()).log);
            assert(rs.commit_index == st2.commit_view());
            if let Some(x) = l1 { assert(st2.lid_in(x)) by { if l1 == l0 { assert(st0.commit_in()); } } }
        }
    }
}

} // verus!
