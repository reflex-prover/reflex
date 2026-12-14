//! [O4-5] The follower's side of a snapshot (coupling.md §8, O4-5 third part): an install request is `LInstallSnapshot` on its
//! `Snapshot` message, the snapshot's content read through `snap_prefix` (a host contract, K row 47); a stale one is
//! S11's refusal.

use vstd::prelude::*;
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::{LInstallSnapshot, install_stale, last_conf_index};
use crate::protocol::RaftOR::ghost_log::{Entry, LogField, LogValue, ActionLabel, replay, fully_closed};
use crate::ports::openraft::coupling::rank::*;
use crate::ports::openraft::coupling::view::*;
use crate::ports::openraft::coupling::segment::*;
use crate::ports::openraft::coupling::quorum::p_gt;
use crate::ports::openraft::engine::Engine;
use crate::ports::openraft::raft_state::{RaftState, IOId};
use crate::ports::openraft::type_config::alias::{LogIdOf, VoteOf, SmSnapshotOf};
use crate::ports::openraft::coupling::gstate::GhostState;

verus! {

broadcast use {crate::ports::openraft::coupling::grows::group_log_grows, crate::ports::hash_wf::group_tables_wf}; // group_tables_wf: [trusted, Verus 0.2026.12] see ports/hash_wf.rs // [O11] the step contract's growth, chained


/// The snapshot's content in the view: the sender's log prefix up to the snapshot's last id (K row 47).
pub uninterp spec fn snap_prefix(sn: SmSnapshotOf) -> Seq<LLogEntry>;

/// The snapshot's last log id.
pub open spec fn snap_last(sn: SmSnapshotOf) -> LogIdOf { sn.meta.last_log_id.unwrap() }

/// The `Snapshot` message the request reads as.
pub open spec fn snap_msg(u: Set<u64>, v: VoteOf, sn: SmSnapshotOf) -> LRaftMessage {
    let x = snap_last(sn);
    LRaftMessage::Snapshot {
        term: enc(u, v.leader_id.term, v.leader_id.node_id),
        index: x.index as int,
        snap_term: enc(u, x.leader_id.term, x.leader_id.node_id),
        prefix: snap_prefix(sn),
    }
}

/// The reply: an `AppendResponse` at the receiver's term claiming a match at `m`.
pub open spec fn snap_resp(s: LState, c: LConstants, m: int) -> LRaftMessage {
    LRaftMessage::AppendResponse { term: s.current_term, success: m > 0, match_index: m, follower: c.my_id, read_ctx: 0int }
}

/// S11's refusal: a failure at the receiver's term.
pub open spec fn snap_stale_resp(s: LState, c: LConstants) -> LRaftMessage {
    LRaftMessage::AppendResponse { term: s.current_term, success: false, match_index: 0int, follower: c.my_id, read_ctx: 0int }
}

pub open spec fn snap_label(u: Set<u64>, v: VoteOf, sn: SmSnapshotOf) -> ActionLabel {
    let x = snap_last(sn);
    ActionLabel::InstallSnapshot {
        term: enc(u, v.leader_id.term, v.leader_id.node_id),
        index: x.index as int,
        snap_term: enc(u, x.leader_id.term, x.leader_id.node_id),
        prefix: snap_prefix(sn),
    }
}

impl Engine {
    /// [K row 47] A snapshot request is well formed: a committed vote above term 0 of another node of the universe;
    /// a last log id above index 0, well formed, at most the vote's leader; the content is a log prefix of that
    /// length ending at the last id's term, its terms ascending, at least 1 and at most the vote's; its membership
    /// is the content's last configuration entry.
    pub(crate) open spec fn snap_req_ok(&self, v: VoteOf, sn: SmSnapshotOf) -> bool {
        let u = self.state.universe();
        let p = snap_prefix(sn);
        let x = snap_last(sn);
        let tv = enc(u, v.leader_id.term, v.leader_id.node_id);
        &&& v.committed && v.leader_id.term > 0 && u.contains(v.leader_id.node_id) && v.leader_id.node_id != self.config.id
        &&& sn.meta.last_log_id is Some
        &&& x.index >= 1 && log_id_wf(u, Some(x))
        &&& enc(u, x.leader_id.term, x.leader_id.node_id) <= tv
        &&& p.len() == x.index as int
        &&& p[p.len() - 1].term == enc(u, x.leader_id.term, x.leader_id.node_id)
        &&& forall|k: int| #![trigger p[k]] 0 <= k < p.len() ==> 1 <= p[k].term <= tv
        &&& forall|i: int, j: int| #![trigger p[i], p[j]] 0 <= i < j < p.len() ==> p[i].term <= p[j].term
        // [O8-3d] the snapshot's membership is the content's last configuration entry (or the initialization entry's)
        &&& crate::ports::openraft::coupling::member::snap_mem_ok(u, self.state.gc(), sn.meta.last_membership, p)
        // [contract audit, K row 47] its log id is at most the snapshot's last (the state machine's applied
        // membership), at term 0 at index 0 (the initialization entry)
        &&& sn.meta.last_membership.log_id matches Some(m)
                && <LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&m, &x) matches Some(core::cmp::Ordering::Less | core::cmp::Ordering::Equal)
                && (m.index == 0 ==> m.leader_id.term == 0)
    }

    /// [B row 47] The snapshot lies in one log with this node's ids: at or below the commit the order of log ids is
    /// the order of indices; at the vote of the accepted io and at or below its log id, this log holds the
    /// snapshot's id; the cluster commit's id has its term in the content at or below the snapshot, and a leader at
    /// least the snapshot's above it (a committed prefix is in every later leader's log; S6's `AcceptedAgrees`).
    pub(crate) open spec fn snap_agree_ok(&self, v: VoteOf, sn: SmSnapshotOf, s: LState) -> bool {
        let st = self.state;
        let u = st.universe();
        let x = snap_last(sn);
        let p = snap_prefix(sn);
        &&& st.io_state.apply_progress.accepted matches Some(c) ==> ((!p_gt(Some(x), Some(c)) ==> x.index <= c.index) && (p_gt(Some(x), Some(c)) ==> x.index > c.index))
        // above the commit, above this node's snapshot too (a snapshot holds applied entries)
        &&& p_gt(Some(x), st.io_state.apply_progress.accepted) ==> p_gt(Some(x), st.snapshot_meta.last_log_id)
        &&& match st.io_state.log_progress.accepted {
                Some(IOId::Log(al)) => (al.committed_vote.leader_id == v.leader_id && al.log_id is Some) ==> {
                    &&& !p_gt(Some(x), al.log_id) ==> (x.index <= al.log_id.unwrap().index && st.log_ids.at_view(x.index as int) == Some(x))
                    &&& p_gt(Some(x), al.log_id) ==> al.log_id.unwrap().index <= x.index
                },
                _ => true,
            }
        // [O8-3d, S9] log matching below a held id: the content is this log's prefix; and a committed membership entry
        // beyond the snapshot is not below the snapshot's membership id (the ids of one log ascend with the index)
        &&& st.log_ids.at_view(x.index as int) == Some(x) ==> (forall|j: int| #![trigger p[j]] 0 <= j < x.index ==> s.log[j] == p[j])
                && (st.com_index() > x.index ==> !p_gt(sn.meta.last_membership.log_id, (*st.membership_state.committed).log_id))
        // [O8-3d, B row 25's form] a conflicting snapshot lies above the committed membership entry (a committed entry is
        // in the sender's log, with the prefix below it)
        &&& (st.log_ids.at_view(x.index as int) matches Some(l) && l != x) ==> st.com_index() < x.index
        &&& st.cc_lid() matches Some(y) ==> {
                &&& (y.index >= 1 && y.index <= x.index) ==> p[y.index - 1].term == enc(u, y.leader_id.term, y.leader_id.node_id)
                &&& (y.index >= 1 && y.index <= x.index && st.log_ids.at_view(x.index as int) == Some(x)) ==> s.log[y.index - 1].term == enc(u, y.leader_id.term, y.leader_id.node_id)
                &&& y.index > x.index ==> enc(u, y.leader_id.term, y.leader_id.node_id) >= enc(u, x.leader_id.term, x.leader_id.node_id)
            }
    }

    /// [O4-5, S11] A snapshot below this node's vote (`accept_vote` refused it): the stale refusal. Nothing changes.
    // [O14] Called before `accept_vote`, which hands the refusal out: `cond` is the refusal's condition, read off
    // the state before the call; when it is false nothing is recorded and the Engine is as it was.
    pub(crate) fn ghost_snap_stale(&mut self, Ghost(pre): Ghost<Engine>, Ghost(v): Ghost<VoteOf>, Ghost(sn): Ghost<SmSnapshotOf>, Ghost(cond): Ghost<bool>)
        requires
            pre.inv(),
            pre.snap_req_ok(v, sn),
            *old(self) == (Engine { output: old(self).output, ..pre }),
            Engine::out_frame_resp(pre, *old(self)),   // [O10-13] the output so far
            cond == !crate::ports::openraft::shims::verus_glue::is_ge(crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(v.leader_id, v.committed, pre.state.vote.data.leader_id, pre.state.vote.data.committed)),
        ensures
            !cond ==> *self == *old(self),
            crate::ports::openraft::raft_state::RaftState::log_grows_in(&old(self).state, &self.state, set![(rank(pre.state.universe(), v.leader_id.node_id), snap_msg(pre.state.universe(), v, sn))]), // [O11] the log only grows; [A20-7] its receipt reads the message
            self.inv(),
            cond ==> crate::ports::openraft::coupling::sends::sent_from(self.state.glog(), old(self).state.glog().len() as int, rank(pre.state.universe(), v.leader_id.node_id), snap_stale_resp(replay(pre.state.glog()), pre.state.gc())),   // [A20-7] the refusal is recorded, to the request's leader
            *self == (Engine { state: RaftState { gs: self.state.gs, ..old(self).state }, ..*old(self) }),
    {
        hide(crate::ports::openraft::raft_state::RaftState::quiet);   // [OCH-12] the tickets' part of the invariant comes through the lemmas, not by unfolding
        let ghost u = pre.state.universe();
        let ghost c = pre.state.gc();
        let ghost s = replay(pre.state.glog());
        let ghost w = pre.state.vote.data.leader_id;
        let ghost r = v.leader_id;
        let ghost src = rank(u, r.node_id);
        let ghost m = snap_msg(u, v, sn);
        let ghost opener = Entry::Recv(src, m);
        let ghost sets = Seq::<(LogField, LogValue)>::empty();
        let ghost sends = seq![(src, snap_stale_resp(s, c))];
        let ghost label = snap_label(u, v, sn);
        let ghost old_self = *self;
        proof {
            // [O14] the output so far keeps the invariant: nothing new, or one bound reply
            if out_frame0(pre.output, old_self.output) { Engine::lemma_inv_out(pre, old_self); } else { Engine::lemma_inv_out_resp(pre, old_self); }   // [A24] the commands' frame: the invariant does not read the send record
        }
        proof { if cond {
            reveal(Engine::wf);
            broadcast use vstd::laws_cmp::group_laws_cmp;
            crate::ports::openraft::shims::verus_glue::lemma_ref_vote_order(r, v.committed, w, pre.state.vote.data.committed);
            crate::ports::openraft::shims::verus_glue::lemma_ref_vote_ge_leader(w, pre.state.vote.data.committed, r, v.committed);
            lemma_enc_order(u, r.term, r.node_id, w.term, w.node_id);
            lemma_rank_bounds(u, r.node_id);
            assert(s == pre.alpha());
            lemma_apply_sets_empty(s);
            crate::ports::openraft::coupling::vote::lemma_send_one((src, snap_stale_resp(s, c)));
            assert(install_stale(s, s, c, enc(u, r.term, r.node_id), seq![snap_stale_resp(s, c)]));
            assert(segment_ok(s, c, opener, sets, sends, label));
        } }
        let tracked cp = self.state.gs.tl.borrow().checkpoint(); // [A21] the point a call with no refusal returns to
        let ghost st_cp = self.state;
        proof { assert(cp@ == old_self.state.gs.tl@@); }
        self.state.record_segment_if(Ghost(cond), Ghost(opener), Ghost(sets), Ghost(sends), Ghost(label), Ghost(Some(crate::ports::openraft::raft_state::IOId::of_vote_spec(self.state.vote.data))));   // [O10-13] the host holds the refusal until the vote's io flushes (`accept_vote`)
        // [O14] without a refusal the ticket history is left as it was (the recording's settle included)
        proof { if !cond {   // [A21] back to the checkpoint: the same view, the settle undone
            RaftState::lemma_tick_grows(st_cp, self.state);
            self.state.gs.tl.borrow_mut().rollback(cp);
            crate::ports::openraft::coupling::tlh::TlHandle::lemma_of_view(old_self.state.gs.tl@);
            assert(self.state.gs.tl@ == old_self.state.gs.tl@);
        } }
        proof { if cond {
            let ghost xs = set![(src, m)]; crate::ports::openraft::coupling::grows::lemma_opener_reads_sub(true, opener, xs); crate::ports::openraft::coupling::grows::lemma_log_grows_in_widen(old_self.state, self.state, crate::ports::openraft::coupling::segment::opener_reads(true, opener), xs);   // [A20-7]
            Engine::lemma_wf_ghost_only(&old_self, self);
            assert(self.alpha() == replay(self.state.glog()));
            Engine::lemma_wire_ok_out(pre, *self);
            crate::ports::openraft::coupling::sends::lemma_sends_frame(pre.state.glog(), self.state.glog(), c);
            RaftState::lemma_tick_grows(old_self.state, self.state);   // [O10-13]
            Engine::lemma_resp_ok_step(pre, old_self, *self);
            assert(self.state.snap_in() == pre.state.snap_in());   // the snapshot and purge targets are not ghost state
        } else {
            assert(*self == old_self);
            crate::ports::openraft::coupling::grows::lemma_log_grows_refl(self.state);
        } }
    }
}

/// [O4-5] `install_full_snapshot`'s effect when it installed (its contract, with the leader's vote `v`).
pub open spec fn snap_installed(st0: RaftState, st1: RaftState, v: VoteOf, sn: SmSnapshotOf) -> bool {
    let x = snap_last(sn);
    let io = IOId::Log(crate::ports::openraft::raft_state::io_state::log_io_id::LogIOId {
        committed_vote: crate::ports::openraft::vote::committed::CommittedVote { leader_id: v.leader_id }, log_id: Some(x) });
    &&& p_gt(sn.meta.last_log_id, st0.io_state.apply_progress.accepted)
    &&& st1.vote == st0.vote
    &&& st1.snapshot_meta == sn.meta && st1.purge_upto == Some(x)
    &&& st1.io_state.apply_progress.accepted == Some(x)
    &&& st1.io_state.cluster_committed == st0.io_state.cluster_committed
    &&& st1.io_state.log_progress.accepted == (if <Option<IOId> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some(io), &st0.io_state.log_progress.accepted) == Some(core::cmp::Ordering::Greater) { Some(io) } else { st0.io_state.log_progress.accepted })
    &&& crate::ports::openraft::coupling::purge::install_ids(st0.log_ids, st1.log_ids, x)
    &&& crate::ports::openraft::coupling::member::snap_mem_rel(st0, st1.membership_state, sn.meta.last_membership, x)   // [O8-3d]
}

/// [O4-5] The install's writes: declined, the durable prefix covers the commit; held, the commit, the accepted and
/// durable prefixes move to the snapshot; else the log becomes the content too.
pub open spec fn snap_sets(s: LState, c: LConstants, installed: bool, held: bool, i: int, p: Seq<LLogEntry>, cc: int) -> Seq<(LogField, LogValue)> {
    if !installed {
        seq![(LogField::DurableLen, LogValue::VInt(crate::protocol::RaftOR::raft::durable_covering(s, s.commit_index)))]
    } else if held {
        seq![(LogField::CommitIndex, LogValue::VInt(i)),
             (LogField::Accepted, LogValue::VInt(crate::protocol::RaftOR::raft::install_accepted_after(s, i))),
             (LogField::DurableLen, LogValue::VInt(crate::protocol::RaftOR::raft::durable_covering(s, i))),
             (LogField::ConfCommitted, LogValue::VInt(cc))]   // [S9 §4f] the known-committed entry: kept, or the content's last configuration entry
    } else {
        seq![(LogField::RaftLog, LogValue::VLog(p)),
             (LogField::CommitIndex, LogValue::VInt(i)),
             (LogField::Accepted, LogValue::VInt(crate::protocol::RaftOR::raft::install_accepted_after(s, i))),
             (LogField::DurableLen, LogValue::VInt(i)),
             (LogField::Config, LogValue::VIntSet(crate::protocol::RaftOR::raft::prefix_config(c, p).0)),   // [O8-3d, S9] the content's configuration
             (LogField::Outgoing, LogValue::VIntSet(crate::protocol::RaftOR::raft::prefix_config(c, p).1)),
             (LogField::ConfIndex, LogValue::VInt(crate::protocol::RaftOR::raft::last_conf_index(p))),
             (LogField::ConfCommitted, LogValue::VInt(crate::protocol::RaftOR::raft::last_conf_index(p)))]   // [S9 §4f]
    }
}

pub open spec fn snap_post(s: LState, c: LConstants, installed: bool, held: bool, i: int, p: Seq<LLogEntry>, cc: int) -> LState {
    if !installed {
        LState { durable_len: crate::protocol::RaftOR::raft::durable_covering(s, s.commit_index), ..s }
    } else if held {
        LState { commit_index: i, accepted: crate::protocol::RaftOR::raft::install_accepted_after(s, i),
                 durable_len: crate::protocol::RaftOR::raft::durable_covering(s, i), conf_committed: cc, ..s }
    } else {
        LState { log: p, commit_index: i, accepted: crate::protocol::RaftOR::raft::install_accepted_after(s, i), durable_len: i,
                 config: crate::protocol::RaftOR::raft::prefix_config(c, p).0, outgoing: crate::protocol::RaftOR::raft::prefix_config(c, p).1,
                 conf_index: crate::protocol::RaftOR::raft::last_conf_index(p),
                 conf_committed: crate::protocol::RaftOR::raft::last_conf_index(p), ..s }
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_apply_snap_sets(s: LState, c: LConstants, installed: bool, held: bool, i: int, p: Seq<LLogEntry>, cc: int)
    ensures apply_sets(s, snap_sets(s, c, installed, held, i, p, cc)) == snap_post(s, c, installed, held, i, p, cc),
{
    let q = snap_sets(s, c, installed, held, i, p, cc);
    lemma_apply_sets_empty(s);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 0);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 1);
    if !installed {
        assert(q.take(1) =~= q);
    } else if held {
        crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 2);
        crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 3);
        crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 4);
        assert(q.take(4) =~= q);
    } else {
        crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 2);
        crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 3);
        crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 4);
        crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 5);
        crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 6);
        crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 7);
        crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 8);
        assert(q.take(8) =~= q);
    }
}

impl Engine {
    /// [O4-5] The install is `LInstallSnapshot` at this node's term: declined within the commit (B row 47), held at
    /// the snapshot's id, or not held (the log's entry there has another term).
    #[verifier::spinoff_prover]
    pub(crate) proof fn lemma_snap_step(mid: Engine, v: VoteOf, sn: SmSnapshotOf, installed: bool, cc: int)
        requires
            mid.inv(),
            mid.snap_req_ok(v, sn),
            mid.snap_agree_ok(v, sn, mid.state.gview()),
            mid.state.vote.data == v, mid.leader is None, mid.candidate is None,
            !installed ==> (!p_gt(sn.meta.last_log_id, mid.state.io_state.apply_progress.accepted) || !p_gt(sn.meta.last_log_id, mid.state.snapshot_meta.last_log_id)),
            installed ==> p_gt(sn.meta.last_log_id, mid.state.io_state.apply_progress.accepted),
            // [S9 §4f] a held install keeps the known-committed entry or takes the content's last configuration entry
            cc == mid.state.com_index() || cc == last_conf_index(snap_prefix(sn)),
        ensures ({
            let u = mid.state.universe();
            let s = replay(mid.state.glog());
            let x = snap_last(sn);
            let i = x.index as int;
            let held = mid.state.log_ids.at_view(i) == Some(x);
            LInstallSnapshot(s, snap_post(s, mid.state.gc(), installed, held, i, snap_prefix(sn), cc), mid.state.gc(),
                enc(u, v.leader_id.term, v.leader_id.node_id), i, enc(u, x.leader_id.term, x.leader_id.node_id), snap_prefix(sn),
                seq![snap_resp(s, mid.state.gc(), i)])
        }),
    {
        reveal(Engine::wf); reveal(RaftState::wf); reveal(crate::ports::openraft::engine::LogIdList::wf);
        let st = mid.state;
        let u = st.universe();
        let s = replay(st.glog());
        let x = snap_last(sn);
        let i = x.index as int;
        let l = st.log_ids;
        let g = replay(st.glog()).log;
        assert(s == mid.alpha());
        lemma_at_view_beyond(l);
        // the commit lies below the snapshot when it installs, at or above it when it declines
        if !installed {
            if !p_gt(sn.meta.last_log_id, st.io_state.apply_progress.accepted) {
                assert(st.io_state.apply_progress.accepted is Some);
            } else {
                assert(p_gt(Some(x), st.snapshot_meta.last_log_id));
            }
            assert(i <= s.commit_index);
        } else {
            assert(s.commit_index < i);
        }
        if l.at_view(i) == Some(x) {
            lemma_at_view_holds(l, i);
            assert(g[i - 1].term == enc(u, x.leader_id.term, x.leader_id.node_id));
        } else if installed && i <= g.len() {
            // held there with another leader: another term (the encoding is injective above term 0)
            lemma_at_view_holds(l, i);
            let y = l.leader_at(i);
            assert(g[i - 1].term == enc(u, y.term, y.node_id) && u.contains(y.node_id) && y.term > 0);
            lemma_enc_order(u, y.term, y.node_id, x.leader_id.term, x.leader_id.node_id);
            lemma_enc_order(u, x.leader_id.term, x.leader_id.node_id, y.term, y.node_id);
        }
        let pf = snap_prefix(sn);
        let held = l.at_view(i) == Some(x);
        let s_ = snap_post(s, st.gc(), installed, held, i, pf, cc);
        let tv = enc(u, v.leader_id.term, v.leader_id.node_id);
        assert(tv == s.current_term);
        assert(s.role is Follower);
        assert(pf.len() == i && i >= 1 && pf[i - 1].term == enc(u, x.leader_id.term, x.leader_id.node_id));
        assert(s_.commit_index >= i || !installed);
        assert(crate::protocol::RaftOR::raft::install_at_term(s, s_, st.gc(), tv, i, enc(u, x.leader_id.term, x.leader_id.node_id), pf,
            seq![snap_resp(s, st.gc(), i)]));
    }

    /// [O8-3d] The membership after an install: held, the snapshot's membership is this log's entry (B row 47's log
    /// matching) and the active configuration stays; else the content's last configuration entry becomes both the
    /// effective and the committed membership (a conflict first cuts the log above the commit, so the effective
    /// entry is covered).
    #[verifier::spinoff_prover]
    pub(crate) proof fn lemma_snap_mem(mid: Engine, e0: Engine, q: RaftState, qs: LState, v: VoteOf, sn: SmSnapshotOf)
        requires
            mid.inv(),
            mid.snap_req_ok(v, sn),
            mid.snap_agree_ok(v, sn, mid.state.gview()),
            mid.state.vote.data == v,
            e0.state.gs == mid.state.gs,
            snap_installed(mid.state, e0.state, v, sn),
            q == (RaftState { gs: q.gs, ..e0.state }),
            q.gs.universe == mid.state.gs.universe, q.gs.c == mid.state.gs.c,
            qs == (LState { log: qs.log, ..q.gview() }),   // [StateMatch 1b] the install's spec state: its log, the replay's rest
            qs.log == (if mid.state.log_ids.at_view(snap_last(sn).index as int) == Some(snap_last(sn)) { replay(mid.state.glog()).log } else { snap_prefix(sn) }),
        ensures ({
            let st = mid.state;
            let x = snap_last(sn);
            let held = st.log_ids.at_view(x.index as int) == Some(x);
            &&& q.mem_ok(qs)
            &&& held ==> q.active_conf() == st.active_conf() && q.eff_index() == st.eff_index()
            // [S9 §4f] the committed membership: kept, or the content's last configuration entry (the snapshot's)
            &&& held ==> q.com_index() == st.com_index() || q.com_index() == last_conf_index(snap_prefix(sn))
            &&& !held ==> q.com_index() == last_conf_index(snap_prefix(sn))
        }),
    {
        reveal(Engine::wf); reveal(RaftState::wf); reveal(crate::ports::openraft::engine::LogIdList::wf);
        let st = mid.state;
        let u = st.universe();
        let x = snap_last(sn);
        let i = x.index as int;
        let pf = snap_prefix(sn);
        let sm = sn.meta.last_membership;
        let l0 = st.log_ids;
        let held = l0.at_view(i) == Some(x);
        lemma_at_view_beyond(l0);
        // the snapshot's membership index is the content's last configuration entry (K row 47)
        crate::ports::openraft::coupling::member::lemma_last_conf(pf, log_id_index(sm.log_id));
        if held {
            assert(i <= replay(st.glog()).log.len());
            RaftState::lemma_mem_snap_held(st, q, sm, pf, i, st.gview(), qs);
            if q.membership_state.committed != st.membership_state.committed {
                assert(crate::ports::openraft::coupling::member::stored_same(crate::ports::openraft::coupling::member::com_of(q.membership_state), sm));
            }
        } else {
            // the effective entry is covered: cut above the commit on a conflict, or at most the last index below the snapshot
            let ms1 = if l0.at_view(i) is Some { crate::ports::openraft::coupling::member::mem_cut(st.membership_state,
                <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&st.io_state.apply_progress.accepted) as int) } else { st.membership_state };
            assert(crate::ports::openraft::coupling::member::mem_snap(ms1, q.membership_state, sm, i));
            let e1 = crate::ports::openraft::coupling::member::eff_of(ms1);
            assert(e1.log_id is None || log_id_index(e1.log_id) <= i) by {
                if l0.at_view(i) is Some {
                    // a conflict: the cut's `since` lies above the commit, which lies below the snapshot; a reverted
                    // effective membership is the committed one, below a conflicting snapshot (B row 47)
                    assert(st.commit_view() < i);
                    if e1.log_id is Some {
                        assert(log_id_index(e1.log_id) <= i);
                    }
                } else {
                    assert(i > l0.last_index_view());
                    assert(log_id_index(e1.log_id) <= replay(st.glog()).log.len());
                }
            }
            RaftState::lemma_mem_snap_content(st, q, sm, pf, st.gview(), qs);
        }
    }

    /// [O4-5] The log clauses after an install: held, the log ids are purged to the snapshot's id and every log id
    /// stays one; else the shadow log is the content and the log ids hold only the snapshot's id.
    #[verifier::spinoff_prover]
    pub(crate) proof fn lemma_snap_logs(mid: Engine, e0: Engine, post: Engine, v: VoteOf, sn: SmSnapshotOf, installed: bool, cc: int)
        requires
            installed,
            mid.inv(),
            mid.snap_req_ok(v, sn),
            mid.snap_agree_ok(v, sn, mid.state.gview()),
            mid.state.vote.data == v, mid.leader is None, mid.candidate is None,
            e0.wf(),
            e0.config == mid.config, e0.leader == mid.leader, e0.candidate == mid.candidate,
            Engine::out_frame_resp(mid, e0),   // [O10-13]
            e0.state.gs == mid.state.gs,
            !installed ==> e0.state == mid.state
                && (!p_gt(sn.meta.last_log_id, mid.state.io_state.apply_progress.accepted) || !p_gt(sn.meta.last_log_id, mid.state.snapshot_meta.last_log_id)),
            installed ==> snap_installed(mid.state, e0.state, v, sn),
            installed ==> cc == post.state.com_index(),   // [S9 §4f]
            post.wf(),
            post == (Engine { state: RaftState { gs: post.state.gs, ..e0.state }, ..e0 }),
            post.state.log_ok(), fully_closed(post.state.glog()),
            mid.state.glog().is_prefix_of(post.state.glog()),
            ({
                let s = replay(mid.state.glog());
                let x = snap_last(sn);
                let i = x.index as int;
                let held = mid.state.log_ids.at_view(i) == Some(x);
                &&& replay(post.state.glog()) == snap_post(s, mid.state.gc(), installed, held, i, snap_prefix(sn), cc)
                &&& post.state.gs == (GhostState {
                        tl: post.state.gs.tl,
                        ..mid.state.gs })
            }),
        ensures ({
            let st = mid.state;
            let q = post.state;
            let x = snap_last(sn);
            let i = x.index as int;
            let held = st.log_ids.at_view(i) == Some(x);
            &&& q.log_ids_agree(q.gview()) && q.gate_log(q.gview()) && q.log_mono(q.gview()) && q.commit_in() && q.snap_in()
            &&& q.commit_view() == i
            &&& held ==> q.log_ids.last_spec() == st.log_ids.last_spec() && (forall|mm: LogIdOf| #[trigger] st.lid_in(mm) ==> q.lid_in(mm))
            &&& !held ==> q.log_ids.last_spec() == Some(x) && q.log_ids.purged == Some(x) && q.log_ids.key_log_ids@.len() == 0 && replay(q.glog()).log == snap_prefix(sn)
        }),
    {
        reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf);
        reveal(RaftState::wf); reveal(crate::ports::openraft::engine::LogIdList::wf);
        broadcast use vstd::laws_cmp::group_laws_cmp;
        crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv();
        let st = mid.state;
        let q = post.state;
        let u = st.universe();
        let s = replay(st.glog());
        let x = snap_last(sn);
        let i = x.index as int;
        let pf = snap_prefix(sn);
        let l0 = st.log_ids;
        let l1 = q.log_ids;
        let held = l0.at_view(i) == Some(x);
        assert(s == mid.alpha());
        lemma_at_view_beyond(l0);
        lemma_at_view_beyond(l1);
        // installed: the commit is the snapshot's id
        assert(q.commit_view() == i);
        crate::ports::openraft::shims::verus_glue::lemma_log_id_order_total(x, x);
        if held {
            // the log ids are purged to the snapshot's id: every log id of the log stays one
            assert(purged_by(l0, l1, x));
            assert forall|mm: LogIdOf| #[trigger] st.lid_in(mm) implies q.lid_in(mm) by {
                crate::ports::openraft::coupling::purge::lemma_lid_in_purge(st, l1, x, mm);
                assert(crate::ports::openraft::coupling::purge::with_ids(st, l1).lid_in(mm));
            }
            assert forall|pp: int| #![trigger replay(q.glog()).log[pp]] 0 <= pp < replay(q.glog()).log.len() && l1.holds_index(pp + 1) implies
                replay(q.glog()).log[pp].term == enc(u, l1.leader_at(pp + 1).term, l1.leader_at(pp + 1).node_id)
                && u.contains(l1.leader_at(pp + 1).node_id) && l1.leader_at(pp + 1).term > 0 by {
                lemma_at_view_holds(l1, pp + 1);
                lemma_at_view_holds(l0, pp + 1);
            }
            // the last id stays
            lemma_at_view_last(l0);
            lemma_at_view_last(l1);
            assert(l0.last_spec() is Some);
            assert(l1.last_spec() == l0.last_spec()) by {
                let x0 = l0.last_spec().unwrap();
                assert(l1.at_view(x0.index as int) == Some(x0));
            }
        } else {
            // only the snapshot's id remains; the shadow log is the content
            assert(l1.purged == Some(x) && l1.key_log_ids@.len() == 0);
            assert(l1.last_spec() == Some(x));
            assert(replay(q.glog()).log == pf);
            assert forall|pp: int| #![trigger replay(q.glog()).log[pp]] 0 <= pp < replay(q.glog()).log.len() && l1.holds_index(pp + 1) implies
                replay(q.glog()).log[pp].term == enc(u, l1.leader_at(pp + 1).term, l1.leader_at(pp + 1).node_id)
                && u.contains(l1.leader_at(pp + 1).node_id) && l1.leader_at(pp + 1).term > 0 by {
                assert(pp + 1 == i);
            }
        }
        assert(q.log_ids_agree(q.gview()));
        assert(q.gate_log(q.gview()));
        assert(q.log_mono(q.gview()));
        assert(q.commit_in());
        assert(q.snap_in());
    }

    /// [O4-5] After the install's record the invariant holds: declined, nothing but the durable prefix moved; held,
    /// the log ids are purged to the snapshot's id and the commit, accepted and durable prefixes reach it; else the
    /// shadow log is the content, the log ids hold only the snapshot's id.
    #[verifier::spinoff_prover]
    pub(crate) proof fn lemma_snap_post(mid: Engine, e0: Engine, post: Engine, v: VoteOf, sn: SmSnapshotOf, installed: bool, cc: int)
        requires
            mid.inv(),
            mid.snap_req_ok(v, sn),
            mid.snap_agree_ok(v, sn, mid.state.gview()),
            mid.state.vote.data == v, mid.leader is None, mid.candidate is None,
            e0.wf(),
            e0.config == mid.config, e0.leader == mid.leader, e0.candidate == mid.candidate,
            Engine::out_frame_resp(mid, e0),   // [O10-13]
            e0.state.gs == mid.state.gs,
            !installed ==> e0.state == mid.state
                && (!p_gt(sn.meta.last_log_id, mid.state.io_state.apply_progress.accepted) || !p_gt(sn.meta.last_log_id, mid.state.snapshot_meta.last_log_id)),
            installed ==> snap_installed(mid.state, e0.state, v, sn),
            installed ==> cc == post.state.com_index(),   // [S9 §4f]
            post.wf(),
            post == (Engine { state: RaftState { gs: post.state.gs, ..e0.state }, ..e0 }),
            post.state.log_ok(), fully_closed(post.state.glog()),
            mid.state.glog().is_prefix_of(post.state.glog()),
            RaftState::raw_grows(&mid.state, &post.state), RaftState::bounds_kept(&mid.state, &post.state),   // [O10-13] the reply binding's transport
            ({
                let s = replay(mid.state.glog());
                let x = snap_last(sn);
                let i = x.index as int;
                let held = mid.state.log_ids.at_view(i) == Some(x);
                &&& replay(post.state.glog()) == snap_post(s, mid.state.gc(), installed, held, i, snap_prefix(sn), cc)
                &&& post.state.gs == (GhostState {
                        tl: post.state.gs.tl,
                        ..mid.state.gs })
            }),
        ensures
            post.inv(),
    {
        reveal(crate::ports::openraft::shims::verus_glue::io_demoted);   // [fix, F-O2] the demoted vote's accepted io names no log id
        reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf);
        reveal(RaftState::wf); reveal(crate::ports::openraft::engine::LogIdList::wf);
        broadcast use vstd::laws_cmp::group_laws_cmp;
        crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv();
        let st = mid.state;
        let q = post.state;
        let u = st.universe();
        let s = replay(st.glog());
        let x = snap_last(sn);
        let i = x.index as int;
        let pf = snap_prefix(sn);
        let l0 = st.log_ids;
        let l1 = q.log_ids;
        let held = l0.at_view(i) == Some(x);
        assert(s == mid.alpha());
        lemma_at_view_beyond(l0);
        lemma_at_view_beyond(l1);
        if !installed {
            RaftState::lemma_mem_keep(st, q, st.gview(), q.gview());   // [O8-3]
            assert(post.alpha() == replay(q.glog()));
            Engine::lemma_wire_ok_out(mid, post);
        Engine::lemma_resp_ok_step(mid, e0, post);   // [O10-13]
            Engine::lemma_resp_ok_step(mid, e0, post);   // [O10-13]
            assert(q.gate_log(q.gview()));
            assert(post.inv_g0());
            return;
        }
        Engine::lemma_snap_logs(mid, e0, post, v, sn, installed, cc);
        Engine::lemma_snap_mem(mid, e0, q, q.gview(), v, sn);   // [O8-3d]
        // [contract audit] the memberships' log ids: the snapshot's (at most its last id, K row 47), or kept from
        // before, which happens only above the snapshot, so on a log that held it (a purge to it)
        assert(q.mem_ids_in()) by {
            let sm = sn.meta.last_membership;
            let m = sm.log_id.unwrap();
            let ea = (*st.membership_state.effective).log_id;
            let ca = (*st.membership_state.committed).log_id;
            assert(l1.purged == Some(x));
            assert(crate::ports::openraft::coupling::member::id_in(l1, m));
            if held {
                assert(purged_by(l0, l1, x));
                if let Some(y) = ea { crate::ports::openraft::coupling::purge::lemma_id_in_purge(st, l1, x, y); }
                if let Some(y) = ca { crate::ports::openraft::coupling::purge::lemma_id_in_purge(st, l1, x, y); }
            } else {
                assert(replay(q.glog()).log.len() == i);
            }
        }
        if !held { q.lemma_conf_of_log(q.gview()); }
        assert(post.alpha() == replay(q.glog()));
        Engine::lemma_wire_ok_out(mid, post);
        Engine::lemma_resp_ok_step(mid, e0, post);   // [O10-13]
        assert(q.acc_ok(q.gview()));
        // the cluster commit lies in one log with the accepted id: the snapshot's (B row 47), or the old one, kept
        assert(q.cc_ok()) by {
            if let (Some(aq), Some(y)) = (q.acc_lid(), q.cc_lid()) {
                assert(st.cc_lid() == Some(y));
                crate::ports::openraft::shims::verus_glue::lemma_ref_vote_refl(v.leader_id, true);
                let io_x = IOId::Log(crate::ports::openraft::raft_state::io_state::log_io_id::LogIOId {
                    committed_vote: crate::ports::openraft::vote::committed::CommittedVote { leader_id: v.leader_id }, log_id: Some(x) });
                if aq == x {
                    if y.index >= 1 && y.index <= x.index {
                        assert(log_id_wf(u, Some(y)));
                        assert(replay(q.glog()).log[y.index - 1].term == enc(u, y.leader_id.term, y.leader_id.node_id));
                        if l1.holds_index(y.index as int) {
                            assert(y.index as int == i);
                            assert(replay(q.glog()).log[i - 1].term == enc(u, x.leader_id.term, x.leader_id.node_id)) by {
                                if held { lemma_at_view_holds(l0, i); }
                            }
                            lemma_enc_order(u, y.leader_id.term, y.leader_id.node_id, x.leader_id.term, x.leader_id.node_id);
                            assert(y == x);
                        }
                    }
                } else {
                    // the old accepted id at least the snapshot's: the log held it, only purged
                    assert(st.cc_ok());
                    assert(st.agree_with(aq, y));
                    assert(held);
                    if y.index >= 1 && y.index <= aq.index && l1.holds_index(y.index as int) {
                        lemma_at_view_holds(l1, y.index as int);
                        lemma_at_view_holds(l0, y.index as int);
                    }
                }
            }
        }
        assert(post.cc_e());
        Engine::lemma_snap_not_due(st, q, v, sn);   // [contract audit, B row 24]
        assert(post.inv_g0());
    }

    /// [contract audit, B row 24] An install leaves no commit owed against a cluster commit of the accepted io's vote
    /// (`commit_not_due`): the commit is the snapshot's id, and the accepted io is the snapshot's (the smaller of that
    /// id and anything is at most it) or the old one (the smaller was within the old commit, which is below).
    pub(crate) proof fn lemma_snap_not_due(st0: RaftState, st1: RaftState, v: VoteOf, sn: SmSnapshotOf)
        requires st0.commit_not_due(), snap_installed(st0, st1, v, sn), sn.meta.last_log_id is Some,
        ensures st1.commit_not_due(),
    {
        broadcast use vstd::laws_cmp::group_laws_cmp;
        crate::ports::openraft::shims::verus_glue::lemma_cmp_agrees_log_id();
        crate::ports::openraft::shims::verus_glue::lemma_total_order_log_id();
        let x = snap_last(sn);
        let l0 = st0.io_state.apply_progress.accepted;
        if let (Some(IOId::Log(al)), Some(c)) = (st1.io_state.log_progress.accepted, st1.io_state.cluster_committed.value) {
            let m = crate::ports::openraft::coupling::fcommit::min_spec(al.log_id, c.log_id);
            crate::ports::openraft::coupling::quorum::lemma_order(Some(x), Some(x), m);
            crate::ports::openraft::coupling::quorum::lemma_order(Some(x), m, m);
            crate::ports::openraft::coupling::quorum::lemma_order(m, Some(x), m);
            crate::ports::openraft::coupling::quorum::lemma_order(m, l0, m);
            crate::ports::openraft::coupling::quorum::lemma_order(Some(x), l0, m);
        }
    }

    /// [O4-5] The install, after the vote is accepted (`mid`) and `install_full_snapshot` ran: `LInstallSnapshot` at
    /// this node's term, in its three outcomes; the reply claims the snapshot's position (S5: within the commit).
    pub(crate) fn ghost_snap_install(&mut self, Ghost(mid): Ghost<Engine>, Ghost(v): Ghost<VoteOf>, Ghost(sn): Ghost<SmSnapshotOf>, Ghost(installed): Ghost<bool>)
        requires
            old(self).state.io_state.log_progress.flushed == mid.state.io_state.log_progress.flushed,   // [OCH-12] the flushed cursor stays since `mid`
            mid.inv(),
            mid.snap_req_ok(v, sn),
            mid.snap_agree_ok(v, sn, mid.state.gview()),
            mid.state.vote.data == v, mid.leader is None, mid.candidate is None,
            old(self).wf(),
            old(self).config == mid.config, old(self).leader == mid.leader, old(self).candidate == mid.candidate,
            Engine::out_frame_resp(mid, *old(self)),   // [O10-13] the reply queued after the install
            old(self).state.gs == mid.state.gs,
            !installed ==> old(self).state == mid.state
                && (!p_gt(sn.meta.last_log_id, mid.state.io_state.apply_progress.accepted) || !p_gt(sn.meta.last_log_id, mid.state.snapshot_meta.last_log_id)),
            installed ==> snap_installed(mid.state, old(self).state, v, sn),
        ensures
            crate::ports::openraft::raft_state::RaftState::log_grows_in(&old(self).state, &self.state, set![(rank(mid.state.universe(), v.leader_id.node_id), snap_msg(mid.state.universe(), v, sn))]), // [O11] the log only grows; [A20-7] its receipt reads the message
            self.inv(),
            crate::ports::openraft::coupling::sends::sent_from(self.state.glog(), old(self).state.glog().len() as int, rank(mid.state.universe(), v.leader_id.node_id), snap_resp(replay(mid.state.glog()), mid.state.gc(), snap_last(sn).index as int)),   // [A20-7] the reply is recorded, to the request's leader
            *self == (Engine { state: RaftState { gs: self.state.gs, ..old(self).state }, ..*old(self) }),
    {
        let ghost u = mid.state.universe();
        let ghost c = mid.state.gc();
        let ghost s = replay(mid.state.glog());
        let ghost x = snap_last(sn);
        let ghost i = x.index as int;
        let ghost p = snap_prefix(sn);
        let ghost src = rank(u, v.leader_id.node_id);
        let ghost m = snap_msg(u, v, sn);
        let ghost opener = Entry::Recv(src, m);
        let ghost held = mid.state.log_ids.at_view(i) == Some(x);
        let ghost cc = self.state.com_index();   // [S9 §4f] the known-committed entry after the install
        let ghost sets = snap_sets(s, c, installed, held, i, p, cc);
        let ghost sends = seq![(src, snap_resp(s, c, i))];
        let ghost label = snap_label(u, v, sn);
        let ghost old_self = *self;
        proof {
            if installed {   // [S9 §4f] the committed membership's index: kept, or the content's last configuration entry
                let q = old_self.state;
                let qs = LState { log: if held { replay(mid.state.glog()).log } else { p }, ..q.gview() };   // [StateMatch 1b] the install's spec state
                Engine::lemma_snap_mem(mid, old_self, q, qs, v, sn);
            }
            Engine::lemma_snap_step(mid, v, sn, installed, cc);
            lemma_apply_snap_sets(s, c, installed, held, i, p, cc);
            crate::ports::openraft::coupling::vote::lemma_send_one((src, snap_resp(s, c, i)));
            assert(segment_ok(s, c, opener, sets, sends, label));
            Engine::lemma_log_ok_moved(mid, *self);   // [O12-2] the install moved the state under the same vote
        }
        self.state.record_segment_if(Ghost(true), Ghost(opener), Ghost(sets), Ghost(sends), Ghost(label), Ghost(None));   // [O10-13] residual early record: the reply waits for `Condition::Snapshot`, a cursor the ticket's io does not express
        proof { let ghost xs = set![(src, m)]; crate::ports::openraft::coupling::grows::lemma_opener_reads_sub(true, opener, xs); crate::ports::openraft::coupling::grows::lemma_log_grows_in_widen(old_self.state, self.state, crate::ports::openraft::coupling::segment::opener_reads(true, opener), xs); }   // [A20-7]
        let ghost s1 = self.state;   // [O10-13]
        proof { RaftState::lemma_tick_grows(old_self.state, s1); }
        let ghost g0 = self.state.gs;
        proof {
            Engine::lemma_wf_ghost_only(&old_self, self);
            assert(self.state.gs.tl == s1.gs.tl);
            assert(RaftState::raw_grows(&mid.state, &self.state));   // [O10-13] the ghost fields after the record keep the ticket history
            assert(RaftState::bounds_kept(&mid.state, &self.state));
            Engine::lemma_snap_post(mid, old_self, *self, v, sn, installed, cc);
        }
    }
}

} // verus!
