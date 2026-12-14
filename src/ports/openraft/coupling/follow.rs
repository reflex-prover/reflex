//! [O4-4] The follower's side of an AppendEntries request (coupling.md §2.8): the vote adopted (`LStepDown` when the
//! term rises), a refusal (`LRejectAppendEntries`, with S3's cut), the accept one component per entry
//! (`LFollowerAppendEntries`).

use vstd::prelude::*;
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::ghost_log::{RaftOrP, Entry, LogField, LogValue, ActionLabel, replay, apply_set, fully_closed};
use crate::ports::openraft::coupling::rank::*;
use crate::ports::openraft::coupling::view::*;
use crate::ports::openraft::coupling::segment::*;
use crate::ports::openraft::coupling::vote::{sets_step_down, lemma_sets_step_down, step_down_post};
use crate::ports::openraft::coupling::leader::payload_value;
use crate::ports::openraft::engine::{Engine, EngineOutput};
use crate::ports::openraft::raft_state::RaftState;
use crate::ports::openraft::coupling::gstate::GhostState;
use crate::protocol::RaftOR::raft::{LRejectAppendEntries, durable_after_cut, LFollowerAppendEntries, ae_log_after, ae_accepted_after, ae_entry_count, prev_log_ok, truncate_ok, conf_after_cut, ae_conf_after, ae_kept, change_applies, config_after, outgoing_after, ae_conf_committed_after, conf_committed_after_cut, second_last_conf_index, last_conf_index};
use crate::ports::openraft::raft::message::LogSegment;
use crate::ports::openraft::type_config::alias::{LogIdOf, VoteOf};
use crate::ports::openraft::entry::RaftEntry;

verus! {

broadcast use {crate::ports::openraft::coupling::grows::group_log_grows, crate::protocol::ghost_log_exec::group_grows, crate::ports::hash_wf::group_tables_wf}; // group_tables_wf: [trusted, Verus 0.2026.12] see ports/hash_wf.rs // [O11] the step contract's growth, chained; [OCH-5] the storage record's growth through the output frame


pub type EntryT = <crate::ports::openraft::type_config_impl::C as crate::ports::openraft::RaftTypeConfig>::Entry;

/// An entry as the spec reads it: its leader's encoded term, its payload's value, and [O8-3] a membership payload's
/// configuration (`SetConfig`, S9).
pub open spec fn ent_view(u: Set<u64>, e: EntryT) -> LLogEntry {
    LLogEntry { term: enc(u, e.log_id.leader_id.term, e.log_id.leader_id.node_id), value: if e.payload is Membership { 0int } else { payload_value(e.payload) } /* [OCH-5] a membership entry's value is 0, as the leader records it (`payload_entry`) */, change: crate::ports::openraft::coupling::member::pay_change(u, e.payload) }
}

/// A component of a request at vote `v`: prev `p`, and the entry `e` if any; commit 0 (§2.8).
pub open spec fn comp_msg(u: Set<u64>, v: VoteOf, p: Option<LogIdOf>, e: Option<EntryT>) -> LRaftMessage {
    LRaftMessage::AppendEntries {
        term: enc(u, v.leader_id.term, v.leader_id.node_id),
        leader: rank(u, v.leader_id.node_id),
        prev_index: log_id_index(p),
        prev_term: log_id_term(u, p),
        entry_term: match e { Some(x) => ent_view(u, x).term, None => 0 },
        value: match e { Some(x) => ent_view(u, x).value, None => 0 },
        entry_change: match e { Some(x) => ent_view(u, x).change, None => LConfChange::NoChange },   // [O8-3]
        has_entry: e is Some,
        leader_commit: 0,
        read_ctx: 0,
    }
}

/// The request's first component (the one a refusal answers).
pub open spec fn first_comp(u: Set<u64>, v: VoteOf, seg: LogSegment) -> LRaftMessage {
    comp_msg(u, v, seg.prev_log_id, if seg.entries.len() > 0 && seg.entries@[0].log_id.index > 0 { Some(seg.entries@[0]) } else { None })
}

/// [O10-13, T7b] The receives a log records, in order (the library's projection), as a port name.
pub open spec fn recvs_of(l: Seq<Entry>) -> Seq<LRaftMessage> { crate::protocol::ghost_log_bind::recvs_of::<RaftOrP>(l) }

/// [O10-13, T7b] The batch message map: the spec components of an accepted request, in order -- the entries'
/// components past the first `t0` (the initialization entry, index 0, lies outside the view), or the one empty
/// component. One physical message, k spec receives: `ghost_accept_comps` records exactly these as its openers
/// (`lemma_batch_map`), and `append_entries` states the whole step's receives by outcome (`ae_recvs`).
pub open spec fn batch_map(u: Set<u64>, v: VoteOf, seg: LogSegment, t0: int) -> Seq<LRaftMessage> {
    let k = seg.entries.len() as int;
    if t0 < k { Seq::new((k - t0) as nat, |i: int| ent_comp(u, v, seg, t0 + i)) } else { seq![empty_comp(u, v, seg)] }
}

/// The step-down a request's vote opens when its term is above the state's: one receive of the message.
pub open spec fn step_down_recv(u: Set<u64>, v: VoteOf, m: LRaftMessage, s0: LState) -> Seq<LRaftMessage> {
    if enc(u, v.leader_id.term, v.leader_id.node_id) > s0.current_term { seq![m] } else { Seq::<LRaftMessage>::empty() }
}

/// What a handled AppendEntries request adds to the log's receives, by its outcome (the stream result the host
/// sees): a lower vote is refused on the first component alone; a conflict is the step-down (when the term rose)
/// then the refusal on the first component; an accept is the step-down then the batch map.
pub open spec fn ae_recvs(u: Set<u64>, v: VoteOf, seg: LogSegment, s0: LState, r: crate::ports::openraft::raft::stream_append::StreamAppendResult) -> Seq<LRaftMessage> {
    match r {
        Err(crate::ports::openraft::raft::StreamAppendError::HigherVote(_)) => seq![first_comp(u, v, seg)],
        Err(crate::ports::openraft::raft::StreamAppendError::Conflict(_)) => step_down_recv(u, v, first_comp(u, v, seg), s0) + seq![first_comp(u, v, seg)],
        Ok(_) => step_down_recv(u, v, first_comp(u, v, seg), s0) + batch_map(u, v, seg, acc_t0(seg)),
    }
}

/// A record sequence without a `Recv` records no receive.
pub proof fn lemma_recvs_of_set_entries(sets: Seq<(LogField, LogValue)>)
    ensures recvs_of(crate::protocol::ghost_log_tickets_bridge::set_entries::<RaftOrP>(sets)) == Seq::<LRaftMessage>::empty(),
    decreases sets.len(),
{
    if sets.len() > 0 {
        lemma_recvs_of_set_entries(sets.drop_last());
        crate::protocol::ghost_log_bind::lemma_recvs_of_push::<RaftOrP>(crate::protocol::ghost_log_tickets_bridge::set_entries::<RaftOrP>(sets.drop_last()), Entry::Set(sets.last().0, sets.last().1));
    }
}

pub proof fn lemma_recvs_of_send_entries(sends: Seq<(int, LRaftMessage)>)
    ensures recvs_of(crate::protocol::ghost_log_tickets_bridge::send_entries::<RaftOrP>(sends)) == Seq::<LRaftMessage>::empty(),
    decreases sends.len(),
{
    if sends.len() > 0 {
        lemma_recvs_of_send_entries(sends.drop_last());
        crate::protocol::ghost_log_bind::lemma_recvs_of_push::<RaftOrP>(crate::protocol::ghost_log_tickets_bridge::send_entries::<RaftOrP>(sends.drop_last()), Entry::Send(sends.last().0, sends.last().1));
    }
}

/// [O10-13, T7b] A segment adds its opener's receive and nothing else.
pub proof fn lemma_recvs_of_segment(l: Seq<Entry>, opener: Entry, sets: Seq<(LogField, LogValue)>, sends: Seq<(int, LRaftMessage)>, label: ActionLabel)
    ensures recvs_of(crate::ports::openraft::coupling::segment::segment(l, opener, sets, sends, label)) == (match opener { Entry::Recv(_, m) => recvs_of(l).push(m), _ => recvs_of(l) }),
{
    use crate::protocol::ghost_log_bind::{lemma_recvs_of_push, lemma_recvs_of_concat};
    let se = crate::protocol::ghost_log_tickets_bridge::set_entries::<RaftOrP>(sets);
    let sn = crate::protocol::ghost_log_tickets_bridge::send_entries::<RaftOrP>(sends);
    let op = seq![opener];
    let cl = seq![Entry::Close(label)];
    crate::protocol::ghost_log_tickets_bridge::lemma_group_is_concat::<RaftOrP>(l, opener, sets, sends, label);
    assert(crate::ports::openraft::coupling::segment::segment(l, opener, sets, sends, label) =~= l + op + se + sn + cl);
    lemma_recvs_of_set_entries(sets);
    lemma_recvs_of_send_entries(sends);
    assert(op =~= Seq::<Entry>::empty().push(opener));
    lemma_recvs_of_push::<RaftOrP>(Seq::<Entry>::empty(), opener);
    assert(cl =~= Seq::<Entry>::empty().push(Entry::Close(label)));
    lemma_recvs_of_push::<RaftOrP>(Seq::<Entry>::empty(), Entry::Close(label));
    lemma_recvs_of_concat::<RaftOrP>(l, op);
    lemma_recvs_of_concat::<RaftOrP>(l + op, se);
    lemma_recvs_of_concat::<RaftOrP>(l + op + se, sn);
    lemma_recvs_of_concat::<RaftOrP>(l + op + se + sn, cl);
    match opener {
        Entry::Recv(_, m) => { assert(recvs_of(l + op + se + sn + cl) =~= recvs_of(l).push(m)); }
        _ => { assert(recvs_of(l + op + se + sn + cl) =~= recvs_of(l)); }
    }
}

/// [O10-13, T7b] The components recorded are the batch map's: one receive per component, in order.
pub proof fn lemma_batch_map(l: Seq<Entry>, c: LConstants, src: int, u: Set<u64>, v: VoteOf, seg: LogSegment, t0: int, t: int)
    requires 0 <= t0 <= t <= seg.entries.len(),
    ensures recvs_of(comps_log(l, c, src, u, v, seg, t0, t)) == recvs_of(l) + Seq::new((t - t0) as nat, |i: int| ent_comp(u, v, seg, t0 + i)),
    decreases t - t0,
{
    if t <= t0 {
        assert(recvs_of(l) + Seq::new((t - t0) as nat, |i: int| ent_comp(u, v, seg, t0 + i)) =~= recvs_of(l));
    } else {
        lemma_batch_map(l, c, src, u, v, seg, t0, t - 1);
        let lp = comps_log(l, c, src, u, v, seg, t0, t - 1);
        let m = ent_comp(u, v, seg, t - 1);
        lemma_recvs_of_segment(lp, Entry::Recv(src, m), fae_sets(c, replay(lp), m), seq![(src, fae_resp(c, m))], fae_label(m));
        assert(recvs_of(l) + Seq::new((t - t0) as nat, |i: int| ent_comp(u, v, seg, t0 + i))
            =~= (recvs_of(l) + Seq::new((t - 1 - t0) as nat, |i: int| ent_comp(u, v, seg, t0 + i))).push(m));
    }
}

impl Engine {
    /// [O4-4, K row 36] A request from the network is well formed: a committed vote above term 0 of another node of the
    /// universe, its log ids well formed and at most the vote's leader, no membership entry (the static gate).
    pub(crate) open spec fn ae_req_ok(&self, v: VoteOf, seg: LogSegment) -> bool {
        let u = self.state.universe();
        &&& v.committed
        &&& v.leader_id.term > 0
        &&& u.contains(v.leader_id.node_id)
        &&& v.leader_id.node_id != self.config.id
        &&& log_id_wf(u, seg.prev_log_id)
        &&& forall|i: int| #![trigger seg.entries@[i]] 0 <= i < seg.entries.len() ==> log_id_wf(u, Some(seg.entries@[i].log_id))
                && enc(u, seg.entries@[i].log_id.leader_id.term, seg.entries@[i].log_id.leader_id.node_id) <= enc(u, v.leader_id.term, v.leader_id.node_id)
                // [O8-3d] a membership entry is well formed (K1); the initialization entry's (index 0) is the initial configuration
                && (seg.entries@[i].payload is Membership ==> crate::ports::openraft::coupling::member::mem_wf(u, crate::ports::openraft::coupling::member::entry_mem(seg.entries@[i]))
                    && (seg.entries@[i].log_id.index == 0 ==> crate::ports::openraft::coupling::member::mem_view(u, crate::ports::openraft::coupling::member::entry_mem(seg.entries@[i])) == (self.state.gc().init_config, Set::<int>::empty())))
        // [K2] index 0 holds the one initialization entry; [B row 37] what the request says at or below this node's
        // commit is this node's log (the committed prefix is in every leader's log)
        &&& seg.prev_log_id matches Some(p) ==> self.state.ids_agree_at(p) && self.state.acc_agree_at(v, p) && self.state.cc_agree_at(v, p) && self.state.cc_prev_at(v, p)
        // the entries do not go below the prev's leader (the leader's log ascends; the B row orders the entries only)
        &&& seg.prev_log_id matches Some(p) ==> seg.entries.len() > 0 ==> enc(u, p.leader_id.term, p.leader_id.node_id) <= enc(u, seg.entries@[0].log_id.leader_id.term, seg.entries@[0].log_id.leader_id.node_id)
        &&& forall|i: int| #![trigger seg.entries@[i]] 0 <= i < seg.entries.len() ==> self.state.ids_agree_at(seg.entries@[i].log_id) && self.state.acc_agree_at(v, seg.entries@[i].log_id) && self.state.cc_agree_at(v, seg.entries@[i].log_id)
    }

    /// [O4-4] The vote of a request adopted (`update_vote` succeeded): `LStepDown` to its term when it rises; the same
    /// ballot changes nothing in the view (the node was already following it).
    #[verifier::rlimit(50)]   // [A20-7]
    pub(crate) fn ghost_ae_vote(&mut self, Ghost(pre): Ghost<Engine>, Ghost(v): Ghost<VoteOf>, Ghost(m): Ghost<LRaftMessage>)
        requires
            old(self).state.io_state.log_progress.flushed == pre.state.io_state.log_progress.flushed,   // [OCH-12] the flushed cursor stays since `pre`
            pre.inv(),
            v.committed, v.leader_id.term > 0,
            pre.state.universe().contains(v.leader_id.node_id),
            v.leader_id.node_id != pre.config.id,
            m is AppendEntries || m is Snapshot,   // [O4-5] an install's step down too
            crate::protocol::RaftOR::ghost_log::msg_term(m) == enc(pre.state.universe(), v.leader_id.term, v.leader_id.node_id),
            old(self).wf(),
            old(self).config.id == pre.config.id,
            old(self).state.gs == pre.state.gs,
            old(self).state.membership_state == pre.state.membership_state,   // [O8-3]
            old(self).state.snapshot_meta == pre.state.snapshot_meta, old(self).state.purge_upto == pre.state.purge_upto,   // [O4-5]
            out_frame(pre.output, old(self).output),
            // `update_vote`'s outcome
            crate::ports::openraft::shims::verus_glue::is_ge(crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(v.leader_id, v.committed, pre.state.vote.data.leader_id, pre.state.vote.data.committed)),
            old(self).state.vote.data == v,
            old(self).leader is None, old(self).candidate is None,
            old(self).state.log_ids == pre.state.log_ids,
            old(self).state.io_state.apply_progress == pre.state.io_state.apply_progress,
            old(self).state.io_state.log_progress.accepted == (if crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(v.leader_id, v.committed, pre.state.vote.data.leader_id, pre.state.vote.data.committed) == Some(core::cmp::Ordering::Greater) { Some(crate::ports::openraft::raft_state::IOId::of_vote_spec(v)) } else { pre.state.io_state.log_progress.accepted }),
            old(self).state.io_state.cluster_committed == pre.state.io_state.cluster_committed,
        ensures
            crate::ports::openraft::raft_state::RaftState::log_grows_in(&old(self).state, &self.state, set![(rank(pre.state.universe(), v.leader_id.node_id), m)]), // [O11] the log only grows; [A20-7] its receipt reads the message
            self.inv(),
            *self == (Engine { state: RaftState { gs: self.state.gs, ..old(self).state }, ..*old(self) }),
            pre.state.glog().is_prefix_of(self.state.glog()),
            recvs_of(self.state.glog()) == recvs_of(pre.state.glog()) + step_down_recv(pre.state.universe(), v, m, replay(pre.state.glog())),   // [O10-13, T7b] the step-down's receive, when the term rose
            replay(self.state.glog()).current_term == enc(pre.state.universe(), v.leader_id.term, v.leader_id.node_id),
            replay(self.state.glog()).role is Follower,
            self.state.gs.universe == pre.state.gs.universe,
            self.state.gs.c == pre.state.gs.c,   // [O8-4] the constants (the initial configuration is no longer a function of the universe)
            replay(self.state.glog()).log == replay(pre.state.glog()).log,
    {
        proof { reveal(crate::ports::openraft::shims::verus_glue::io_demoted); }   // [fix, F-O2] the demoted vote's accepted io names no log id
        let ghost u = pre.state.universe();
        let ghost c = pre.state.gc();
        let ghost s = replay(pre.state.glog());
        let ghost w = pre.state.vote.data.leader_id;
        let ghost r = v.leader_id;
        let ghost src = rank(u, r.node_id);
        let ghost t = enc(u, r.term, r.node_id);
        let ghost down = t > s.current_term;
        let ghost opener = Entry::Recv(src, m);
        let ghost down_sets = sets_step_down(t);
        let ghost no_sends = Seq::<(int, LRaftMessage)>::empty();
        let ghost label = ActionLabel::StepDown { new_term: t };
        let ghost old_self = *self;
        proof {
            reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf);
            lemma_sets_step_down(s, t);
            lemma_apply_sets_empty(s);
            crate::ports::openraft::shims::verus_glue::lemma_ref_vote_ge_leader(r, v.committed, w, pre.state.vote.data.committed);
            crate::ports::openraft::shims::verus_glue::lemma_ref_vote_order(r, v.committed, w, pre.state.vote.data.committed);
            lemma_enc_order(u, w.term, w.node_id, r.term, r.node_id);
            lemma_enc_order(u, r.term, r.node_id, w.term, w.node_id);
            assert(s == pre.alpha());
            assert(t >= s.current_term);
            if !down {
                // the same ballot: the node already followed it (a leader's or a candidate's ballot names this node)
                assert(t == s.current_term);
                assert(r == w);
                assert(pre.leader is None && pre.candidate is None);
            }
            if down {
                assert(segment_ok(s, c, opener, down_sets, no_sends, label));
            }
        }
        proof { crate::ports::openraft::raft_state::RaftState::lemma_vote_moved(pre.state, self.state); }   // [O12-2] the log invariant at the vote `update_vote` left; a strictly greater vote leaves the state raised
        self.state.record_segment_if(Ghost(down), Ghost(opener), Ghost(down_sets), Ghost(no_sends), Ghost(label), Ghost(None));
        proof { let ghost xs = set![(src, m)]; crate::ports::openraft::coupling::grows::lemma_opener_reads_sub(down, opener, xs); crate::ports::openraft::coupling::grows::lemma_log_grows_in_widen(old_self.state, self.state, crate::ports::openraft::coupling::segment::opener_reads(down, opener), xs); }   // [A20-7]
        proof {   // [O10-13, T7b] the receives: the step-down's, when it was recorded
            if down { lemma_recvs_of_segment(pre.state.glog(), opener, down_sets, no_sends, label); assert(recvs_of(pre.state.glog()).push(m) =~= recvs_of(pre.state.glog()) + seq![m]); }
            else { assert(recvs_of(pre.state.glog()) + Seq::<LRaftMessage>::empty() =~= recvs_of(pre.state.glog())); }
        }
        let ghost s1 = self.state;   // [O10-13]
        let ghost g0 = self.state.gs;
        proof {
            assert(self.state.gs.tl == s1.gs.tl);   // [A20-7] the growth, stated: the recording, then ghost fields only
            assert(crate::ports::openraft::raft_state::RaftState::log_grows_in(&old_self.state, &s1, set![(src, m)]));
            assert(crate::ports::openraft::raft_state::RaftState::log_grows_in(&old_self.state, &self.state, set![(src, m)]));
            Engine::lemma_wf_ghost_only(&old_self, self);
            RaftState::lemma_tick_grows(old_self.state, s1); RaftState::lemma_moved_same(pre.state, old_self.state); RaftState::lemma_moved_same(s1, self.state);   // [O10-13] the reply binding's transport
            RaftState::lemma_moved_trans(pre.state, old_self.state, s1); RaftState::lemma_moved_trans(pre.state, s1, self.state);
            Engine::lemma_resp_ok_kept(pre, *self);
            RaftState::lemma_mem_keep(pre.state, self.state, pre.state.gview(), self.state.gview());   // [O8-3]
            let a = self.alpha();
            let rp = replay(self.state.glog());
            if down {
                assert(rp == step_down_post(s, t));
            } else {
                assert(rp == s);
            }
            assert(a.current_term == rp.current_term);
            assert(a.role == rp.role);
            assert(a.has_voted == rp.has_voted);
            assert(a.voted_for == rp.voted_for);
            assert(a.log == rp.log);
            assert(a.commit_index == rp.commit_index);
            assert(a.votes_granted == rp.votes_granted);
            assert(a.match_index == rp.match_index);
            assert(a.next_index == rp.next_index);
            assert(a.pending_reads == rp.pending_reads);
            assert(a.served_ctxs == rp.served_ctxs);
            assert(a.config == rp.config);
            assert(a.outgoing == rp.outgoing);
            assert(a.conf_index == rp.conf_index);
            assert(a.conf_committed == rp.conf_committed);   // [S9 §4f]
            assert(a.accepted == rp.accepted);
            assert(a.durable_len == rp.durable_len);
            assert(a.sent_len == rp.sent_len);
            assert(self.alpha() == replay(self.state.glog()));
            Engine::lemma_wire_ok_frame(pre, *self);
            if !down { crate::ports::openraft::coupling::sends::lemma_sends_frame(pre.state.glog(), self.state.glog(), c); }
            // the accepted io: reset with a greater vote (to nothing at the new vote), else kept
            let st = self.state;
            assert(st.log_ids == pre.state.log_ids);
            if crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(r, v.committed, w, pre.state.vote.data.committed) == Some(core::cmp::Ordering::Greater) {
                if !down {
                    // the same ballot, now committed: nothing was accepted at the uncommitted one
                    assert(!pre.state.vote.data.committed);
                    assert(replay(pre.state.glog()).accepted == 0);
                }
            } else {
                assert(v == pre.state.vote.data);
                if let Some(io) = st.io_state.log_progress.accepted {
                    if let Some(a) = io.last_log_id_spec() {
                        assert(pre.state.lid_in(a));
                    }
                }
            }
            assert(st.acc_ok(st.gview()));
        }
    }
}


/// A refusal's reply.
pub open spec fn reject_resp(s: LState, c: LConstants) -> LRaftMessage {
    LRaftMessage::AppendResponse { term: s.current_term, success: false, match_index: 0, follower: c.my_id, read_ctx: 0 }
}

pub open spec fn reject_label(m: LRaftMessage) -> ActionLabel {
    ActionLabel::RejectAppendEntries {
        ae_term: m->AppendEntries_term, ae_prev_index: m->AppendEntries_prev_index, ae_prev_term: m->AppendEntries_prev_term,
        ae_has_entry: m->AppendEntries_has_entry, ae_read_ctx: m->AppendEntries_read_ctx, reply_ctx: 0,
    }
}

/// A refusal's writes: the cut at `n` (S3), and [O8-3d] the configuration it reverts to (S9), or none.
pub open spec fn cut_sets(c: LConstants, s: LState, cut: Option<int>) -> Seq<(LogField, LogValue)> {
    match cut {
        Some(n) => seq![(LogField::RaftLog, LogValue::VLog(s.log.take(n))), (LogField::DurableLen, LogValue::VInt(durable_after_cut(s, n))),
            (LogField::Config, LogValue::VIntSet(conf_after_cut(c, s, n).0)), (LogField::Outgoing, LogValue::VIntSet(conf_after_cut(c, s, n).1)),
            (LogField::ConfIndex, LogValue::VInt(conf_after_cut(c, s, n).2)),
            (LogField::ConfCommitted, LogValue::VInt(conf_committed_after_cut(c, s, n)))],   // [S9 §4f]
        None => Seq::<(LogField, LogValue)>::empty(),
    }
}

pub open spec fn reject_post(c: LConstants, s: LState, cut: Option<int>) -> LState {
    match cut {
        Some(n) => LState { log: s.log.take(n), durable_len: durable_after_cut(s, n),
            config: conf_after_cut(c, s, n).0, outgoing: conf_after_cut(c, s, n).1, conf_index: conf_after_cut(c, s, n).2,
            conf_committed: conf_committed_after_cut(c, s, n), ..s },   // [S9 §4f]
        None => s,
    }
}

pub proof fn lemma_cut_sets(c: LConstants, s: LState, cut: Option<int>)
    ensures apply_sets(s, cut_sets(c, s, cut)) == reject_post(c, s, cut),
{
    lemma_apply_sets_empty(s);
    if let Some(n) = cut {
        let q = cut_sets(c, s, cut);
        assert(q.take(6) =~= q);
        crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 0);
        crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 1);
        crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 2);
        crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 3);
        crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 4);
        crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 5);
        crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 6);
    }
}

impl RaftState {
    /// [O4-4] A refusal of the component `m` from `src`, with S3's cut at `n` if `cut` is `Some(n)`:
    /// `LRejectAppendEntries` (the caller shows its guard).
    pub fn ghost_reject(&mut self, Ghost(src): Ghost<int>, Ghost(m): Ghost<LRaftMessage>, Ghost(cut): Ghost<Option<int>>)
        requires
            old(self).log_ok(),
            fully_closed(old(self).glog()),
            m is AppendEntries,
            LRejectAppendEntries(replay(old(self).glog()), reject_post(old(self).gc(), replay(old(self).glog()), cut), old(self).gc(),
                m->AppendEntries_term, m->AppendEntries_prev_index, m->AppendEntries_prev_term, m->AppendEntries_has_entry,
                m->AppendEntries_read_ctx, 0, seq![reject_resp(replay(old(self).glog()), old(self).gc())]),
        ensures
            crate::ports::openraft::raft_state::RaftState::log_grows_in(old(self), self, set![(src, m)]), // [O11] the log only grows; [A20-7] its receipt reads the message
            self.log_ok(),
            fully_closed(self.glog()),
            old(self).glog().is_prefix_of(self.glog()),
            replay(self.glog()) == reject_post(old(self).gc(), replay(old(self).glog()), cut),
            recvs_of(self.glog()) == recvs_of(old(self).glog()).push(m),   // [O10-13, T7b] the one receive
            crate::ports::openraft::coupling::gstate::recorded(self.glog(), reject_resp(replay(old(self).glog()), old(self).gc())),   // [O10-10] the reply
            crate::ports::openraft::coupling::sends::sent_from(self.glog(), old(self).glog().len() as int, src, reject_resp(replay(old(self).glog()), old(self).gc())),   // [A20-7] ... to the sender
            crate::ports::openraft::coupling::tickets::raw_recorded(self.gs.tl@@, reject_resp(replay(old(self).glog()), old(self).gc())),   // [O10-13] the refusal leaves at the step: in the raw history
            RaftState::raw_grows(old(self), self), RaftState::bounds_kept(old(self), self),
            *self == (RaftState { gs: GhostState {
                tl: self.gs.tl,
                ..old(self).gs }, ..*old(self) }),
    {
        let ghost s = replay(self.glog());
        let ghost c = self.gc();
        let ghost sets = cut_sets(c, s, cut);
        let ghost sends = seq![(src, reject_resp(s, c))];
        let ghost label = reject_label(m);
        proof {
            lemma_cut_sets(c, s, cut);
            crate::ports::openraft::coupling::vote::lemma_send_one((src, reject_resp(s, c)));
            assert(segment_ok(s, c, Entry::Recv(src, m), sets, sends, label));
        }
        let ghost l0 = old(self).glog();   // [O10-13, T7b]
        self.record_segment_if(Ghost(true), Ghost(Entry::Recv(src, m)), Ghost(sets), Ghost(sends), Ghost(label), Ghost(None));
        proof { let ghost xs = set![(src, m)]; crate::ports::openraft::coupling::grows::lemma_opener_reads_sub(true, Entry::Recv(src, m), xs); crate::ports::openraft::coupling::grows::lemma_log_grows_in_widen(*old(self), *self, crate::ports::openraft::coupling::segment::opener_reads(true, Entry::Recv(src, m)), xs); }   // [A20-7]
        proof { assert(sends[0] == (src, reject_resp(s, c))); reveal(RaftState::sends_bound); reveal(RaftState::tick_post); }   // [O10-10, O10-13]
        proof { lemma_recvs_of_segment(l0, Entry::Recv(src, m), sets, sends, label); }   // [O10-13, T7b]
        let ghost g0 = self.gs;
    }
}


impl Engine {
    /// [O4-4] A request whose vote is lower than this node's (`update_vote` refused it): `LRejectAppendEntries` on its
    /// first component, the term being lower. Nothing else changes.
    pub(crate) fn ghost_ae_low_vote(&mut self, Ghost(pre): Ghost<Engine>, Ghost(v): Ghost<VoteOf>, Ghost(seg): Ghost<LogSegment>)
        requires
            pre.inv(),
            pre.ae_req_ok(v, seg),
            *old(self) == (Engine { output: old(self).output, ..pre }),
            out_frame(pre.output, old(self).output),
            !crate::ports::openraft::shims::verus_glue::is_ge(crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(v.leader_id, v.committed, pre.state.vote.data.leader_id, pre.state.vote.data.committed)),
        ensures
            crate::ports::openraft::raft_state::RaftState::log_grows_in(&old(self).state, &self.state, set![(rank(pre.state.universe(), v.leader_id.node_id), first_comp(pre.state.universe(), v, seg))]), // [O11] the log only grows; [A20-7] the refusal reads the request's first component
            self.inv(),
            self.state.gs.universe == old(self).state.gs.universe,   // [O4-4 (d)]
            *self == (Engine { state: RaftState { gs: self.state.gs, ..old(self).state }, ..*old(self) }),
            crate::ports::openraft::coupling::gstate::recorded(self.state.glog(), reject_resp(pre.alpha(), pre.state.gc())),   // [O10-10] the reply
            crate::ports::openraft::coupling::sends::sent_from(self.state.glog(), old(self).state.glog().len() as int, rank(pre.state.universe(), v.leader_id.node_id), reject_resp(pre.alpha(), pre.state.gc())),   // [A20-7] ... to the request's leader
            recvs_of(self.state.glog()) == recvs_of(pre.state.glog()).push(first_comp(pre.state.universe(), v, seg)),   // [O10-13, T7b] the one receive
            crate::ports::openraft::coupling::tickets::raw_recorded(self.state.gs.tl@@, reject_resp(pre.alpha(), pre.state.gc())),   // [O10-13] in the raw history
    {
        let ghost u = pre.state.universe();
        let ghost c = pre.state.gc();
        let ghost s = replay(pre.state.glog());
        let ghost w = pre.state.vote.data.leader_id;
        let ghost r = v.leader_id;
        let ghost m = first_comp(u, v, seg);
        proof {
            reveal(Engine::wf);
            broadcast use vstd::laws_cmp::group_laws_cmp;
            crate::ports::openraft::shims::verus_glue::lemma_ref_vote_order(r, v.committed, w, pre.state.vote.data.committed);
            crate::ports::openraft::shims::verus_glue::lemma_ref_vote_ge_leader(w, pre.state.vote.data.committed, r, v.committed);
            lemma_enc_order(u, r.term, r.node_id, w.term, w.node_id);
            assert(s == pre.alpha());
            assert(m->AppendEntries_term < s.current_term);
            assert(LRejectAppendEntries(s, reject_post(c, s, None), c, m->AppendEntries_term, m->AppendEntries_prev_index, m->AppendEntries_prev_term,
                m->AppendEntries_has_entry, m->AppendEntries_read_ctx, 0, seq![reject_resp(s, c)]));
        }
        let ghost old_self = *self;
        self.state.ghost_reject(Ghost(rank(u, r.node_id)), Ghost(m), Ghost(None));
        proof {
            Engine::lemma_wf_ghost_only(&old_self, self);
            assert(self.alpha() == replay(self.state.glog()));
            Engine::lemma_wire_ok_frame(pre, *self);
            RaftState::lemma_moved_same(pre.state, old_self.state); RaftState::lemma_moved_trans(pre.state, old_self.state, self.state);   // [O10-13]
            Engine::lemma_resp_ok_kept(pre, *self);
            crate::ports::openraft::coupling::sends::lemma_sends_frame(pre.state.glog(), self.state.glog(), c);
        }
    }
}


impl RaftState {
    /// [O4-4] A log id of a request agrees with this node's log where this node knows it must: at index 0 (if it holds
    /// one) and at or below the commit index.
    pub open spec fn ids_agree_at(&self, x: LogIdOf) -> bool {
        &&& (x.index == 0 && self.log_ids.at_view(0) is Some) ==> self.log_ids.at_view(0) == Some(x)
        &&& (x.index >= 1 && (x.index as int) <= self.commit_view()) ==> self.id_here(x)
    }

    /// [O4-4] A log id at index 1 or above is this log's: the shadow log's term at its index is its leader's, and the
    /// log ids name it where they hold the index (below the purged id the shadow log alone keeps it).
    pub open spec fn id_here(&self, x: LogIdOf) -> bool {
        &&& (x.index as int) <= replay(self.glog()).log.len()
        &&& replay(self.glog()).log[x.index - 1].term == enc(self.universe(), x.leader_id.term, x.leader_id.node_id)
        &&& self.log_ids.holds_index(x.index as int) ==> self.log_ids.at_view(x.index as int) == Some(x)
    }

    /// [O4-4 (d)] The cluster commit's vote is at most `v`.
    pub open spec fn cc_at_most(&self, v: VoteOf) -> bool {
        match self.io_state.cluster_committed.value {
            Some(c) => crate::ports::openraft::shims::verus_glue::is_le(crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(c.committed_vote.leader_id, true, v.leader_id, v.committed)),
            None => true,
        }
    }

    /// [O4-4 (d), B row 40] A log id of a request at a vote at least the cluster commit's lies in one log with the
    /// cluster commit's log id (a committed id is in every later leader's log, which ascends).
    #[verifier::opaque]
    pub open spec fn cc_agree_at(&self, v: VoteOf, x: LogIdOf) -> bool {
        match self.cc_lid() {
            Some(c) => self.cc_at_most(v) ==> {
                &&& x.index == c.index ==> x == c
                &&& x.index < c.index ==> enc(self.universe(), x.leader_id.term, x.leader_id.node_id) <= enc(self.universe(), c.leader_id.term, c.leader_id.node_id)
                &&& x.index > c.index ==> enc(self.universe(), x.leader_id.term, x.leader_id.node_id) >= enc(self.universe(), c.leader_id.term, c.leader_id.node_id)
            },
            None => true,
        }
    }

    /// [O4-4 (d), B row 40] Where this node holds the prev of a request at a vote at least the cluster commit's, this
    /// log holds the cluster commit's log id at or below it (log matching: the logs agree below a common id).
    #[verifier::opaque]
    pub open spec fn cc_prev_at(&self, v: VoteOf, p: LogIdOf) -> bool {
        match self.cc_lid() {
            Some(c) => (self.cc_at_most(v) && present_at(*self, p) && 1 <= c.index && c.index <= p.index) ==> self.id_here(c),
            None => true,
        }
    }

    /// [O4-4] The accepted log id at the committed vote `v`: the accepted io's log id when the io is `v`'s.
    pub open spec fn acc_at(&self, v: VoteOf) -> Option<LogIdOf> {
        match self.io_state.log_progress.accepted {
            Some(io) => if v.committed && io.io_vote_parts() == (v.leader_id, true) { io.last_log_id_spec() } else { None },
            None => None,
        }
    }

    /// [O4-4, B row 38] A log id of a request at the vote of this node's accepted io: this log's at or below the
    /// accepted log id (the accepted prefix agrees with the leader's log, S6), of a leader at least the accepted
    /// one's above it (the leader's log ascends).
    pub open spec fn acc_agree_at(&self, v: VoteOf, x: LogIdOf) -> bool {
        self.acc_at(v) matches Some(a) ==> {
            &&& (x.index >= 1 && x.index <= a.index) ==> self.id_here(x)
            &&& x.index > a.index ==> enc(self.universe(), x.leader_id.term, x.leader_id.node_id) >= enc(self.universe(), a.leader_id.term, a.leader_id.node_id)
        }
    }
}

/// [O4-4] What `ghost_ae_conflict` assumes of the request, the state before it (`mid`) and the state after the
/// code's cut (`e`): the log ids cut at the prev, the membership reverted where its entry was cut (O8-3d), the rest
/// unchanged.
pub(crate) open spec fn conflict_req(mid: Engine, v: VoteOf, seg: LogSegment, e: Engine) -> bool {
    &&& mid.inv()
    &&& mid.ae_req_ok(v, seg)
    &&& mid.state.vote.data == v && mid.leader is None && mid.candidate is None
    &&& mid.pre_candidate is None   // [contract audit, B row 24] the accepted vote closed the Pre-Vote round
    &&& mid.state.has_room()
    &&& seg.prev_log_id is Some
    &&& ({
        let p = seg.prev_log_id.unwrap();
        &&& p.index as int > mid.state.commit_view() || (p.index == 0 && mid.state.io_state.apply_progress.accepted is None)
        &&& mid.state.log_ids.at_view(p.index as int) != Some(p)
        &&& e.state.log_ids.purged == mid.state.log_ids.purged
        &&& forall|j: int| #![trigger e.state.log_ids.at_view(j)] j < p.index ==> e.state.log_ids.at_view(j) == mid.state.log_ids.at_view(j)
        &&& forall|j: int| #![trigger e.state.log_ids.at_view(j)] j >= p.index ==> e.state.log_ids.at_view(j) is None
        &&& (p.index >= 1 && p.index as int <= mid.state.log_ids.last_index_view()) ==> e.state.log_ids.last_index_view() == p.index - 1
        &&& mid.state.log_ids.at_view(p.index as int) is None ==> e.state.log_ids == mid.state.log_ids
    })
    &&& e.state.wf()
    &&& e.state.vote == mid.state.vote
    &&& e.state.io_state == mid.state.io_state
    &&& e.state.gs == mid.state.gs
    // [O8-3d] the cut at the prev reverts a cut-away effective membership (`truncate`); the committed one lies
    // below the prev (`ensure_log_consecutive`'s B row, S4)
    &&& e.state.membership_state == (if mid.state.log_ids.at_view(seg.prev_log_id.unwrap().index as int) is Some {
        crate::ports::openraft::coupling::member::mem_cut(mid.state.membership_state, seg.prev_log_id.unwrap().index as int) } else { mid.state.membership_state })
    &&& seg.prev_log_id.unwrap().index as int >= <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&(*mid.state.membership_state.committed).log_id)
    &&& e.state.snapshot_meta == mid.state.snapshot_meta && e.state.purge_upto == mid.state.purge_upto   // [O4-5]
    &&& e.config == mid.config && e.leader == mid.leader && e.candidate == mid.candidate
    &&& e.pre_candidate == mid.pre_candidate
    &&& out_frame(mid.output, e.output)
}

impl Engine {
    /// [O4-4] A request whose prev conflicts (`ensure_log_consecutive` refused it after cutting the log at the prev):
    /// `LRejectAppendEntries` on its first component, with S3's cut when there was an entry at the prev's index.
    pub(crate) fn ghost_ae_conflict(&mut self, Ghost(mid): Ghost<Engine>, Ghost(v): Ghost<VoteOf>, Ghost(seg): Ghost<LogSegment>)
        requires
            conflict_req(mid, v, seg, *old(self)),
        ensures
            crate::ports::openraft::raft_state::RaftState::log_grows_in(&old(self).state, &self.state, set![(rank(mid.state.universe(), v.leader_id.node_id), first_comp(mid.state.universe(), v, seg))]), // [O11] the log only grows; [A20-7] the refusal reads the request's first component
            self.inv(),
            self.state.gs.universe == old(self).state.gs.universe,   // [O4-4 (d)]
            *self == (Engine { state: RaftState { gs: self.state.gs, ..old(self).state }, ..*old(self) }),
            crate::ports::openraft::coupling::gstate::recorded(self.state.glog(), reject_resp(mid.alpha(), mid.state.gc())),   // [O10-10] the reply
            crate::ports::openraft::coupling::sends::sent_from(self.state.glog(), old(self).state.glog().len() as int, rank(mid.state.universe(), v.leader_id.node_id), reject_resp(mid.alpha(), mid.state.gc())),   // [A20-7] ... to the request's leader
            recvs_of(self.state.glog()) == recvs_of(mid.state.glog()).push(first_comp(mid.state.universe(), v, seg)),   // [O10-13, T7b] the one receive
            crate::ports::openraft::coupling::tickets::raw_recorded(self.state.gs.tl@@, reject_resp(mid.alpha(), mid.state.gc())),   // [O10-13] in the raw history
    {
        let ghost u = mid.state.universe();
        let ghost c = mid.state.gc();
        let ghost s = replay(mid.state.glog());
        let ghost p = seg.prev_log_id.unwrap();
        let ghost pi = p.index as int;
        let ghost m = first_comp(u, v, seg);
        let ghost pre_ids = mid.state.log_ids;
        let ghost cut: Option<int> = if pre_ids.at_view(pi) is Some { Some(pi - 1) } else { None };
        proof {
            reveal(Engine::wf); reveal(crate::ports::openraft::raft_state::RaftState::wf); reveal(crate::ports::openraft::engine::LogIdList::wf);
            assert(s == mid.alpha());
            assert(s.role is Follower && s.current_term == enc(u, v.leader_id.term, v.leader_id.node_id));
            lemma_at_view_beyond(pre_ids);
            if pi >= 1 {
                lemma_at_view_holds(pre_ids, pi);
                if let Some(l) = pre_ids.at_view(pi) {
                    // another log id at the prev's index: another leader, so another spec term
                    assert(l.index == p.index && l != p);
                    assert(l.leader_id != p.leader_id);
                    assert(s.log[pi - 1].term == enc(u, l.leader_id.term, l.leader_id.node_id));
                    lemma_enc_order(u, l.leader_id.term, l.leader_id.node_id, p.leader_id.term, p.leader_id.node_id);
                    lemma_enc_order(u, p.leader_id.term, p.leader_id.node_id, l.leader_id.term, l.leader_id.node_id);
                    assert(s.log[pi - 1].term != m->AppendEntries_prev_term);
                } else {
                    assert(pi > s.log.len());
                }
            }
            assert(LRejectAppendEntries(s, reject_post(c, s, cut), c, m->AppendEntries_term, m->AppendEntries_prev_index, m->AppendEntries_prev_term,
                m->AppendEntries_has_entry, m->AppendEntries_read_ctx, 0, seq![reject_resp(s, c)]));
        }
        let ghost old_self = *self;
        self.state.ghost_reject(Ghost(rank(u, v.leader_id.node_id)), Ghost(m), Ghost(cut));
        proof { Engine::lemma_conflict_post(mid, v, seg, old_self, *self); }
    }

    /// [O4-4] After the refusal's record, the log clauses: the shadow log is the log ids' prefix below the cut, the
    /// last id and the committed id stay well formed and held.
    #[verifier::spinoff_prover]
    pub(crate) proof fn lemma_conflict_ids(mid: Engine, v: VoteOf, seg: LogSegment, e: Engine, post: Engine)
        requires
            conflict_req(mid, v, seg, e),
            ({
                let s = replay(mid.state.glog());
                let c = mid.state.gc();
                let pi = seg.prev_log_id.unwrap().index as int;
                let cut: Option<int> = if mid.state.log_ids.at_view(pi) is Some { Some(pi - 1) } else { None };
                &&& post.state.log_ok()
                &&& fully_closed(post.state.glog())
                &&& e.state.glog().is_prefix_of(post.state.glog())
                &&& replay(post.state.glog()) == reject_post(c, s, cut)
                &&& post == (Engine { state: RaftState { gs: GhostState {
                        tl: post.state.gs.tl,
                        ..e.state.gs }, ..e.state }, ..e })
            }),
        ensures
            post.state.log_ids_agree(post.state.gview()), post.state.gate_log(post.state.gview()), post.state.log_mono(post.state.gview()), post.state.commit_in(), post.state.snap_in(),
            post.wire_ok(),
    {
        let u = mid.state.universe();
        let c = mid.state.gc();
        let s = replay(mid.state.glog());
        let p = seg.prev_log_id.unwrap();
        let pi = p.index as int;
        let pre_ids = mid.state.log_ids;
        let cut: Option<int> = if pre_ids.at_view(pi) is Some { Some(pi - 1) } else { None };
        {
            reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf);
            reveal(crate::ports::openraft::raft_state::RaftState::wf); reveal(crate::ports::openraft::engine::LogIdList::wf);
            let st = post.state;
            let g2 = replay(st.glog()).log;
            let ids = st.log_ids;
            lemma_at_view_beyond(ids);
            lemma_at_view_last(ids);
            lemma_at_view_last(pre_ids);
            // the shadow log is the log ids' prefix below the cut
            if cut is Some {
                assert(pi >= 1) by { if pi == 0 { assert(pre_ids.at_view(0) is Some); } }
                assert(pi <= pre_ids.last_index_view());
                assert(g2.len() == pi - 1);
            }
            assert(g2.len() == ids.last_index_view());
            assert forall|q: int| #![trigger g2[q]] 0 <= q < g2.len() && ids.holds_index(q + 1) implies
                g2[q].term == enc(u, ids.leader_at(q + 1).term, ids.leader_at(q + 1).node_id)
                && u.contains(ids.leader_at(q + 1).node_id) && ids.leader_at(q + 1).term > 0 by {
                lemma_at_view_holds(ids, q + 1);
                lemma_at_view_holds(pre_ids, q + 1);
                assert(q + 1 < pi);
                assert(g2[q] == replay(mid.state.glog()).log[q]);
            }
            Engine::lemma_wire_ok_frame(mid, post);
            if cut is Some {
                // the new last id is the old one at `pi - 1`: well formed (a held entry's, or the initialization entry's)
                let q = pi - 1;
                assert(ids.at_view(q) == pre_ids.at_view(q));
                if q >= 1 {
                    lemma_at_view_holds(pre_ids, q);
                    assert(pre_ids.holds_index(q));
                    assert(replay(mid.state.glog()).log[q - 1].term == enc(u, pre_ids.leader_at(q).term, pre_ids.leader_at(q).node_id));
                }
                assert(ids.at_view(0) == pre_ids.at_view(0));
                // the committed id lies below the cut
                if let Some(cm) = st.io_state.apply_progress.accepted {
                    assert(mid.state.lid_in(cm));
                    assert((cm.index as int) < pi);
                    assert(ids.at_view(cm.index as int) == pre_ids.at_view(cm.index as int));
                    if cm.index >= 1 {
                        lemma_at_view_holds(ids, cm.index as int);
                        lemma_at_view_holds(pre_ids, cm.index as int);
                    }
                }
            }
            assert(post.state.gate_log(post.state.gview()));
            assert(post.state.log_ids_agree(post.state.gview()));
            assert(post.state.log_mono(post.state.gview()));
            assert(post.state.commit_in());
            assert(post.state.snap_in());
        }
    }

    /// [O4-4] After the refusal's record the invariant holds: the shadow log is the log ids' prefix below the cut,
    /// the committed id lies below it, the membership is the cut's (O8-3d).
    #[verifier::spinoff_prover]
    #[verifier::rlimit(20)] // [F9] tipped past the default when the spec's `LReadReq` gained its tag (an encoding change only)
    pub(crate) proof fn lemma_conflict_post(mid: Engine, v: VoteOf, seg: LogSegment, e: Engine, post: Engine)
        requires
            conflict_req(mid, v, seg, e),
            ({
                let s = replay(mid.state.glog());
                let c = mid.state.gc();
                let pi = seg.prev_log_id.unwrap().index as int;
                let cut: Option<int> = if mid.state.log_ids.at_view(pi) is Some { Some(pi - 1) } else { None };
                &&& post.state.log_ok()
                &&& fully_closed(post.state.glog())
                &&& e.state.glog().is_prefix_of(post.state.glog())
                &&& replay(post.state.glog()) == reject_post(c, s, cut)
                &&& post == (Engine { state: RaftState { gs: GhostState {
                        tl: post.state.gs.tl,
                        ..e.state.gs }, ..e.state }, ..e })
            }),
            RaftState::raw_grows(&e.state, &post.state), RaftState::bounds_kept(&e.state, &post.state),   // [O10-13] the reply binding's transport
        ensures post.inv(), post.state.gs.universe == e.state.gs.universe,
    {
        let u = mid.state.universe();
        let c = mid.state.gc();
        let s = replay(mid.state.glog());
        let p = seg.prev_log_id.unwrap();
        let pi = p.index as int;
        let pre_ids = mid.state.log_ids;
        let cut: Option<int> = if pre_ids.at_view(pi) is Some { Some(pi - 1) } else { None };
        RaftState::lemma_moved_same(mid.state, e.state); RaftState::lemma_moved_trans(mid.state, e.state, post.state);   // [O10-13]
        Engine::lemma_resp_ok_kept(mid, post);
        {
            reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf);
            reveal(crate::ports::openraft::raft_state::RaftState::wf); reveal(crate::ports::openraft::engine::LogIdList::wf);
            let st = post.state;
            let g2 = replay(st.glog()).log;
            let ids = st.log_ids;
            Engine::lemma_conflict_ids(mid, v, seg, e, post);
            if cut is Some { RaftState::lemma_cut_mem(mid.state, post.state, s, pi - 1, mid.state.gview(), post.state.gview()); }   // [O8-3d] the configuration the cut leaves
            else { RaftState::lemma_mem_keep(mid.state, post.state, mid.state.gview(), post.state.gview()); }
            // [S9 §4f] the cut keeps the known-committed entry: the committed membership entry lies below the prev
            assert(post.state.com_index() == mid.state.com_index());
            assert(reject_post(c, s, cut).conf_committed == mid.state.com_index()) by {
                if let Some(n) = cut { assert(mid.state.com_index() <= n); }
            }
            assert(post.alpha() == replay(post.state.glog()));
            assert(post.state.commit_in());
            Engine::lemma_conflict_acc(mid, post.state, v, seg);
        }
    }

    /// [O4-4] A refusal at a conflicting prev keeps the accepted io a log id of the log: the cut lies above it (B row
    /// 38: at or below the accepted log id the prev would be this log's).
    #[verifier::spinoff_prover]
    pub(crate) proof fn lemma_conflict_acc(mid: Engine, post: RaftState, v: VoteOf, seg: LogSegment)
        requires
            mid.inv(),
            mid.ae_req_ok(v, seg),
            mid.state.vote.data == v,
            seg.prev_log_id is Some,
            ({
                let p = seg.prev_log_id.unwrap();
                let pi = p.index as int;
                let cut: Option<int> = if mid.state.log_ids.at_view(pi) is Some { Some(pi - 1) } else { None };
                &&& pi > mid.state.commit_view() || (p.index == 0 && mid.state.io_state.apply_progress.accepted is None)
                &&& mid.state.log_ids.at_view(pi) != Some(p)
                &&& post.log_ids.purged == mid.state.log_ids.purged
                &&& forall|j: int| #![trigger post.log_ids.at_view(j)] j < pi ==> post.log_ids.at_view(j) == mid.state.log_ids.at_view(j)
                &&& (pi >= 1 && pi <= mid.state.log_ids.last_index_view()) ==> post.log_ids.last_index_view() == pi - 1
                &&& mid.state.log_ids.at_view(pi) is None ==> post.log_ids == mid.state.log_ids
                &&& replay(post.glog()).log == (match cut { Some(n) => replay(mid.state.glog()).log.take(n), None => replay(mid.state.glog()).log })
            }),
            post.log_ids.wf(),
            post.io_state == mid.state.io_state,
            post.vote == mid.state.vote,
            replay(post.glog()).accepted == replay(mid.state.glog()).accepted,
            post.gs.universe == mid.state.gs.universe,
        ensures
            post.acc_ok(post.gview()),
    {
        reveal(crate::ports::openraft::shims::verus_glue::io_demoted);   // [fix, F-O2] the demoted vote's accepted io names no log id
        reveal(Engine::wf); reveal(crate::ports::openraft::raft_state::RaftState::wf); reveal(crate::ports::openraft::engine::LogIdList::wf);
        let st = mid.state;
        let p = seg.prev_log_id.unwrap();
        let pi = p.index as int;
        lemma_at_view_beyond(st.log_ids);
        lemma_at_view_beyond(post.log_ids);
        if let Some(io) = st.io_state.log_progress.accepted {
            if let Some(a) = io.last_log_id_spec() {
                assert(st.acc_at(v) == Some(a));
                assert(st.acc_agree_at(v, p));
                if pi >= 1 && pi <= a.index {
                    // the prev would be this log's: held (above the purged id, which lies within the commit), so named
                    assert(st.id_here(p));
                    if let Some(pp) = st.log_ids.purged { assert(pp.index as int <= st.commit_view()); }
                    assert(st.lid_in(a));
                    assert(st.log_ids.holds_index(pi));
                    assert(false);
                }
                if st.log_ids.at_view(pi) is Some && pi >= 1 {
                    assert(a.index < pi);
                    assert(a.index as int <= post.log_ids.last_index_view()) by {
                        lemma_at_view_holds(st.log_ids, pi);
                    }
                    if post.log_ids.holds_index(a.index as int) {
                        lemma_at_view_holds(post.log_ids, a.index as int);
                        lemma_at_view_holds(st.log_ids, a.index as int);
                    }
                } else if st.log_ids.at_view(pi) is Some {
                    assert(pi == 0);
                    assert(st.ids_agree_at(p));
                    assert(false);
                }
                assert(post.lid_in(a));
            }
        }
    }
}


/// [O4-4] `has_log_id`'s answer for a request's id: below the commit, or the id at its index.
pub open spec fn present_at(st: RaftState, x: LogIdOf) -> bool {
    (x.index as int) < <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&st.io_state.apply_progress.accepted) as int
        || st.log_ids.at_view(x.index as int) == Some(x)
}

/// [O4-4] The last log id an accept names: the greater of the prev and the last entry's (`std::cmp::max`).
pub open spec fn acc_last(prev: Option<LogIdOf>, es: Seq<EntryT>) -> Option<LogIdOf> {
    let l = if es.len() > 0 { Some(es[es.len() - 1].log_id) } else { None };
    if <Option<LogIdOf> as vstd::std_specs::cmp::OrdSpec>::cmp_spec(&prev, &l) == core::cmp::Ordering::Greater { prev } else { l }
}

/// [O4-4] The accepted io after an accept: the greater of the current one and the accept's.
pub open spec fn acc_io_after(old_acc: Option<crate::ports::openraft::raft_state::IOId>, vote: crate::ports::openraft::type_config::alias::CommittedVoteOf, prev: Option<LogIdOf>, es: Seq<EntryT>) -> Option<crate::ports::openraft::raft_state::IOId> {
    let n = crate::ports::openraft::raft_state::IOId::Log(crate::ports::openraft::raft_state::io_state::log_io_id::LogIOId { committed_vote: vote, log_id: acc_last(prev, es) });
    if <Option<crate::ports::openraft::raft_state::IOId> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some(n), &old_acc) == Some(core::cmp::Ordering::Greater) { Some(n) } else { old_acc }
}

/// [O4-4] The first entry of `es` from position `t` on whose id is not present (`es.len()` if none).
pub open spec fn first_conflict(st: RaftState, es: Seq<EntryT>, t: int) -> int
    decreases es.len() - t,
{
    if t >= es.len() || t < 0 { es.len() as int }
    else if !present_at(st, es[t].log_id) { t }
    else { first_conflict(st, es, t + 1) }
}

pub proof fn lemma_first_conflict(st: RaftState, es: Seq<EntryT>, t: int)
    requires 0 <= t <= es.len(),
    ensures
        t <= first_conflict(st, es, t) <= es.len(),
        forall|j: int| t <= j < first_conflict(st, es, t) ==> present_at(st, (#[trigger] es[j]).log_id),
        first_conflict(st, es, t) < es.len() ==> !present_at(st, es[first_conflict(st, es, t)].log_id),
    decreases es.len() - t,
{
    if t < es.len() && present_at(st, es[t].log_id) { lemma_first_conflict(st, es, t + 1); }
}


/// [O4-4] `first_conflicting_index`'s answer is `first_conflict`.
pub proof fn lemma_first_conflict_eq(st: RaftState, es: Seq<EntryT>, r: int, t: int)
    requires
        0 <= t <= r <= es.len(),
        forall|j: int| 0 <= j < r ==> present_at(st, (#[trigger] es[j]).log_id),
        r < es.len() ==> !present_at(st, es[r].log_id),
    ensures first_conflict(st, es, t) == r,
    decreases es.len() - t,
{
    if t < r { lemma_first_conflict_eq(st, es, r, t + 1); }
}

/// [contract audit, B row 26] The request's order of the prev's and the first entry's leaders (`ae_req_ok`, by their
/// spec terms) is the leader-id order: the first entry lies above index 0, so above term 0.
pub proof fn lemma_enc_le_leader(u: Set<u64>, p: LogIdOf, x: LogIdOf)
    requires u.finite(), log_id_wf(u, Some(p)), log_id_wf(u, Some(x)), x.index >= 1,
        enc(u, p.leader_id.term, p.leader_id.node_id) <= enc(u, x.leader_id.term, x.leader_id.node_id),
    ensures crate::ports::openraft::coupling::quorum::p_ge(x.leader_id, p.leader_id),
{
    broadcast use vstd::laws_cmp::group_laws_cmp;
    lemma_enc_order(u, p.leader_id.term, p.leader_id.node_id, x.leader_id.term, x.leader_id.node_id);
    lemma_enc_order(u, x.leader_id.term, x.leader_id.node_id, p.leader_id.term, p.leader_id.node_id);
}

/// [contract audit, B row 26] The id right below a conflicting request id (the prev, or the entry before the
/// conflict): present and agreeing with this log where it must (B row 37), it is this log's id at its index. The
/// conflict lies above the commit and the purged id, so a present id below the commit is at the commit's index,
/// which the log holds (`lid_in`), or the initialization entry, which the log holds or has purged (`commit_in`).
pub proof fn lemma_present_held(st: RaftState, w: LogIdOf, x: LogIdOf)
    requires
        st.log_ids.wf(), st.commit_in(), st.log_ids.last_index_view() < u64::MAX,
        present_at(st, w), st.ids_agree_at(w), !present_at(st, x),
        x.index as int == w.index as int + 1,
        x.index >= <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&st.log_ids.purged),
    ensures st.log_ids.at_view(w.index as int) == Some(w),
{
    reveal(crate::ports::openraft::engine::LogIdList::wf);
    let l = st.log_ids;
    lemma_at_view_beyond(l);
    if let Some(pp) = l.purged { assert(l.at_view(pp.index as int) == Some(pp)); assert(pp.index as int <= l.last_index_view()); }
    if l.at_view(w.index as int) != Some(w) {
        let c = st.io_state.apply_progress.accepted.unwrap();
        assert(st.lid_in(c));
        assert(w.index == c.index);
        if w.index >= 1 {
            lemma_at_view_holds(l, w.index as int);
            assert(l.holds_index(w.index as int));
            assert(st.id_here(w));
        } else {
            assert(st.zero_held(Some(c)));
            if let Some(pp) = l.purged { assert(pp.index == 0); }
            assert(l.at_view(0) is Some);
        }
    }
}

/// [contract audit, B row 26] Along a consecutive, ascending batch the leaders do not decrease.
pub proof fn lemma_batch_leaders(es: Seq<EntryT>, a: int, b: int)
    requires
        0 <= a <= b < es.len(),
        forall|i: int, j: int| #![trigger es[i], es[j]] 0 < i < es.len() && j == i - 1 ==> es[i].log_id.index == es[j].log_id.index + 1,
        forall|i: int, j: int| #![trigger es[i], es[j]] 0 < i < es.len() && j == i - 1 ==> crate::ports::openraft::coupling::quorum::p_gt(es[i].log_id, es[j].log_id),
    ensures
        crate::ports::openraft::coupling::quorum::p_ge(es[b].log_id.leader_id, es[a].log_id.leader_id),
        es[b].log_id.index as int == es[a].log_id.index as int + (b - a),
    decreases b - a,
{
    broadcast use vstd::laws_cmp::group_laws_cmp;
    crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv();
    if a < b {
        lemma_batch_leaders(es, a, b - 1);
        assert(es[b].log_id.index == es[b - 1].log_id.index + 1);
        assert(crate::ports::openraft::coupling::quorum::p_gt(es[b].log_id, es[b - 1].log_id));
        crate::ports::openraft::shims::verus_glue::lemma_leader_id_ge_trans(es[b].log_id.leader_id, es[b - 1].log_id.leader_id, es[a].log_id.leader_id);
    }
}

/// [contract audit, B row 26] After the cut at the conflict the effective membership's id, if any, lies below the
/// conflict and is a log id of the log before the cut (`mem_ids_in`), held at index 0 if it is there (`zero_held`).
pub proof fn lemma_cut_eff(st0: RaftState, st1: RaftState, xi: int)
    requires
        st0.log_ids.wf(), st0.mem_ids_in(), st0.log_ids.last_index_view() < u64::MAX,
        0 <= xi < u64::MAX,
        xi >= <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&st0.log_ids.purged),
        xi >= <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&(*st0.membership_state.committed).log_id),
        st1.membership_state == crate::ports::openraft::coupling::member::mem_cut_if(st0.membership_state, xi, st0.log_ids.at_view(xi) is Some),
    ensures
        (*st1.membership_state.effective).log_id matches Some(e) ==> (e.index as int) < xi
            && crate::ports::openraft::coupling::member::id_in(st0.log_ids, e) && st0.zero_held(Some(e)),
{
    reveal(crate::ports::openraft::engine::LogIdList::wf);
    let l = st0.log_ids;
    let ms0 = st0.membership_state;
    lemma_at_view_beyond(l);
    if xi >= 1 { lemma_at_view_holds(l, xi); }
    if let Some(pp) = l.purged { assert(l.at_view(pp.index as int) == Some(pp)); assert(pp.index as int <= l.last_index_view()); assert(pp.index as int + 1 <= xi); }
    if let Some(e) = (*st1.membership_state.effective).log_id {
        if l.at_view(xi) is Some && ((*ms0.effective).log_id matches Some(f) && xi <= f.index) {
            assert((*st1.membership_state.effective).log_id == (*ms0.committed).log_id);
        } else {
            assert((*st1.membership_state.effective).log_id == (*ms0.effective).log_id);
            assert(crate::ports::openraft::coupling::member::id_in(l, e));
            if e.index as int >= xi {
                assert(l.at_view(xi) is None);
                if e.index >= 1 && l.at_view(e.index as int) == Some(e) { lemma_at_view_holds(l, e.index as int); }
                assert(false);
            }
        }
    }
}

/// [contract audit, B row 26, proved 2026-12-05] The batch from the first conflict continues the log the cut leaves.
/// The id right below the conflict (the prev, or the entry before it) is the cut log's last (`lemma_present_held`);
/// the effective membership after the cut lies below the conflict in the log before it (`lemma_cut_eff`), so at most
/// that last id (`probe_ok`: the log's leaders do not decrease), or the initialization entry (term 0). Upstream's
/// `debug_assert!`s in `do_append_entries` and `MembershipState::append`.
#[verifier::spinoff_prover]
pub proof fn lemma_conflict_continues(st0: RaftState, st1: RaftState, es: Seq<EntryT>, sc: int, prev: Option<LogIdOf>)
    requires
        st0.log_ids.wf(), st0.commit_in(), st0.mem_ids_in(), st0.probe_ok(), st0.log_ids.last_index_view() < u64::MAX,
        st1.log_ids.wf(),
        0 <= sc < es.len(),
        sc > 0 ==> present_at(st0, es[sc - 1].log_id),
        !present_at(st0, es[sc].log_id),
        forall|i: int, j: int| #![trigger es[i], es[j]] 0 < i < es.len() && j == i - 1 ==> es[i].log_id.index == es[j].log_id.index + 1,
        forall|i: int, j: int| #![trigger es[i], es[j]] 0 < i < es.len() && j == i - 1 ==> crate::ports::openraft::coupling::quorum::p_gt(es[i].log_id, es[j].log_id),
        forall|i: int| 0 <= i < es.len() ==> (#[trigger] es[i]).log_id.index < u64::MAX,
        forall|i: int| 0 <= i < es.len() ==> ((#[trigger] es[i]).log_id.index > 0 ==> es[i].log_id.leader_id.term > 0),
        forall|i: int| 0 <= i < es.len() ==> st0.ids_agree_at((#[trigger] es[i]).log_id),
        es[0].log_id.index == <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&prev),
        prev matches Some(p) ==> present_at(st0, p) && st0.ids_agree_at(p) && crate::ports::openraft::coupling::quorum::p_ge(es[0].log_id.leader_id, p.leader_id),
        // B row 25 (trusted): the conflict lies above the purged id and the committed membership
        es[sc].log_id.index >= <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&st0.log_ids.purged),
        es[sc].log_id.index >= <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&(*st0.membership_state.committed).log_id),
        // `truncate_logs` at the conflict's index
        forall|j: int| #![trigger st1.log_ids.at_view(j)] j < es[sc].log_id.index ==> st1.log_ids.at_view(j) == st0.log_ids.at_view(j),
        forall|j: int| #![trigger st1.log_ids.at_view(j)] j >= es[sc].log_id.index ==> st1.log_ids.at_view(j) is None,
        st1.membership_state == crate::ports::openraft::coupling::member::mem_cut_if(st0.membership_state, es[sc].log_id.index as int, st0.log_ids.at_view(es[sc].log_id.index as int) is Some),
    ensures ({
        let ne = es.subrange(sc, es.len() as int);
        let eff = (*st1.membership_state.effective).log_id;
        &&& ne[0].log_id.index == <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&st1.log_ids.last_spec())
        &&& st1.append_ok(ne[0].log_id)
        &&& forall|i: int| 0 <= i < ne.len() ==> <Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some((#[trigger] ne[i]).log_id), &eff) == Some(core::cmp::Ordering::Greater)
                && <Option<u64> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some(ne[i].log_id.index), &<Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::index_spec(&eff)) == Some(core::cmp::Ordering::Greater)
    }),
{
    reveal(crate::ports::openraft::engine::LogIdList::wf);
    reveal(probe_ok_of);
    broadcast use vstd::laws_cmp::group_laws_cmp;
    crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv();
    crate::ports::openraft::shims::verus_glue::lemma_total_order_log_id();
    let l0 = st0.log_ids;
    let l1 = st1.log_ids;
    let ne = es.subrange(sc, es.len() as int);
    let x = es[sc].log_id;
    let xi = x.index as int;
    assert(ne[0] == es[sc]);
    lemma_at_view_beyond(l0);
    lemma_at_view_beyond(l1);
    lemma_at_view_last(l1);
    lemma_cut_eff(st0, st1, xi);
    let eff = (*st1.membership_state.effective).log_id;
    if xi >= 1 {
        // the id right below the conflict is the cut log's last
        let w = if sc > 0 { es[sc - 1].log_id } else { prev.unwrap() };
        if sc > 0 { assert(es[sc].log_id.index == es[sc - 1].log_id.index + 1); }
        lemma_present_held(st0, w, x);
        assert(l1.at_view(w.index as int) == Some(w));
        assert(l1.last_spec() is Some);
        let last = l1.last_spec().unwrap();
        assert(l1.at_view(last.index as int) == Some(last));
        assert(last == w);
        assert(crate::ports::openraft::coupling::quorum::p_gt(x, w)) by {
            if sc > 0 { assert(crate::ports::openraft::coupling::quorum::p_gt(es[sc].log_id, es[sc - 1].log_id)); }
        }
        // the effective membership is at most `w` by leader, below `x` by index, or of term 0
        if let Some(e) = eff {
            assert(crate::ports::openraft::coupling::member::id_in(l0, e));
            assert(e.leader_id.term == 0 || crate::ports::openraft::coupling::quorum::p_ge(w.leader_id, e.leader_id)) by {
                if !(e.index == 0 && e.leader_id.term == 0) {
                    if l0.at_view(e.index as int) == Some(e) {
                        if (e.index as int) < (w.index as int) { assert(l0.at_view(e.index as int) is Some && l0.at_view(w.index as int) is Some); }
                    } else {
                        let pp = l0.purged.unwrap();
                        assert(l0.at_view(pp.index as int) == Some(pp));
                        if (pp.index as int) < (w.index as int) { assert(l0.at_view(pp.index as int) is Some && l0.at_view(w.index as int) is Some); }
                        crate::ports::openraft::shims::verus_glue::lemma_leader_id_ge_trans(w.leader_id, pp.leader_id, e.leader_id);
                    }
                }
            }
        }
        assert forall|i: int| 0 <= i < ne.len() implies <Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some((#[trigger] ne[i]).log_id), &eff) == Some(core::cmp::Ordering::Greater)
                && <Option<u64> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some(ne[i].log_id.index), &<Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::index_spec(&eff)) == Some(core::cmp::Ordering::Greater) by {
            assert(ne[i] == es[sc + i]);
            lemma_batch_leaders(es, sc, sc + i);
            let y = es[sc + i].log_id;
            assert(y.leader_id.term > 0);
            if let Some(e) = eff {
                crate::ports::openraft::shims::verus_glue::lemma_leader_id_ge_trans(y.leader_id, x.leader_id, w.leader_id);
                if e.leader_id.term != 0 {
                    crate::ports::openraft::shims::verus_glue::lemma_leader_id_ge_trans(y.leader_id, w.leader_id, e.leader_id);
                }
                crate::ports::openraft::shims::verus_glue::lemma_log_id_order(y, e);
            }
        }
    } else {
        // a conflict at index 0: the cut leaves no log and no membership
        assert(l1.last_spec() is None) by { if let Some(last) = l1.last_spec() { assert(l1.at_view(last.index as int) == Some(last)); } }
        assert(eff is None);
    }
}

/// [O4-4] What an accept that conflicts at position `sc` does to the log ids: kept below the conflicting entry's
/// index, the request's ids from there on, none beyond its last.
#[verifier::opaque]
pub open spec fn accepted_ids(pre: crate::ports::openraft::engine::LogIdList<crate::ports::openraft::type_config::alias::CommittedLeaderIdOf>,
    post: crate::ports::openraft::engine::LogIdList<crate::ports::openraft::type_config::alias::CommittedLeaderIdOf>, es: Seq<EntryT>, sc: int) -> bool {
    let k = es.len() as int;
    &&& 0 <= sc < k
    &&& forall|j: int| #![trigger post.at_view(j)] j < es[sc].log_id.index ==> post.at_view(j) == pre.at_view(j)
    &&& forall|t: int| #![trigger es[t]] sc <= t < k ==> post.at_view(es[t].log_id.index as int) == Some(es[t].log_id)
    &&& forall|j: int| #![trigger post.at_view(j)] (j < 0 || j > es[k - 1].log_id.index) ==> post.at_view(j) is None
    &&& post.last_spec() == Some(es[k - 1].log_id)
}

/// [O4-4] The truncation at the conflicting entry, then the extension by the rest.
pub proof fn lemma_accepted_ids(
    pre: crate::ports::openraft::engine::LogIdList<crate::ports::openraft::type_config::alias::CommittedLeaderIdOf>,
    mid: crate::ports::openraft::engine::LogIdList<crate::ports::openraft::type_config::alias::CommittedLeaderIdOf>,
    post: crate::ports::openraft::engine::LogIdList<crate::ports::openraft::type_config::alias::CommittedLeaderIdOf>,
    es: Seq<EntryT>, sc: int)
    requires
        0 <= sc < es.len(),
        forall|j: int| #![trigger mid.at_view(j)] j < es[sc].log_id.index ==> mid.at_view(j) == pre.at_view(j),
        consecutive_after(mid, es.subrange(sc, es.len() as int).map_values(|e: EntryT| e.log_id)),
        extended_view(mid, post, es.subrange(sc, es.len() as int).map_values(|e: EntryT| e.log_id)),
    ensures
        accepted_ids(pre, post, es, sc),
{
    reveal(accepted_ids); reveal(extended_view); reveal(consecutive_after);
    let k = es.len() as int;
    let ids = es.subrange(sc, k).map_values(|e: EntryT| e.log_id);
    assert(ids[0] == es[sc].log_id);
    assert(ids.last() == es[k - 1].log_id);
    assert forall|j: int| #![trigger post.at_view(j)] j < es[sc].log_id.index implies post.at_view(j) == pre.at_view(j) by {
        if j >= 0 { assert(mid.last_spec() matches Some(l) && j <= l.index as int) by {
            if mid.last_spec() is None { assert(ids[0].index == 0); } } }
        else { assert(post.at_view(j) is None); }
    }
    assert forall|t: int| #![trigger es[t]] sc <= t < k implies post.at_view(es[t].log_id.index as int) == Some(es[t].log_id) by {
        assert(ids[t - sc] == es[t].log_id);
    }
}


/// [O4-4] An accepted component `m` (same term, a follower): the log after it, the accepted prefix to its end, the log
/// durable when the reply leaves (S8), nothing sent yet, no pending read.
pub open spec fn fae_post(c: LConstants, s: LState, m: LRaftMessage) -> LState {
    let prev = m->AppendEntries_prev_index;
    let h = m->AppendEntries_has_entry;
    let lg = ae_log_after(s, prev, m->AppendEntries_entry_term, m->AppendEntries_value, m->AppendEntries_entry_change, h);
    let cf = ae_conf_after(c, s, prev, m->AppendEntries_entry_term, m->AppendEntries_entry_change, h);   // [O8-3d] S9
    LState {
        log: lg, accepted: ae_accepted_after(s, m->AppendEntries_term, prev + ae_entry_count(h)), durable_len: lg.len() as int, sent_len: 0int,
        pending_reads: Seq::<LReadReq>::empty(), served_ctxs: Set::<int>::empty(),
        config: cf.0, outgoing: cf.1, conf_index: cf.2,
        conf_committed: ae_conf_committed_after(c, s, prev, m->AppendEntries_entry_term, m->AppendEntries_entry_change, h),   // [S9 §4f]
        ..s
    }
}

pub open spec fn fae_sets(c: LConstants, s: LState, m: LRaftMessage) -> Seq<(LogField, LogValue)> {
    let t = fae_post(c, s, m);
    seq![
        (LogField::RaftLog, LogValue::VLog(t.log)),
        (LogField::Accepted, LogValue::VInt(t.accepted)),
        (LogField::DurableLen, LogValue::VInt(t.durable_len)),
        (LogField::SentLen, LogValue::VInt(0int)),
        (LogField::PendingReads, LogValue::VReads(Seq::<LReadReq>::empty())),
        (LogField::ServedCtxs, LogValue::VIntSet(Set::<int>::empty())),
        (LogField::Config, LogValue::VIntSet(t.config)),   // [O8-3d]
        (LogField::Outgoing, LogValue::VIntSet(t.outgoing)),
        (LogField::ConfIndex, LogValue::VInt(t.conf_index)),
        (LogField::ConfCommitted, LogValue::VInt(t.conf_committed)),   // [S9 §4f]
    ]
}

pub open spec fn fae_resp(c: LConstants, m: LRaftMessage) -> LRaftMessage {
    LRaftMessage::AppendResponse { term: m->AppendEntries_term, success: true,
        match_index: m->AppendEntries_prev_index + ae_entry_count(m->AppendEntries_has_entry), follower: c.my_id, read_ctx: 0 }
}

pub open spec fn fae_label(m: LRaftMessage) -> ActionLabel {
    ActionLabel::FollowerAppendEntries {
        ae_term: m->AppendEntries_term, ae_leader: m->AppendEntries_leader, ae_prev_index: m->AppendEntries_prev_index,
        ae_prev_term: m->AppendEntries_prev_term, ae_entry_term: m->AppendEntries_entry_term, ae_value: m->AppendEntries_value,
        ae_change: m->AppendEntries_entry_change, ae_has_entry: m->AppendEntries_has_entry, ae_leader_commit: m->AppendEntries_leader_commit,
    }
}

pub open spec fn fae_seg(l: Seq<Entry>, c: LConstants, src: int, m: LRaftMessage) -> Seq<Entry> {
    segment(l, Entry::Recv(src, m), fae_sets(c, replay(l), m), seq![(src, fae_resp(c, m))], fae_label(m))
}

/// [O4-4] The guard of an accepted component, on the state it applies to.
pub open spec fn fae_ok(s: LState, m: LRaftMessage) -> bool {
    let prev = m->AppendEntries_prev_index;
    let h = m->AppendEntries_has_entry;
    &&& m is AppendEntries
    &&& s.role is Follower
    &&& m->AppendEntries_term == s.current_term
    &&& m->AppendEntries_leader_commit == 0
    &&& 0 <= prev
    &&& (prev_log_ok(s, prev, m->AppendEntries_prev_term) || prev < s.commit_index)
    &&& truncate_ok(s, prev, m->AppendEntries_entry_term, h)
    &&& (h ==> prev <= s.log.len())
    &&& 0 <= s.commit_index
    // [S9] an eager node's configuration is loaded
    &&& (s.conf_index > 0 || s.config != Set::<int>::empty())
}

pub proof fn lemma_fae_seg(l: Seq<Entry>, c: LConstants, src: int, m: LRaftMessage)
    requires
        crate::ports::openraft::coupling::sends::layer_ok(l, c),
        fae_ok(replay(l), m),
    ensures
        crate::ports::openraft::coupling::sends::layer_ok(fae_seg(l, c, src, m), c),
        replay(fae_seg(l, c, src, m)) == fae_post(c, replay(l), m),
        l.is_prefix_of(fae_seg(l, c, src, m)),
        crate::ports::openraft::coupling::gstate::recorded(fae_seg(l, c, src, m), fae_resp(c, m)),   // [O10-10] the component's reply
        crate::ports::openraft::coupling::gstate::recorded_from(fae_seg(l, c, src, m), l.len() as int, fae_resp(c, m)),   // [O10-13] in the new segment
{
    let s = replay(l);
    let sets = fae_sets(c, s, m);
    let sends = seq![(src, fae_resp(c, m))];
    assert(sends[0] == (src, fae_resp(c, m)));
    let label = fae_label(m);
    assert(sets.take(10) =~= sets);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, sets, 0);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, sets, 1);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, sets, 2);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, sets, 3);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, sets, 4);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, sets, 5);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, sets, 6);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, sets, 7);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, sets, 8);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, sets, 9);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, sets, 10);
    lemma_apply_sets_empty(s);
    crate::ports::openraft::coupling::vote::lemma_send_one((src, fae_resp(c, m)));
    assert(apply_sets(s, sets) == fae_post(c, s, m));
    assert(LFollowerAppendEntries(s, apply_sets(s, sets), c, m->AppendEntries_term, m->AppendEntries_leader, m->AppendEntries_prev_index,
        m->AppendEntries_prev_term, m->AppendEntries_entry_term, m->AppendEntries_value, m->AppendEntries_entry_change,
        m->AppendEntries_has_entry, m->AppendEntries_leader_commit, send_msgs(sends)));
    assert(segment_ok(s, c, Entry::Recv(src, m), sets, sends, label));
    lemma_segment(l, Entry::Recv(src, m), sets, sends, label, c);
    assert(fae_seg(l, c, src, m)[l.len() as int + 1 + sets.len() as int] == Entry::Send(src, fae_resp(c, m)));   // [O10-13]
}


/// [O4-4] The prev of the `t`-th entry's component: the request's prev, or the entry before.
pub open spec fn comp_prev(seg: LogSegment, t: int) -> Option<LogIdOf> {
    if t == 0 { seg.prev_log_id } else { Some(seg.entries@[t - 1].log_id) }
}

pub open spec fn ent_comp(u: Set<u64>, v: VoteOf, seg: LogSegment, t: int) -> LRaftMessage {
    comp_msg(u, v, comp_prev(seg, t), Some(seg.entries@[t]))
}

/// [O4-4] The components of entries `t0..t`, one segment each.
pub open spec fn comps_log(l: Seq<Entry>, c: LConstants, src: int, u: Set<u64>, v: VoteOf, seg: LogSegment, t0: int, t: int) -> Seq<Entry>
    decreases t - t0,
{
    if t <= t0 { l } else { fae_seg(comps_log(l, c, src, u, v, seg, t0, t - 1), c, src, ent_comp(u, v, seg, t - 1)) }
}

/// [A20-7] What a step may read of an AppendEntries request from `src`: its first component (a refusal, the step
/// down), its entry-less component, or one of its entries' components.
pub open spec fn ae_reads(src: int, u: Set<u64>, v: VoteOf, seg: LogSegment) -> Set<(int, LRaftMessage)> {
    Set::<int>::range(0, seg.entries.len() as int).map(|t: int| (src, ent_comp(u, v, seg, t)))
        .insert((src, first_comp(u, v, seg))).insert((src, empty_comp(u, v, seg)))
}

/// [A20-7] The readings, one by one.
pub proof fn lemma_ae_reads_has(src: int, u: Set<u64>, v: VoteOf, seg: LogSegment, t: int)
    ensures
        ae_reads(src, u, v, seg).contains((src, first_comp(u, v, seg))),
        ae_reads(src, u, v, seg).contains((src, empty_comp(u, v, seg))),
        0 <= t < seg.entries.len() ==> ae_reads(src, u, v, seg).contains((src, ent_comp(u, v, seg, t))),
{
    let f = |t: int| (src, ent_comp(u, v, seg, t));
    let r = Set::<int>::range(0, seg.entries.len() as int);
    if 0 <= t < seg.entries.len() {
        assert(r.contains(t));
        assert(r.map(f).contains(f(t)));
    }
}

/// [A20-7] The components' segments read the request's components.
pub proof fn lemma_comps_log_recvs(l: Seq<Entry>, c: LConstants, src: int, u: Set<u64>, v: VoteOf, seg: LogSegment, t0: int, t: int)
    requires 0 <= t0, t <= seg.entries.len(),
    ensures
        l.is_prefix_of(comps_log(l, c, src, u, v, seg, t0, t)),
        crate::ports::openraft::coupling::segment::recvs_in(comps_log(l, c, src, u, v, seg, t0, t), l.len() as int, ae_reads(src, u, v, seg)),
    decreases t - t0,
{
    if t <= t0 {
        lemma_prefix_refl(l);
    } else {
        lemma_comps_log_recvs(l, c, src, u, v, seg, t0, t - 1);
        let lp = comps_log(l, c, src, u, v, seg, t0, t - 1);
        let m = ent_comp(u, v, seg, t - 1);
        lemma_ae_reads_has(src, u, v, seg, t - 1);
        crate::ports::openraft::coupling::segment::lemma_recvs_in_segment(l, lp, Entry::Recv(src, m), fae_sets(c, replay(lp), m), seq![(src, fae_resp(c, m))], fae_label(m), ae_reads(src, u, v, seg));
    }
}

/// [O4-4] The spec log after the components up to `t`: the base log until the conflict at `sc`, then cut there and
/// the request's entries from `sc` on.
pub open spec fn log_upto(base: Seq<LLogEntry>, u: Set<u64>, es: Seq<EntryT>, sc: int, t: int) -> Seq<LLogEntry> {
    if t <= sc { base } else { base.take(es[sc].log_id.index - 1) + es.subrange(sc, t).map_values(|e: EntryT| ent_view(u, e)) }
}

/// [O4-4] What the components need of the request and the base state (F1–F5 of the design).
pub open spec fn comps_ok(s0: LState, u: Set<u64>, v: VoteOf, seg: LogSegment, sc: int, t0: int) -> bool {
    let es = seg.entries@;
    let k = es.len() as int;
    let base = s0.log;
    &&& 0 <= t0 <= 1 && t0 <= k && (t0 == 1 <==> (k > 0 && es[0].log_id.index == 0))
    &&& t0 <= sc <= k
    &&& s0.role is Follower
    &&& s0.current_term == enc(u, v.leader_id.term, v.leader_id.node_id)
    &&& 0 <= s0.commit_index
    &&& (s0.conf_index > 0 || s0.config != Set::<int>::empty())   // [S9] loaded
    // F1: consecutive entries after the prev
    &&& forall|i: int, j: int| #![trigger es[i], es[j]] 0 < i < k && j == i - 1 ==> es[i].log_id.index == es[j].log_id.index + 1
    &&& k > 0 ==> es[0].log_id.index as int == log_id_index(seg.prev_log_id) + (if seg.prev_log_id is Some { 1int } else { 0int })
    &&& forall|i: int| #![trigger es[i]] 0 <= i < k ==> es[i].log_id.index < u64::MAX && (es[i].log_id.index >= 1 ==> ent_view(u, es[i]).term >= 1)
    // F2: the entries before the conflict are in the base log, at their terms
    &&& forall|i: int| #![trigger es[i]] t0 <= i < sc ==> es[i].log_id.index <= base.len() && base[es[i].log_id.index - 1].term == ent_view(u, es[i]).term
    // F3: the conflicting entry lies above the commit, at most one past the base log, at another term
    &&& sc < k ==> {
        &&& es[sc].log_id.index - 1 <= base.len()
        &&& es[sc].log_id.index - 1 >= s0.commit_index
        &&& (es[sc].log_id.index - 1 < base.len() ==> base[es[sc].log_id.index - 1].term != ent_view(u, es[sc]).term)
    }
    // F4: the prev matches (or lies below the commit)
    &&& t0 == 0 ==> (prev_log_ok(s0, log_id_index(seg.prev_log_id), log_id_term(u, seg.prev_log_id)) || log_id_index(seg.prev_log_id) < s0.commit_index)
    &&& log_id_index(seg.prev_log_id) <= base.len()
}


/// [O4-4] Consecutive entries: the index grows by the position.
pub proof fn lemma_es_index(es: Seq<EntryT>, a: int, b: int)
    requires
        forall|i: int, j: int| #![trigger es[i], es[j]] 0 < i < es.len() && j == i - 1 ==> es[i].log_id.index == es[j].log_id.index + 1,
        0 <= a <= b < es.len(),
    ensures es[b].log_id.index as int == es[a].log_id.index as int + (b - a),
    decreases b - a,
{
    if a < b { lemma_es_index(es, a, b - 1); assert(es[b].log_id.index == es[b - 1].log_id.index + 1); }
}

/// [O8-3d] The configuration after the components up to `t` (S9's eager activation): the base state's until the
/// conflict at `sc`; there the cut's (`conf_after_cut`); then each membership entry's, as placed.
pub open spec fn comps_conf(c: LConstants, s0: LState, u: Set<u64>, es: Seq<EntryT>, sc: int, t: int) -> (Set<int>, Set<int>, int)
    decreases t,
{
    if t <= sc || t <= 0 { (s0.config, s0.outgoing, s0.conf_index) } else {
        let prev = if t - 1 == sc { conf_after_cut(c, s0, es[sc].log_id.index - 1) } else { comps_conf(c, s0, u, es, sc, t - 1) };
        let ch = crate::ports::openraft::coupling::member::pay_change(u, es[t - 1].payload);
        if ch is NoChange { prev } else { (ch->SetConfig_incoming, ch->SetConfig_outgoing, es[t - 1].log_id.index as int) }
    }
}

/// [O8-3d] The configuration after the components stays loaded: a placed entry's index is positive, and a cut back
/// to no configuration entry restores the initial configuration (nonempty, K1).
pub proof fn lemma_comps_conf_loaded(c: LConstants, s0: LState, u: Set<u64>, es: Seq<EntryT>, sc: int, t: int)
    requires
        s0.conf_index > 0 || s0.config != Set::<int>::empty(),
        c.init_config != Set::<int>::empty(),
        0 <= sc, t <= es.len(),
        forall|i: int| #![trigger es[i]] sc <= i < t ==> es[i].log_id.index >= 1,
    ensures ({ let cf = comps_conf(c, s0, u, es, sc, t); cf.2 > 0 || cf.0 != Set::<int>::empty() }),
    decreases t,
{
    if t <= sc || t <= 0 {
    } else {
        assert(es[t - 1].log_id.index >= 1);
        if t - 1 == sc {
            let kept = es[sc].log_id.index - 1;
            if !(s0.conf_index <= kept || kept >= s0.log.len()) {
                let k = crate::protocol::RaftOR::raft::last_conf_index(s0.log.take(kept));
                crate::ports::openraft::coupling::member::lemma_lci_le(s0.log.take(kept));
                if k == 0 { assert(s0.log.take(kept).take(0) =~= Seq::<LLogEntry>::empty()); }
            }
        } else {
            lemma_comps_conf_loaded(c, s0, u, es, sc, t - 1);
        }
    }
}

/// [O8-3d] The configuration after the components is the spec log's (`log_conf`), given the cut's is.
pub proof fn lemma_comps_conf_log(c: LConstants, s0: LState, u: Set<u64>, es: Seq<EntryT>, sc: int, t: int)
    requires
        0 <= sc < t <= es.len(),
        es[sc].log_id.index >= 1, es[sc].log_id.index - 1 <= s0.log.len(),
        forall|i: int| #![trigger es[i]] sc <= i < es.len() ==> es[i].log_id.index as int == es[sc].log_id.index as int + (i - sc),
        conf_after_cut(c, s0, es[sc].log_id.index - 1) == crate::ports::openraft::coupling::member::log_conf(c, s0.log.take(es[sc].log_id.index - 1)),
    ensures comps_conf(c, s0, u, es, sc, t) == crate::ports::openraft::coupling::member::log_conf(c, log_upto(s0.log, u, es, sc, t)),
    decreases t,
{
    let base = s0.log;
    let n = es[sc].log_id.index - 1;
    let f = |x: EntryT| ent_view(u, x);
    let e = ent_view(u, es[t - 1]);
    assert(es[t - 1].log_id.index as int == n + 1 + (t - 1 - sc));
    if t - 1 == sc {
        assert(es.subrange(sc, t).map_values(f) =~= seq![e]);
        assert(log_upto(base, u, es, sc, t) =~= base.take(n).push(e));
        crate::ports::openraft::coupling::member::lemma_log_conf_push(c, base.take(n), e);
    } else {
        lemma_comps_conf_log(c, s0, u, es, sc, t - 1);
        let lp = log_upto(base, u, es, sc, t - 1);
        assert(es.subrange(sc, t).map_values(f) =~= es.subrange(sc, t - 1).map_values(f).push(e));
        assert(log_upto(base, u, es, sc, t) =~= lp.push(e));
        assert(lp.len() == n + (t - 1 - sc));
        crate::ports::openraft::coupling::member::lemma_log_conf_push(c, lp, e);
    }
}

/// [S9 §4f] The known-committed configuration entry after the components up to `t`: the base state's until the
/// conflict; there the cut's (`conf_committed_after_cut`); then a placed configuration entry makes the previously
/// active one known committed.
pub open spec fn comps_cc(c: LConstants, s0: LState, u: Set<u64>, es: Seq<EntryT>, sc: int, t: int) -> int
    decreases t,
{
    if t <= sc || t <= 0 { s0.conf_committed } else {
        let prev_cc = if t - 1 == sc { conf_committed_after_cut(c, s0, es[sc].log_id.index - 1) } else { comps_cc(c, s0, u, es, sc, t - 1) };
        let prev_cf = if t - 1 == sc { conf_after_cut(c, s0, es[sc].log_id.index - 1) } else { comps_conf(c, s0, u, es, sc, t - 1) };
        let ch = crate::ports::openraft::coupling::member::pay_change(u, es[t - 1].payload);
        if ch is NoChange { prev_cc } else { prev_cf.2 }
    }
}

/// [S9 §4f] The known-committed entry after the components: unchanged by the cut (the committed entry is never
/// cut) when no configuration entry is placed; else the second-to-last configuration entry of the log (the one
/// before the last placed).
pub proof fn lemma_comps_cc_log(c: LConstants, s0: LState, u: Set<u64>, es: Seq<EntryT>, sc: int, t: int)
    requires
        c.conf_eager,
        0 <= sc < t <= es.len(),
        es[sc].log_id.index >= 1, es[sc].log_id.index - 1 <= s0.log.len(),
        forall|i: int| #![trigger es[i]] sc <= i < es.len() ==> es[i].log_id.index as int == es[sc].log_id.index as int + (i - sc),
        conf_after_cut(c, s0, es[sc].log_id.index - 1) == crate::ports::openraft::coupling::member::log_conf(c, s0.log.take(es[sc].log_id.index - 1)),
    ensures comps_cc(c, s0, u, es, sc, t) == (
        if exists|j: int| #![trigger es[j]] sc <= j < t && es[j].payload is Membership { second_last_conf_index(log_upto(s0.log, u, es, sc, t)) }
        else { conf_committed_after_cut(c, s0, es[sc].log_id.index - 1) }),
    decreases t,
{
    let base = s0.log;
    let n = es[sc].log_id.index - 1;
    let f = |x: EntryT| ent_view(u, x);
    let e = ent_view(u, es[t - 1]);
    let placed = es[t - 1].payload is Membership;
    assert(e.change is NoChange <==> !placed);
    if t - 1 == sc {
        assert(es.subrange(sc, t).map_values(f) =~= seq![e]);
        assert(log_upto(base, u, es, sc, t) =~= base.take(n).push(e));
        crate::ports::openraft::coupling::member::lemma_second_last_push(base.take(n), e);
        if placed {
            assert(comps_cc(c, s0, u, es, sc, t) == conf_after_cut(c, s0, n).2);
            assert(exists|j: int| #![trigger es[j]] sc <= j < t && es[j].payload is Membership) by { assert(es[sc].payload is Membership); }
        } else {
            assert(!exists|j: int| #![trigger es[j]] sc <= j < t && es[j].payload is Membership) by {
                assert forall|j: int| #![trigger es[j]] sc <= j < t implies !(es[j].payload is Membership) by { assert(j == sc); }
            }
        }
    } else {
        lemma_comps_cc_log(c, s0, u, es, sc, t - 1);
        lemma_comps_conf_log(c, s0, u, es, sc, t - 1);
        let lp = log_upto(base, u, es, sc, t - 1);
        assert(es.subrange(sc, t).map_values(f) =~= es.subrange(sc, t - 1).map_values(f).push(e));
        assert(log_upto(base, u, es, sc, t) =~= lp.push(e));
        crate::ports::openraft::coupling::member::lemma_second_last_push(lp, e);
        if placed {
            assert(comps_cc(c, s0, u, es, sc, t) == comps_conf(c, s0, u, es, sc, t - 1).2);
            assert(comps_conf(c, s0, u, es, sc, t - 1).2 == last_conf_index(lp));
            assert(exists|j: int| #![trigger es[j]] sc <= j < t && es[j].payload is Membership) by { assert(es[t - 1].payload is Membership); }
        } else {
            assert((exists|j: int| #![trigger es[j]] sc <= j < t && es[j].payload is Membership) <==> (exists|j: int| #![trigger es[j]] sc <= j < t - 1 && es[j].payload is Membership)) by {
                if exists|j: int| #![trigger es[j]] sc <= j < t && es[j].payload is Membership {
                    let j = choose|j: int| #![trigger es[j]] sc <= j < t && es[j].payload is Membership;
                    assert(j < t - 1);
                }
            }
        }
    }
}

/// [O4-4] The state after the components up to `t`.
pub open spec fn comps_post(c: LConstants, s0: LState, u: Set<u64>, es: Seq<EntryT>, sc: int, t0: int, t: int) -> LState {
    if t <= t0 { s0 } else {
        let lg = log_upto(s0.log, u, es, sc, t);
        let cf = comps_conf(c, s0, u, es, sc, t);   // [O8-3d]
        LState {
            log: lg,
            accepted: if (es[t - 1].log_id.index as int) >= s0.accepted { es[t - 1].log_id.index as int } else { s0.accepted },
            durable_len: lg.len() as int, sent_len: 0int,
            pending_reads: Seq::<LReadReq>::empty(), served_ctxs: Set::<int>::empty(),
            config: cf.0, outgoing: cf.1, conf_index: cf.2,
            conf_committed: comps_cc(c, s0, u, es, sc, t),   // [S9 §4f]
            ..s0
        }
    }
}

/// [O4-4] One component of the accept, on the state the earlier ones left (`lemma_comps_log`'s step).
#[verifier::spinoff_prover]
pub proof fn lemma_comps_step(lp: Seq<Entry>, c: LConstants, src: int, u: Set<u64>, v: VoteOf, seg: LogSegment, sc: int, t0: int, s0: LState, i: int)
    requires
        crate::ports::openraft::coupling::sends::layer_ok(lp, c),
        comps_ok(s0, u, v, seg, sc, t0),
        t0 <= i < seg.entries.len(),
        replay(lp) == comps_post(c, s0, u, seg.entries@, sc, t0, i),
        c.init_config != Set::<int>::empty(), c.conf_eager,   // [O8-3d] K1, S9's use-at-once discipline
    ensures
        crate::ports::openraft::coupling::sends::layer_ok(fae_seg(lp, c, src, ent_comp(u, v, seg, i)), c),
        lp.is_prefix_of(fae_seg(lp, c, src, ent_comp(u, v, seg, i))),
        replay(fae_seg(lp, c, src, ent_comp(u, v, seg, i))) == comps_post(c, s0, u, seg.entries@, sc, t0, i + 1),
        crate::ports::openraft::coupling::gstate::recorded(fae_seg(lp, c, src, ent_comp(u, v, seg, i)), fae_resp(c, ent_comp(u, v, seg, i))),   // [O10-10]
        crate::ports::openraft::coupling::gstate::recorded_from(fae_seg(lp, c, src, ent_comp(u, v, seg, i)), lp.len() as int, fae_resp(c, ent_comp(u, v, seg, i))),   // [O10-13]
{
    let es = seg.entries@;
    let base = s0.log;
    let t = i + 1;
    let sp = replay(lp);
    let m = ent_comp(u, v, seg, i);
    let e = es[i];
    let idx = e.log_id.index as int;
    assert(idx >= 1) by { if i == 0 { assert(t0 == 0); } else { lemma_es_index(es, 0, i); } }
    // the component's prev is the index before the entry's
    assert(m->AppendEntries_prev_index == idx - 1) by {
        if i > 0 { assert(es[i].log_id.index == es[i - 1].log_id.index + 1); }
    }
    let lg = sp.log;
    assert(lg == log_upto(base, u, es, sc, i)) by { if i <= t0 { assert(sp == s0); } }
    // the prev matches
    if i > t0 {
        let q = es[i - 1];
        assert(q.log_id.index as int == idx - 1);
        if i - 1 < sc {
            assert(lg == base);
        } else {
            lemma_es_index(es, sc, i - 1);
            assert(lg[idx - 2] == ent_view(u, q)) by {
                let pre = base.take(es[sc].log_id.index - 1);
                assert(pre.len() == es[sc].log_id.index - 1);
                assert(lg[idx - 2] == es.subrange(sc, i).map_values(|x: EntryT| ent_view(u, x))[i - 1 - sc]);
            }
        }
        assert(prev_log_ok(sp, idx - 1, m->AppendEntries_prev_term));
    }
    if i == t0 && t0 == 1 { assert(idx - 1 == 0); }
    // the log after the component
    if i < sc {
        assert(lg == base);
        assert(idx <= base.len() && base[idx - 1].term == ent_view(u, e).term);
    } else if i == sc {
        assert(lg == base);
    } else {
        lemma_es_index(es, sc, i);
        assert(lg.len() == idx - 1);
    }
    assert forall|j: int| #![trigger es[j]] sc <= j < i implies es[j].log_id.index >= 1 by {
        if j > 0 { lemma_es_index(es, 0, j); }
    }
    if i > t0 { lemma_comps_conf_loaded(c, s0, u, es, sc, i); }
    assert(fae_ok(sp, m));
    lemma_fae_seg(lp, c, src, m);
    let post = fae_post(c, sp, m);
    assert(post.log =~= log_upto(base, u, es, sc, t)) by {
        if i < sc {
        } else if i == sc {
            if idx - 1 == base.len() { assert(base.take(idx - 1) =~= base); }
            assert(es.subrange(sc, t).map_values(|x: EntryT| ent_view(u, x)) =~= seq![ent_view(u, e)]);
        } else {
            assert(es.subrange(sc, t) =~= es.subrange(sc, i).push(e));
            assert(es.subrange(sc, t).map_values(|x: EntryT| ent_view(u, x)) =~= es.subrange(sc, i).map_values(|x: EntryT| ent_view(u, x)).push(ent_view(u, e)));
        }
    }
    // [O8-3d] the configuration: the cut's at the conflict, then each placed configuration entry's (S9's `ae_conf_after`)
    let ch = crate::ports::openraft::coupling::member::pay_change(u, e.payload);
    let cf = comps_conf(c, s0, u, es, sc, t);
    assert(ae_conf_after(c, sp, idx - 1, m->AppendEntries_entry_term, ch, true) == cf) by {
        let kept = ae_kept(sp, idx - 1, m->AppendEntries_entry_term, true);
        if i < sc {
            assert(kept == lg.len());
            assert(conf_after_cut(c, sp, kept) == (sp.config, sp.outgoing, sp.conf_index));
            assert(!(idx - 1 == lg.len()));
            assert(cf == (s0.config, s0.outgoing, s0.conf_index));
        } else {
            if i == sc { assert(kept == idx - 1); } else { assert(kept == idx - 1 && kept == lg.len()); }
            let base_cf = if i == sc { conf_after_cut(c, s0, idx - 1) } else { comps_conf(c, s0, u, es, sc, i) };
            assert(conf_after_cut(c, sp, kept) == base_cf) by {
                if i == sc { assert(sp.config == s0.config && sp.outgoing == s0.outgoing && sp.conf_index == s0.conf_index && sp.log == s0.log); }
                else { assert(kept >= sp.log.len()); }
            }
            if ch is NoChange {
                assert(cf == base_cf);
            } else {
                assert(ch is SetConfig);
                assert(change_applies(base_cf.0, base_cf.1, ch));
                assert(config_after(base_cf.0, base_cf.1, ch) == ch->SetConfig_incoming);
                assert(outgoing_after(base_cf.0, base_cf.1, ch) == ch->SetConfig_outgoing);
            }
        }
    }
    // [S9 §4f] the known-committed entry: the cut's at the conflict, then the previously active one at a placed entry
    assert(ae_conf_committed_after(c, sp, idx - 1, m->AppendEntries_entry_term, ch, true) == comps_cc(c, s0, u, es, sc, t)) by {
        let kept = ae_kept(sp, idx - 1, m->AppendEntries_entry_term, true);
        if i < sc {
            assert(kept == lg.len());
            assert(conf_committed_after_cut(c, sp, kept) == sp.conf_committed);
            assert(sp.conf_committed == s0.conf_committed);
        } else if i == sc {
            assert(kept == idx - 1);
            assert(sp.conf_committed == s0.conf_committed && sp.log == s0.log);
            if ch is NoChange {
                assert(conf_committed_after_cut(c, sp, kept) == conf_committed_after_cut(c, s0, idx - 1));
            } else {
                assert(conf_after_cut(c, sp, kept) == conf_after_cut(c, s0, idx - 1));
            }
        } else {
            assert(kept == idx - 1 && kept == lg.len());
            if ch is NoChange {
                assert(conf_committed_after_cut(c, sp, kept) == sp.conf_committed);
            } else {
                assert(conf_after_cut(c, sp, kept) == (sp.config, sp.outgoing, sp.conf_index));
            }
        }
    }
    assert(post == comps_post(c, s0, u, es, sc, t0, t));
}

#[verifier::spinoff_prover]
pub proof fn lemma_comps_log(l: Seq<Entry>, c: LConstants, src: int, u: Set<u64>, v: VoteOf, seg: LogSegment, sc: int, t0: int, t: int)
    requires
        crate::ports::openraft::coupling::sends::layer_ok(l, c),
        comps_ok(replay(l), u, v, seg, sc, t0),
        t0 <= t <= seg.entries.len(),
        c.init_config != Set::<int>::empty(), c.conf_eager,   // [O8-3d] K1, S9's use-at-once discipline
    ensures
        crate::ports::openraft::coupling::sends::layer_ok(comps_log(l, c, src, u, v, seg, t0, t), c),
        l.is_prefix_of(comps_log(l, c, src, u, v, seg, t0, t)),
        replay(comps_log(l, c, src, u, v, seg, t0, t)) == comps_post(c, replay(l), u, seg.entries@, sc, t0, t),
        t > t0 ==> crate::ports::openraft::coupling::gstate::recorded(comps_log(l, c, src, u, v, seg, t0, t), fae_resp(c, ent_comp(u, v, seg, t - 1))),   // [O10-10] the last component's reply
        t > t0 ==> crate::ports::openraft::coupling::gstate::recorded_from(comps_log(l, c, src, u, v, seg, t0, t), l.len() as int, fae_resp(c, ent_comp(u, v, seg, t - 1))),   // [O10-13] in the new segments
    decreases t - t0,
{
    if t <= t0 {
        lemma_prefix_refl(l);
    } else {
        lemma_comps_log(l, c, src, u, v, seg, sc, t0, t - 1);
        let lp = comps_log(l, c, src, u, v, seg, t0, t - 1);
        lemma_comps_step(lp, c, src, u, v, seg, sc, t0, replay(l), t - 1);
        lemma_prefix_trans(l, lp, comps_log(l, c, src, u, v, seg, t0, t));
        assert(lp.len() >= l.len());
    }
}


/// [O4-4] An accept with no entry in the view: one entry-less component at the request's prev, or at the
/// initialization entry the request starts with.
pub open spec fn empty_comp(u: Set<u64>, v: VoteOf, seg: LogSegment) -> LRaftMessage {
    comp_msg(u, v, if seg.entries.len() > 0 { Some(seg.entries@[0].log_id) } else { seg.prev_log_id }, None)
}

/// [O4-4] The state after an accept: its components (`comps_post`), or the one entry-less component.
pub open spec fn acc_post(c: LConstants, s0: LState, u: Set<u64>, v: VoteOf, seg: LogSegment, sc: int, t0: int) -> LState {
    if t0 < seg.entries.len() { comps_post(c, s0, u, seg.entries@, sc, t0, seg.entries.len() as int) } else { fae_post(c, s0, empty_comp(u, v, seg)) }
}

impl RaftState {
    /// [O4-4] The accept's components: `LFollowerAppendEntries` for each entry from `t0` on (index 0 is outside the
    /// view), or for one entry-less component when there is none.
    #[verifier::rlimit(40)]   // [O12-3] the wider `log_ok` and the extension's role conditions (the default was at its edge)
    #[verifier::spinoff_prover]
    pub fn ghost_accept_comps(&mut self, Ghost(src): Ghost<int>, Ghost(u): Ghost<Set<u64>>, Ghost(v): Ghost<VoteOf>, Ghost(seg): Ghost<LogSegment>, Ghost(sc): Ghost<int>, Ghost(t0): Ghost<int>)
        requires
            old(self).log_ok(),
            fully_closed(old(self).glog()),
            comps_ok(replay(old(self).glog()), u, v, seg, sc, t0),
            old(self).gc().init_config != Set::<int>::empty(), old(self).gc().conf_eager,   // [O8-3d] K1, S9's use-at-once discipline
            old(self).dep_now() is Some,   // [O12-3] the append's io is accepted: the replies are held on it
        ensures
            crate::ports::openraft::raft_state::RaftState::log_grows_in(old(self), self, ae_reads(src, u, v, seg)), // [O11] the log only grows; [A20-7] the components read the request
            self.log_ok(),
            fully_closed(self.glog()),
            old(self).glog().is_prefix_of(self.glog()),
            replay(self.glog()) == acc_post(old(self).gc(), replay(old(self).glog()), u, v, seg, sc, t0),
            recvs_of(self.glog()) == recvs_of(old(self).glog()) + batch_map(u, v, seg, t0),   // [O10-13, T7b] one receive per component, in order
            crate::ports::openraft::coupling::gstate::recorded(self.glog(), ae_reply_view(u, old(self).gc().my_id, v, Ok(seg.seg_last()))),   // [O10-10] the reply the code sends
            crate::ports::openraft::coupling::sends::sent_from(self.glog(), old(self).glog().len() as int, src, ae_reply_view(u, old(self).gc().my_id, v, Ok(seg.seg_last()))),   // [A20-7] ... to the sender
            self.reply_bound(old(self).dep_now(), ae_reply_view(u, old(self).gc().my_id, v, Ok(seg.seg_last()))),   // [O10-13] IOMatch: raw-recorded, or owed by a ticket on the accepted io
            RaftState::raw_grows(old(self), self), RaftState::bounds_kept(old(self), self),
            ({
                let p = acc_post(old(self).gc(), replay(old(self).glog()), u, v, seg, sc, t0);
                *self == (RaftState { gs: GhostState {
                    tl: self.gs.tl,
                    ..old(self).gs }, ..*old(self) })
            }),
    {
        let ghost l = self.glog();
        let ghost c = self.gs.c@;
        let ghost s0 = replay(l);
        let ghost k = seg.entries.len() as int;
        let ghost m = empty_comp(u, v, seg);
        let ghost l2 = if t0 < k { comps_log(l, c, src, u, v, seg, t0, k) } else { fae_seg(l, c, src, m) };
        proof {
            if t0 < k {
                lemma_comps_log(l, c, src, u, v, seg, sc, t0, k);
                lemma_batch_map(l, c, src, u, v, seg, t0, k);   // [O10-13, T7b]
                assert(recvs_of(l) + Seq::new((k - t0) as nat, |i: int| ent_comp(u, v, seg, t0 + i)) =~= recvs_of(l) + batch_map(u, v, seg, t0));
            } else {
                assert(fae_ok(s0, m));
                lemma_fae_seg(l, c, src, m);
                assert(fae_post(c, s0, m).log == s0.log);
                lemma_recvs_of_segment(l, Entry::Recv(src, m), fae_sets(c, s0, m), seq![(src, fae_resp(c, m))], fae_label(m));   // [O10-13, T7b]
                assert(recvs_of(l).push(m) =~= recvs_of(l) + batch_map(u, v, seg, t0));
            }
            // [O10-10] the last component's recorded reply is the view of the code's reply `Ok(seg.last())`
            let es = seg.entries@;
            if t0 < k {
                let mk = ent_comp(u, v, seg, k - 1);
                if k - 1 > 0 { assert(es[k - 1].log_id.index == es[k - 2].log_id.index + 1); }
                assert(fae_resp(c, mk) == ae_reply_view(u, c.my_id, v, Ok(seg.seg_last())));
            } else {
                assert(fae_resp(c, m) == ae_reply_view(u, c.my_id, v, Ok(seg.seg_last())));
            }
        }
        let ghost p = acc_post(c, s0, u, v, seg, sc, t0);
        let ghost reply = ae_reply_view(u, c.my_id, v, Ok(seg.seg_last()));
        proof { assert(crate::ports::openraft::coupling::gstate::recorded_from(l2, l.len() as int, reply)); }
        proof { assert(replay(l2).current_term == s0.current_term); }   // [O12-2] the components keep the term (the step down was its own ticket)
        proof { assert(replay(l2).role is Follower); }   // [O12-3] the components leave the node a follower
        proof {   // [A20-7] the new receipts are the request's components
            if t0 < k { lemma_comps_log_recvs(l, c, src, u, v, seg, t0, k); }
            else {
                lemma_ae_reads_has(src, u, v, seg, 0);
                lemma_prefix_refl(l);
                crate::ports::openraft::coupling::segment::lemma_recvs_in_segment(l, l, Entry::Recv(src, m), fae_sets(c, s0, m), seq![(src, fae_resp(c, m))], fae_label(m), ae_reads(src, u, v, seg));
            }
        }
        self.ghost_extend(Ghost(l2), Ghost(self.dep_now()));   // [O10-13] the host holds the replies until the accepted io flushes (`IOFlushed`): owed by the tickets
        proof {
            reveal(RaftState::extend_sends_bound); reveal(RaftState::tick_post);
            let k = choose|k: int| #![trigger l2[k]] l.len() <= k < l2.len() && l2[k] is Send && l2[k]->Send_1 == reply;
            assert(self.reply_bound(old(self).dep_now(), reply));
        }
    }
}

/// [O4-4] The accept's first component in the view: 1 when the request starts with the initialization entry (index 0,
/// outside the view), else 0.
pub open spec fn acc_t0(seg: LogSegment) -> int {
    if seg.entries.len() > 0 && seg.entries@[0].log_id.index == 0 { 1 } else { 0 }
}

/// [O4-4] Where the spec's log is cut: the code's first conflict, or past the initialization entry when that is what
/// conflicts (the log above index 0 is then empty: `lemma_accept_comps`).
pub open spec fn acc_sc(st: RaftState, seg: LogSegment) -> int {
    let r = first_conflict(st, seg.entries@, 0);
    if r < acc_t0(seg) { acc_t0(seg) } else { r }
}

/// [O4-4] A present id at index 1 or above is this log's.
pub proof fn lemma_present(st: RaftState, x: LogIdOf)
    requires
        st.log_ids.wf(), st.commit_in(), st.log_ids_agree(st.gview()), st.ids_agree_at(x), present_at(st, x), x.index >= 1,
        st.log_ids.last_index_view() < u64::MAX,
    ensures
        st.id_here(x),
        st.log_ids.holds_index(x.index as int) ==> st.log_ids.leader_at(x.index as int) == x.leader_id,
        x.index as int <= st.log_ids.last_index_view(),
{
    reveal(crate::ports::openraft::engine::LogIdList::wf);
    if let Some(c) = st.io_state.apply_progress.accepted {
        assert(c.index as int <= st.log_ids.last_index_view());
    }
    lemma_at_view_holds(st.log_ids, x.index as int);
    if st.log_ids.at_view(x.index as int) == Some(x) {
        assert(replay(st.glog()).log[x.index - 1].term == enc(st.universe(), st.log_ids.leader_at(x.index as int).term, st.log_ids.leader_at(x.index as int).node_id));
    }
}

impl Engine {
    /// [O4-4] What an accepted request needs of the spec (`comps_ok`), read off the code's checks: the prev matched
    /// (`ensure_log_consecutive`), the entries before the first conflict are present, the conflicting one is not.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(30)]   // [OCH-12] at the default limit's edge before; over it once `log_ok` gained `quiet`
    pub(crate) proof fn lemma_accept_comps(mid: Engine, v: VoteOf, seg: LogSegment)
        requires
            mid.inv(),
            mid.ae_req_ok(v, seg),
            Engine::append_request_ok(mid.state, seg),
            mid.state.vote.data == v, mid.leader is None, mid.candidate is None,
            mid.state.has_room(),
            seg.prev_log_id matches Some(p) ==> present_at(mid.state, p),
        ensures ({
            let st = mid.state;
            let u = st.universe();
            let es = seg.entries@;
            let k = es.len() as int;
            let t0 = acc_t0(seg);
            let scc = first_conflict(st, es, 0);
            let sc = acc_sc(st, seg);
            let base = replay(st.glog()).log;
            &&& comps_ok(replay(st.glog()), u, v, seg, sc, t0)
            &&& 0 <= scc <= k
            &&& scc < t0 ==> base.len() == 0 && st.io_state.apply_progress.accepted is None && st.log_ids.at_view(0) is None
            &&& (scc >= t0 && scc < k && st.log_ids.purged is None) ==> st.log_ids.at_view(0) is Some
            &&& (scc >= t0 && scc < k && es[scc].log_id.index >= 2) ==> base[es[scc].log_id.index - 2].term <= ent_view(u, es[scc]).term
            &&& forall|i: int| #![trigger es[i]] t0 <= i < k ==> es[i].log_id.index >= 1
        }),
    {
        hide(crate::protocol::ghost_log_core::replay);   // [StateMatch 1b] the body needs no unfolding of it
        hide(crate::ports::openraft::raft_state::RaftState::quiet);   // [OCH-12] nor of the tickets' part of the invariant
        reveal(Engine::wf); reveal(crate::ports::openraft::raft_state::RaftState::wf); reveal(crate::ports::openraft::engine::LogIdList::wf);
        let st = mid.state;
        let u = st.universe();
        let es = seg.entries@;
        let k = es.len() as int;
        let t0 = acc_t0(seg);
        let scc = first_conflict(st, es, 0);
        let sc = acc_sc(st, seg);
        let base = replay(st.glog()).log;
        let s0 = replay(st.glog());
        let ids = st.log_ids;
        assert(s0 == mid.alpha());
        lemma_first_conflict(st, es, 0);
        lemma_at_view_beyond(ids);
        lemma_at_view_last(ids);
        assert(u.len() >= 1) by { vstd::set_lib::lemma_set_empty_equivalency_len(u); assert(u.contains(mid.config.id)); }
        // the entries: consecutive, at indices from the prev's next on
        assert forall|i: int, j: int| #![trigger es[i], es[j]] 0 < i < k && j == i - 1 implies es[i].log_id.index == es[j].log_id.index + 1 by {
            assert(seg.entries[i].log_id_spec().index == seg.entries[j].log_id_spec().index + 1);
        }
        if k > 0 {
            assert(seg.entries[0].log_id_spec().index == <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&seg.prev_log_id));
            assert(es[0].log_id.index < u64::MAX) by { assert(seg.entries[0].log_id_spec().index < u64::MAX); }
        }
        assert forall|i: int| #![trigger es[i]] t0 <= i < k implies es[i].log_id.index >= 1 by {
            if i > 0 { lemma_es_index(es, 0, i); }
        }
        assert forall|i: int| #![trigger es[i]] 0 <= i < k implies es[i].log_id.index < u64::MAX && (es[i].log_id.index >= 1 ==> ent_view(u, es[i]).term >= 1) by {
            assert(seg.entries[i].log_id_spec().index < u64::MAX);
            assert(log_id_wf(u, Some(seg.entries@[i].log_id)));
            lemma_enc_order(u, es[i].log_id.leader_id.term, es[i].log_id.leader_id.node_id, es[i].log_id.leader_id.term, es[i].log_id.leader_id.node_id);
        }
        // the prev lies within the log, and matches (or lies below the commit)
        if let Some(p) = seg.prev_log_id {
            assert(st.ids_agree_at(p));
            if p.index >= 1 {
                lemma_present(st, p);
                assert(base[p.index - 1].term == enc(u, p.leader_id.term, p.leader_id.node_id));
            }
        }
        // the entries before the conflict are in the log, at their terms
        assert forall|i: int| #![trigger es[i]] t0 <= i < sc implies es[i].log_id.index <= base.len() && base[es[i].log_id.index - 1].term == ent_view(u, es[i]).term by {
            assert(present_at(st, es[i].log_id));
            assert(st.ids_agree_at(seg.entries@[i].log_id));
            lemma_present(st, es[i].log_id);
        }
        if scc < t0 {
            // the initialization entry is not here: nothing is committed, index 0 is not held (K2: index 0 holds the one
            // initialization entry), so nothing is purged and the log above index 0 is empty
            assert(scc == 0 && t0 == 1);
            assert(!present_at(st, es[0].log_id));
            assert(st.io_state.apply_progress.accepted is None);
            assert(st.ids_agree_at(seg.entries@[0].log_id));
            assert(ids.at_view(0) is None);
            if let Some(pp) = ids.purged {
                assert(pp.index as int <= st.commit_view());
                assert(ids.at_view(pp.index as int) is Some);
            }
            assert(ids.last_index_view() == 0);
        }
        if sc < k {
            let e = es[sc];
            let idx = e.log_id.index as int;
            if scc >= t0 {
                assert(!present_at(st, e.log_id));
                assert(idx >= 1);
                assert(idx - 1 >= st.commit_view()) by {
                    if let Some(c) = st.io_state.apply_progress.accepted { assert(c.index < u64::MAX); }
                }
                // one past the log at most
                if sc > t0 {
                    assert(present_at(st, es[sc - 1].log_id));
                    assert(st.ids_agree_at(seg.entries@[sc - 1].log_id));
                    assert(es[sc - 1].log_id.index >= 1);
                    lemma_present(st, es[sc - 1].log_id);
                    assert(es[sc].log_id.index == es[sc - 1].log_id.index + 1);
                } else if t0 == 0 {
                    assert(sc == 0);
                    assert(seg.prev_log_id is Some);
                }
                assert(idx - 1 <= base.len());
                if idx - 1 < base.len() {
                    // another log id at the conflicting entry's index: another leader, another spec term
                    lemma_at_view_holds(ids, idx);
                    if let Some(pp) = ids.purged { assert(pp.index as int <= st.commit_view()); }
                    assert(ids.holds_index(idx));
                    let l = ids.leader_at(idx);
                    assert(ids.at_view(idx) != Some(e.log_id));
                    assert(l != e.log_id.leader_id);
                    assert(base[idx - 1].term == enc(u, l.term, l.node_id));
                    assert(log_id_wf(u, Some(seg.entries@[sc].log_id)));
                    lemma_enc_order(u, l.term, l.node_id, e.log_id.leader_id.term, e.log_id.leader_id.node_id);
                    lemma_enc_order(u, e.log_id.leader_id.term, e.log_id.leader_id.node_id, l.term, l.node_id);
                }
                // the junction: the entry below the cut is at most the conflicting one's term
                if idx >= 2 {
                    if sc > t0 {
                        let q = es[sc - 1];
                        crate::ports::openraft::shims::verus_glue::lemma_log_id_order(e.log_id, q.log_id);
                        assert(<LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&seg.entries[sc].log_id_spec(), &seg.entries[sc - 1].log_id_spec()) == Some(core::cmp::Ordering::Greater));
                        assert(log_id_wf(u, Some(seg.entries@[sc - 1].log_id)));
                        crate::ports::openraft::coupling::vote::lemma_log_id_ge(u, Some(e.log_id), Some(q.log_id));
                    } else {
                        assert(t0 == 0 && sc == 0);
                        let p = seg.prev_log_id.unwrap();
                        assert(p.index as int == idx - 1);
                    }
                }
                // an unpurged log that reaches the conflict holds the initialization entry
                if ids.purged is None && ids.at_view(0) is None {
                    assert(ids.last_index_view() == 0 && st.io_state.apply_progress.accepted is None);
                    assert(idx == 1);
                    if sc == 0 {
                        let p = seg.prev_log_id.unwrap();
                        assert(st.ids_agree_at(p));
                    } else {
                        assert(sc == 1);
                        assert(present_at(st, es[0].log_id));
                        assert(st.ids_agree_at(seg.entries@[0].log_id));
                    }
                }
            } else {
                assert(sc == 1 && idx == 1);
            }
        }
        assert(comps_ok(s0, u, v, seg, sc, t0));
    }
}


/// [O8-3d] `FollowingHandler::append_entries`'s effect on the membership: the cut at the first conflict (when the log
/// holds its index), then the batch's last two membership entries; B row 25: the conflict lies above the committed
/// membership.
pub open spec fn acc_mem_rel(st: RaftState, ms: crate::ports::openraft::type_config::alias::MembershipStateOf, seg: LogSegment) -> bool {
    let es = seg.entries@;
    let fc = first_conflict(st, es, 0);
    &&& fc == es.len() ==> ms == st.membership_state
    &&& fc < es.len() ==> crate::ports::openraft::coupling::member::mem_appended(
            crate::ports::openraft::coupling::member::mem_cut_if(st.membership_state, es[fc].log_id.index as int, st.log_ids.at_view(es[fc].log_id.index as int) is Some),
            ms, es.subrange(fc, es.len() as int))
    &&& fc < es.len() ==> es[fc].log_id.index as int >= <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&(*st.membership_state.committed).log_id)
}

/// [contract audit, B rows 12 and 21] The accept keeps the memberships' log ids this log's: what the cut keeps lies
/// below the conflict (the committed membership; the effective one unless the cut reverts it to the committed one),
/// and the batch's membership entries are held at their ids. The conflict is past the commit, so past the purged id.
#[verifier::spinoff_prover]
pub proof fn lemma_acc_mem_ids(st: RaftState, post: RaftState, seg: LogSegment)
    requires
        st.mem_ids_in(), st.log_ids.wf(), st.commit_in(), st.has_room(),
        acc_ids(st, post.log_ids, seg),
        acc_mem_rel(st, post.membership_state, seg),
    ensures post.mem_ids_in(),
{
    reveal(crate::ports::openraft::engine::LogIdList::wf);
    let es = seg.entries@;
    let fc = first_conflict(st, es, 0);
    let l0 = st.log_ids;
    let ids = post.log_ids;
    lemma_first_conflict(st, es, 0);
    lemma_at_view_beyond(l0);
    if fc < es.len() {
        let cut = es[fc].log_id.index as int;
        let held = l0.at_view(cut) is Some;
        let ms0 = st.membership_state;
        let c = crate::ports::openraft::coupling::member::mem_cut_if(ms0, cut, held);
        assert(!present_at(st, es[fc].log_id));
        reveal(accepted_ids);
        // a kept id below the conflict stays
        assert forall|x: LogIdOf| crate::ports::openraft::coupling::member::id_in(l0, x) && (x.index as int) < cut
            implies #[trigger] crate::ports::openraft::coupling::member::id_in(ids, x) by {
            if x.index >= 1 && l0.at_view(x.index as int) == Some(x) { assert(ids.at_view(x.index as int) == l0.at_view(x.index as int)); }
        }
        // what the cut keeps lies below the conflict (or at index 0)
        if let Some(x) = (*ms0.committed).log_id { assert((x.index as int) < cut); }
        if let Some(x) = (*c.effective).log_id {
            if !(held && ((*ms0.effective).log_id matches Some(e) && cut <= e.index)) {
                assert((*c.effective).log_id == (*ms0.effective).log_id);
                if x.index >= 1 && (x.index as int) >= cut {
                    // not held at the conflict, yet held (or purged) at or above it: impossible past the purged id
                    if let Some(a) = st.io_state.apply_progress.accepted { assert(a.index as int + 1 <= cut); }
                    assert(false);
                }
            }
        }
        // the batch's membership entries are held at their ids
        let es2 = es.subrange(fc, es.len() as int);
        crate::ports::openraft::coupling::member::lemma_back_mems_facts(es2, 0);
        let p = crate::ports::openraft::coupling::member::back_mems(es2, 0);
        assert forall|k: int| 0 <= k < p.len() implies ids.at_view(es2[#[trigger] p[k]].log_id.index as int) == Some(es2[p[k]].log_id) by {
            assert(es2[p[k]] == es[fc + p[k]]);
        }
    }
}

/// [O8-3d] The state the accept's cut leaves: the membership `mem_cut_if` gives, the log's kept prefix.
pub(crate) open spec fn acc_b1(mid: Engine, seg: LogSegment) -> RaftState {
    let st = mid.state;
    let es = seg.entries@;
    let idx = es[first_conflict(st, es, 0)].log_id.index as int;
    RaftState {
        membership_state: crate::ports::openraft::coupling::member::mem_cut_if(st.membership_state, idx, st.log_ids.at_view(idx) is Some),
        gs: GhostState { ..st.gs },
        ..st
    }
}

/// [StateMatch 1b] The spec state of the accept's cut (`acc_b1`, whose code state it goes with): the log's kept
/// prefix, the rest of the replay unchanged. The cut is not in the ghost log, so it is an argument of the predicates.
pub(crate) open spec fn acc_b1_s(mid: Engine, seg: LogSegment) -> LState {
    LState { log: replay(mid.state.glog()).log.take(acc_cut(mid, seg)), ..replay(mid.state.glog()) }
}

/// [O4-4] What the accept's ghost proofs assume of the request and the state before it.
pub(crate) open spec fn acc_req(mid: Engine, v: VoteOf, seg: LogSegment) -> bool {
    &&& mid.inv()
    &&& mid.ae_req_ok(v, seg)
    &&& Engine::append_request_ok(mid.state, seg)
    &&& mid.state.vote.data == v && mid.leader is None && mid.candidate is None
    &&& mid.pre_candidate is None   // [contract audit, B row 24] the accepted vote closed the Pre-Vote round
    &&& mid.state.has_room()
    &&& seg.prev_log_id matches Some(p) ==> present_at(mid.state, p)
}

/// [O4-4] `FollowingHandler::append_entries`'s effect on the log ids.
pub open spec fn acc_ids(st: RaftState, ids: crate::ports::openraft::engine::LogIdList<crate::ports::openraft::type_config::alias::CommittedLeaderIdOf>, seg: LogSegment) -> bool {
    let r = first_conflict(st, seg.entries@, 0);
    &&& ids.wf()
    &&& ids.purged == st.log_ids.purged
    &&& r == seg.entries.len() ==> ids == st.log_ids
    &&& r < seg.entries.len() ==> accepted_ids(st.log_ids, ids, seg.entries@, r)
}

/// [O4-4] The spec log after the accept.
pub(crate) open spec fn acc_glog(mid: Engine, v: VoteOf, seg: LogSegment) -> Seq<LLogEntry> {
    acc_post(mid.state.gc(), replay(mid.state.glog()), mid.state.universe(), v, seg, acc_sc(mid.state, seg), acc_t0(seg)).log
}

/// [O4-4] Where the spec log is cut (its length when nothing conflicts).
pub(crate) open spec fn acc_cut(mid: Engine, seg: LogSegment) -> int {
    let sc = acc_sc(mid.state, seg);
    if sc < seg.entries.len() { seg.entries@[sc].log_id.index - 1 } else { replay(mid.state.glog()).log.len() as int }
}

impl Engine {
    /// [O4-4] The spec log after the accept: the base below the cut, the request's entries from the cut on; as long as
    /// the log ids.
    #[verifier::spinoff_prover]
    pub(crate) proof fn lemma_acc_log(mid: Engine, v: VoteOf, seg: LogSegment, ids: crate::ports::openraft::engine::LogIdList<crate::ports::openraft::type_config::alias::CommittedLeaderIdOf>)
        requires acc_req(mid, v, seg), acc_ids(mid.state, ids, seg),
        ensures ({
            let st = mid.state;
            let u = st.universe();
            let es = seg.entries@;
            let k = es.len() as int;
            let sc = acc_sc(st, seg);
            let scc = first_conflict(st, es, 0);
            let cut = acc_cut(mid, seg);
            let base = replay(st.glog()).log;
            let g2 = acc_glog(mid, v, seg);
            &&& g2.len() == ids.last_index_view()
            &&& scc == k ==> g2 == base && ids == st.log_ids
            &&& scc < k ==> {
                &&& 0 <= cut <= base.len() && (sc < k ==> cut == es[sc].log_id.index - 1)
                &&& (scc < acc_t0(seg) ==> base.len() == 0)
                &&& forall|q: int| #![trigger g2[q]] 0 <= q < cut ==> g2[q] == base[q]
                &&& forall|q: int| #![trigger g2[q]] cut <= q < g2.len() ==> g2[q] == ent_view(u, es[sc + (q - cut)]) && sc <= sc + (q - cut) < k
                        && es[sc + (q - cut)].log_id.index as int == q + 1 && ids.at_view(q + 1) == Some(es[sc + (q - cut)].log_id)
                &&& scc >= acc_t0(seg) ==> forall|j: int| #![trigger ids.at_view(j)] j <= cut ==> ids.at_view(j) == st.log_ids.at_view(j)
                &&& ids.last_spec() == Some(es[k - 1].log_id)
            }
        }),
    {
        // [contract audit, B row 24] parts of the invariant the accept's log does not read: hidden (as in `lemma_acc_agree`;
        // the function tipped past the default limit when the invariant gained `commit_not_due` and `round_member`)
        hide(RaftState::commit_not_due); hide(RaftState::cc_vote_ok); hide(Engine::round_member);
        hide(Engine::leader_ids_ok); hide(Engine::leader_durable_ok); hide(Engine::leader_match_ok); hide(Engine::leader_held_ok);
        hide(Engine::tally_ok); hide(Engine::qs_inv); hide(Engine::wire_ok);
        hide(crate::ports::openraft::coupling::sends::sends_ok);
        reveal(accepted_ids); reveal(crate::ports::openraft::engine::LogIdList::wf);
        Engine::lemma_accept_comps(mid, v, seg);
        let st = mid.state;
        let u = st.universe();
        let es = seg.entries@;
        let k = es.len() as int;
        let t0 = acc_t0(seg);
        let sc = acc_sc(st, seg);
        let scc = first_conflict(st, es, 0);
        let cut = acc_cut(mid, seg);
        let base = replay(st.glog()).log;
        let g2 = acc_glog(mid, v, seg);
        let pre_ids = st.log_ids;
        reveal(Engine::wf); reveal(crate::ports::openraft::raft_state::RaftState::wf);
        lemma_at_view_beyond(ids);
        lemma_at_view_last(ids);
        assert(replay(st.glog()) == mid.alpha());
        if scc == k {
            assert(sc == k);
            if t0 >= k { assert(g2 == base); }
        } else {
            if sc < k { lemma_es_index(es, sc, k - 1); }
            if scc < t0 { assert(base.len() == 0); assert(cut == 0); }
            if t0 < k {
                assert(g2 =~= base.take(cut) + es.subrange(sc, k).map_values(|e: EntryT| ent_view(u, e)));
            } else {
                assert(k == 1 && t0 == 1 && es[0].log_id.index == 0 && g2 == base && base.len() == 0);
            }
            assert(g2.len() == es[k - 1].log_id.index);
            assert forall|q: int| #![trigger g2[q]] cut <= q < g2.len() implies g2[q] == ent_view(u, es[sc + (q - cut)]) && sc <= sc + (q - cut) < k
                && es[sc + (q - cut)].log_id.index as int == q + 1 && ids.at_view(q + 1) == Some(es[sc + (q - cut)].log_id) by {
                let t = sc + (q - cut);
                lemma_es_index(es, sc, t);
                lemma_es_index(es, t, k - 1);
            }
            if scc >= t0 {
                assert forall|j: int| #![trigger ids.at_view(j)] j <= cut implies ids.at_view(j) == pre_ids.at_view(j) by {}
            }
        }
    }
}

/// [O4-4] The state after the accept, as the lemmas below read it.
pub(crate) open spec fn acc_state(mid: Engine, v: VoteOf, seg: LogSegment, post: RaftState) -> bool {
    &&& acc_req(mid, v, seg)
    &&& acc_ids(mid.state, post.log_ids, seg)
    &&& replay(post.glog()).log == acc_glog(mid, v, seg)
    &&& replay(post.glog()).durable_len == replay(post.glog()).log.len()
    &&& post.gs.universe == mid.state.gs.universe
    &&& post.vote == mid.state.vote
    &&& post.io_state.apply_progress == mid.state.io_state.apply_progress
}

impl Engine {
    /// [O4-4] After the accept, the shadow log agrees with the log ids, and the gate holds.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(150)]
    #[verifier::spinoff_prover]
    pub(crate) proof fn lemma_acc_agree(mid: Engine, v: VoteOf, seg: LogSegment, post: RaftState)
        requires acc_state(mid, v, seg, post),
        ensures post.log_ids_agree(post.gview()), post.gate_log(post.gview()),
    {
        // [O10-15] parts of the invariant a follower's accept does not read: hidden, so the solver does not unfold them
        // (the function sat at its rlimit's edge and tipped when the leader invariant grew a clause)
        hide(Engine::leader_ids_ok); hide(Engine::leader_durable_ok); hide(Engine::leader_match_ok); hide(Engine::leader_held_ok);   // [StateMatch 2] `leader_ok`'s four parts
        hide(Engine::tally_ok);
        hide(Engine::qs_inv);
        hide(Engine::wire_ok);
        hide(crate::ports::openraft::coupling::sends::sends_ok);
        hide(crate::ports::openraft::raft_state::RaftState::log_ok);
        reveal(crate::ports::openraft::engine::LogIdList::wf); reveal(Engine::wf); reveal(crate::ports::openraft::raft_state::RaftState::wf);
        Engine::lemma_accept_comps(mid, v, seg);
        Engine::lemma_acc_log(mid, v, seg, post.log_ids);
        let st = mid.state;
        let u = st.universe();
        let es = seg.entries@;
        let k = es.len() as int;
        let t0 = acc_t0(seg);
        let sc = acc_sc(st, seg);
        let scc = first_conflict(st, es, 0);
        let cut = acc_cut(mid, seg);
        let base = replay(st.glog()).log;
        let g2 = replay(post.glog()).log;
        let ids = post.log_ids;
        let pre_ids = st.log_ids;
        assert forall|q: int| #![trigger g2[q]] 0 <= q < g2.len() && ids.holds_index(q + 1) implies
            g2[q].term == enc(u, ids.leader_at(q + 1).term, ids.leader_at(q + 1).node_id)
            && u.contains(ids.leader_at(q + 1).node_id) && ids.leader_at(q + 1).term > 0 by {
            lemma_at_view_holds(ids, q + 1);
            if scc == k {
            } else if q < cut {
                assert(scc >= t0);
                assert(ids.at_view(q + 1) == pre_ids.at_view(q + 1));
                lemma_at_view_holds(pre_ids, q + 1);
            } else {
                let t = sc + (q - cut);
                assert(log_id_wf(u, Some(seg.entries@[t].log_id)));
            }
        }
        assert forall|q: int| #![trigger g2[q]] 0 <= q < g2.len() implies g2[q].term >= 1 by {
            if scc < k && q >= cut {
                let t = sc + (q - cut);
                assert(es[t].log_id.index >= 1);
            } else {
                assert(g2[q] == base[q]);
            }
        }
        if scc < k {
            assert(log_id_wf(u, Some(seg.entries@[k - 1].log_id)));
            if scc >= t0 {
                assert(ids.at_view(0) == pre_ids.at_view(0));
            } else {
                lemma_at_view_last(ids);
                assert(es[0].log_id.index == 0);
                assert(ids.at_view(0) == Some(es[0].log_id)) by { reveal(accepted_ids); }
                assert(log_id_wf(u, Some(seg.entries@[0].log_id)));
            }
        }
    }

    /// [O4-4] After the accept, the shadow log's terms do not decrease and stay at most the current term.
    pub(crate) proof fn lemma_acc_mono(mid: Engine, v: VoteOf, seg: LogSegment, post: RaftState)
        requires acc_state(mid, v, seg, post),
        ensures post.log_mono(post.gview()),
    {
        Engine::lemma_acc_mono_order(mid, v, seg, post);   // [O8-3] split for the limit
        Engine::lemma_acc_mono_bound(mid, v, seg, post);
    }

    #[verifier::spinoff_prover]
    #[verifier::rlimit(20)] // [F9] tipped past the default when the spec's `LReadReq` gained its tag (an encoding change only)
    pub(crate) proof fn lemma_acc_mono_order(mid: Engine, v: VoteOf, seg: LogSegment, post: RaftState)
        requires acc_state(mid, v, seg, post),
        ensures forall|i: int, j: int| #![trigger replay(post.glog()).log[i], replay(post.glog()).log[j]] 0 <= i < j < replay(post.glog()).log.len() ==> replay(post.glog()).log[i].term <= replay(post.glog()).log[j].term,
    {
        hide(Engine::coupled);   // [StateMatch 1b] not needed here; its view reads the replay
        hide(RaftState::commit_not_due);   // [contract audit, B row 24] not needed here (the limit)
        Engine::lemma_accept_comps(mid, v, seg);
        Engine::lemma_acc_log(mid, v, seg, post.log_ids);
        let st = mid.state;
        let u = st.universe();
        let es = seg.entries@;
        let k = es.len() as int;
        let sc = acc_sc(st, seg);
        let scc = first_conflict(st, es, 0);
        let cut = acc_cut(mid, seg);
        let base = replay(st.glog()).log;
        let g2 = replay(post.glog()).log;
        assert(st.log_mono(st.gview()));
        assert(u.finite()) by { reveal(Engine::wf); }
        assert forall|i: int, j: int| #![trigger g2[i], g2[j]] 0 <= i < j < g2.len() implies g2[i].term <= g2[j].term by {
            if scc < k && j >= cut {
                let tj = sc + (j - cut);
                if i >= cut {
                    let ti = sc + (i - cut);
                    Engine::lemma_es_terms(u, seg, ti, tj);
                } else {
                    Engine::lemma_es_terms(u, seg, sc, tj);
                    if cut >= 1 {
                        assert(base[cut - 1].term <= ent_view(u, es[sc]).term);
                        if i < cut - 1 { assert(base[i].term <= base[cut - 1].term); }
                    }
                }
            }
        }
    }

    #[verifier::spinoff_prover]
    pub(crate) proof fn lemma_acc_mono_bound(mid: Engine, v: VoteOf, seg: LogSegment, post: RaftState)
        requires acc_state(mid, v, seg, post),
        ensures forall|i: int| #![trigger replay(post.glog()).log[i]] 0 <= i < replay(post.glog()).log.len() ==> replay(post.glog()).log[i].term <= post.term_view(),
    {
        Engine::lemma_accept_comps(mid, v, seg);
        Engine::lemma_acc_log(mid, v, seg, post.log_ids);
        let st = mid.state;
        let u = st.universe();
        let es = seg.entries@;
        let k = es.len() as int;
        let sc = acc_sc(st, seg);
        let scc = first_conflict(st, es, 0);
        let cut = acc_cut(mid, seg);
        let base = replay(st.glog()).log;
        let g2 = replay(post.glog()).log;
        assert(st.log_mono(st.gview()));
        assert(u.finite()) by { reveal(Engine::wf); }
        assert forall|i: int| #![trigger g2[i]] 0 <= i < g2.len() implies g2[i].term <= post.term_view() by {
            if scc < k && i >= cut {
                let t = sc + (i - cut);
                assert(log_id_wf(u, Some(seg.entries@[t].log_id)));
            }
        }
    }

    /// [O4-5] After the accept, the snapshot and the purge target are still committed ids: the log keeps its ids up
    /// to the cut, and the commit lies below it.
    #[verifier::spinoff_prover]
    pub(crate) proof fn lemma_acc_snap(mid: Engine, v: VoteOf, seg: LogSegment, post: RaftState)
        requires acc_state(mid, v, seg, post),
            post.snapshot_meta == mid.state.snapshot_meta, post.purge_upto == mid.state.purge_upto,
        ensures post.snap_in(),
    {
        reveal(crate::ports::openraft::engine::LogIdList::wf); reveal(Engine::wf); reveal(crate::ports::openraft::raft_state::RaftState::wf);
        Engine::lemma_accept_comps(mid, v, seg);
        Engine::lemma_acc_log(mid, v, seg, post.log_ids);
        let st = mid.state;
        let es = seg.entries@;
        let k = es.len() as int;
        let t0 = acc_t0(seg);
        let scc = first_conflict(st, es, 0);
        let cut = acc_cut(mid, seg);
        if let Some(cm) = post.io_state.apply_progress.accepted {
            assert(st.lid_in(cm));
            if scc < k {
                assert(scc >= t0);
                assert((cm.index as int) <= cut);
            }
        }
        assert(post.commit_view() == st.commit_view());
        if scc < k && scc < t0 {
            // the initialization entry conflicts: this log holds nothing, so no snapshot and no purge target either
            assert(replay(st.glog()).log.len() == 0);
            assert(st.log_ids.at_view(0) is None);
            assert(st.log_ids.purged is None);
            assert(st.snapshot_meta.last_log_id is None);
            assert(st.purge_upto is None);
        } else {
            assert forall|j: int| #![trigger post.log_ids.at_view(j)] j <= st.commit_view() implies post.log_ids.at_view(j) == st.log_ids.at_view(j) by {
                if scc < k {
                    assert(post.commit_view() <= cut) by {
                        if let Some(cm) = post.io_state.apply_progress.accepted { assert(st.lid_in(cm)); }
                    }
                }
            }
            lemma_snap_keep(st, post);
        }
    }

    /// [O4-4] After the accept, the commit is still a log id of the log, and the last log id at most the vote's leader.
    #[verifier::spinoff_prover]
    pub(crate) proof fn lemma_acc_commit(mid: Engine, v: VoteOf, seg: LogSegment, post: RaftState)
        requires acc_state(mid, v, seg, post),
        ensures post.commit_in(), post.log_below_vote(),
    {
        reveal(crate::ports::openraft::engine::LogIdList::wf); reveal(Engine::wf); reveal(crate::ports::openraft::raft_state::RaftState::wf);
        broadcast use vstd::laws_cmp::group_laws_cmp;
        Engine::lemma_accept_comps(mid, v, seg);
        Engine::lemma_acc_log(mid, v, seg, post.log_ids);
        let st = mid.state;
        let u = st.universe();
        let es = seg.entries@;
        let k = es.len() as int;
        let t0 = acc_t0(seg);
        let scc = first_conflict(st, es, 0);
        let cut = acc_cut(mid, seg);
        let ids = post.log_ids;
        let pre_ids = st.log_ids;
        if let Some(cm) = post.io_state.apply_progress.accepted {
            assert(st.lid_in(cm));
            if scc < k {
                assert(scc >= t0);
                assert((cm.index as int) <= cut);
                assert(ids.at_view(cm.index as int) == pre_ids.at_view(cm.index as int));
                if cm.index >= 1 {
                    lemma_at_view_holds(ids, cm.index as int);
                    lemma_at_view_holds(pre_ids, cm.index as int);
                }
            }
        }
        if scc < k {
            let x = es[k - 1].log_id.leader_id;
            let w = v.leader_id;
            assert(log_id_wf(u, Some(seg.entries@[k - 1].log_id)));
            lemma_enc_order(u, x.term, x.node_id, w.term, w.node_id);
            lemma_enc_order(u, w.term, w.node_id, x.term, x.node_id);
        }
    }

    /// [O8-3d] The membership the cut leaves (`acc_b1`): `mem_ok` over the kept prefix, the spec's cut configuration.
    #[verifier::spinoff_prover]
    pub(crate) proof fn lemma_acc_mem_cut(mid: Engine, v: VoteOf, seg: LogSegment)
        requires
            acc_req(mid, v, seg),
            first_conflict(mid.state, seg.entries@, 0) < seg.entries.len(),
            seg.entries@[first_conflict(mid.state, seg.entries@, 0)].log_id.index as int >= <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&(*mid.state.membership_state.committed).log_id),
        ensures ({
            let st = mid.state;
            let b1 = acc_b1(mid, seg);
            &&& b1.mem_ok(acc_b1_s(mid, seg))
            &&& acc_b1_s(mid, seg).log == replay(st.glog()).log.take(acc_cut(mid, seg))
            &&& acc_cut(mid, seg) <= replay(st.glog()).log.len()
            &&& b1.gs.universe == st.gs.universe && b1.gs.c == st.gs.c
            &&& first_conflict(st, seg.entries@, 0) < acc_t0(seg) ==> replay(st.glog()).log.len() == 0 && acc_cut(mid, seg) == 0
            &&& first_conflict(st, seg.entries@, 0) >= acc_t0(seg) ==> conf_after_cut(st.gc(), replay(st.glog()), acc_cut(mid, seg)) == crate::ports::openraft::coupling::member::log_conf(st.gc(), acc_b1_s(mid, seg).log)
        }),
    {
        reveal(Engine::wf); reveal(crate::ports::openraft::raft_state::RaftState::wf); reveal(crate::ports::openraft::engine::LogIdList::wf);
        Engine::lemma_accept_comps(mid, v, seg);
        let st = mid.state;
        let c = st.gc();
        let es = seg.entries@;
        let k = es.len() as int;
        let t0 = acc_t0(seg);
        let sc = acc_sc(st, seg);
        let scc = first_conflict(st, es, 0);
        let cut = acc_cut(mid, seg);
        let base = replay(st.glog()).log;
        let s0 = replay(st.glog());
        let idx = es[scc].log_id.index as int;
        let held = st.log_ids.at_view(idx) is Some;
        let b1 = acc_b1(mid, seg);
        let g1 = base.take(cut);
        assert(s0 == mid.alpha());
        st.lemma_conf_of_log(st.gview());
        lemma_first_conflict(st, es, 0);
        lemma_at_view_beyond(st.log_ids);
        if scc < t0 {
            assert(idx == 0 && !held);
            assert(g1 =~= base);
            RaftState::lemma_mem_keep(st, b1, st.gview(), acc_b1_s(mid, seg));
        } else {
            assert(sc == scc && cut == idx - 1);
            if held {
                assert(cut < base.len());
                RaftState::lemma_cut_mem(st, b1, s0, cut, st.gview(), acc_b1_s(mid, seg));
            } else {
                if idx <= st.log_ids.last_index_view() {
                    lemma_at_view_holds(st.log_ids, idx);
                }
                assert(cut == base.len());
                assert(g1 =~= base);
                RaftState::lemma_mem_keep(st, b1, st.gview(), acc_b1_s(mid, seg));
            }
            b1.lemma_conf_of_log(acc_b1_s(mid, seg));
        }
    }

    /// [O8-3d] The batch's last two membership entries appended over the cut: `mem_ok` over the new log.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(30)]
    pub(crate) proof fn lemma_acc_mem_app(mid: Engine, v: VoteOf, seg: LogSegment, post: RaftState)
        requires
            acc_req(mid, v, seg),
            acc_ids(mid.state, post.log_ids, seg),
            post.gs.universe == mid.state.gs.universe, post.gs.c == mid.state.gs.c,
            replay(post.glog()).log == acc_glog(mid, v, seg),
            first_conflict(mid.state, seg.entries@, 0) < seg.entries.len(),
            acc_b1(mid, seg).mem_ok(acc_b1_s(mid, seg)),
            acc_b1_s(mid, seg).log == replay(mid.state.glog()).log.take(acc_cut(mid, seg)),
            acc_cut(mid, seg) <= replay(mid.state.glog()).log.len(),
            acc_b1(mid, seg).gs.universe == mid.state.gs.universe && acc_b1(mid, seg).gs.c == mid.state.gs.c,
            first_conflict(mid.state, seg.entries@, 0) < acc_t0(seg) ==> acc_cut(mid, seg) == 0,
            crate::ports::openraft::coupling::member::mem_appended(acc_b1(mid, seg).membership_state, post.membership_state,
                seg.entries@.subrange(first_conflict(mid.state, seg.entries@, 0), seg.entries.len() as int)),
        ensures post.mem_ok(post.gview()),
    {
        // [O10] the `hide(accepted_after_step_aside)` of O9 is gone: with the log layer an instance of the
        // library the function is no longer in this module's reachable set, and Verus 0.2026.10.12 panics on
        // hiding an undeclared function (ill-typed AIR, fuel variable); the rlimit attribute below replaces it.
        Engine::lemma_accept_comps(mid, v, seg);
        Engine::lemma_acc_log(mid, v, seg, post.log_ids);
        let st = mid.state;
        let u = st.universe();
        let c = st.gc();
        let es = seg.entries@;
        let k = es.len() as int;
        let t0 = acc_t0(seg);
        let sc = acc_sc(st, seg);
        let scc = first_conflict(st, es, 0);
        let cut = acc_cut(mid, seg);
        let g2 = acc_glog(mid, v, seg);
        let b1 = acc_b1(mid, seg);
        lemma_first_conflict(st, es, 0);
        let es2 = es.subrange(scc, k);
        assert forall|j: int| #![trigger es2[j]] 0 <= j < es2.len() implies es2[j].log_id.index as int == es2[0].log_id.index as int + j by {
            lemma_es_index(es, scc, scc + j);
        }
        assert(es2[es2.len() - 1] == es[k - 1]);
        assert(es2[0].log_id.index as int == acc_b1_s(mid, seg).log.len() + 1 || (es2[0].log_id.index == 0 && acc_b1_s(mid, seg).log.len() == 0)) by {
            if scc >= t0 { assert(sc == scc); }
        }
        assert forall|j: int| #![trigger es2[j]] 0 <= j < es2.len() && es2[j].log_id.index >= 1 implies
            g2[es2[j].log_id.index - 1].change == crate::ports::openraft::coupling::member::pay_change(u, es2[j].payload) by {
            lemma_es_index(es, scc, scc + j);
            let q = es2[j].log_id.index - 1;
            if scc >= t0 { assert(sc == scc); } else { assert(sc == 1 && scc == 0); lemma_es_index(es, 0, j); }
            assert(cut <= q < g2.len());
            assert(es[sc + (q - cut)] == es2[j]);
        }
        assert forall|j: int| #![trigger es2[j]] 0 <= j < es2.len() && es2[j].payload is Membership implies
            crate::ports::openraft::coupling::member::mem_wf(u, crate::ports::openraft::coupling::member::entry_mem(es2[j]))
            && (es2[j].log_id.index == 0 ==> crate::ports::openraft::coupling::member::mem_view(u, crate::ports::openraft::coupling::member::entry_mem(es2[j])) == (c.init_config, Set::<int>::empty())) by {
            assert(es2[j] == seg.entries@[scc + j]);
        }
        assert forall|p: int| #![trigger replay(post.glog()).log[p]] 0 <= p < acc_b1_s(mid, seg).log.len() implies replay(post.glog()).log[p] == acc_b1_s(mid, seg).log[p] by {}
        crate::ports::openraft::coupling::member::lemma_append_mem(b1, post, es2, acc_b1_s(mid, seg), post.gview());
    }

    /// [O8-3d] The accept's membership against the spec's: `mem_ok` over the new log, and the active configuration
    /// the components' (`comps_conf`: the cut's, then the last configuration entry placed).
    #[verifier::spinoff_prover]
    pub(crate) proof fn lemma_acc_mem(mid: Engine, v: VoteOf, seg: LogSegment, post: RaftState)
        requires
            acc_req(mid, v, seg),
            acc_ids(mid.state, post.log_ids, seg),
            post.gs.universe == mid.state.gs.universe, post.gs.c == mid.state.gs.c,
            replay(post.glog()).log == acc_glog(mid, v, seg),
            acc_mem_rel(mid.state, post.membership_state, seg),
        ensures ({
            let p = acc_post(mid.state.gc(), replay(mid.state.glog()), mid.state.universe(), v, seg, acc_sc(mid.state, seg), acc_t0(seg));
            &&& post.mem_ok(post.gview())
            &&& post.active_conf() == (p.config, p.outgoing)
            &&& post.eff_index() == p.conf_index
        }),
    {
        reveal(Engine::wf); reveal(crate::ports::openraft::raft_state::RaftState::wf); reveal(crate::ports::openraft::engine::LogIdList::wf);
        Engine::lemma_accept_comps(mid, v, seg);
        Engine::lemma_acc_log(mid, v, seg, post.log_ids);
        let st = mid.state;
        let u = st.universe();
        let c = st.gc();
        let es = seg.entries@;
        let k = es.len() as int;
        let t0 = acc_t0(seg);
        let sc = acc_sc(st, seg);
        let scc = first_conflict(st, es, 0);
        let s0 = replay(st.glog());
        assert(s0 == mid.alpha());
        st.lemma_conf_of_log(st.gview());
        lemma_first_conflict(st, es, 0);
        if t0 >= k {
            assert(fae_post(c, s0, empty_comp(u, v, seg)).config == s0.config);
        }
        let pp = acc_post(c, s0, u, v, seg, sc, t0);
        if scc == k {
            assert(post.membership_state == st.membership_state);
            RaftState::lemma_mem_keep(st, post, st.gview(), post.gview());
            assert(post.active_conf() == (pp.config, pp.outgoing) && post.eff_index() == pp.conf_index);
        } else {
            Engine::lemma_acc_mem_cut(mid, v, seg);
            Engine::lemma_acc_mem_app(mid, v, seg, post);
            post.lemma_conf_of_log(post.gview());
            assert(crate::ports::openraft::coupling::member::log_conf(c, replay(post.glog()).log) == (post.active_conf().0, post.active_conf().1, post.eff_index()));
            if t0 < k {
                assert forall|i: int| #![trigger es[i]] sc <= i < k implies es[i].log_id.index as int == es[sc].log_id.index as int + (i - sc) by {
                    lemma_es_index(es, sc, i);
                }
                if scc < t0 {
                    // the initialization entry conflicted: the log was empty, the cut leaves nothing, the initial configuration
                    assert(sc == 1 && replay(st.glog()).log.len() == 0 && es[1].log_id.index == 1);
                    assert(st.eff_index() == 0);
                    assert(s0.log.take(0) =~= Seq::<LLogEntry>::empty());
                    assert(conf_after_cut(c, s0, 0) == crate::ports::openraft::coupling::member::log_conf(c, s0.log.take(0)));
                }
                lemma_comps_conf_log(c, s0, u, es, sc, k);
                assert(replay(post.glog()).log == log_upto(s0.log, u, es, sc, k));
                assert((pp.config, pp.outgoing, pp.conf_index) == comps_conf(c, s0, u, es, sc, k));
            } else {
                // one entry, the initialization entry, over an empty log: the initial configuration stays
                assert(scc == 0 && t0 == 1 && k == 1 && replay(st.glog()).log.len() == 0);
                assert(replay(post.glog()).log.len() == 0);
                assert(post.eff_index() == 0);
                assert(st.eff_index() == 0);
                assert((pp.config, pp.outgoing, pp.conf_index) == (s0.config, s0.outgoing, s0.conf_index));
            }
            assert(post.active_conf() == (pp.config, pp.outgoing) && post.eff_index() == pp.conf_index);
        }
    }

    /// [S9 §4f] The spec's known-committed entry after the accept: unchanged when no configuration entry is placed in
    /// the view, else the second-to-last configuration entry of the new log.
    #[verifier::spinoff_prover]
    pub(crate) proof fn lemma_acc_cc_spec(mid: Engine, v: VoteOf, seg: LogSegment)
        requires acc_req(mid, v, seg),
            // B row 25: a conflicting entry lies above the committed membership entry
            first_conflict(mid.state, seg.entries@, 0) < seg.entries.len() ==> seg.entries@[first_conflict(mid.state, seg.entries@, 0)].log_id.index as int >= <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&(*mid.state.membership_state.committed).log_id),
        ensures ({
            let st = mid.state;
            let es = seg.entries@;
            let k = es.len() as int;
            let sc = acc_sc(st, seg);
            let s0 = replay(st.glog());
            let pp = acc_post(st.gc(), s0, st.universe(), v, seg, sc, acc_t0(seg));
            let placed = exists|j: int| #![trigger es[j]] sc <= j < k && es[j].payload is Membership;
            &&& s0.conf_committed == st.com_index()
            &&& first_conflict(st, es, 0) == k ==> pp.conf_committed == st.com_index()
            &&& first_conflict(st, es, 0) < k ==> pp.conf_committed == (if placed { second_last_conf_index(acc_glog(mid, v, seg)) } else { st.com_index() })
        }),
    {
        reveal(Engine::wf); reveal(crate::ports::openraft::raft_state::RaftState::wf); reveal(crate::ports::openraft::engine::LogIdList::wf);
        Engine::lemma_accept_comps(mid, v, seg);
        let st = mid.state;
        let u = st.universe();
        let c = st.gc();
        let es = seg.entries@;
        let k = es.len() as int;
        let t0 = acc_t0(seg);
        let sc = acc_sc(st, seg);
        let scc = first_conflict(st, es, 0);
        let cut = acc_cut(mid, seg);
        let s0 = replay(st.glog());
        let pp = acc_post(c, s0, u, v, seg, sc, t0);
        assert(s0 == mid.alpha());
        assert(c.conf_eager);
        st.lemma_conf_of_log(st.gview());
        lemma_first_conflict(st, es, 0);
        if t0 >= k {
            let m = empty_comp(u, v, seg);
            assert(!m->AppendEntries_has_entry);
            assert(ae_kept(s0, m->AppendEntries_prev_index, m->AppendEntries_entry_term, false) == s0.log.len());
            assert(pp.conf_committed == s0.conf_committed);
            return;
        }
        if scc == k { assert(sc == k); return; }
        Engine::lemma_acc_mem_cut(mid, v, seg);
        let idx = es[scc].log_id.index as int;
        // B row 25: the committed membership entry lies at or below the cut
        assert(st.com_index() <= cut) by {
            if scc >= t0 { assert(cut == idx - 1); } else { assert(cut == 0 && idx == 0); }
        }
        assert forall|i: int| #![trigger es[i]] sc <= i < k implies es[i].log_id.index as int == es[sc].log_id.index as int + (i - sc) by { lemma_es_index(es, sc, i); }
        if scc < t0 {
            assert(sc == 1 && replay(st.glog()).log.len() == 0 && es[1].log_id.index == 1);
            assert(st.eff_index() == 0);
            assert(s0.log.take(0) =~= Seq::<LLogEntry>::empty());
            assert(conf_after_cut(c, s0, 0) == crate::ports::openraft::coupling::member::log_conf(c, s0.log.take(0)));
        }
        lemma_comps_cc_log(c, s0, u, es, sc, k);
        assert(acc_glog(mid, v, seg) == log_upto(s0.log, u, es, sc, k));
        assert(conf_committed_after_cut(c, s0, es[sc].log_id.index - 1) == s0.conf_committed) by {
            assert(es[sc].log_id.index - 1 == cut || (scc < t0 && es[sc].log_id.index - 1 == 0));
        }
    }

    /// [S9 §4f] The port's known-committed entry after the accept, at the state level: the batch's last two membership
    /// entries (`mem_appended`) over the cut state `b1` give the second-to-last configuration entry of the new log when
    /// a membership entry above index 0 is among them; else the committed membership stays.
    #[verifier::spinoff_prover]
    pub(crate) proof fn lemma_appended_cc(b1: RaftState, b1s: LState, post: RaftState, es2: Seq<EntryT>, cut: int, placed: bool)
        requires
            b1.mem_ok(b1s), post.mem_ok(post.gview()),
            post.gs.universe == b1.gs.universe, post.gs.c == b1.gs.c,
            crate::ports::openraft::coupling::member::mem_appended(b1.membership_state, post.membership_state, es2),
            b1.eff_index() <= cut, b1.com_index() <= cut, b1s.log.len() == cut,
            es2.len() >= 1,
            forall|j: int| #![trigger es2[j]] 0 <= j < es2.len() ==> es2[j].log_id.index as int == es2[0].log_id.index as int + j,
            es2[0].log_id.index as int == cut + 1 || (es2[0].log_id.index == 0 && cut == 0),
            placed <==> exists|j: int| #![trigger es2[j]] 0 <= j < es2.len() && es2[j].log_id.index >= 1 && es2[j].payload is Membership,
        ensures post.com_index() == (if placed { second_last_conf_index(replay(post.glog()).log) } else { b1.com_index() }),
    {
        let p = crate::ports::openraft::coupling::member::back_mems(es2, 0);
        crate::ports::openraft::coupling::member::lemma_back_mems_facts(es2, 0);
        crate::ports::openraft::coupling::member::lemma_back_mems_only(es2, 0);
        if p.len() == 0 {
            assert(post.membership_state == b1.membership_state);
            assert(!placed) by {
                if placed {
                    let j = choose|j: int| #![trigger es2[j]] 0 <= j < es2.len() && es2[j].log_id.index >= 1 && es2[j].payload is Membership;
                    assert(<EntryT as crate::ports::openraft::entry::RaftEntry>::has_membership_spec(&es2[j]));
                }
            }
        } else {
            let p0 = p[0];
            let last = if p.len() == 2 { p[1] } else { p0 };
            assert(0 <= p0 <= last < es2.len());
            assert(crate::ports::openraft::coupling::member::stored_at(crate::ports::openraft::coupling::member::eff_of(post.membership_state), es2, last));
            assert(post.eff_index() == es2[last].log_id.index as int);
            if p.len() == 2 {
                assert(crate::ports::openraft::coupling::member::stored_at(crate::ports::openraft::coupling::member::com_of(post.membership_state), es2, p0));
                assert(post.com_index() == es2[p0].log_id.index as int);
                assert(post.com_index() < post.eff_index());
            } else {
                assert(post.membership_state.committed == b1.membership_state.effective);
                assert(post.com_index() == b1.eff_index());
            }
            if es2[last].log_id.index >= 1 {
                assert(placed) by { assert(es2[last].payload is Membership); }
                if p.len() == 1 { assert(post.com_index() < post.eff_index()) by { assert(es2[last].log_id.index as int > cut); } }
                post.lemma_mem_ok_second_last(post.gview());
            } else {
                // the initialization entry alone (index 0): no membership entry above index 0
                assert(last == p0 && es2[p0].log_id.index == 0 && p0 == 0);
                assert(p.len() == 1 && cut == 0);
                assert(!placed) by {
                    if placed {
                        let j = choose|j: int| #![trigger es2[j]] 0 <= j < es2.len() && es2[j].log_id.index >= 1 && es2[j].payload is Membership;
                        assert(<EntryT as crate::ports::openraft::entry::RaftEntry>::has_membership_spec(&es2[j]));
                        assert(j == p0);
                    }
                }
                assert(post.com_index() == b1.eff_index() && b1.eff_index() == 0 && b1.com_index() == 0);
            }
        }
    }

    /// [S9 §4f] The accept's cut state and appended entries, as `lemma_appended_cc` reads them.
    pub(crate) open spec fn acc_cc_facts(mid: Engine, seg: LogSegment, post: RaftState) -> bool {
        let st = mid.state;
        let es = seg.entries@;
        let k = es.len() as int;
        let scc = first_conflict(st, es, 0);
        let cut = acc_cut(mid, seg);
        let b1 = acc_b1(mid, seg);
        let es2 = es.subrange(scc, k);
        &&& b1.mem_ok(acc_b1_s(mid, seg)) && post.mem_ok(post.gview())
        &&& post.gs.universe == b1.gs.universe && post.gs.c == b1.gs.c
        &&& crate::ports::openraft::coupling::member::mem_appended(b1.membership_state, post.membership_state, es2)
        &&& b1.eff_index() <= cut && b1.com_index() <= cut && acc_b1_s(mid, seg).log.len() == cut
        &&& b1.com_index() == st.com_index()
        &&& es2.len() >= 1
        &&& forall|j: int| #![trigger es2[j]] 0 <= j < es2.len() ==> es2[j].log_id.index as int == es2[0].log_id.index as int + j
        &&& es2[0].log_id.index as int == cut + 1 || (es2[0].log_id.index == 0 && cut == 0)
    }

    #[verifier::spinoff_prover]
    pub(crate) proof fn lemma_acc_cc_facts(mid: Engine, v: VoteOf, seg: LogSegment, post: RaftState)
        requires
            acc_req(mid, v, seg),
            acc_ids(mid.state, post.log_ids, seg),
            post.gs.universe == mid.state.gs.universe, post.gs.c == mid.state.gs.c,
            replay(post.glog()).log == acc_glog(mid, v, seg),
            acc_mem_rel(mid.state, post.membership_state, seg),
            first_conflict(mid.state, seg.entries@, 0) < seg.entries.len(),
        ensures Engine::acc_cc_facts(mid, seg, post),
    {
        Engine::lemma_accept_comps(mid, v, seg);
        let st = mid.state;
        let es = seg.entries@;
        let k = es.len() as int;
        let t0 = acc_t0(seg);
        let scc = first_conflict(st, es, 0);
        let cut = acc_cut(mid, seg);
        Engine::lemma_acc_mem_cut(mid, v, seg);
        Engine::lemma_acc_mem_app(mid, v, seg, post);
        let b1 = acc_b1(mid, seg);
        let idx = es[scc].log_id.index as int;
        let es2 = es.subrange(scc, k);
        assert(b1.com_index() == st.com_index());
        assert(st.com_index() <= cut) by {
            if scc >= t0 { assert(cut == idx - 1); } else { assert(cut == 0 && idx == 0); }
        }
        assert(acc_b1_s(mid, seg).log == replay(st.glog()).log.take(cut));
        assert(acc_b1_s(mid, seg).log.len() == cut);
        assert forall|j: int| #![trigger es2[j]] 0 <= j < es2.len() implies es2[j].log_id.index as int == es2[0].log_id.index as int + j by {
            lemma_es_index(es, scc, scc + j);
        }
        assert(es2[0].log_id.index as int == cut + 1 || (es2[0].log_id.index == 0 && cut == 0)) by {
            if scc >= t0 { assert(cut == idx - 1); } else { assert(idx == 0 && cut == 0); }
        }
    }

    /// [S9 §4f] A membership entry above index 0 among the appended entries is one the view places (at or above `sc`).
    #[verifier::spinoff_prover]
    pub(crate) proof fn lemma_acc_cc_placed_iff(mid: Engine, v: VoteOf, seg: LogSegment)
        requires acc_req(mid, v, seg), first_conflict(mid.state, seg.entries@, 0) < seg.entries.len(),
        ensures ({
            let st = mid.state;
            let es = seg.entries@;
            let k = es.len() as int;
            let es2 = es.subrange(first_conflict(st, es, 0), k);
            (exists|j: int| #![trigger es2[j]] 0 <= j < es2.len() && es2[j].log_id.index >= 1 && es2[j].payload is Membership)
                <==> (exists|j: int| #![trigger es[j]] acc_sc(st, seg) <= j < k && es[j].payload is Membership)
        }),
    {
        Engine::lemma_accept_comps(mid, v, seg);
        let st = mid.state;
        let es = seg.entries@;
        let k = es.len() as int;
        let t0 = acc_t0(seg);
        let sc = acc_sc(st, seg);
        let scc = first_conflict(st, es, 0);
        let es2 = es.subrange(scc, k);
        assert forall|j: int| #![trigger es2[j]] 0 <= j < es2.len() implies es2[j] == es[scc + j] by {}
        let placed_port = exists|j: int| #![trigger es2[j]] 0 <= j < es2.len() && es2[j].log_id.index >= 1 && es2[j].payload is Membership;
        let placed_spec = exists|j: int| #![trigger es[j]] sc <= j < k && es[j].payload is Membership;
        if placed_port {
            let j = choose|j: int| #![trigger es2[j]] 0 <= j < es2.len() && es2[j].log_id.index >= 1 && es2[j].payload is Membership;
            assert(es[scc + j].payload is Membership);
            assert(scc + j >= t0) by { if scc + j < t0 { assert(es[scc + j].log_id.index == 0); } }
            assert(sc <= scc + j < k) by { if scc < t0 { assert(sc == t0); } }
            assert(placed_spec);
        }
        if placed_spec {
            let j = choose|j: int| #![trigger es[j]] sc <= j < k && es[j].payload is Membership;
            assert(es2[j - scc] == es[j]);
            assert(es[j].log_id.index >= 1);
            assert(placed_port);
        }
    }

    /// [S9 §4f] The port's known-committed entry after the accept (`lemma_appended_cc` on the accept's cut state).
    pub(crate) proof fn lemma_acc_cc_port(mid: Engine, v: VoteOf, seg: LogSegment, post: RaftState)
        requires
            acc_req(mid, v, seg),
            acc_ids(mid.state, post.log_ids, seg),
            post.gs.universe == mid.state.gs.universe, post.gs.c == mid.state.gs.c,
            replay(post.glog()).log == acc_glog(mid, v, seg),
            acc_mem_rel(mid.state, post.membership_state, seg),
            first_conflict(mid.state, seg.entries@, 0) < seg.entries.len(),
        ensures ({
            let st = mid.state;
            let es = seg.entries@;
            let k = es.len() as int;
            let placed = exists|j: int| #![trigger es[j]] acc_sc(st, seg) <= j < k && es[j].payload is Membership;
            post.com_index() == (if placed { second_last_conf_index(acc_glog(mid, v, seg)) } else { st.com_index() })
        }),
    {
        let st = mid.state;
        let es = seg.entries@;
        let k = es.len() as int;
        let scc = first_conflict(st, es, 0);
        let es2 = es.subrange(scc, k);
        let placed_spec = exists|j: int| #![trigger es[j]] acc_sc(st, seg) <= j < k && es[j].payload is Membership;
        Engine::lemma_acc_cc_facts(mid, v, seg, post);
        Engine::lemma_acc_cc_placed_iff(mid, v, seg);
        Engine::lemma_appended_cc(acc_b1(mid, seg), acc_b1_s(mid, seg), post, es2, acc_cut(mid, seg), placed_spec);
    }

    /// [S9 §4f] The accept's known-committed entry against the spec's (`comps_cc`).
    pub(crate) proof fn lemma_acc_conf_committed(mid: Engine, v: VoteOf, seg: LogSegment, post: RaftState)
        requires
            acc_req(mid, v, seg),
            acc_ids(mid.state, post.log_ids, seg),
            post.gs.universe == mid.state.gs.universe, post.gs.c == mid.state.gs.c,
            replay(post.glog()).log == acc_glog(mid, v, seg),
            acc_mem_rel(mid.state, post.membership_state, seg),
        ensures post.com_index() == acc_post(mid.state.gc(), replay(mid.state.glog()), mid.state.universe(), v, seg, acc_sc(mid.state, seg), acc_t0(seg)).conf_committed,
    {
        Engine::lemma_accept_comps(mid, v, seg);
        Engine::lemma_acc_cc_spec(mid, v, seg);
        if first_conflict(mid.state, seg.entries@, 0) == seg.entries.len() {
            assert(post.membership_state == mid.state.membership_state);
        } else {
            Engine::lemma_acc_cc_port(mid, v, seg, post);
        }
    }

    /// [O4-4] An accepted request (`ensure_log_consecutive` matched the prev, `FollowingHandler::append_entries` cut
    /// the log at the first conflicting entry and appended the rest): one `LFollowerAppendEntries` per entry in the
    /// view (§2.8), or one entry-less component when there is none.
    pub(crate) fn ghost_ae_accept(&mut self, Ghost(mid): Ghost<Engine>, Ghost(v): Ghost<VoteOf>, Ghost(seg): Ghost<LogSegment>)
        requires
            acc_req(mid, v, seg),
            // `FollowingHandler::append_entries`'s effect
            acc_ids(mid.state, old(self).state.log_ids, seg),
            crate::ports::openraft::shims::verus_glue::io_vote_le(old(self).state.io_state.log_progress.accepted, crate::ports::openraft::raft_state::IOId::of_vote_spec(old(self).state.vote.data)),
            old(self).state.vote == mid.state.vote,
            old(self).state.io_state.apply_progress == mid.state.io_state.apply_progress,
            old(self).state.gs == mid.state.gs,
            old(self).state.io_state.log_progress.flushed == mid.state.io_state.log_progress.flushed,   // [OCH-12] the flushed cursor stays
            acc_mem_rel(mid.state, old(self).state.membership_state, seg),   // [O8-3d] the cut, then the batch's last two membership entries
            old(self).state.snapshot_meta == mid.state.snapshot_meta, old(self).state.purge_upto == mid.state.purge_upto,   // [O4-5]
            old(self).config == mid.config, old(self).leader == mid.leader, old(self).candidate == mid.candidate,
            old(self).pre_candidate == mid.pre_candidate,
            out_frame(mid.output, old(self).output),
            old(self).state.io_state.cluster_committed == mid.state.io_state.cluster_committed,
            old(self).state.io_state.log_progress.accepted == acc_io_after(mid.state.io_state.log_progress.accepted, crate::ports::openraft::vote::committed::CommittedVote { leader_id: v.leader_id }, seg.prev_log_id, seg.entries@),
        ensures
            crate::ports::openraft::raft_state::RaftState::log_grows_in(&old(self).state, &self.state, ae_reads(rank(mid.state.universe(), v.leader_id.node_id), mid.state.universe(), v, seg)), // [O11] the log only grows; [A20-7] the components read the request
            self.inv_owed(v),
            self.state.gs.universe == old(self).state.gs.universe,   // [O4-4 (d)]
            *self == (Engine { state: RaftState { gs: self.state.gs, ..old(self).state }, ..*old(self) }),
            recvs_of(self.state.glog()) == recvs_of(mid.state.glog()) + batch_map(mid.state.universe(), v, seg, acc_t0(seg)),   // [O10-13, T7b] the batch map: one receive per component
            crate::ports::openraft::coupling::gstate::recorded(self.state.glog(), ae_reply_view(old(self).state.universe(), old(self).state.gc().my_id, v, Ok(seg.seg_last()))),   // [O10-10] the reply
            crate::ports::openraft::coupling::sends::sent_from(self.state.glog(), old(self).state.glog().len() as int, rank(mid.state.universe(), v.leader_id.node_id), ae_reply_view(old(self).state.universe(), old(self).state.gc().my_id, v, Ok(seg.seg_last()))),   // [A20-7] ... to the request's leader
            self.state.reply_bound(old(self).state.dep_now(), ae_reply_view(old(self).state.universe(), old(self).state.gc().my_id, v, Ok(seg.seg_last()))),   // [O10-13] IOMatch: raw-recorded or owed by a ticket on the accepted io, the reply's condition
            // [OCH-5] the log now holds the entries the follower appended: the request's, from the first conflict on
            forall|i: int| #![trigger seg.entries@[i]] first_conflict(mid.state, seg.entries@, 0) <= i < seg.entries.len() ==> crate::ports::openraft::coupling::stream::held_entry(self.state, seg.entries@[i]),
    {
        let ghost st = mid.state;
        proof {   // [contract audit] the memberships' log ids stay this log's
            assert(st.log_ids.wf() && st.commit_in() && st.mem_ids_in()) by { reveal(Engine::wf); reveal(RaftState::wf); }
            lemma_acc_mem_ids(st, self.state, seg);
        }
        let ghost u = st.universe();
        let ghost s0 = replay(st.glog());
        proof {
            Engine::lemma_accept_comps(mid, v, seg);
            reveal(Engine::wf);
            assert(s0 == mid.alpha());
            assert(st.gc().init_config != Set::<int>::empty()) by {   // [O8-4] K1: the initial configuration is non-empty (`universe_ok`)
                if st.gc().init_config == Set::<int>::empty() { assert(st.gc().init_config.len() == 0); }
            }
        }
        let ghost old_self = *self;   // [O10-13]
        proof { RaftState::lemma_acc_moved(mid.state, self.state); }   // [O12-2] the accepted io moved to the append's, under the same vote
        self.state.ghost_accept_comps(Ghost(rank(u, v.leader_id.node_id)), Ghost(u), Ghost(v), Ghost(seg), Ghost(acc_sc(st, seg)), Ghost(acc_t0(seg)));
        proof {
            let post = self.state;
            assert(acc_state(mid, v, seg, post));
            Engine::lemma_acc_agree(mid, v, seg, post);
            Engine::lemma_acc_held(mid, v, seg, post);   // [OCH-5]
            Engine::lemma_acc_mono(mid, v, seg, post);
            Engine::lemma_acc_commit(mid, v, seg, post);
            Engine::lemma_acc_snap(mid, v, seg, post);   // [O4-5]
            Engine::lemma_acc_acc(mid, v, seg, post);
            Engine::lemma_acc_cc(mid, v, seg, post);
            reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf);
            reveal(crate::ports::openraft::raft_state::RaftState::wf);
            assert(self.wf());
            Engine::lemma_acc_mem(mid, v, seg, post);   // [O8-3d]
            Engine::lemma_acc_conf_committed(mid, v, seg, post);   // [S9 §4f]
            assert(self.alpha() == replay(self.state.glog()));
            Engine::lemma_wire_ok_frame(mid, *self);
            RaftState::lemma_moved_same(mid.state, old_self.state); RaftState::lemma_moved_trans(mid.state, old_self.state, self.state);   // [O10-13]
            Engine::lemma_resp_ok_kept(mid, *self);
        }
    }

    /// [OCH-5] After the accept, the shadow log holds every entry of the request from the first conflict on, at its
    /// index: the entries the follower hands its log store (`FollowingHandler::append_entries` appends that suffix).
    /// The entries before the conflict matched by id and were not written; nothing is said of them here.
    #[verifier::spinoff_prover]
    pub(crate) proof fn lemma_acc_held(mid: Engine, v: VoteOf, seg: LogSegment, post: RaftState)
        requires acc_state(mid, v, seg, post),
        ensures forall|i: int| #![trigger seg.entries@[i]] first_conflict(mid.state, seg.entries@, 0) <= i < seg.entries.len() ==>
            crate::ports::openraft::coupling::stream::held_entry(post, seg.entries@[i]),
    {
        Engine::lemma_accept_comps(mid, v, seg);
        Engine::lemma_acc_log(mid, v, seg, post.log_ids);
        let st = mid.state;
        let u = st.universe();
        let es = seg.entries@;
        let k = es.len() as int;
        let t0 = acc_t0(seg);
        let sc = acc_sc(st, seg);
        let scc = first_conflict(st, es, 0);
        let cut = acc_cut(mid, seg);
        let g2 = replay(post.glog()).log;
        assert(post.universe() == u);
        assert forall|i: int| #![trigger es[i]] scc <= i < k implies crate::ports::openraft::coupling::stream::held_entry(post, es[i]) by {
            if es[i].log_id.index >= 1 {
                assert(i >= t0);
                assert(i >= sc);
                lemma_es_index(es, sc, i);
                lemma_es_index(es, i, k - 1);
                let q = cut + (i - sc);
                reveal(crate::ports::openraft::engine::LogIdList::wf);
                assert(g2.len() == es[k - 1].log_id.index as int);
                assert(cut <= q < g2.len());
                assert(g2[q] == ent_view(u, es[sc + (q - cut)]));
            }
        }
    }

    /// [O4-4] The request's entries' terms do not decrease (the B row orders them).
    pub(crate) proof fn lemma_es_terms(u: Set<u64>, seg: LogSegment, a: int, b: int)
        requires
            u.finite(),
            forall|i: int| #![trigger seg.entries@[i]] 0 <= i < seg.entries.len() ==> log_id_wf(u, Some(seg.entries@[i].log_id)),
            forall|i: int, j: int| #![trigger seg.entries[i], seg.entries[j]] 0 < i < seg.entries.len() && j == i - 1 ==> <LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&(seg.entries[i]).log_id_spec(), &seg.entries[j].log_id_spec()) == Some(core::cmp::Ordering::Greater),
            0 <= a <= b < seg.entries.len(),
            seg.entries@[a].log_id.index >= 1,
        ensures ent_view(u, seg.entries@[a]).term <= ent_view(u, seg.entries@[b]).term,
        decreases b - a,
    {
        if a < b {
            Engine::lemma_es_terms(u, seg, a, b - 1);
            let x = seg.entries@[b].log_id;
            let y = seg.entries@[b - 1].log_id;
            assert(<LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&seg.entries[b].log_id_spec(), &seg.entries[b - 1].log_id_spec()) == Some(core::cmp::Ordering::Greater));
            crate::ports::openraft::coupling::vote::lemma_log_id_ge(u, Some(x), Some(y));
            assert(log_id_wf(u, Some(seg.entries@[a].log_id)));
            assert(log_id_wf(u, Some(seg.entries@[b - 1].log_id)));
            assert(log_id_wf(u, Some(seg.entries@[b].log_id)));
        }
    }
}


/// [O4-4] Of two well-formed log ids, the one at a greater index whose leader is at least the other's is the greater.
pub proof fn lemma_lid_gt(u: Set<u64>, x: LogIdOf, y: LogIdOf)
    requires
        u.finite(), log_id_wf(u, Some(x)), log_id_wf(u, Some(y)),
        x.index > y.index,
        enc(u, x.leader_id.term, x.leader_id.node_id) >= enc(u, y.leader_id.term, y.leader_id.node_id),
    ensures
        <Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some(x), &Some(y)) == Some(core::cmp::Ordering::Greater),
        <Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some(y), &Some(x)) == Some(core::cmp::Ordering::Less),
{
    broadcast use vstd::laws_cmp::group_laws_cmp;
    lemma_enc_order(u, y.leader_id.term, y.leader_id.node_id, x.leader_id.term, x.leader_id.node_id);
    lemma_enc_order(u, x.leader_id.term, x.leader_id.node_id, y.leader_id.term, y.leader_id.node_id);
    crate::ports::openraft::shims::verus_glue::lemma_log_id_order(x, y);
}

/// [O4-4] Of two log ids of this log (the shadow log's terms at their indices), the one at the lower index is not the
/// greater; at the same index they are the same.
pub proof fn lemma_lid_here_le(st: RaftState, x: LogIdOf, y: LogIdOf)
    requires
        st.universe().finite(), st.log_mono(st.gview()),
        log_id_wf(st.universe(), Some(x)), log_id_wf(st.universe(), Some(y)),
        1 <= x.index <= y.index, (y.index as int) <= replay(st.glog()).log.len(),
        replay(st.glog()).log[x.index - 1].term == enc(st.universe(), x.leader_id.term, x.leader_id.node_id),
        replay(st.glog()).log[y.index - 1].term == enc(st.universe(), y.leader_id.term, y.leader_id.node_id),
    ensures
        <Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some(x), &Some(y)) != Some(core::cmp::Ordering::Greater),
        x.index == y.index ==> x == y,
{
    broadcast use vstd::laws_cmp::group_laws_cmp;
    let u = st.universe();
    let g = replay(st.glog()).log;
    if x.index < y.index { assert(g[x.index - 1].term <= g[y.index - 1].term); }
    lemma_enc_order(u, y.leader_id.term, y.leader_id.node_id, x.leader_id.term, x.leader_id.node_id);
    lemma_enc_order(u, x.leader_id.term, x.leader_id.node_id, y.leader_id.term, y.leader_id.node_id);
    crate::ports::openraft::shims::verus_glue::lemma_log_id_order(x, y);
}


/// [O4-4] A log id stays a log id of the log, at the shadow log's term.
pub open spec fn lid_here(st: RaftState, a: LogIdOf) -> bool {
    &&& st.lid_in(a)
    &&& a.index >= 1 ==> (a.index as int) <= replay(st.glog()).log.len() && replay(st.glog()).log[a.index - 1].term == enc(st.universe(), a.leader_id.term, a.leader_id.node_id)
    &&& a.index == 0 ==> (st.log_ids.purged is Some || st.log_ids.at_view(0) is Some)   // [O4-4 (d)]
}

impl Engine {
    /// [O4-4] The accepted log id at the request's vote survives the accept: the first conflicting entry lies above it
    /// (B row 38: at or below it the request's entries are this log's, so present).
    #[verifier::spinoff_prover]
    pub(crate) proof fn lemma_acc_keep(mid: Engine, v: VoteOf, seg: LogSegment, post: RaftState, a: LogIdOf)
        requires
            acc_state(mid, v, seg, post),
            mid.state.acc_at(v) == Some(a),
            lid_here(mid.state, a),
        ensures
            lid_here(post, a),
    {
        reveal(crate::ports::openraft::engine::LogIdList::wf); reveal(Engine::wf); reveal(crate::ports::openraft::raft_state::RaftState::wf);
        Engine::lemma_accept_comps(mid, v, seg);
        Engine::lemma_acc_log(mid, v, seg, post.log_ids);
        let st = mid.state;
        let es = seg.entries@;
        let k = es.len() as int;
        let t0 = acc_t0(seg);
        let scc = first_conflict(st, es, 0);
        let cut = acc_cut(mid, seg);
        let ids = post.log_ids;
        let pre_ids = st.log_ids;
        lemma_first_conflict(st, es, 0);
        if scc < k {
            if scc >= t0 {
                let x = es[scc].log_id;
                assert(st.acc_agree_at(v, seg.entries@[scc].log_id));
                if x.index >= 1 && x.index <= a.index {
                    assert(st.id_here(x));
                    if let Some(pp) = pre_ids.purged { assert(pp.index as int <= st.commit_view()); }
                    lemma_at_view_holds(pre_ids, x.index as int);
                    assert(present_at(st, x));
                    assert(false);
                }
                assert(a.index as int <= cut);
                if ids.holds_index(a.index as int) {
                    lemma_at_view_holds(ids, a.index as int);
                    lemma_at_view_holds(pre_ids, a.index as int);
                }
                if a.index >= 1 { assert(replay(post.glog()).log[a.index - 1] == replay(st.glog()).log[a.index - 1]); }
            } else {
                assert(replay(st.glog()).log.len() == 0);
                assert(a.index == 0);
            }
        }
    }

    /// [O4-4] The accept's last log id (the last entry's, or the prev) is a log id of the log after it.
    #[verifier::spinoff_prover]
    pub(crate) proof fn lemma_acc_last_here(mid: Engine, v: VoteOf, seg: LogSegment, post: RaftState)
        requires
            acc_state(mid, v, seg, post),
            acc_last(seg.prev_log_id, seg.entries@) is Some,
            seg.entries.len() > 0 ==> acc_last(seg.prev_log_id, seg.entries@) == Some(seg.entries@[seg.entries.len() - 1].log_id),
            seg.entries.len() == 0 ==> acc_last(seg.prev_log_id, seg.entries@) == seg.prev_log_id,
        ensures
            lid_here(post, acc_last(seg.prev_log_id, seg.entries@).unwrap()),
    {
        reveal(crate::ports::openraft::engine::LogIdList::wf); reveal(Engine::wf); reveal(crate::ports::openraft::raft_state::RaftState::wf);
        Engine::lemma_accept_comps(mid, v, seg);
        Engine::lemma_acc_log(mid, v, seg, post.log_ids);
        let st = mid.state;
        let u = st.universe();
        let es = seg.entries@;
        let k = es.len() as int;
        let sc = acc_sc(st, seg);
        let scc = first_conflict(st, es, 0);
        let cut = acc_cut(mid, seg);
        let ids = post.log_ids;
        let pre_ids = st.log_ids;
        let l = acc_last(seg.prev_log_id, es).unwrap();
        lemma_first_conflict(st, es, 0);
        lemma_at_view_beyond(ids);
        lemma_at_view_last(ids);
        lemma_at_view_last(pre_ids);
        assert(log_id_wf(u, Some(l)) && enc(u, l.leader_id.term, l.leader_id.node_id) <= st.term_view()) by {
            if k > 0 { assert(log_id_wf(u, Some(seg.entries@[k - 1].log_id))); }
        }
        if scc < k && l.index >= 1 {
            // the last entry, appended
            let q = l.index - 1;
            lemma_es_index(es, sc, k - 1);
            assert(q >= cut);
            assert(replay(post.glog()).log[q] == ent_view(u, es[sc + (q - cut)]));
            assert(sc + (q - cut) == k - 1);
            lemma_at_view_holds(ids, l.index as int);
        } else if l.index >= 1 {
            // present before (the prev matched; every entry was present), and the log ids are as they were
            assert(ids == pre_ids && replay(post.glog()).log == replay(st.glog()).log);
            if k > 0 {
                assert(present_at(st, es[k - 1].log_id));
                assert(st.ids_agree_at(seg.entries@[k - 1].log_id));
            } else {
                assert(st.ids_agree_at(seg.prev_log_id.unwrap()));
            }
            lemma_present(st, l);
            lemma_at_view_holds(pre_ids, l.index as int);
            if let Some(pp) = pre_ids.purged {
                if (l.index as int) < (pp.index as int) {
                    lemma_at_view_holds(pre_ids, pp.index as int);
                    assert(replay(st.glog()).log[l.index - 1].term <= replay(st.glog()).log[pp.index - 1].term);
                }
            }
        }
    }

    /// [O4-4] After the accept, the accepted io is the spec's accepted prefix.
    #[verifier::spinoff_prover]
    pub(crate) proof fn lemma_acc_acc(mid: Engine, v: VoteOf, seg: LogSegment, post: RaftState)
        requires
            acc_state(mid, v, seg, post),
            post.io_state.log_progress.accepted == acc_io_after(mid.state.io_state.log_progress.accepted, crate::ports::openraft::vote::committed::CommittedVote { leader_id: v.leader_id }, seg.prev_log_id, seg.entries@),
            replay(post.glog()).accepted == acc_post(mid.state.gc(), replay(mid.state.glog()), mid.state.universe(), v, seg, acc_sc(mid.state, seg), acc_t0(seg)).accepted,
        ensures
            post.acc_ok(post.gview()),
    {
        reveal(crate::ports::openraft::shims::verus_glue::io_demoted);   // [fix, F-O2] the demoted vote's accepted io names no log id
        reveal(Engine::wf);
        broadcast use vstd::laws_cmp::group_laws_cmp;
        crate::ports::openraft::shims::verus_glue::lemma_cmp_agrees_log_id();
        Engine::lemma_accept_comps(mid, v, seg);
        let st = mid.state;
        let u = st.universe();
        let es = seg.entries@;
        let k = es.len() as int;
        let t0 = acc_t0(seg);
        let s0 = replay(st.glog());
        assert(s0 == mid.alpha());
        let l_opt = acc_last(seg.prev_log_id, es);
        // the accept's last log id: the last entry's (above the prev), or the prev
        if k > 0 {
            let e = es[k - 1].log_id;
            if let Some(p) = seg.prev_log_id {
                lemma_es_index(es, 0, k - 1);
                assert(log_id_wf(u, Some(seg.entries@[0].log_id)) && log_id_wf(u, Some(seg.entries@[k - 1].log_id)));
                assert(es[0].log_id.index >= 1);
                Engine::lemma_es_terms(u, seg, 0, k - 1);
                lemma_lid_gt(u, e, p);
            }
            assert(l_opt == Some(e));
        } else {
            assert(l_opt == seg.prev_log_id);
        }
        let li = log_id_index(l_opt);
        assert(replay(post.glog()).accepted == (if li >= replay(st.glog()).accepted { li } else { replay(st.glog()).accepted })) by {
            if t0 < k { lemma_es_index(es, 0, k - 1); } else if k == 1 { assert(es[0].log_id.index == 0); }
        }
        let n = crate::ports::openraft::raft_state::IOId::Log(crate::ports::openraft::raft_state::io_state::log_io_id::LogIOId { committed_vote: crate::ports::openraft::vote::committed::CommittedVote { leader_id: v.leader_id }, log_id: l_opt });
        crate::ports::openraft::shims::verus_glue::lemma_ref_vote_refl(v.leader_id, true);
        if l_opt is Some { Engine::lemma_acc_last_here(mid, v, seg, post); }
        match st.io_state.log_progress.accepted {
            None => {}
            Some(io0) => {
                assert(io0.io_vote_parts() == (v.leader_id, true));
                assert(st.acc_at(v) == io0.last_log_id_spec());
                if let Some(a) = io0.last_log_id_spec() {
                    Engine::lemma_acc_keep(mid, v, seg, post, a);
                    if let Some(l) = l_opt {
                        let x = if k > 0 { seg.entries@[k - 1].log_id } else { seg.prev_log_id.unwrap() };
                        assert(x == l);
                        assert(st.acc_agree_at(v, x));
                        assert(log_id_wf(u, Some(l))) by { if k > 0 { assert(log_id_wf(u, Some(seg.entries@[k - 1].log_id))); } }
                        assert(log_id_wf(u, Some(a))) by { assert(st.lid_in(a)); }
                        if l.index > a.index {
                            lemma_lid_gt(u, l, a);
                        } else if l.index >= 1 {
                            assert(st.id_here(l));
                            lemma_lid_here_le(st, l, a);
                        } else if a.index >= 1 {
                            lemma_lid_gt(u, a, l);
                        }
                    }
                }
            }
        }
    }
}


impl Engine {
    /// [O4-4 (d)] A log id of the log before the accept below its first conflict stays one after it.
    #[verifier::spinoff_prover]
    pub(crate) proof fn lemma_acc_kept_here(mid: Engine, v: VoteOf, seg: LogSegment, post: RaftState, x: LogIdOf)
        requires
            acc_state(mid, v, seg, post),
            x.index >= 1,
            mid.state.id_here(x),
            first_conflict(mid.state, seg.entries@, 0) < seg.entries.len() ==> (x.index as int) < seg.entries@[first_conflict(mid.state, seg.entries@, 0)].log_id.index,
        ensures
            post.id_here(x),
    {
        reveal(crate::ports::openraft::engine::LogIdList::wf); reveal(Engine::wf); reveal(crate::ports::openraft::raft_state::RaftState::wf);
        Engine::lemma_accept_comps(mid, v, seg);
        Engine::lemma_acc_log(mid, v, seg, post.log_ids);
        let st = mid.state;
        let k = seg.entries.len() as int;
        let t0 = acc_t0(seg);
        let scc = first_conflict(st, seg.entries@, 0);
        let ids = post.log_ids;
        let pre_ids = st.log_ids;
        if scc < k {
            if scc < t0 { assert(replay(st.glog()).log.len() == 0); }
            assert(replay(post.glog()).log[x.index - 1] == replay(st.glog()).log[x.index - 1]);
            if ids.holds_index(x.index as int) {
                lemma_at_view_holds(ids, x.index as int);
                lemma_at_view_holds(pre_ids, x.index as int);
            }
        }
    }

    /// [O4-4 (d)] After the accept, the cluster commit lies in one log with the accepted id (B row 40: the request's
    /// ids lie in one log with the cluster commit, which this log holds below a matched prev).
    #[verifier::spinoff_prover]
    pub(crate) proof fn lemma_acc_cc(mid: Engine, v: VoteOf, seg: LogSegment, post: RaftState)
        requires
            acc_state(mid, v, seg, post),
            post.io_state.log_progress.accepted == acc_io_after(mid.state.io_state.log_progress.accepted, crate::ports::openraft::vote::committed::CommittedVote { leader_id: v.leader_id }, seg.prev_log_id, seg.entries@),
            post.io_state.cluster_committed == mid.state.io_state.cluster_committed,
        ensures
            post.cc_ok(),
    {
        reveal(crate::ports::openraft::shims::verus_glue::io_demoted);   // [fix, F-O2] the demoted vote's accepted io names no log id
        reveal(RaftState::cc_agree_at); reveal(RaftState::cc_prev_at);
        reveal(crate::ports::openraft::engine::LogIdList::wf); reveal(Engine::wf); reveal(crate::ports::openraft::raft_state::RaftState::wf);
        broadcast use vstd::laws_cmp::group_laws_cmp;
        crate::ports::openraft::shims::verus_glue::lemma_cmp_agrees_log_id();
        Engine::lemma_accept_comps(mid, v, seg);
        Engine::lemma_acc_log(mid, v, seg, post.log_ids);
        let st = mid.state;
        let u = st.universe();
        let es = seg.entries@;
        let k = es.len() as int;
        let t0 = acc_t0(seg);
        let sc = acc_sc(st, seg);
        let scc = first_conflict(st, es, 0);
        let cut = acc_cut(mid, seg);
        lemma_first_conflict(st, es, 0);
        let l_opt = acc_last(seg.prev_log_id, es);
        // the accept's last log id (as in `lemma_acc_acc`)
        if k > 0 {
            let e = es[k - 1].log_id;
            if let Some(p) = seg.prev_log_id {
                lemma_es_index(es, 0, k - 1);
                assert(log_id_wf(u, Some(seg.entries@[0].log_id)) && log_id_wf(u, Some(seg.entries@[k - 1].log_id)));
                Engine::lemma_es_terms(u, seg, 0, k - 1);
                lemma_lid_gt(u, e, p);
            }
            assert(l_opt == Some(e));
        } else {
            assert(l_opt == seg.prev_log_id);
        }
        assert(st.cc_at_most(v)) by {
            if let Some(cc) = st.io_state.cluster_committed.value {
                assert(st.cc_le());
            }
        }
        if let (Some(r), Some(c)) = (post.acc_lid(), post.cc_lid()) {
            assert(st.cc_lid() == Some(c));
            let a_opt = st.acc_lid();
            // the entries before the first conflict are present; the first conflict lies above the accepted id
            if let Some(a) = a_opt {
                assert(st.acc_at(v) == Some(a));
            }
            if c.index >= 1 && c.index <= r.index {
                if a_opt is Some && c.index <= a_opt.unwrap().index {
                    let a = a_opt.unwrap();
                    assert(st.agree_with(a, c));
                    if scc < k && scc >= t0 {
                        let x = es[scc].log_id;
                        assert(st.acc_agree_at(v, seg.entries@[scc].log_id));
                        if x.index >= 1 && x.index <= a.index {
                            assert(st.id_here(x));
                            if let Some(pp) = st.log_ids.purged { assert(pp.index as int <= st.commit_view()); }
                            lemma_at_view_holds(st.log_ids, x.index as int);
                            assert(present_at(st, x));
                            assert(false);
                        }
                    }
                    Engine::lemma_acc_kept_here(mid, v, seg, post, c);
                } else if seg.prev_log_id is Some && c.index <= seg.prev_log_id.unwrap().index {
                    let p = seg.prev_log_id.unwrap();
                    assert(st.cc_prev_at(v, p));
                    assert(present_at(st, p));
                    if scc < k { lemma_es_index(es, 0, scc); }
                    Engine::lemma_acc_kept_here(mid, v, seg, post, c);
                } else {
                    // an entry of the request sits at the cluster commit's index, and is it (B row 40)
                    assert(k > 0) by { if k == 0 { assert(r == seg.prev_log_id.unwrap() || a_opt == Some(r)); } }
                    let t = c.index - es[0].log_id.index;
                    assert(0 <= t);
                    lemma_es_index(es, 0, k - 1);
                    assert(t < k) by {
                        if a_opt == Some(r) { } else { assert(r == es[k - 1].log_id); }
                    }
                    lemma_es_index(es, 0, t);
                    assert(st.cc_agree_at(v, seg.entries@[t].log_id));
                    assert(es[t].log_id == c);
                    if t >= sc && scc < k {
                        let q = c.index - 1;
                        lemma_es_index(es, sc, t);
                        assert(q >= cut);
                        assert(replay(post.glog()).log[q] == ent_view(u, es[sc + (q - cut)]));
                        assert(sc + (q - cut) == t);
                        lemma_at_view_holds(post.log_ids, c.index as int);
                    } else {
                        assert(present_at(st, es[t].log_id));
                        assert(st.ids_agree_at(seg.entries@[t].log_id));
                        lemma_present(st, c);
                        if scc < k { lemma_es_index(es, t, scc); }
                        Engine::lemma_acc_kept_here(mid, v, seg, post, c);
                    }
                }
            } else if c.index > r.index {
                if a_opt == Some(r) {
                    assert(st.agree_with(r, c));
                } else {
                    let x = if k > 0 { seg.entries@[k - 1].log_id } else { seg.prev_log_id.unwrap() };
                    assert(x == r);
                    assert(st.cc_agree_at(v, x));
                }
            }
        }
    }
}

} // verus!
