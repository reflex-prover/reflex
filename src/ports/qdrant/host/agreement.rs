//! [QD9, QD11] The node's agreement log (docs/ghost-log/qdrant/roadmap.md §10, §12): this peer as a node of the
//! apply layer's distributed spec (`protocol/Qdrant/dist.rs`), with the machine that P3 compares (`QM`: the
//! compared part `hview`, the committed operations, `agree::p3_next` in `agree::p3_scope`).
//!
//! Since QD11 the agreement log is not kept: it is a reading of the node's one log (`ConsensusManager::events`).
//! `ard` reads the log's closes as the peer's record of applications and builds the agreement log from them
//! (`protocol/Qdrant/dist_log.rs`, `aread`): one `Apply` segment per application that completed and was in P3's
//! scope, until the first that was not (a service error, or an operation outside the scope); from there on the
//! reading is not alive, and nothing is claimed. That the reading is a certified log is a theorem about the
//! reading (`lemma_aread`, built through the handle), not an invariant the driver keeps.
//!
//! `agree_inv` is what the driver keeps: while the reading is alive, storage's compared part is the reading's
//! state (StateMatch). IOMatch's output half is the node's (`io_inv`: the answers the notifier was handed are the
//! answers the log's closes name). Port-owned.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::*;
use super::p3::some_state;
use crate::ports::qdrant::agree;
use crate::ports::qdrant::couple::*;
use crate::ports::qdrant::csm::{ClusterState, NodeContext, ctx_shared};
use crate::ports::qdrant::ops::ConsensusOperations;
use crate::protocol::Qdrant::dist::*;
use crate::protocol::Qdrant::dist_log::*;
use crate::protocol::ghost_log_core::Entry;
use super::events::{Event, hist};
use crate::ports::qdrant::replay as rp; // [QD18]
use crate::protocol::Qdrant::actions as qa;
use crate::protocol::Qdrant::model as qm;
use crate::protocol::Qdrant::safety as qs;

verus! {

/// The machine P3 compares: the compared part of the cluster state, the committed operations, the result a waiting
/// client is told, and the context every peer shares (L5: contexts differ in `peer_id` only).
/// [QD14] One committed entry handed to the operation applier, as the receive record keeps it (`recvd`, host.md
/// §8): the entry as it crossed, and the apply layer's message the peer read it as, `Some(Entry { to: me, idx: j,
/// o })` when its agreement log took it as its `j`-th operation, `None` when it did not (no operation, a peer
/// change, a service error, outside P3's scope, or the reading already stopped). The reading is fixed only once the
/// entry is applied, so it is kept with it: the run model's messages are the spec's.
pub struct QIo {
    pub entry: RaftEntry,
    pub msg: Option<AMsg<QM>>,
}

/// [QD14] The message an application read: the agreement log's new operation, if it took one.
pub open(crate) spec fn rx_reading<C: CollectionContainer>(m0: ConsensusManager<C>, m1: ConsensusManager<C>) -> Option<AMsg<QM>> {
    let (o0, o1) = (m0.aread().node.ops, m1.aread().node.ops);
    if o1.len() > o0.len() { Some(AMsg::Entry { to: m1.events@@.me, idx: o0.len() as int, o: o1[o0.len() as int] }) } else { None }
}

/// [QD14] The receive record's readings, in order, without the `None`s.
pub open spec fn rx_msgs(ios: Seq<QIo>) -> Seq<AMsg<QM>>
    decreases ios.len(),
{
    if ios.len() == 0 { Seq::empty() } else {
        rx_msgs(ios.drop_last()) + (match ios.last().msg { Some(w) => seq![w], None => Seq::<AMsg<QM>>::empty() })
    }
}

/// [QD14] The apply layer's entries for a peer's operations, in order.
pub open spec fn op_entries(me: int, ops: Seq<ConsensusOperations>) -> Seq<AMsg<QM>> {
    Seq::new(ops.len(), |j: int| AMsg::Entry { to: me, idx: j, o: ops[j] })
}

/// [§8.6] How the agreement log's entries read the receive record: every entry of the apply layer is a receipt, and it
/// reads a record entry whose reading it is.
pub open spec fn rx_reads() -> spec_fn(AMsg<QM>, Option<QIo>) -> bool {
    |e: AMsg<QM>, m: Option<QIo>| m is Some ==> m->Some_0.msg == Some(e)
}

/// [§8.6] crate::protocol::ghost_log_io::Match at a step, the receive half against the agreement log: every entry the log gained reads an entry the
/// record gained (the library's `recvd_among`); and, more, the readings gained are exactly those entries, in order.
pub open spec fn rx_step(r0: Seq<QIo>, r1: Seq<QIo>, me: int, o0: Seq<ConsensusOperations>, o1: Seq<ConsensusOperations>) -> bool {
    &&& crate::protocol::ghost_log_io::recvd_among(r0, r1, o0.len() as int, op_entries(me, o1), rx_reads())
    &&& rx_msgs(crate::protocol::ghost_log_io::gain(r0, r1)) == op_entries(me, o1).skip(o0.len() as int)
}

/// [§8.6] The readings of two runs of record entries.
pub proof fn lemma_rx_msgs_concat(a: Seq<QIo>, b: Seq<QIo>)
    ensures rx_msgs(a + b) == rx_msgs(a) + rx_msgs(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(rx_msgs(a) + rx_msgs(b) =~= rx_msgs(a));
    } else {
        lemma_rx_msgs_concat(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        let t = match b.last().msg { Some(w) => seq![w], None => Seq::<AMsg<QM>>::empty() };
        assert((rx_msgs(a) + rx_msgs(b.drop_last())) + t =~= rx_msgs(a) + (rx_msgs(b.drop_last()) + t));
    }
}

/// [§8.6] Every reading comes from a record entry.
pub proof fn lemma_rx_msgs_from(g: Seq<QIo>, j: int)
    requires 0 <= j < rx_msgs(g).len(),
    ensures exists|t: int| 0 <= t < g.len() && (#[trigger] g[t]).msg == Some(rx_msgs(g)[j]),
    decreases g.len(),
{
    let d = g.drop_last();
    if j < rx_msgs(d).len() {
        lemma_rx_msgs_from(d, j);
        let t = choose|t: int| 0 <= t < d.len() && (#[trigger] d[t]).msg == Some(rx_msgs(d)[j]);
        assert(g[t] == d[t]);
    } else {
        assert(g[g.len() - 1].msg == Some(rx_msgs(g)[j]));
    }
}

/// [§8.6] The receive half at a step, from the lifetime form before and after it (`rx_inv`) and the record's gain.
pub proof fn lemma_rx_step(r0: Seq<QIo>, r1: Seq<QIo>, ms: Seq<QIo>, me: int, o0: Seq<ConsensusOperations>, o1: Seq<ConsensusOperations>)
    requires
        crate::protocol::ghost_log_io::recvd_gains(r0, r1, ms),
        rx_msgs(r0) == op_entries(me, o0), rx_msgs(r1) == op_entries(me, o1),
    ensures rx_step(r0, r1, me, o0, o1),
{
    crate::protocol::ghost_log_io::lemma_gain_of(r0, r1, ms);
    let g = crate::protocol::ghost_log_io::gain(r0, r1);
    lemma_rx_msgs_concat(r0, g);
    let e1 = op_entries(me, o1);
    assert(rx_msgs(g) =~= e1.skip(o0.len() as int)) by {
        assert(rx_msgs(r0).len() == o0.len());
        assert forall|j: int| 0 <= j < rx_msgs(g).len() implies rx_msgs(g)[j] == e1[o0.len() + j] by {
            assert((rx_msgs(r0) + rx_msgs(g))[o0.len() + j] == rx_msgs(g)[j]);
        }
    }
    assert forall|q: int| o0.len() as int <= q < e1.len() && rx_reads()(#[trigger] e1[q], None) implies
        exists|t: int| 0 <= t < g.len() && rx_reads()(e1[q], Some(#[trigger] g[t])) by {
        let j = q - o0.len();
        assert(rx_msgs(g)[j] == e1.skip(o0.len() as int)[j]);
        lemma_rx_msgs_from(g, j);
        let t = choose|t: int| 0 <= t < g.len() && (#[trigger] g[t]).msg == Some(rx_msgs(g)[j]);
        assert(rx_reads()(e1[q], Some(g[t])));
    }
}

/// [QD14] A crossing whose reading is the agreement log's new operation (or none, when it took none) keeps `rx_inv`.
pub proof fn lemma_rx_push(r0: Seq<QIo>, x: QIo, me: int, o0: Seq<ConsensusOperations>, o1: Seq<ConsensusOperations>)
    requires rx_msgs(r0) == op_entries(me, o0),
        o1 == o0 || exists|o: ConsensusOperations| o1 == #[trigger] o0.push(o),
        x.msg == (if o1.len() > o0.len() { Some(AMsg::Entry { to: me, idx: o0.len() as int, o: o1[o0.len() as int] }) } else { None }),
    ensures rx_msgs(r0.push(x)) == op_entries(me, o1),
{
    assert(r0.push(x).drop_last() =~= r0);
    if o1 == o0 {
        assert(rx_msgs(r0.push(x)) =~= rx_msgs(r0));
    } else {
        let o = choose|o: ConsensusOperations| o1 == #[trigger] o0.push(o);
        assert(op_entries(me, o1) =~= op_entries(me, o0).push(AMsg::Entry { to: me, idx: o0.len() as int, o: o }));
    }
}

/// [QD14] The entries of a run of crossings.
pub open spec fn io_entries(ios: Seq<QIo>) -> Seq<RaftEntry> {
    Seq::new(ios.len(), |k: int| ios[k].entry)
}

pub struct QM;

impl Machine for QM {
    type S = HView;
    type O = ConsensusOperations;
    type R = StorageResult<bool>;
    type C = NodeContext;

    open spec fn next(c: NodeContext, s: HView, o: ConsensusOperations) -> HView {
        agree::p3_next(some_state(s), c, o)
    }
    open spec fn scope(c: NodeContext, s: HView, o: ConsensusOperations) -> bool {
        agree::p3_scope(some_state(s), c, o)
    }
}

/// [QD18] Where a failed application may be attempted again: where P1 covers the operation (`replay.rs`: its scope
/// and its premises at the state where the first attempt begins), for an operation that is neither a deletion (P1
/// says nothing of the aliases a replayed deletion leaves) nor one the model does not see.
impl Retry for QM {
    open spec fn retriable(c: NodeContext, s: HView, o: ConsensusOperations) -> bool {
        let w = some_state(s);
        rp::p1_scope(w, c, o) && rp::p1_premises(w, o) && !rp::p1_deletes(o) && !local_op(o)
    }
}

pub type QP = Apply<QM>;

/// [QD18] Storage `s` is where failed attempts of `o`, the first begun at compared part `h`, may have left it: `h`
/// itself, or a point on the trajectory of the first attempt's plan, with the aliases and the peers kept (the
/// invariant of `retry::apply_until_done`'s loop). `h` is a compared part, and P1 covers `o` there.
pub open spec fn retry_pt(h: HView, c: NodeContext, o: ConsensusOperations, s: ClusterState) -> bool {
    let w = some_state(h);
    &&& hview(w) == h
    &&& rp::p1_scope(w, c, o) && rp::p1_premises(w, o) && !rp::p1_deletes(o) && !local_op(o)
    &&& hview(s) == h || (rp::p1_accepts(w, c, o) && rp::traj_point(h.0, rp::p1_acts(w, o), view(s)) && rp::p1_kept(w, s, o))
}

/// [QD18] The refinement's premises for a committed operation at a compared part (P2's side): the model does not
/// see the operation, or it reads it as a step whose premises hold there (`couple.rs`, `premises_w`: the witnessed
/// defects K1 to K5, L8, L10 excluded, and what the proposer owes).
pub open spec fn m_pre(h: HView, o: ConsensusOperations) -> bool {
    let w = some_state(h);
    local_op(o) || (op_view_w(w, o) is Some && premises_w(w, op_view_w(w, o).unwrap()))
}

/// [QD18] A sequence of committed operations, applied from `s0`, meets the refinement's premises: `s0` satisfies
/// P2's invariant, and every operation meets `m_pre` at the compared part where it is applied.
pub open spec fn m_scoped(c: NodeContext, s0: HView, ops: Seq<ConsensusOperations>) -> bool
    decreases ops.len(),
{
    if ops.len() == 0 { qs::inv(s0.0) } else {
        m_scoped(c, s0, ops.drop_last()) && m_pre(crate::protocol::Qdrant::dist::run::<QM>(c, s0, ops.drop_last()), ops.last())
    }
}

/// [QD18] The answers that are not service errors, in order: the ones the apply layer's spec speaks of (a service
/// error answers an application that did not complete; the entry is applied again).
pub open spec fn cans(rs: Seq<(ConsensusOperations, StorageResult<bool>)>) -> Seq<(ConsensusOperations, StorageResult<bool>)>
    decreases rs.len(),
{
    if rs.len() == 0 { Seq::empty() } else if completed(rs.last().1) { cans(rs.drop_last()).push(rs.last()) } else { cans(rs.drop_last()) }
}

/// The machine's step at a compared part is P3's at any state with that compared part, with the node's own context.
pub proof fn lemma_machine(s: ClusterState, ctx: NodeContext, o: ConsensusOperations)
    ensures
        QM::scope(ctx_shared(ctx), hview(s), o) == agree::p3_scope(s, ctx, o),
        QM::next(ctx_shared(ctx), hview(s), o) == agree::p3_next(s, ctx, o),
{
    let w = some_state(hview(s));
    assert(hview(w) == hview(s));
    agree::lemma_p3_same_hview(w, s, ctx_shared(ctx), o);
    agree::lemma_p3_ctx(s, ctx_shared(ctx), ctx, o);
}

/// The node's constants in the distributed spec: peer `i`, with the shared context.
pub open spec fn aconsts(i: int, ctx: NodeContext) -> AConsts<QM> {
    AConsts { log: false, me: i, c: ctx_shared(ctx) }
}

/// An application completed: a success, or the plan's rejection (not a service error).
pub open spec fn completed(r: StorageResult<bool>) -> bool {
    r is Ok || !(r->Err_0 is ServiceError)
}

/// A close of the log as the peer's record of an application.
pub open spec fn adone(s: Seg) -> ADone<QM> {
    ADone { o: s.op, r: s.r, completed: completed(s.r) }
}

/// The peer's record of applications: the log's closes.
pub open spec fn adones(ev: Seq<Event>) -> Seq<ADone<QM>> {
    hist(ev).map_values(|s: Seg| adone(s))
}

/// THE READING: peer `i`'s agreement log, from the node's log.
pub open spec fn ard(i: int, ctx: NodeContext, h0: HView, ev: Seq<Event>) -> ARead<QM> {
    aread::<QM>(aconsts(i, ctx), h0, adones(ev))
}

/// The answer the peer gives for the operation at index `idx`.
pub open spec fn reply_msg(i: int, idx: int, p: (ConsensusOperations, StorageResult<bool>)) -> AMsg<QM> {
    AMsg::Reply { from: i, idx, o: p.0, r: p.1 }
}

impl<C: CollectionContainer> ConsensusManager<C> {
    /// This node's agreement log, read off its log.
    pub open(crate) spec fn aread(self) -> ARead<QM> {
        ard(self.events@@.me, self.toc.spec_node_context(), self.events@@.h0, self.events@@.ev)
    }

    /// [QD14] IOMatch's input half over the lifetime, on P3's side: the receive record's readings, without the
    /// `None`s, are the agreement log's entries, in order (host.md §8).
    pub open(crate) spec fn rx_inv(self) -> bool {
        rx_msgs(self.recvd@@) == op_entries(self.events@@.me, self.aread().node.ops)
    }

    /// THE COUPLING of the agreement log with the driver, while the reading is alive.
    /// - StateMatch: the driver's invariant; storage's compared part is the reading's state, or ([QD18]) while the
    ///   reading waits for an operation's next attempt, storage is where its failed attempts may have left it
    ///   (`retry_pt`).
    /// - [QD18] P2: if the operations the reading applied meet the refinement's premises (`m_scoped`), the reading's
    ///   state satisfies P2's invariant; and so will the state after the operation it waits for, if that meets them.
    pub open(crate) spec fn agree_inv(self) -> bool {
        agree_core(self.aread(), ctx_shared(self.toc.spec_node_context()), self.events@@.h0, self.host_inv(), self.storage())
    }
}

/// The coupling (`agree_inv`), of what it reads: the agreement log's reading `a`, the shared context, the log's
/// start, the driver's invariant and storage. Opaque: the driver's code carries it whole (a step that leaves these
/// five leaves the coupling); `lemma_agree_step` and the run theorem open it.
#[verifier::opaque]
pub open spec fn agree_core(a: ARead<QM>, c: NodeContext, h0: HView, host_inv: bool, storage: ClusterState) -> bool {
    &&& a.alive ==> host_inv && match a.pend {
            None => hview(storage) == a.node.st,
            Some(o) => retry_pt(a.node.st, c, o, storage),
        }
    &&& a.alive && m_scoped(c, h0, a.node.ops) ==> qs::inv(a.node.st.0)
            && (a.pend matches Some(o) ==> (m_pre(a.node.st, o) ==> qs::inv(QM::next(c, a.node.st, o).0)))
}

/// A close added to the log: the record of applications gains it.
pub proof fn lemma_adones_close(ev: Seq<Event>, s: Seg)
    ensures adones(ev.push(Event::Close(s))) == adones(ev).push(adone(s)),
{
    super::events::lemma_hist_close(ev, s);
    assert(adones(ev.push(Event::Close(s))) =~= adones(ev).push(adone(s)));
}

/// A longer log: the reading extends, and is alive only if it was.
pub proof fn lemma_ard_grows(i: int, ctx: NodeContext, h0: HView, a: Seq<Event>, b: Seq<Event>)
    requires a.is_prefix_of(b),
    ensures
        ard(i, ctx, h0, a).log.is_prefix_of(ard(i, ctx, h0, b).log),
        ard(i, ctx, h0, a).node.ops.is_prefix_of(ard(i, ctx, h0, b).node.ops),
        ard(i, ctx, h0, b).alive ==> ard(i, ctx, h0, a).alive,
{
    super::events::lemma_hist_grows(a, b);
    assert(adones(a).is_prefix_of(adones(b))) by {
        assert forall|k: int| 0 <= k < adones(a).len() implies adones(a)[k] == #[trigger] adones(b)[k] by {
            assert(hist(a)[k] == hist(b)[k]);
        }
    }
    lemma_aread_grows::<QM>(aconsts(i, ctx), h0, adones(a), adones(b));
}

/// [QD18] The completed applications of a history are its answers that are not service errors.
pub proof fn lemma_comp_cans(h: Seq<Seg>)
    ensures
        comp(h.map_values(|s: Seg| adone(s))).len() == cans(resps(h)).len(),
        forall|j: int| 0 <= j < cans(resps(h)).len() ==>
            (#[trigger] cans(resps(h))[j]) == ((comp(h.map_values(|s: Seg| adone(s)))[j]).o, comp(h.map_values(|s: Seg| adone(s)))[j].r),
    decreases h.len(),
{
    if h.len() > 0 {
        let d = h.drop_last();
        lemma_comp_cans(d);
        assert(h.map_values(|s: Seg| adone(s)).drop_last() =~= d.map_values(|s: Seg| adone(s)));
        assert(resps(h).drop_last() =~= resps(d));
        assert(resps(h).last() == (h.last().op, h.last().r));
        assert(h.map_values(|s: Seg| adone(s)).last() == adone(h.last()));
    }
}

/// [QD18] The answers the reading's log records are the log's first answers that are not service errors: the
/// operations it applied are the first completed applications, all of them while it is alive.
pub proof fn lemma_ard_first(i: int, ctx: NodeContext, h0: HView, ev: Seq<Event>)
    ensures ({
        let a = ard(i, ctx, h0, ev);
        let cs = cans(resps(hist(ev)));
        &&& a.node.ops.len() <= cs.len()
        &&& a.rs.len() == a.node.ops.len()
        &&& a.alive ==> a.node.ops.len() == cs.len()
        &&& forall|j: int| 0 <= j < a.node.ops.len() ==> (#[trigger] cs[j]) == (a.node.ops[j], a.rs[j])
    }),
{
    lemma_aread_first::<QM>(aconsts(i, ctx), h0, adones(ev));
    lemma_comp_cans(hist(ev));
    let a = ard(i, ctx, h0, ev);
    let cs = cans(resps(hist(ev)));
    assert forall|j: int| 0 <= j < a.node.ops.len() implies (#[trigger] cs[j]) == (a.node.ops[j], a.rs[j]) by {
        assert(a.node.ops[j] == comp(adones(ev))[j].o);
    }
}

// ---------------------------------------------------------------
// [QD18] One application against the reading: a completed application, a failed attempt, a replay
// ---------------------------------------------------------------

/// L5 for P1's scope and acceptance: two contexts that differ only in `peer_id` give the same.
pub proof fn lemma_p1_ctx(s: ClusterState, a: NodeContext, b: NodeContext, o: ConsensusOperations)
    requires ctx_shared(a) == ctx_shared(b),
    ensures rp::p1_scope(s, a, o) == rp::p1_scope(s, b, o), rp::p1_accepts(s, a, o) == rp::p1_accepts(s, b, o),
{
    assert(a.is_distributed == b.is_distributed && a.max_collections == b.max_collections);
}

/// What `retried_one` says of the storage before and after one attempt, when its hypothesis holds.
pub open spec fn retried_s(s0: ClusterState, s1: ClusterState, ctx: NodeContext, o: ConsensusOperations, r: StorageResult<bool>,
    reload: bool) -> bool {
    let acts = rp::p1_acts(s0, o);
    &&& r is Ok ==> rp::p1_accepts(s0, ctx, o) && view(s1) == qa::apply_all(view(s0), acts) && rp::p1_kept(s0, s1, o)
    &&& r is Err ==> (s1 == s0 && !rp::p1_accepts(s0, ctx, o) && !reload)
        || (reload && rp::p1_accepts(s0, ctx, o) && rp::traj_point(view(s0), acts, view(s1)) && rp::p1_kept(s0, s1, o))
}

/// THE REPLAY AT THE READING (P1 in the run). Storage `x` is where failed attempts of `o` left it, the first begun
/// at compared part `h`; one more attempt takes it to `s1` with result `r`. P1 covers the operation at `x`. If the
/// attempt completed (a success, or the plan's rejection), storage's compared part is the machine's step from `h`:
/// where one application from `h` leads. If it failed again, storage is again where failed attempts leave it.
pub proof fn lemma_retry_step(h: HView, ctx: NodeContext, o: ConsensusOperations, x: ClusterState, s1: ClusterState,
    r: StorageResult<bool>, reload: bool)
    requires
        retry_pt(h, ctx_shared(ctx), o, x),
        QM::scope(ctx_shared(ctx), h, o),
        rp::p1_scope(x, ctx, o) ==> retried_s(x, s1, ctx, o, r, reload),
        agree::p3_scope(x, ctx, o) && completed(r) ==> hview(s1) == agree::p3_next(x, ctx, o),
        r is Err && !(r->Err_0 is ServiceError) ==> s1 == x && !reload,
    ensures
        rp::p1_scope(x, ctx, o),
        completed(r) ==> hview(s1) == QM::next(ctx_shared(ctx), h, o),
        !completed(r) ==> retry_pt(h, ctx_shared(ctx), o, s1),
{
    let c = ctx_shared(ctx);
    let w = some_state(h);
    let a0 = rp::p1_acts(w, o);
    lemma_p1_ctx(w, c, ctx, o);
    lemma_p1_ctx(x, c, ctx, o);
    assert(ctx_shared(c) == c);
    if hview(x) == h {
        // nothing of the plan took effect: an attempt from the first state
        rp::lemma_p1_same_hview(w, x, ctx, o);
        lemma_machine(x, ctx, o);
        if !completed(r) && !(s1 == x) {
            assert(rp::p1_kept(w, s1, o));
        }
    } else {
        let j = choose|j: int| 0 <= j <= a0.len() && #[trigger] qa::apply_all(h.0, a0.take(j)) == view(x);
        rp::lemma_p1_retry(w, x, c, o, j);
        let again = rp::p1_acts(x, o);
        if r is Ok {
            // the replay reaches the goal; the aliases and the peers are the first state's
            assert(view(s1) == qa::apply_all(h.0, a0));
            assert(hview(s1) == QM::next(c, h, o));
        } else if completed(r) {
            // rejected: the crash had reached the goal
            assert(view(x) == qa::apply_all(h.0, a0));
            assert(hview(x) == QM::next(c, h, o));
        } else if !(s1 == x) {
            // a crash during the replay: on the first plan's trajectory
            let k = choose|k: int| 0 <= k <= again.len() && #[trigger] qa::apply_all(view(x), again.take(k)) == view(s1);
            rp::lemma_shaped_prefix(h.0, a0, j, again, k);
            assert(rp::p1_kept(w, s1, o));
        }
    }
}

/// P2 for one completed application, from a state that satisfies P2's invariant, of an operation that meets the
/// refinement's premises there: the model's step (`applied_one`), a stutter (`stuttered_one`), or the plan's
/// rejection keeps the invariant (`theorem_p2_step`).
pub proof fn lemma_p2_direct<C: CollectionContainer>(m0: ConsensusManager<C>, m1: ConsensusManager<C>, o: ConsensusOperations,
    r: StorageResult<bool>)
    requires
        m0.host_inv(), qs::inv(view(m0.storage())), m_pre(hview(m0.storage()), o), completed(r),
        applied_one(m0, m1, o, r), stuttered_one(m0, m1, o, r),
        r is Err ==> m1.storage() == m0.storage(),
    ensures qs::inv(view(m1.storage())),
{
    let s0 = m0.storage();
    let w = some_state(hview(s0));
    assert(hview(w) == hview(s0));
    if r is Ok && !local_op(o) {
        let op = op_view_w(w, o).unwrap();
        lemma_same_hview(w, s0, o, op, Seq::empty());
        crate::protocol::Qdrant::p2::theorem_p2_step(view(s0), op);
    }
}

/// P2 for the operation a failed first attempt leaves the reading waiting for: where one application leads
/// satisfies P2's invariant, if the operation meets the refinement's premises (`p2_one`: the first attempt's plan
/// refines the model's step).
pub proof fn lemma_p2_first<C: CollectionContainer>(m0: ConsensusManager<C>, o: ConsensusOperations)
    requires
        m0.host_inv(), p2_one(m0, o),
        QM::retriable(ctx_shared(m0.toc_s().spec_node_context()), hview(m0.storage()), o),
        m_pre(hview(m0.storage()), o),
    ensures qs::inv(QM::next(ctx_shared(m0.toc_s().spec_node_context()), hview(m0.storage()), o).0),
{
    let s0 = m0.storage();
    let ctx = m0.toc.spec_node_context();
    let c = ctx_shared(ctx);
    let w = some_state(hview(s0));
    assert(hview(w) == hview(s0));
    let op = op_view_w(w, o).unwrap();
    lemma_same_hview(w, s0, o, op, Seq::empty());
    rp::lemma_p1_same_hview(w, s0, c, o);
    lemma_p1_ctx(s0, c, ctx, o);
    lemma_machine(s0, ctx, o);
}

/// THE AGREEMENT LOG'S COUPLING OVER ONE APPLICATION (`apply_normal_entry`): `m0` before, `m1` after the attempt
/// (`apply_with_state_machine`, whose postconditions are the premises), `m2` after the application's close `seg`
/// joined the log. The coupling holds again; the reading gained the operation, or nothing; while it is alive, it
/// gained the operation exactly if the application completed.
pub proof fn lemma_agree_step<C: CollectionContainer>(m0: ConsensusManager<C>, m1: ConsensusManager<C>, m2: ConsensusManager<C>,
    o: ConsensusOperations, r: StorageResult<bool>, seg: Seg)
    requires
        applied_one(m0, m1, o, r), retried_one(m0, m1, o, r), stuttered_one(m0, m1, o, r), p3_one(m0, m1, o, r), p2_one(m0, o),
        r is Err && !(r->Err_0 is ServiceError) ==> m1.storage() == m0.storage() && (m0.host_inv() ==> m1.host_inv())
            && !m1.state_machine_s().needs_reload,
        m1.toc_s().spec_node_context() == m0.toc_s().spec_node_context(),
        m2.toc_s() == m1.toc_s() && m2.persistent_s() == m1.persistent_s() && m2.state_machine_s() == m1.state_machine_s(),
        m2.events_s()@@.h0 == m0.events_s()@@.h0 && m2.events_s()@@.me == m0.events_s()@@.me,
        adones(m2.events_s()@@.ev) == adones(m0.events_s()@@.ev).push(adone(seg)),
        seg.op == o && seg.r == r,
    ensures
        m0.agree_inv() ==> m2.agree_inv(),
        m2.aread().node.ops == m0.aread().node.ops || m2.aread().node.ops == m0.aread().node.ops.push(o),
        m2.aread().alive ==> m2.aread().node.ops == m0.aread().node.ops + (if completed(r) { seq![o] } else { Seq::<ConsensusOperations>::empty() }),
{
    reveal(agree_core);
    let me = m0.events@@.me;
    let ctx = m0.toc.spec_node_context();
    let c = ctx_shared(ctx);
    let h0 = m0.events@@.h0;
    let a0 = m0.aread();
    let a1 = m2.aread();
    let (s0, s1) = (m0.storage(), m1.storage());
    lemma_aread_push::<QM>(aconsts(me, ctx), h0, adones(m0.events@@.ev), adone(seg));
    lemma_aread_run::<QM>(aconsts(me, ctx), h0, adones(m0.events@@.ev));
    assert(m2.storage() == s1 && m2.host_inv() == m1.host_inv());
    assert(a0.node.ops + seq![o] =~= a0.node.ops.push(o));
    assert(a0.node.ops + Seq::<ConsensusOperations>::empty() =~= a0.node.ops);
    if a1.alive && m0.agree_inv() {
        let h = a0.node.st;
        assert(QM::scope(c, h, o));
        if a0.pend is None {
            lemma_machine(s0, ctx, o);
            if completed(r) {
                // the machine's step (`p3_one`)
                assert(hview(s1) == QM::next(c, h, o));
                if m_scoped(c, h0, a1.node.ops) {
                    assert(a1.node.ops.drop_last() =~= a0.node.ops);
                    lemma_p2_direct(m0, m1, o, r);
                }
            } else {
                // a first failure: the reading waits
                let w = some_state(h);
                assert(hview(w) == h);
                assert(retry_pt(h, c, o, s0));
                lemma_retry_step(h, ctx, o, s0, s1, r, m1.state_machine.needs_reload);
                if m_scoped(c, h0, a1.node.ops) && m_pre(h, o) {
                    lemma_p2_first(m0, o);
                }
            }
        } else {
            // an attempt of the operation the reading waits for
            lemma_retry_step(h, ctx, o, s0, s1, r, m1.state_machine.needs_reload);
            if completed(r) && m_scoped(c, h0, a1.node.ops) {
                assert(a1.node.ops.drop_last() =~= a0.node.ops);
            }
        }
    }
}

} // verus!
