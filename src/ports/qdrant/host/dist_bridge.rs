//! [QD9-5] Qdrant's apply layer as an instance of the run model (`protocol/ghost_log_exec.rs`) and of the
//! composition theorem (docs/ghost-log/qdrant/roadmap.md §10): the peers' agreement logs and the committed log's,
//! under the run model's premises, form a behavior of the apply layer's distributed spec
//! (`protocol/Qdrant/dist.rs`), whose safety theorem then gives agreement (P3): two peers whose logs still follow
//! storage and that applied the same number of committed operations hold the same compared part.
//!
//! The nodes. Node 0 is the committed log: what consensus gives the peers (Raft's state-machine safety, L1 to L3
//! of roadmap.md §2). It is a contract node (gate class 2): its log is certified as the spec's committed log (one
//! operation per index, served as committed), and it keeps the run model's per-call guarantees. It replaces
//! R-Agree, which was a premise about two peers' WALs. Nodes 1.. are the peers: the driver
//! (`host/entry.rs`), whose agreement log is a reading of its one log (`agreement::ard`, QD11).
//!
//! A peer's run. Its boundaries are points at which the driver's coupling of the agreement log and IOMatch's
//! output half hold (`agree_inv`, `io_inv`): the entry points' returns. The record of what it handed out is the
//! answers the notifier was handed (`responses`), as far as the agreement log records them (all of them while it
//! is alive); the record of what it was handed is read off the agreement log, and tied to the WAL by
//! `apply_entries`.
//!
//! What stays trusted (P1 to P3 at this wire): a node's calls do not overlap; an entry a call applied was served
//! by a call of the committed log that had returned before, and is addressed to the peer that applied it.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::*;
use super::agreement::*;
use super::events::Event;
use crate::ports::qdrant::couple::*;
use crate::ports::qdrant::csm::{NodeContext, ctx_shared};
use crate::ports::qdrant::ops::ConsensusOperations;
use crate::protocol::Qdrant::dist::*;
use crate::protocol::Qdrant::dist_compose::*;
use crate::protocol::Qdrant::dist_log::*;
use crate::protocol::ghost_log_core::{Entry, fully_closed, is_mark, is_close, log_grows, replay_from, boundaries, lemma_boundaries_basic};
use crate::protocol::ghost_log_local::routed;
use crate::protocol::ghost_log_compose as gc;
use crate::protocol::ghost_log_compose::{ComposeProtocol, nsegs, seg_lo, seg_hi, lemma_boundaries_adjacent};
use crate::protocol::ghost_log_exec as gx;
use crate::protocol::ghost_log_exec::{ExecBridge, NodeRun};
use crate::protocol::ghost_log_run::RunProtocol;
use crate::protocol::Qdrant::safety as qs; // [QD18]

verus! {

pub type QCfg = ACfg<QM>;
pub type QMsg = AMsg<QM>;

// ---------------------------------------------------------------
// The bridge
// ---------------------------------------------------------------

/// The run model's view of the wire between the committed log and the peers: the spec's messages.
pub struct ApplyWire;

/// An entry goes to the peer it names; an answer goes to the operation's clients, who are no node.
pub open spec fn wire_dst(w: QMsg) -> int {
    match w {
        AMsg::Entry { to, .. } => to,
        AMsg::Reply { .. } => -1,
    }
}

impl ExecBridge<QP> for ApplyWire {
    type Wire = QMsg;

    open spec fn reads(&self, cfg: QCfg, i: int, e: Entry<QP>, w: QMsg) -> bool {
        recv_of::<QM>()(e) == Some(w)
    }

    open spec fn recorded(&self, cfg: QCfg, j: int, l: Seq<Entry<QP>>, w: QMsg) -> bool {
        exists|t: int| 0 <= t < l.len() && sent_of::<QM>()(#[trigger] l[t]) == Some(w)
    }

    open spec fn dst(&self, cfg: QCfg, w: QMsg) -> int { wire_dst(w) }

    open spec fn is_rcv(&self, e: Entry<QP>) -> bool { e is Recv }

    open spec fn rcv_pos(&self, cfg: QCfg, log: Seq<Entry<QP>>, k: int) -> int { gx::trig_pos::<QP>(log, k) }

    open spec fn at_close(&self) -> bool { false }

    proof fn lemma_consumed_pos(&self, cfg: QCfg, i: int, log: Seq<Entry<QP>>, k: int) {
        lemma_boundaries_adjacent::<QP>(log, k);
        gx::lemma_opener_pos::<QP>(log, seg_hi::<QP>(log, k) - 1);
    }

    proof fn lemma_bridge(&self, cfg: QCfg, i: int, li: Seq<Entry<QP>>, k: int, j: int, lj: Seq<Entry<QP>>, h: int, w: QMsg) {
        // The message the segment consumes is the one its trigger reads.
        lemma_boundaries_adjacent::<QP>(li, k);
        gx::lemma_opener_pos::<QP>(li, seg_hi::<QP>(li, k) - 1);
        assert(QP::consumed(cfg, i, li, k) == Some(w));
        // Its `Send` lies below `h`, in a closed segment of the sender, which emits it.
        let lh = lj.take(h);
        let t = choose|t: int| 0 <= t < lh.len() && sent_of::<QM>()(#[trigger] lh[t]) == Some(w);
        assert(lj[t] == lh[t]);
        assert(lj[t] is Send && lj[t]->Send_1 == w);
        let k1 = gx::lemma_seg_containing::<QP>(lj, t);
        lemma_boundaries_adjacent::<QP>(lj, k1);
        gx::lemma_send_between::<QP>(lj, seg_lo::<QP>(lj, k1), seg_hi::<QP>(lj, k1), t);
        assert(QP::emits(cfg, j, lj, k1, QP::consumed(cfg, i, li, k)->Some_0));
        assert(0 <= k1 < nsegs::<QP>(lj) && seg_lo::<QP>(lj, k1) <= t < seg_hi::<QP>(lj, k1) && t < h
            && !is_mark::<QP>(lj[t]) && QP::emits(cfg, j, lj, k1, QP::consumed(cfg, i, li, k)->Some_0));
    }
}

// ---------------------------------------------------------------
// A peer's run
// ---------------------------------------------------------------

/// The answers the notifier was handed, as the spec's messages. [QD18] The `j`-th answer that is not a service
/// error reads as the peer's answer for its `j`-th operation, as far as the agreement log records them (all of them
/// while it is alive). A service error is no message of the spec: it answers an application that did not complete,
/// and the entry is applied again (L6; `responded_one` claims nothing of it).
pub open(crate) spec fn replies_sent<C: CollectionContainer>(m: ConsensusManager<C>) -> Seq<QMsg> {
    Seq::new(m.aread().node.ops.len(), |j: int| reply_msg(m.events@@.me, j, cans(m.responses@@)[j]))
}

/// A boundary of peer `i`'s run under the configuration `cfg`: the driver's coupling of the agreement log and
/// IOMatch's output half, for this node of the spec, from the configuration's start.
pub open(crate) spec fn p_bound<C: CollectionContainer>(cfg: QCfg, i: int, m: ConsensusManager<C>) -> bool {
    &&& i >= 1
    &&& m.agree_inv()
    &&& m.io_inv()
    &&& m.rx_inv() // [QD14] the receive record's readings are the agreement log's
    &&& m.events@@.me == i
    &&& m.events@@.h0 == cfg.s0
    &&& ctx_shared(m.toc.spec_node_context()) == cfg.c
}

/// One call: what every entry point ensures of the node's log (it grows; its constants and the node's context
/// stay).
pub open(crate) spec fn p_call<C: CollectionContainer>(a: ConsensusManager<C>, b: ConsensusManager<C>) -> bool {
    &&& a.events@@.ev.is_prefix_of(b.events@@.ev)
    &&& b.events@@.h0 == a.events@@.h0 && b.events@@.me == a.events@@.me
    &&& b.toc.spec_node_context() == a.toc.spec_node_context()
}

/// Peer `i`'s run as the run model sees it. [QD14] Both records are the driver's I/O records: the answers handed to
/// the notifier (as far as the agreement log records them) and the readings of the entries handed to the operation
/// applier (`rx_msgs`; until QD14 read off the agreement log, which `rx_inv` makes the same).
pub open(crate) spec fn p_run<C: CollectionContainer>(st: Seq<ConsensusManager<C>>, ts: Seq<int>, te: Seq<int>) -> NodeRun<QP, QMsg> {
    NodeRun {
        logs: Seq::new(st.len(), |x: int| st[x].aread().log),
        sent: Seq::new(st.len(), |x: int| replies_sent(st[x])),
        recvd: Seq::new(st.len(), |x: int| rx_msgs(st[x].recvd@@)),
        ts: ts,
        te: te,
    }
}

/// Peer `i`'s run by its boundaries: an empty log, every boundary as the driver leaves it, one call at a time (P1).
/// [QD18] No premise of the theorem any more: it follows from a run driven by the entry point (`lemma_p_driven`).
pub open(crate) spec fn p_run_ok<C: CollectionContainer>(cfg: QCfg, i: int, st: Seq<ConsensusManager<C>>, ts: Seq<int>, te: Seq<int>) -> bool {
    &&& st.len() == ts.len() + 1
    &&& te.len() == ts.len()
    &&& st[0].events@@.ev == Seq::<Event>::empty()
    &&& forall|x: int| 0 <= x < st.len() ==> p_bound(cfg, i, #[trigger] st[x])
    &&& forall|x: int| 0 <= x < ts.len() ==> #[trigger] p_call(st[x], st[x + 1])
    &&& gx::timing_ok(p_run(st, ts, te))
}

/// At a boundary the agreement log is certified for this node of the spec.
proof fn lemma_p_cert_facts<C: CollectionContainer>(cfg: QCfg, i: int, m: ConsensusManager<C>)
    requires p_bound(cfg, i, m),
    ensures
        aconsts(m.events@@.me, m.toc.spec_node_context()) == consts_of(cfg, i),
        aread_cert::<QM>(consts_of(cfg, i), cfg.s0, m.aread()),
{
    lemma_aread_cert::<QM>(aconsts(i, m.toc.spec_node_context()), cfg.s0, adones(m.events@@.ev));
}

/// At a boundary the answers handed out are the sends the agreement log records.
proof fn lemma_replies<C: CollectionContainer>(cfg: QCfg, i: int, m: ConsensusManager<C>)
    requires p_bound(cfg, i, m),
    ensures replies_sent(m) == sent_rec(m.aread().log),
{
    lemma_p_cert_facts(cfg, i, m);
    let a = m.aread();
    lemma_ard_first(i, m.toc.spec_node_context(), cfg.s0, m.events@@.ev);
    let h = m.history();
    assert(replies_sent(m) =~= sent_rec(a.log)) by {
        assert forall|j: int| 0 <= j < replies_sent(m).len() implies replies_sent(m)[j] == #[trigger] sent_rec(a.log)[j] by {
            assert(sent_rec(a.log)[j] == aread_reply(consts_of(cfg, i), a, j));
            assert(cans(m.responses@@)[j] == (a.node.ops[j], a.rs[j]));
        }
    }
}

/// [QD14] At a boundary the receive record's readings are the receipts the agreement log records.
proof fn lemma_rx_recv<C: CollectionContainer>(cfg: QCfg, i: int, m: ConsensusManager<C>)
    requires p_bound(cfg, i, m),
    ensures rx_msgs(m.recvd@@) == recv_rec(m.aread().log),
{
    lemma_p_cert_facts(cfg, i, m);
    let a = m.aread();
    let c = consts_of(cfg, i);
    assert(op_entries(m.events@@.me, a.node.ops) =~= Seq::new(a.node.ops.len(), |j: int| aread_entry(c, a, j)));
}

/// The boundaries give the run model's per-call guarantees.
pub proof fn lemma_p_node_ok<C: CollectionContainer>(cfg: QCfg, i: int, st: Seq<ConsensusManager<C>>, ts: Seq<int>, te: Seq<int>)
    requires p_run_ok(cfg, i, st, ts, te), 1 <= i < nn(cfg),
    ensures gx::node_ok::<QP, ApplyWire>(ApplyWire, cfg, i, p_run(st, ts, te)),
{
    let r = p_run(st, ts, te);
    let b = ApplyWire;
    assert(gx::shape_ok(r));
    assert(p_bound(cfg, i, st[0]));
    assert(r.recvd[0].len() == 0) by {
        lemma_rx_recv(cfg, i, st[0]); // [QD14]
        assert(crate::ports::qdrant::host::events::hist(st[0].events@@.ev) =~= Seq::<Seg>::empty());
        assert(adones(st[0].events@@.ev) =~= Seq::<ADone<QM>>::empty());
        assert(st[0].aread().log =~= Seq::<Entry<QP>>::empty());
    }
    assert forall|x: int| 0 <= x < gx::ncalls(r) implies #[trigger] gx::call_ok(r, x) by {
        assert(p_call(st[x], st[x + 1]));
        assert(p_bound(cfg, i, st[x]) && p_bound(cfg, i, st[x + 1]));
        lemma_ard_grows(i, st[x].toc.spec_node_context(), cfg.s0, st[x].events@@.ev, st[x + 1].events@@.ev);
        let la = st[x].aread().log;
        let lb = st[x + 1].aread().log;
        assert(lb.take(la.len() as int) =~= la);
        gx::lemma_picks_grows::<QP, QMsg>(la, lb, recv_of::<QM>());
        gx::lemma_picks_grows::<QP, QMsg>(la, lb, sent_of::<QM>());
        lemma_replies(cfg, i, st[x]);
        lemma_replies(cfg, i, st[x + 1]);
        lemma_rx_recv(cfg, i, st[x]); // [QD14]
        lemma_rx_recv(cfg, i, st[x + 1]);
    }
    assert forall|x: int| 0 <= x <= gx::ncalls(r) implies #[trigger] gx::bound_ok::<QP, ApplyWire>(b, cfg, i, r, x) by {
        assert(p_bound(cfg, i, st[x]));
        let l = st[x].aread().log;
        lemma_replies(cfg, i, st[x]);
        lemma_rx_recv(cfg, i, st[x]); // [QD14]
        assert(r.logs[x] == l && r.sent[x] == sent_rec(l) && r.recvd[x] == recv_rec(l));
        assert forall|u: int| 0 <= u < r.sent[x].len() implies b.recorded(cfg, i, l, #[trigger] r.sent[x][u]) by {
            gx::lemma_picks_from::<QP, QMsg>(l, sent_of::<QM>(), u);
        }
        assert forall|p: int| 0 <= p < l.len() && b.is_rcv(#[trigger] l[p]) implies
            exists|t: int| 0 <= t < r.recvd[x].len() && b.reads(cfg, i, l[p], #[trigger] r.recvd[x][t]) by {
            gx::lemma_picks_has::<QP, QMsg>(l, recv_of::<QM>(), p);
            let t = choose|t: int| 0 <= t < recv_rec(l).len() && #[trigger] recv_rec(l)[t] == recv_of::<QM>()(l[p])->Some_0;
            assert(b.reads(cfg, i, l[p], r.recvd[x][t]));
        }
    }
}

/// Every log of the spec is routed (the spec constrains no destination).
pub proof fn lemma_routed(log: Seq<Entry<QP>>)
    ensures routed::<QP>(log),
{
}

/// A peer's agreement log at a boundary is certified.
pub proof fn lemma_p_cert<C: CollectionContainer>(cfg: QCfg, i: int, m: ConsensusManager<C>)
    requires p_bound(cfg, i, m),
    ensures gc::node_cert_from::<QP>(init_node(cfg), m.aread().log, consts_of(cfg, i)),
{
    lemma_p_cert_facts(cfg, i, m);
    lemma_routed(m.aread().log);
}

/// A closed log that ends at a `Close` (or is empty) is all segments: its last boundary is its end.
pub proof fn lemma_all_segs(log: Seq<Entry<QP>>)
    requires fully_closed::<QP>(log), log.len() == 0 || log.last() is Close,
    ensures seg_lo::<QP>(log, nsegs::<QP>(log)) == log.len(),
{
    lemma_boundaries_basic::<QP>(log);
    if boundaries::<QP>(log).last() < log.len() {
        assert(!is_close::<QP>(log[log.len() - 1]));
    }
}

// ---------------------------------------------------------------
// [QD18] A peer's run, driven by the entry point
// ---------------------------------------------------------------

/// The peer is settled: its agreement log follows storage, and it waits for no replay.
pub open(crate) spec fn settled<C: CollectionContainer>(m: ConsensusManager<C>) -> bool {
    m.aread().alive && m.aread().pend is None
}

/// The manager as the host builds it (D3, D4; the port has no constructor): an empty log and empty I/O records,
/// this peer's index, the configuration's start as the log's and as storage's compared part, the shared context,
/// and a cache coupled with storage or marked for reloading.
pub open(crate) spec fn p_init<C: CollectionContainer>(cfg: QCfg, i: int, m: ConsensusManager<C>) -> bool {
    &&& i >= 1
    &&& m.events@@.ev == Seq::<Event>::empty()
    &&& m.responses@@ == Seq::<(ConsensusOperations, StorageResult<bool>)>::empty()
    &&& m.recvd@@ == Seq::<QIo>::empty()
    &&& m.events@@.me == i
    &&& m.events@@.h0 == cfg.s0
    &&& ctx_shared(m.toc.spec_node_context()) == cfg.c
    &&& m.host_inv()
    &&& hview(m.storage()) == cfg.s0
}

/// A restart of the peer between two calls. What is on disk stays: storage (the table of contents and the persistent
/// state, with the apply queue's cursor) and the WAL. The node's log and its I/O records are history, not state.
/// The cache is lost: it is rebuilt from storage (`CachedStateMachine::new`) or marked for it.
pub open(crate) spec fn restarted<C: CollectionContainer>(a: ConsensusManager<C>, b: ConsensusManager<C>) -> bool {
    &&& b.persistent == a.persistent && b.toc == a.toc && b.wal == a.wal
    &&& b.responses == a.responses && b.recvd == a.recvd && b.events == a.events
    &&& b.state_machine.needs_reload
        || (b.cache() == a.storage() && b.state_machine.machine.spec_context() == a.toc.spec_node_context())
}

/// The host between two calls (consensus appends to the WAL and queues committed entries): the WAL and the apply
/// queue change, and nothing else.
pub open(crate) spec fn hosted<C: CollectionContainer>(a: ConsensusManager<C>, b: ConsensusManager<C>) -> bool {
    &&& b.persistent.rest == a.persistent.rest && b.toc == a.toc && b.state_machine == a.state_machine
    &&& b.responses == a.responses && b.recvd == a.recvd && b.events == a.events
}

/// ONE STEP OF A PEER'S RUN: a call of `apply_entries` in scope, by its contract (`entry::applied_entries`, which
/// the function ensures; a call that fails with a service error in the middle of an entry's plan included); a
/// restart; or the host's bookkeeping between calls.
pub open(crate) spec fn p_step<C: CollectionContainer>(a: ConsensusManager<C>, b: ConsensusManager<C>) -> bool {
    ||| super::entry::entries_pre(a) && super::entry::applied_entries(a, b)
    ||| restarted(a, b)
    ||| hosted(a, b)
}

/// PEER `i`'S RUN, DRIVEN: the manager as the host builds it, then steps (`p_step`), one at a time (P1).
pub open(crate) spec fn p_driven<C: CollectionContainer>(cfg: QCfg, i: int, st: Seq<ConsensusManager<C>>, ts: Seq<int>, te: Seq<int>) -> bool {
    &&& st.len() == ts.len() + 1
    &&& te.len() == ts.len()
    &&& p_init(cfg, i, st[0])
    &&& forall|x: int| 0 <= x < ts.len() ==> #[trigger] p_step(st[x], st[x + 1])
    &&& gx::timing_ok(p_run(st, ts, te))
}

/// The manager as built is a boundary.
proof fn lemma_p_init<C: CollectionContainer>(cfg: QCfg, i: int, m: ConsensusManager<C>)
    requires p_init(cfg, i, m),
    ensures p_bound(cfg, i, m),
{
    reveal(agree_core);
    assert(crate::ports::qdrant::host::events::hist(m.events@@.ev) =~= Seq::<Seg>::empty());
    assert(adones(m.events@@.ev) =~= Seq::<ADone<QM>>::empty());
    assert(resps(m.history()) =~= Seq::<(ConsensusOperations, StorageResult<bool>)>::empty());
    assert(op_entries(m.events@@.me, m.aread().node.ops) =~= Seq::<QMsg>::empty());
}

/// A step from a boundary ends at a boundary, and is a call as the run model reads one.
proof fn lemma_p_step<C: CollectionContainer>(cfg: QCfg, i: int, a: ConsensusManager<C>, b: ConsensusManager<C>)
    requires p_bound(cfg, i, a), p_step(a, b),
    ensures p_bound(cfg, i, b), p_call(a, b),
{
    if !(super::entry::entries_pre(a) && super::entry::applied_entries(a, b)) {
        // a restart or the host: the log, the records and storage are as they were
        reveal(agree_core);
        assert(b.aread() == a.aread());
        assert(b.storage() == a.storage());
        assert(a.aread().alive ==> b.host_inv());
    }
}

/// THE BOUNDARIES OF A DRIVEN RUN: every point of it is a boundary as the driver leaves one.
proof fn lemma_p_driven<C: CollectionContainer>(cfg: QCfg, i: int, st: Seq<ConsensusManager<C>>, ts: Seq<int>, te: Seq<int>, x: int)
    requires p_driven(cfg, i, st, ts, te), 0 <= x < st.len(),
    ensures p_bound(cfg, i, st[x]), x > 0 ==> p_call(st[x - 1], st[x]),
    decreases x,
{
    if x == 0 {
        lemma_p_init(cfg, i, st[0]);
    } else {
        lemma_p_driven(cfg, i, st, ts, te, x - 1);
        let y = x - 1;
        assert(p_step(st[y], st[y + 1]));
        lemma_p_step(cfg, i, st[y], st[y + 1]);
    }
}

/// A driven run is a run by its boundaries.
proof fn lemma_p_run_ok<C: CollectionContainer>(cfg: QCfg, i: int, st: Seq<ConsensusManager<C>>, ts: Seq<int>, te: Seq<int>)
    requires p_driven(cfg, i, st, ts, te),
    ensures p_run_ok(cfg, i, st, ts, te),
{
    assert forall|x: int| 0 <= x < st.len() implies p_bound(cfg, i, #[trigger] st[x]) by {
        lemma_p_driven(cfg, i, st, ts, te, x);
    }
    assert forall|x: int| 0 <= x < ts.len() implies #[trigger] p_call(st[x], st[x + 1]) by {
        lemma_p_driven(cfg, i, st, ts, te, x + 1);
    }
}

/// The operations a peer had applied at a boundary are the first of those it applied by a later one.
proof fn lemma_p_ops_grow<C: CollectionContainer>(cfg: QCfg, i: int, st: Seq<ConsensusManager<C>>, ts: Seq<int>, te: Seq<int>, x: int, y: int)
    requires p_run_ok(cfg, i, st, ts, te), 0 <= x <= y < st.len(),
    ensures
        st[x].events@@.ev.is_prefix_of(st[y].events@@.ev),
        st[x].aread().node.ops.is_prefix_of(st[y].aread().node.ops),
    decreases y - x,
{
    assert(p_bound(cfg, i, st[x]) && p_bound(cfg, i, st[y]));
    if x < y {
        lemma_p_ops_grow(cfg, i, st, ts, te, x, y - 1);
        let z = y - 1;
        assert(p_call(st[z], st[z + 1]));
        assert(st[x].events@@.ev.is_prefix_of(st[y].events@@.ev)) by {
            assert forall|k: int| 0 <= k < st[x].events@@.ev.len() implies st[x].events@@.ev[k] == #[trigger] st[y].events@@.ev[k] by {
                assert(st[x].events@@.ev[k] == st[z].events@@.ev[k]);
            }
        }
    }
    assert(aconsts(i, st[x].toc.spec_node_context()) == aconsts(i, st[y].toc.spec_node_context()));
    lemma_ard_grows(i, st[y].toc.spec_node_context(), cfg.s0, st[x].events@@.ev, st[y].events@@.ev);
}

/// A message a node's log records as sent is in the network once the schedule ran every segment.
proof fn lemma_sent_in_net(cfg: QCfg, logs: Seq<Seq<Entry<QP>>>, sched: Seq<int>, i: int, t: int)
    requires
        gc::sched_ok::<QP>(cfg, logs, sched),
        0 <= i < nn(cfg), fully_closed::<QP>(logs[i]),
        gc::count(sched, i, sched.len() as int) == nsegs::<QP>(logs[i]),
        0 <= t < logs[i].len(), logs[i][t] is Send,
    ensures gc::ds_at::<QP>(cfg, logs, sched, sched.len() as int).net.contains(logs[i][t]->Send_1),
{
    let l = logs[i];
    let w = l[t]->Send_1;
    let k1 = gx::lemma_seg_containing::<QP>(l, t);
    lemma_boundaries_adjacent::<QP>(l, k1);
    gx::lemma_send_between::<QP>(l, seg_lo::<QP>(l, k1), seg_hi::<QP>(l, k1), t);
    assert(QP::emits(cfg, i, l, k1, w));
    gc::lemma_count_scheduled(sched, i, sched.len() as int, k1);
    let m1 = choose|m1: int| 0 <= m1 < sched.len() && #[trigger] sched[m1] == i && gc::count(sched, i, m1) == k1;
    QP::lemma_emits_in_net(cfg, gc::ds_at::<QP>(cfg, logs, sched, m1), i, l, k1, w);
    assert(gc::ds_at::<QP>(cfg, logs, sched, m1 + 1)
        == QP::dstep(cfg, gc::ds_at::<QP>(cfg, logs, sched, m1), sched[m1], logs[sched[m1]], gc::count(sched, sched[m1], m1)));
    crate::protocol::ghost_log_run::lemma_net_kept_from::<QP>(cfg, logs, sched, w, m1 + 1, sched.len() as int);
}

/// A sequence of operations that meets the refinement's premises: so do its first operations.
pub proof fn lemma_m_scoped_prefix(c: NodeContext, s0: HView, a: Seq<ConsensusOperations>, b: Seq<ConsensusOperations>)
    requires m_scoped(c, s0, b), a.is_prefix_of(b),
    ensures m_scoped(c, s0, a),
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        let d = b.drop_last();
        assert(a.is_prefix_of(d)) by {
            assert forall|k: int| 0 <= k < a.len() implies a[k] == #[trigger] d[k] by { assert(a[k] == b[k]); }
        }
        lemma_m_scoped_prefix(c, s0, a, d);
    }
}

// ---------------------------------------------------------------
// The run
// ---------------------------------------------------------------

/// The runs of the committed log (node 0) and the peers (nodes 1..).
pub open spec fn q_runs<C: CollectionContainer>(lr: NodeRun<QP, QMsg>, ps: Seq<Seq<ConsensusManager<C>>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>) -> Seq<NodeRun<QP, QMsg>> {
    Seq::new(ps.len() + 1, |i: int| if i == 0 { lr } else { p_run(ps[i - 1], ts[i - 1], te[i - 1]) })
}

/// The committed log's contract (gate class 2; what consensus gives the peers): its log is certified as the
/// spec's committed log, and its calls keep the run model's per-call guarantees, one at a time.
pub open spec fn committed_ok(cfg: QCfg, lr: NodeRun<QP, QMsg>) -> bool {
    &&& gc::node_cert_from::<QP>(init_node(cfg), gx::final_log(lr), consts_of(cfg, 0))
    &&& gx::node_ok::<QP, ApplyWire>(ApplyWire, cfg, 0, lr)
    &&& gx::timing_ok(lr)
}

/// The last point of peer `w`'s run.
pub open spec fn p_last<C: CollectionContainer>(ps: Seq<Seq<ConsensusManager<C>>>, w: int) -> ConsensusManager<C> {
    ps[w][ps[w].len() - 1]
}

/// THE PREMISES OF THE END-TO-END THEOREM: the committed log's contract (D1); every peer's run driven by the entry
/// point from the manager the host builds (D3, D4; `p_driven`); and the wire between them (D2).
pub open spec fn q_exec_pre<C: CollectionContainer>(cfg: QCfg, lr: NodeRun<QP, QMsg>, ps: Seq<Seq<ConsensusManager<C>>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>) -> bool {
    &&& ps.len() == cfg.peers && ts.len() == ps.len() && te.len() == ps.len()
    &&& committed_ok(cfg, lr)
    &&& forall|w: int| 0 <= w < ps.len() ==> p_driven(cfg, w + 1, #[trigger] ps[w], ts[w], te[w])
    &&& gx::net_ok::<QP, ApplyWire>(ApplyWire, cfg, q_runs(lr, ps, ts, te))
}

/// The same with the peers' runs by their boundaries (what the driven runs give: `lemma_q_bounds`).
pub open spec fn q_bounds_pre<C: CollectionContainer>(cfg: QCfg, lr: NodeRun<QP, QMsg>, ps: Seq<Seq<ConsensusManager<C>>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>) -> bool {
    &&& ps.len() == cfg.peers && ts.len() == ps.len() && te.len() == ps.len()
    &&& committed_ok(cfg, lr)
    &&& forall|w: int| 0 <= w < ps.len() ==> p_run_ok(cfg, w + 1, #[trigger] ps[w], ts[w], te[w])
    &&& gx::net_ok::<QP, ApplyWire>(ApplyWire, cfg, q_runs(lr, ps, ts, te))
}

/// Driven runs are runs by their boundaries.
proof fn lemma_q_bounds<C: CollectionContainer>(cfg: QCfg, lr: NodeRun<QP, QMsg>, ps: Seq<Seq<ConsensusManager<C>>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>)
    requires q_exec_pre(cfg, lr, ps, ts, te),
    ensures q_bounds_pre(cfg, lr, ps, ts, te),
{
    assert forall|w: int| 0 <= w < ps.len() implies p_run_ok(cfg, w + 1, #[trigger] ps[w], ts[w], te[w]) by {
        assert(p_driven(cfg, w + 1, ps[w], ts[w], te[w]));
        lemma_p_run_ok(cfg, w + 1, ps[w], ts[w], te[w]);
    }
}

/// Peer `w`'s final log is its last point's, certified.
proof fn lemma_q_final<C: CollectionContainer>(cfg: QCfg, lr: NodeRun<QP, QMsg>, ps: Seq<Seq<ConsensusManager<C>>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>, w: int)
    requires q_bounds_pre(cfg, lr, ps, ts, te), 0 <= w < ps.len(),
    ensures
        gx::finals(q_runs(lr, ps, ts, te))[w + 1] == p_last(ps, w).aread().log,
        p_bound(cfg, w + 1, p_last(ps, w)),
        gc::node_cert_from::<QP>(init_node(cfg), p_last(ps, w).aread().log, consts_of(cfg, w + 1)),
{
    assert(p_run_ok(cfg, w + 1, ps[w], ts[w], te[w]));
    assert(p_bound(cfg, w + 1, ps[w][ps[w].len() - 1]));
    lemma_p_cert(cfg, w + 1, p_last(ps, w));
    let r = q_runs(lr, ps, ts, te)[w + 1];
    assert(r == p_run(ps[w], ts[w], te[w]));
    assert(gx::final_log(r) == ps[w][ps[w].len() - 1].aread().log);
}

/// The whole of peer `w`'s final log replays to its last point's node.
proof fn lemma_q_final_node<C: CollectionContainer>(cfg: QCfg, lr: NodeRun<QP, QMsg>, ps: Seq<Seq<ConsensusManager<C>>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>, w: int)
    requires q_bounds_pre(cfg, lr, ps, ts, te), 0 <= w < ps.len(),
    ensures
        ({
            let l = gx::finals(q_runs(lr, ps, ts, te))[w + 1];
            replay_from::<QP>(init_node(cfg), l.take(seg_lo::<QP>(l, nsegs::<QP>(l)))) == p_last(ps, w).aread().node
        }),
{
    lemma_q_final(cfg, lr, ps, ts, te, w);
    lemma_p_cert_facts(cfg, w + 1, p_last(ps, w));
    let l = p_last(ps, w).aread().log;
    lemma_all_segs(l);
    assert(l.take(l.len() as int) =~= l);
}

/// The run model's premises hold of the runs, and every final log is certified.
proof fn lemma_q_exec_ok<C: CollectionContainer>(cfg: QCfg, lr: NodeRun<QP, QMsg>, ps: Seq<Seq<ConsensusManager<C>>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>)
    requires q_bounds_pre(cfg, lr, ps, ts, te),
    ensures
        gc::certs_ok::<QP>(cfg, gx::finals(q_runs(lr, ps, ts, te))),
        gx::exec_ok::<QP, ApplyWire>(ApplyWire, cfg, q_runs(lr, ps, ts, te)),
{
    let runs = q_runs(lr, ps, ts, te);
    let logs = gx::finals(runs);
    let n = nn(cfg);
    assert(runs.len() == n);
    assert forall|i: int| 0 <= i < n implies gc::node_cert_from::<QP>(init_node(cfg), #[trigger] logs[i], consts_of(cfg, i)) by {
        if i > 0 {
            lemma_q_final(cfg, lr, ps, ts, te, i - 1);
        }
    }
    assert forall|i: int| 0 <= i < runs.len() implies gx::node_ok::<QP, ApplyWire>(ApplyWire, cfg, i, #[trigger] runs[i]) by {
        if i > 0 {
            let w = i - 1;
            assert(p_run_ok(cfg, w + 1, ps[w], ts[w], te[w]));
            lemma_p_node_ok(cfg, i, ps[w], ts[w], te[w]);
        }
    }
    assert forall|i: int| 0 <= i < runs.len() implies gx::timing_ok(#[trigger] runs[i]) by {
        if i > 0 {
            let w = i - 1;
            assert(p_run_ok(cfg, w + 1, ps[w], ts[w], te[w]));
        }
    }
}

/// [QD9-5, QD18] QDRANT'S APPLY LAYER, END TO END, FOR EVERY RUN. A committed log that keeps its contract, and
/// peers each built by the host and then driven by calls of `apply_entries` (a call that fails in the middle of an
/// entry's plan included), restarts and the host's bookkeeping, one step at a time, with every entry a peer took
/// served before by the committed log:
///
/// - REFINEMENT. The logs have a schedule under which they form a behavior of the apply layer's distributed spec
///   (`protocol/Qdrant/dist.rs`), which ends in a state that satisfies the distributed invariant and whose peers
///   are the peers' logs replayed.
/// - P3, agreement. Every settled peer's compared part is the machine's run over the committed sequence's first
///   operations, as many as it applied; so two settled peers that applied the same number hold the same compared
///   part.
/// - P1, in the run. While a peer waits for an entry's replay (after an attempt that failed in the middle of the
///   entry's plan, with restarts in between or not), its storage is where failed attempts leave it (`retry_pt`);
///   after the attempt that completes it is settled again (`lemma_retry_step`), and at every point where it is
///   settled its compared part is the machine's run over the operations it applied: ONE application of each, the
///   replayed ones included.
/// - P2, along the run. At every point of every peer's run where the peer is settled, if the operations it applied
///   (the first of the committed sequence) meet the refinement's premises where they were applied (`m_scoped`),
///   the model's view of its storage satisfies P2's invariant (`safety.rs`, `inv`).
/// - P4, along the run. At every point of every peer's run the answers handed to the notifier are the results of
///   the applications its log closed, in order. At the end, the `j`-th answer of a peer that is not a service error
///   is the answer to the `j`-th committed operation, with the result of the peer's application of it, and it is in
///   the network of the spec's last state; every such answer is one, while the peer's log follows storage. And at
///   every point of the behavior, an answer in the network names the committed operation at its index, and its
///   sender had applied it.
pub proof fn theorem_exec_qdrant<C: CollectionContainer>(cfg: QCfg, lr: NodeRun<QP, QMsg>, ps: Seq<Seq<ConsensusManager<C>>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>) -> (r: (Seq<int>, AState<QM>))
    requires
        // the committed log's contract (D1), the peers driven by the entry point (D3, D4), the wire (D2)
        q_exec_pre(cfg, lr, ps, ts, te),
    ensures
        // REFINEMENT: a behavior of the distributed spec
        gc::behavior_of::<QP>(cfg, gx::finals(q_runs(lr, ps, ts, te)), r.0).len() == r.0.len() + 1,
        gc::behavior_of::<QP>(cfg, gx::finals(q_runs(lr, ps, ts, te)), r.0)[0] == dinit_s(cfg),
        forall|k: int| #![trigger gc::behavior_of::<QP>(cfg, gx::finals(q_runs(lr, ps, ts, te)), r.0)[k]] 0 <= k < r.0.len() ==>
            dnext_s(cfg, gc::behavior_of::<QP>(cfg, gx::finals(q_runs(lr, ps, ts, te)), r.0)[k],
                gc::behavior_of::<QP>(cfg, gx::finals(q_runs(lr, ps, ts, te)), r.0)[k + 1]),
        // that ends at the peers the hosts hold
        r.1 == gc::behavior_of::<QP>(cfg, gx::finals(q_runs(lr, ps, ts, te)), r.0)[r.0.len() as int],
        dinv_s(cfg, r.1),
        forall|w: int| 0 <= w < ps.len() ==> r.1.nodes[w + 1] == (#[trigger] p_last(ps, w)).aread().node,
        // P3 (and P1) against the committed sequence: a settled peer's storage
        forall|w: int| 0 <= w < ps.len() && settled(#[trigger] p_last(ps, w)) ==>
            hview(p_last(ps, w).storage()) == crate::protocol::Qdrant::dist::run::<QM>(cfg.c, cfg.s0, committed(r.1).take(p_last(ps, w).aread().node.ops.len() as int)),
        // P3, agreement: two settled peers that applied the same number of operations
        forall|a: int, b: int| #![trigger p_last(ps, a), p_last(ps, b)] 0 <= a < ps.len() && 0 <= b < ps.len()
            && settled(p_last(ps, a)) && settled(p_last(ps, b))
            && p_last(ps, a).aread().node.ops.len() == p_last(ps, b).aread().node.ops.len()
            ==> hview(p_last(ps, a).storage()) == hview(p_last(ps, b).storage()),
        // P3 and P1 along the run: wherever a peer is settled (after a replay too), its compared part is the machine's
        // run over the operations it applied; where it waits for a replay, storage is where failed attempts leave it
        forall|w: int, x: int| 0 <= w < ps.len() && 0 <= x < ps[w].len() && settled(#[trigger] ps[w][x]) ==>
            hview(ps[w][x].storage()) == crate::protocol::Qdrant::dist::run::<QM>(cfg.c, cfg.s0, ps[w][x].aread().node.ops),
        forall|w: int, x: int| 0 <= w < ps.len() && 0 <= x < ps[w].len() && (#[trigger] ps[w][x]).aread().alive && ps[w][x].aread().pend is Some ==>
            retry_pt(crate::protocol::Qdrant::dist::run::<QM>(cfg.c, cfg.s0, ps[w][x].aread().node.ops), cfg.c,
                ps[w][x].aread().pend->Some_0, ps[w][x].storage()),
        // P2 along the run: a settled peer's storage, where the operations it applied meet the refinement's premises
        forall|w: int, x: int| 0 <= w < ps.len() && 0 <= x < ps[w].len() ==>
            (#[trigger] ps[w][x]).aread().node.ops.is_prefix_of(committed(r.1))
            && (settled(ps[w][x]) && m_scoped(cfg.c, cfg.s0, ps[w][x].aread().node.ops) ==> qs::inv(view(ps[w][x].storage()))),
        // P4 along the run: the answers handed out are the results of the applications the log closed
        forall|w: int, x: int| 0 <= w < ps.len() && 0 <= x < ps[w].len() ==>
            (#[trigger] ps[w][x]).responses_s()@@ == resps(ps[w][x].history()),
        // P4 at the end: the answers that are not service errors, against the committed sequence and the network
        forall|w: int| 0 <= w < ps.len() ==>
            (#[trigger] p_last(ps, w)).aread().node.ops.len() <= cans(p_last(ps, w).responses_s()@@).len()
            && (p_last(ps, w).aread().alive ==> p_last(ps, w).aread().node.ops.len() == cans(p_last(ps, w).responses_s()@@).len()),
        forall|w: int, j: int| 0 <= w < ps.len() && 0 <= j < p_last(ps, w).aread().node.ops.len() ==>
            (#[trigger] cans(p_last(ps, w).responses_s()@@)[j]) == (committed(r.1)[j], p_last(ps, w).aread().rs[j])
            && r.1.net.contains(reply_msg(w + 1, j, cans(p_last(ps, w).responses_s()@@)[j])),
        // P4 in the behavior: an answer is in the network only once its sender applied the committed operation
        forall|k: int, from: int, idx: int, o: ConsensusOperations, rr: StorageResult<bool>|
            0 <= k <= r.0.len()
            && (#[trigger] gc::behavior_of::<QP>(cfg, gx::finals(q_runs(lr, ps, ts, te)), r.0)[k].net.contains(AMsg::<QM>::Reply { from, idx, o, r: rr })) ==> {
                let ds = gc::behavior_of::<QP>(cfg, gx::finals(q_runs(lr, ps, ts, te)), r.0)[k];
                1 <= from < nn(cfg) && 0 <= idx < ds.nodes[from].ops.len() && idx < committed(ds).len() && committed(ds)[idx] == o
            },
{
    reveal(agree_core);
    lemma_q_bounds(cfg, lr, ps, ts, te);
    let runs = q_runs(lr, ps, ts, te);
    let logs = gx::finals(runs);
    lemma_q_exec_ok(cfg, lr, ps, ts, te);
    let sched = gx::theorem_exec_run::<QP, ApplyWire>(ApplyWire, cfg, runs);
    gc::theorem_compose::<QP>(cfg, logs, sched);
    let m = sched.len() as int;
    let ds = gc::ds_at::<QP>(cfg, logs, sched, m);
    let beh = gc::behavior_of::<QP>(cfg, logs, sched);
    assert(gc::ds_props::<QP>(cfg, logs, sched, m, ds));
    assert(ds == beh[m]);
    // the schedule ran every segment: the peers of the last state are the logs replayed
    assert forall|w: int| 0 <= w < ps.len() implies ds.nodes[w + 1] == (#[trigger] p_last(ps, w)).aread().node by {
        assert(gc::count(sched, w + 1, m) == nsegs::<QP>(logs[w + 1]));
        lemma_q_final_node(cfg, lr, ps, ts, te, w);
        assert(QP::node_of(ds, w + 1) == ds.nodes[w + 1]);
    }
    theorem_apply_safety::<QM>(cfg, ds);
    // P3
    assert forall|w: int| 0 <= w < ps.len() && settled(#[trigger] p_last(ps, w)) implies
        hview(p_last(ps, w).storage()) == crate::protocol::Qdrant::dist::run::<QM>(cfg.c, cfg.s0, committed(ds).take(p_last(ps, w).aread().node.ops.len() as int)) by {
        lemma_q_final(cfg, lr, ps, ts, te, w);
        assert(ds.nodes[w + 1] == p_last(ps, w).aread().node);
    }
    assert forall|a: int, b: int| #![trigger p_last(ps, a), p_last(ps, b)] 0 <= a < ps.len() && 0 <= b < ps.len()
        && settled(p_last(ps, a)) && settled(p_last(ps, b))
        && p_last(ps, a).aread().node.ops.len() == p_last(ps, b).aread().node.ops.len()
        implies hview(p_last(ps, a).storage()) == hview(p_last(ps, b).storage()) by {
        lemma_q_final(cfg, lr, ps, ts, te, a);
        lemma_q_final(cfg, lr, ps, ts, te, b);
        assert(ds.nodes[a + 1] == p_last(ps, a).aread().node);
        assert(ds.nodes[b + 1] == p_last(ps, b).aread().node);
    }
    // P3 and P1 along the run: from the boundaries
    assert forall|w: int, x: int| 0 <= w < ps.len() && 0 <= x < ps[w].len() && (#[trigger] ps[w][x]).aread().alive implies
        (settled(ps[w][x]) ==> hview(ps[w][x].storage()) == crate::protocol::Qdrant::dist::run::<QM>(cfg.c, cfg.s0, ps[w][x].aread().node.ops))
        && (ps[w][x].aread().pend is Some ==> retry_pt(crate::protocol::Qdrant::dist::run::<QM>(cfg.c, cfg.s0, ps[w][x].aread().node.ops), cfg.c,
                ps[w][x].aread().pend->Some_0, ps[w][x].storage())) by {
        assert(p_run_ok(cfg, w + 1, ps[w], ts[w], te[w]));
        assert(p_bound(cfg, w + 1, ps[w][x]));
        lemma_aread_run::<QM>(aconsts(w + 1, ps[w][x].toc.spec_node_context()), cfg.s0, adones(ps[w][x].events@@.ev));
    }
    // P2 and P4 along the run: from the boundaries
    assert forall|w: int, x: int| 0 <= w < ps.len() && 0 <= x < ps[w].len() implies
        (#[trigger] ps[w][x]).aread().node.ops.is_prefix_of(committed(ds))
        && (settled(ps[w][x]) && m_scoped(cfg.c, cfg.s0, ps[w][x].aread().node.ops) ==> qs::inv(view(ps[w][x].storage())))
        && ps[w][x].responses@@ == resps(ps[w][x].history()) by {
        reveal(agree_core);
        assert(p_run_ok(cfg, w + 1, ps[w], ts[w], te[w]));
        assert(p_bound(cfg, w + 1, ps[w][x]));
        lemma_p_ops_grow(cfg, w + 1, ps[w], ts[w], te[w], x, ps[w].len() - 1);
        assert(ds.nodes[w + 1] == p_last(ps, w).aread().node);
        assert(peer_ok(cfg, ds, w + 1));
        let (o1, o2, o3) = (ps[w][x].aread().node.ops, p_last(ps, w).aread().node.ops, committed(ds));
        assert(o1.is_prefix_of(o3)) by {
            assert forall|k: int| 0 <= k < o1.len() implies o1[k] == #[trigger] o3[k] by { assert(o1[k] == o2[k]); }
        }
    }
    // P4 at the end
    assert forall|w: int| 0 <= w < ps.len() implies
        (#[trigger] p_last(ps, w)).aread().node.ops.len() <= cans(p_last(ps, w).responses@@).len()
        && (p_last(ps, w).aread().alive ==> p_last(ps, w).aread().node.ops.len() == cans(p_last(ps, w).responses@@).len()) by {
        lemma_q_final(cfg, lr, ps, ts, te, w);
        let pm = p_last(ps, w);
        lemma_ard_first(w + 1, pm.toc.spec_node_context(), cfg.s0, pm.events@@.ev);
    }
    assert forall|w: int, j: int| 0 <= w < ps.len() && 0 <= j < p_last(ps, w).aread().node.ops.len() implies
        (#[trigger] cans(p_last(ps, w).responses@@)[j]) == (committed(ds)[j], p_last(ps, w).aread().rs[j])
        && ds.net.contains(reply_msg(w + 1, j, cans(p_last(ps, w).responses@@)[j])) by {
        lemma_q_final(cfg, lr, ps, ts, te, w);
        let pm = p_last(ps, w);
        let l = pm.aread().log;
        lemma_ard_first(w + 1, pm.toc.spec_node_context(), cfg.s0, pm.events@@.ev);
        assert(ds.nodes[w + 1] == pm.aread().node);
        assert(peer_ok(cfg, ds, w + 1));
        assert(pm.aread().node.ops[j] == committed(ds)[j]);
        // the answer is a send the log records, so it joined the network when its segment ran
        lemma_replies(cfg, w + 1, pm);
        lemma_p_cert_facts(cfg, w + 1, pm);
        gx::lemma_picks_from::<QP, QMsg>(l, sent_of::<QM>(), j);
        let t = choose|t: int| 0 <= t < l.len() && sent_of::<QM>()(#[trigger] l[t]) == Some(sent_rec(l)[j]);
        assert(logs[w + 1] == l);
        assert(gc::count(sched, w + 1, m) == nsegs::<QP>(logs[w + 1]));
        lemma_sent_in_net(cfg, logs, sched, w + 1, t);
        assert(replies_sent(pm)[j] == reply_msg(w + 1, j, cans(pm.responses@@)[j]));
    }
    // P4 in the behavior
    assert forall|k: int, from: int, idx: int, o: ConsensusOperations, rr: StorageResult<bool>|
        0 <= k <= sched.len() && (#[trigger] beh[k].net.contains(AMsg::<QM>::Reply { from, idx, o, r: rr })) implies
            1 <= from < nn(cfg) && 0 <= idx < beh[k].nodes[from].ops.len() && idx < committed(beh[k]).len() && committed(beh[k])[idx] == o by {
        assert(gc::ds_props::<QP>(cfg, logs, sched, k, gc::ds_at::<QP>(cfg, logs, sched, k)));
        assert(beh[k] == gc::ds_at::<QP>(cfg, logs, sched, k));
        theorem_apply_safety::<QM>(cfg, beh[k]);
    }
    (sched, ds)
}

} // verus!
