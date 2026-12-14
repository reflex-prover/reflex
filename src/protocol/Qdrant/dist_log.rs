//! [QD9-2] A peer's ghost log, through the log's handle (`ghost_log_handle::GLog`; docs/ghost-log/qdrant/
//! roadmap.md §10).
//!
//! One operation, `al_apply`: the peer applied the operation at its next index and is about to answer its
//! clients. It records one closed segment in the order the send rule asks: the receipt of the entry (the opener),
//! the write of the peer's state, the certification of the segment as the spec's `Apply` (the handle's `certify`:
//! `node_step` from the segment's start state, with the machine's scope as its guard), then the answer (the send),
//! then the close, which only checks that what was permitted was recorded.
//!
//! `sent_last` is what the port's send interface requires of the log: the answer stands there as the last
//! segment's send.
use vstd::prelude::*;
use super::dist::*;
use crate::protocol::ghost_log_core::{LogProtocol, Entry, replay_from, fully_closed, is_opener, log_inv_from};
use crate::protocol::ghost_log_local::{LocalInv, wf, seg_sends, lemma_seg_open_from, lemma_seg_set_from, lemma_seg_send_from, lemma_seg_close_from};
use crate::protocol::ghost_log_node::Perm;
use crate::protocol::ghost_log_handle::{GLog, GHist};
use crate::protocol::ghost_log_exec::picks;

verus! {

/// The node a peer's log replays to.
pub open spec fn pnode<M: Machine>(g: GLog<Apply<M>>) -> ANode<M> {
    replay_from::<Apply<M>>(g.start(), g@)
}

/// A peer's log between its segments: bound to its constants, a peer's, closed.
pub open spec fn plog_ok<M: Machine>(g: GLog<Apply<M>>, c: AConsts<M>) -> bool {
    &&& g.consts() == c
    &&& !c.log
    &&& fully_closed::<Apply<M>>(g@)
}

/// `m` stands in the log as the last segment's send.
pub open spec fn sent_last<M: Machine>(log: Seq<Entry<Apply<M>>>, m: AMsg<M>) -> bool {
    &&& log.len() >= 2
    &&& log[log.len() - 2] == Entry::<Apply<M>>::Send(0, m)
    &&& log.last() is Close
}

// ---------------------------------------------------------------
// The two I/O records, read off the log
// ---------------------------------------------------------------

/// The message a `Send` records.
pub open spec fn sent_of<M: Machine>() -> spec_fn(Entry<Apply<M>>) -> Option<AMsg<M>> {
    |e: Entry<Apply<M>>| match e { Entry::Send(_, m) => Some(m), _ => None }
}

/// The message a receipt names.
pub open spec fn recv_of<M: Machine>() -> spec_fn(Entry<Apply<M>>) -> Option<AMsg<M>> {
    |e: Entry<Apply<M>>| match e { Entry::Recv(_, m) => Some(m), _ => None }
}

/// The messages the log records as sent, in order.
pub open spec fn sent_rec<M: Machine>(log: Seq<Entry<Apply<M>>>) -> Seq<AMsg<M>> { picks(log, sent_of::<M>()) }

/// The messages the log records as received, in order.
pub open spec fn recv_rec<M: Machine>(log: Seq<Entry<Apply<M>>>) -> Seq<AMsg<M>> { picks(log, recv_of::<M>()) }

pub proof fn lemma_picks_push<M: Machine>(l: Seq<Entry<Apply<M>>>, e: Entry<Apply<M>>, f: spec_fn(Entry<Apply<M>>) -> Option<AMsg<M>>)
    ensures picks(l.push(e), f) == (match f(e) { Some(w) => picks(l, f).push(w), None => picks(l, f) }),
{
    assert(l.push(e).drop_last() =~= l);
}

/// The four records of an `Apply` segment of a peer at node state `n0`: the entry's receipt, the peer's new state,
/// the answer, the close.
pub open spec fn apply_seg<M: Machine>(c: AConsts<M>, n0: ANode<M>, o: M::O, r: M::R) -> Seq<Entry<Apply<M>>> {
    let idx = n0.ops.len() as int;
    let post = ANode::<M> { ops: n0.ops.push(o), st: M::next(c.c, n0.st, o) };
    seq![
        Entry::<Apply<M>>::Recv(0, AMsg::<M>::Entry { to: c.me, idx, o }),
        Entry::<Apply<M>>::Set(AField::Node(post), ()),
        Entry::<Apply<M>>::Send(0, AMsg::<M>::Reply { from: c.me, idx, o, r }),
        Entry::<Apply<M>>::Close(ALabel::<M>::Apply { me: c.me, idx, o, r }),
    ]
}

/// THE PEER APPLIES the operation `o` at its next index, with the result `r` for its clients. Certified (the
/// machine's scope admits `o` at the peer's state), then recorded: the entry's receipt, the peer's new state, the
/// answer. The port hands the answer out through the send interface next.
pub proof fn al_apply<M: Machine>(tracked g: &mut GLog<Apply<M>>, o: M::O, r: M::R)
    requires
        plog_ok(*old(g), old(g).consts()),
        M::scope(old(g).consts().c, pnode(*old(g)).st, o),
    ensures
        plog_ok(*g, old(g).consts()), g.start() == old(g).start(),
        g@ == old(g)@ + apply_seg(old(g).consts(), pnode(*old(g)), o, r),
        pnode(*g) == (ANode::<M> { ops: pnode(*old(g)).ops.push(o), st: M::next(old(g).consts().c, pnode(*old(g)).st, o) }),
        old(g)@.is_prefix_of(g@),
        g@.len() > 0 && g@.last() is Close,
        sent_last(g@, AMsg::<M>::Reply { from: old(g).consts().me, idx: pnode(*old(g)).ops.len() as int, o, r }),
        sent_rec(g@) == sent_rec(old(g)@).push(AMsg::<M>::Reply { from: old(g).consts().me, idx: pnode(*old(g)).ops.len() as int, o, r }),
        recv_rec(g@) == recv_rec(old(g)@).push(AMsg::<M>::Entry { to: old(g).consts().me, idx: pnode(*old(g)).ops.len() as int, o }),
{
    let s0 = g.start();
    let c = g.consts();
    let l0 = g@;
    let n0 = pnode(*g);
    let idx = n0.ops.len() as int;
    let post = ANode::<M> { ops: n0.ops.push(o), st: M::next(c.c, n0.st, o) };
    let opener = Entry::<Apply<M>>::Recv(0, AMsg::<M>::Entry { to: c.me, idx, o });
    let m = AMsg::<M>::Reply { from: c.me, idx, o, r };
    let label = ALabel::<M>::Apply { me: c.me, idx, o, r };
    g.lemma_ok();
    lemma_seg_open_from::<Apply<M>>(s0, l0, opener, c);
    // the permission at the open: the spec's `Apply`, its one write and its answer
    let perm = Perm::<Apply<M>> { label, post, sends: seq![m] };
    let nowr = Seq::<(<Apply<M> as LogProtocol>::Field, <Apply<M> as LogProtocol>::Value)>::empty();
    crate::protocol::ghost_log_handle::lemma_after_pre::<Apply<M>>(n0, true, AField::Node(post), (), nowr);
    assert(crate::protocol::ghost_log_handle::apply_all::<Apply<M>>(post, nowr) == post) by {
        reveal_with_fuel(crate::protocol::ghost_log_handle::apply_all, 1);
    }
    let wrs = crate::protocol::ghost_log_handle::pre_if::<Apply<M>>(true, AField::Node(post), (), nowr);
    assert(wrs.drop_first() =~= nowr);
    g.open_with(opener, perm, wrs);
    let l1 = g@;
    lemma_picks_push(l0, opener, sent_of::<M>());
    lemma_picks_push(l0, opener, recv_of::<M>());
    g.lemma_ok();
    lemma_seg_set_from::<Apply<M>>(s0, l1, AField::Node(post), (), c);
    g.set_next(AField::Node(post), ());
    let l2 = g@;
    lemma_picks_push(l1, Entry::<Apply<M>>::Set(AField::Node(post), ()), sent_of::<M>());
    lemma_picks_push(l1, Entry::<Apply<M>>::Set(AField::Node(post), ()), recv_of::<M>());
    g.lemma_ok();
    lemma_seg_send_from::<Apply<M>>(s0, l2, 0, m, c);
    g.send(0, m);
    assert(seg_sends::<Apply<M>>(g@) =~= seq![m]);
    let l3 = g@;
    lemma_picks_push(l2, Entry::<Apply<M>>::Send(0, m), sent_of::<M>());
    lemma_picks_push(l2, Entry::<Apply<M>>::Send(0, m), recv_of::<M>());
    g.close_done();
    lemma_picks_push(l3, Entry::<Apply<M>>::Close(label), sent_of::<M>());
    lemma_picks_push(l3, Entry::<Apply<M>>::Close(label), recv_of::<M>());
    g.lemma_ok();
    lemma_seg_close_from::<Apply<M>>(s0, l3, label, c);
    assert(l0.is_prefix_of(g@)) by {
        assert forall|k: int| 0 <= k < l0.len() implies #[trigger] l0[k] == g@[k] by {}
    }
    assert(g@ =~= l0 + apply_seg(c, n0, o, r));
}

// ---------------------------------------------------------------
// [QD11] The peer's log as a reading of its record of applications
// ---------------------------------------------------------------
//
// A peer that records every application of a committed operation (the operation, the result its clients were told,
// and whether the application completed) need not keep this log beside that record: the log is a function of it
// (`aread`). The log follows the record while every application was in the machine's scope and completed, or
// ([QD18]) failed where the operation may be attempted again and was then attempted again: a failed application
// leaves the reading waiting for the same operation (`pend`), any number of failed attempts later the attempt that
// completes is the one `Apply` segment of the operation, at the node state where the first attempt began. At the
// first application that is neither, the reading stops (`alive` falls) and says nothing of what comes after.

/// [QD18] What the reading needs besides the spec's machine: where a failed application of an operation may be
/// attempted again (the port proves that the attempts end where one application leads: its P1).
pub trait Retry: Machine {
    spec fn retriable(c: Self::C, s: Self::S, o: Self::O) -> bool;
}

/// One application, as the peer's record names it.
pub struct ADone<M: Machine> {
    pub o: M::O,
    pub r: M::R,
    pub completed: bool,
}

/// The reading: whether the log still follows the record, the peer's node, the results of the operations it
/// applied, and its log.
pub struct ARead<M: Machine> {
    pub alive: bool,
    pub node: ANode<M>,
    pub rs: Seq<M::R>,
    pub log: Seq<Entry<Apply<M>>>,
    /// [QD18] the operation whose last application failed and is to be attempted again (none: the node's state is
    /// the peer's)
    pub pend: Option<M::O>,
}

/// [QD18] The reading takes the application `d`: it is alive, the operation is in the machine's scope at the node's
/// state, and it is the operation the reading waits for, if it waits for one.
pub open spec fn takes<M: Machine>(c: AConsts<M>, p: ARead<M>, d: ADone<M>) -> bool {
    p.alive && M::scope(c.c, p.node.st, d.o) && (p.pend is None || p.pend == Some(d.o))
}

/// [QD18] A failed application the reading takes leaves it waiting: a failed attempt of the operation it waits
/// for, or the first failure of an operation that may be attempted again.
pub open spec fn waits<M: Retry>(c: AConsts<M>, p: ARead<M>, d: ADone<M>) -> bool {
    takes(c, p, d) && !d.completed && (p.pend is Some || M::retriable(c.c, p.node.st, d.o))
}

pub open spec fn aread<M: Retry>(c: AConsts<M>, s0: M::S, ds: Seq<ADone<M>>) -> ARead<M>
    decreases ds.len(),
{
    if ds.len() == 0 {
        ARead { alive: true, node: ANode { ops: Seq::empty(), st: s0 }, rs: Seq::empty(), log: Seq::empty(), pend: None }
    } else {
        let p = aread::<M>(c, s0, ds.drop_last());
        let d = ds.last();
        if takes(c, p, d) && d.completed {
            ARead {
                alive: true,
                node: ANode { ops: p.node.ops.push(d.o), st: M::next(c.c, p.node.st, d.o) },
                rs: p.rs.push(d.r),
                log: p.log + apply_seg(c, p.node, d.o, d.r),
                pend: None,
            }
        } else if waits(c, p, d) {
            ARead { pend: Some(d.o), ..p }
        } else {
            ARead { alive: false, ..p }
        }
    }
}

/// [QD18] The applications that completed, in order.
pub open spec fn comp<M: Machine>(ds: Seq<ADone<M>>) -> Seq<ADone<M>>
    decreases ds.len(),
{
    if ds.len() == 0 { Seq::empty() } else if ds.last().completed { comp(ds.drop_last()).push(ds.last()) } else { comp(ds.drop_last()) }
}

/// The answer the reading's log records for the operation at index `j`.
pub open spec fn aread_reply<M: Machine>(c: AConsts<M>, a: ARead<M>, j: int) -> AMsg<M> {
    AMsg::Reply { from: c.me, idx: j, o: a.node.ops[j], r: a.rs[j] }
}

/// The entry the reading's log names as received for index `j`.
pub open spec fn aread_entry<M: Machine>(c: AConsts<M>, a: ARead<M>, j: int) -> AMsg<M> {
    AMsg::Entry { to: c.me, idx: j, o: a.node.ops[j] }
}

/// What the handle guarantees of a log (`GLog::lemma_ok`), with the reading's own facts: the log is certified from
/// the peer's start state, well formed and closed; it replays to the reading's node; its sends are the answers for
/// the operations applied, in order, and its receipts their entries.
pub open spec fn aread_cert<M: Machine>(c: AConsts<M>, s0: M::S, a: ARead<M>) -> bool {
    let start = ANode::<M> { ops: Seq::empty(), st: s0 };
    &&& log_inv_from::<Apply<M>>(start, a.log, c)
    &&& wf::<Apply<M>>(a.log)
    &&& fully_closed::<Apply<M>>(a.log)
    &&& (a.log.len() == 0 || a.log.last() is Close)
    &&& replay_from::<Apply<M>>(start, a.log) == a.node
    &&& a.rs.len() == a.node.ops.len()
    &&& sent_rec(a.log) == Seq::new(a.node.ops.len(), |j: int| aread_reply(c, a, j))
    &&& recv_rec(a.log) == Seq::new(a.node.ops.len(), |j: int| aread_entry(c, a, j))
}

/// THE READING IS A CERTIFIED LOG, for every record. The proof builds the log through the handle, one `Apply`
/// segment per application the reading keeps (`al_apply`: each certified before its answer is recorded), so the
/// handle's invariant is the reading's.
pub proof fn lemma_aread<M: Retry>(c: AConsts<M>, s0: M::S, ds: Seq<ADone<M>>) -> (tracked g: GLog<Apply<M>>)
    requires !c.log,
    ensures
        g@ == aread::<M>(c, s0, ds).log, g.consts() == c, g.start() == (ANode::<M> { ops: Seq::empty(), st: s0 }),
        plog_ok(g, c),
        aread_cert::<M>(c, s0, aread::<M>(c, s0, ds)),
    decreases ds.len(),
{
    let start = ANode::<M> { ops: Seq::empty(), st: s0 };
    if ds.len() == 0 {
        let tracked g: GLog<Apply<M>> = GLog::new_from(start, c);
        GLog::<Apply<M>>::lemma_spec_of_from(start, Seq::<Entry<Apply<M>>>::empty(), c);
        g.lemma_ok();
        let a = aread::<M>(c, s0, ds);
        assert(sent_rec(a.log) =~= Seq::new(a.node.ops.len(), |j: int| aread_reply(c, a, j)));
        assert(recv_rec(a.log) =~= Seq::new(a.node.ops.len(), |j: int| aread_entry(c, a, j)));
        g
    } else {
        let tracked mut g = lemma_aread::<M>(c, s0, ds.drop_last());
        let p = aread::<M>(c, s0, ds.drop_last());
        let d = ds.last();
        let a = aread::<M>(c, s0, ds);
        if takes(c, p, d) && d.completed {
            al_apply::<M>(&mut g, d.o, d.r);
            g.lemma_ok();
            assert(sent_rec(a.log) =~= Seq::new(a.node.ops.len(), |j: int| aread_reply(c, a, j))) by {
                assert forall|j: int| 0 <= j < a.node.ops.len() implies #[trigger] sent_rec(a.log)[j] == aread_reply(c, a, j) by {
                    if j < p.node.ops.len() {
                        assert(sent_rec(p.log)[j] == aread_reply(c, p, j));
                        assert(a.node.ops[j] == p.node.ops[j] && a.rs[j] == p.rs[j]);
                    }
                }
            }
            assert(recv_rec(a.log) =~= Seq::new(a.node.ops.len(), |j: int| aread_entry(c, a, j))) by {
                assert forall|j: int| 0 <= j < a.node.ops.len() implies #[trigger] recv_rec(a.log)[j] == aread_entry(c, a, j) by {
                    if j < p.node.ops.len() {
                        assert(recv_rec(p.log)[j] == aread_entry(c, p, j));
                        assert(a.node.ops[j] == p.node.ops[j]);
                    }
                }
            }
        } else {
            // the reading waits or stops: the same node and log
            assert(sent_rec(a.log) =~= Seq::new(a.node.ops.len(), |j: int| aread_reply(c, a, j))) by {
                assert forall|j: int| 0 <= j < a.node.ops.len() implies #[trigger] sent_rec(a.log)[j] == aread_reply(c, a, j) by {
                    assert(sent_rec(p.log)[j] == aread_reply(c, p, j));
                }
            }
            assert(recv_rec(a.log) =~= Seq::new(a.node.ops.len(), |j: int| aread_entry(c, a, j))) by {
                assert forall|j: int| 0 <= j < a.node.ops.len() implies #[trigger] recv_rec(a.log)[j] == aread_entry(c, a, j) by {
                    assert(recv_rec(p.log)[j] == aread_entry(c, p, j));
                }
            }
        }
        g
    }
}

/// The same, for a caller that needs the facts only.
pub proof fn lemma_aread_cert<M: Retry>(c: AConsts<M>, s0: M::S, ds: Seq<ADone<M>>)
    requires !c.log,
    ensures aread_cert::<M>(c, s0, aread::<M>(c, s0, ds)),
{
    let tracked g = lemma_aread::<M>(c, s0, ds);
}

/// One more application in the record.
pub proof fn lemma_aread_push<M: Retry>(c: AConsts<M>, s0: M::S, ds: Seq<ADone<M>>, d: ADone<M>)
    ensures ({
        let p = aread::<M>(c, s0, ds);
        let a = aread::<M>(c, s0, ds.push(d));
        if takes(c, p, d) && d.completed {
            &&& a.alive && a.pend is None
            &&& a.node == (ANode::<M> { ops: p.node.ops.push(d.o), st: M::next(c.c, p.node.st, d.o) })
            &&& a.rs == p.rs.push(d.r)
            &&& a.log == p.log + apply_seg(c, p.node, d.o, d.r)
            &&& sent_last(a.log, AMsg::<M>::Reply { from: c.me, idx: p.node.ops.len() as int, o: d.o, r: d.r })
        } else if waits(c, p, d) {
            a == (ARead::<M> { pend: Some(d.o), ..p })
        } else {
            a == (ARead::<M> { alive: false, ..p })
        }
    }),
{
    assert(ds.push(d).drop_last() =~= ds);
}

/// The reading of a longer record extends the reading of a shorter one, and is alive only if that was.
pub proof fn lemma_aread_grows<M: Retry>(c: AConsts<M>, s0: M::S, a: Seq<ADone<M>>, b: Seq<ADone<M>>)
    requires a.is_prefix_of(b),
    ensures
        aread::<M>(c, s0, a).log.is_prefix_of(aread::<M>(c, s0, b).log),
        aread::<M>(c, s0, a).node.ops.is_prefix_of(aread::<M>(c, s0, b).node.ops),
        aread::<M>(c, s0, b).alive ==> aread::<M>(c, s0, a).alive,
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        let d = b.drop_last();
        assert(a.is_prefix_of(d)) by {
            assert forall|k: int| 0 <= k < a.len() implies a[k] == #[trigger] d[k] by { assert(a[k] == b[k]); }
        }
        lemma_aread_grows::<M>(c, s0, a, d);
        lemma_aread_push::<M>(c, s0, d, b.last());
        assert(d.push(b.last()) =~= b);
        let x = aread::<M>(c, s0, a);
        let y = aread::<M>(c, s0, d);
        let z = aread::<M>(c, s0, b);
        assert(x.log.is_prefix_of(z.log)) by {
            assert forall|k: int| 0 <= k < x.log.len() implies x.log[k] == #[trigger] z.log[k] by { assert(x.log[k] == y.log[k]); }
        }
        assert(x.node.ops.is_prefix_of(z.node.ops)) by {
            assert forall|k: int| 0 <= k < x.node.ops.len() implies x.node.ops[k] == #[trigger] z.node.ops[k] by { assert(x.node.ops[k] == y.node.ops[k]); }
        }
    }
}

/// [QD18] The operations the reading applied are the record's first completed applications, with their results;
/// all of them while the reading is alive.
pub proof fn lemma_aread_first<M: Retry>(c: AConsts<M>, s0: M::S, ds: Seq<ADone<M>>)
    ensures ({
        let a = aread::<M>(c, s0, ds);
        &&& a.node.ops.len() <= comp(ds).len()
        &&& a.rs.len() == a.node.ops.len()
        &&& a.alive ==> a.node.ops.len() == comp(ds).len()
        &&& forall|j: int| 0 <= j < a.node.ops.len() ==> a.node.ops[j] == (#[trigger] comp(ds)[j]).o && a.rs[j] == comp(ds)[j].r
    }),
    decreases ds.len(),
{
    if ds.len() > 0 {
        let d = ds.drop_last();
        lemma_aread_first::<M>(c, s0, d);
        let p = aread::<M>(c, s0, d);
        let a = aread::<M>(c, s0, ds);
        assert forall|j: int| 0 <= j < a.node.ops.len() implies a.node.ops[j] == (#[trigger] comp(ds)[j]).o && a.rs[j] == comp(ds)[j].r by {
            if j < p.node.ops.len() { assert(comp(ds)[j] == comp(d)[j]); }
        }
    }
}

/// [QD18] The reading's state is the machine's run over the operations it applied.
pub proof fn lemma_aread_run<M: Retry>(c: AConsts<M>, s0: M::S, ds: Seq<ADone<M>>)
    ensures aread::<M>(c, s0, ds).node.st == run::<M>(c.c, s0, aread::<M>(c, s0, ds).node.ops),
    decreases ds.len(),
{
    if ds.len() > 0 {
        lemma_aread_run::<M>(c, s0, ds.drop_last());
        let p = aread::<M>(c, s0, ds.drop_last());
        if takes(c, p, ds.last()) && ds.last().completed {
            super::dist_compose::lemma_run_push::<M>(c.c, s0, p.node.ops, ds.last().o);
        }
    }
}

} // verus!
