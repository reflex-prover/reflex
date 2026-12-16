//! Composition with an arbitrary source of captured inputs. The wire bridge
//! follows the identity-message bridge of deltars/coupling/dist_bridge.rs.
use vstd::prelude::*;
use super::{coupling::*, record::*, trace::*};
use crate::protocol::Pqsee::{model::*, safety::*, compose::*};
use crate::protocol::ghost_log_core::{Entry, is_mark, replay_from, trace_of_from, theorem_log_refines_from,
    lemma_boundaries_basic, lemma_replay_over_marks_from, boundaries};
use crate::protocol::ghost_log_compose::*;
use crate::protocol::ghost_log_exec as gx;
use crate::protocol::ghost_log_exec::{ExecBridge, NodeRun};
use crate::protocol::ghost_log_run::RunProtocol;

verus! {
pub type Run = NodeRun<P,Msg>;
pub struct CaptureWire;
impl ExecBridge<P> for CaptureWire {
    type Wire = Msg;

    open spec fn reads(&self, cfg: Kind, i: int, e: Entry<P>, w: Msg) -> bool {
        recv_of()(e) == Some(w)
    }

    open spec fn recorded(&self, cfg: Kind, j: int, l: Seq<Entry<P>>, w: Msg) -> bool {
        exists|t: int| 0 <= t < l.len() && send_of()(#[trigger] l[t]) == Some(w)
    }

    open spec fn dst(&self, cfg: Kind, w: Msg) -> int { if input(w) { 1 } else { 0 } }

    open spec fn is_rcv(&self, e: Entry<P>) -> bool { e is Recv }

    open spec fn rcv_pos(&self, cfg: Kind, log: Seq<Entry<P>>, k: int) -> int { gx::trig_pos::<P>(log, k) }

    open spec fn at_close(&self) -> bool { false }

    proof fn lemma_consumed_pos(&self, cfg: Kind, i: int, log: Seq<Entry<P>>, k: int) {
        lemma_boundaries_adjacent::<P>(log, k);
        gx::lemma_opener_pos::<P>(log, seg_hi::<P>(log, k) - 1);
    }

    proof fn lemma_bridge(&self, cfg: Kind, i: int, li: Seq<Entry<P>>, k: int, j: int, lj: Seq<Entry<P>>, h: int, w: Msg) {
        // The message the segment consumes is the one its trigger reads.
        lemma_boundaries_adjacent::<P>(li, k);
        gx::lemma_opener_pos::<P>(li, seg_hi::<P>(li, k) - 1);
        assert(P::consumed(cfg, i, li, k) == Some(w));
        // Its `Send` lies below `h`, in a closed segment of the sender, which emits it.
        let lh = lj.take(h);
        let t = choose|t: int| 0 <= t < lh.len() && send_of()(#[trigger] lh[t]) == Some(w);
        assert(lj[t] == lh[t]);
        assert(lj[t] is Send && lj[t]->Send_1 == w);
        let k1 = gx::lemma_seg_containing::<P>(lj, t);
        lemma_boundaries_adjacent::<P>(lj, k1);
        gx::lemma_send_between::<P>(lj, seg_lo::<P>(lj, k1), seg_hi::<P>(lj, k1), t);
        assert(P::emits(cfg, j, lj, k1, P::consumed(cfg, i, li, k)->Some_0));
        assert(0 <= k1 < nsegs::<P>(lj) && seg_lo::<P>(lj, k1) <= t < seg_hi::<P>(lj, k1) && t < h
            && !is_mark::<P>(lj[t]) && P::emits(cfg, j, lj, k1, P::consumed(cfg, i, li, k)->Some_0));
    }
}

pub open spec fn observer(v:Seq<Point>,ts:Seq<int>,te:Seq<int>) -> Run {
    NodeRun {
        logs: Seq::new(v.len(),|i:int| v[i].j().log@@),
        sent: Seq::new(v.len(),|i:int| v[i].j().sent.host@@),
        recvd: Seq::new(v.len(),|i:int| v[i].j().received.host@@),
        ts,te,
    }
}

proof fn bound(k:Kind,j:Journal)
    requires j.io_ok(),
    ensures gx::sends_recorded::<P,CaptureWire>(CaptureWire,k,1,j.log@@,j.sent.host@@),
        gx::recvs_read::<P,CaptureWire>(CaptureWire,k,1,j.log@@,j.received.host@@),
{
    let l = j.log@@;
    let sent = j.sent.host@@;
    let rec = j.received.host@@;
    assert forall|u:int| 0 <= u < sent.len() implies CaptureWire.recorded(k,1,l,#[trigger] sent[u]) by {
        gx::lemma_picks_from::<P,Msg>(l,send_of(),u);
    }
    assert forall|q:int| 0 <= q < l.len() && CaptureWire.is_rcv(#[trigger] l[q]) implies
        exists|t:int| 0 <= t < rec.len() && CaptureWire.reads(k,1,l[q],#[trigger] rec[t]) by {
        gx::lemma_picks_has::<P,Msg>(l,recv_of(),q);
        let t = choose|t:int| 0 <= t < rec.len() && #[trigger] rec[t] == recv_of()(l[q]).unwrap();
        assert(CaptureWire.reads(k,1,l[q],rec[t]));
    }
}

proof fn verified_calls(k:Kind,v:Seq<Point>,ts:Seq<int>,te:Seq<int>)
    requires chain_ok(k,v), ts.len()+1 == v.len(), te.len() == ts.len(),
    ensures gx::node_ok::<P,CaptureWire>(CaptureWire,k,1,observer(v,ts,te)),
        node_cert_from::<P>(start(k),gx::final_log(observer(v,ts,te)),1),
        gx::final_log(observer(v,ts,te)) == v.last().j().log@@,
        v.last().view() == v.last().j().state(),
{
    let r = observer(v,ts,te);
    assert(v[0].coupled());
    assert(v[0].j().io_ok());
    assert(r.recvd[0].len() == 0);
    assert forall|i:int| 0 <= i < gx::ncalls(r) implies #[trigger] gx::call_ok(r,i) by {
        assert(grows(v[i].j(),v[i+1].j()));
        assert(v[i].coupled() && v[i+1].coupled());
        assert(v[i].j().io_ok() && v[i+1].j().io_ok());
        assert(r.sent[i+1].take(r.sent[i].len() as int) =~= r.sent[i]);
        assert(r.recvd[i+1].take(r.recvd[i].len() as int) =~= r.recvd[i]);
    }
    assert forall|i:int| 0 <= i <= gx::ncalls(r) implies
        #[trigger] gx::bound_ok::<P,CaptureWire>(CaptureWire,k,1,r,i) by {
        assert(v[i].coupled());
        bound(k,v[i].j());
    }
    assert(v[v.len()-1].coupled());
    assert(v.last().j().closed());
}

pub open spec fn runs(host:Run,v:Seq<Point>,ts:Seq<int>,te:Seq<int>) -> Seq<Run> {
    seq![host, observer(v,ts,te)]
}

/// Node 0 is a contract node. It can send any capture input, without a peer-consistency premise.
pub open spec fn source(k:Kind,h:Run) -> bool {
    &&& node_cert_from::<P>(State::Host,gx::final_log(h),0)
    &&& gx::node_ok::<P,CaptureWire>(CaptureWire,k,0,h)
    &&& gx::timing_ok(h)
}

pub open spec fn host_ok(k:Kind,h:Run,v:Seq<Point>,ts:Seq<int>,te:Seq<int>) -> bool {
    &&& source(k,h)
    &&& ts.len()+1 == v.len() && ts.len() == te.len()
    &&& gx::timing_ok(observer(v,ts,te))
    &&& gx::net_ok::<P,CaptureWire>(CaptureWire,k,runs(h,v,ts,te))
}

proof fn schedule(k:Kind,h:Run,v:Seq<Point>,ts:Seq<int>,te:Seq<int>) -> (s:Seq<int>)
    requires chain_ok(k,v), host_ok(k,h,v,ts,te),
    ensures ({
        let logs = gx::finals(runs(h,v,ts,te));
        &&& certs_ok::<P>(k,logs)
        &&& sched_ok::<P>(k,logs,s) && causal::<P>(k,logs,s)
        &&& count(s,1,s.len() as int) == nsegs::<P>(logs[1])
        &&& logs[1] == v.last().j().log@@
    }),
{
    let both = runs(h,v,ts,te);
    verified_calls(k,v,ts,te);
    assert forall|i:int| 0 <= i < 2 implies
        gx::node_ok::<P,CaptureWire>(CaptureWire,k,i,#[trigger] both[i]) by {
        if i != 0 { assert(i == 1); }
    }
    assert forall|i:int| 0 <= i < 2 implies gx::timing_ok(#[trigger] both[i]) by {
        if i != 0 { assert(i == 1); }
    }
    let logs = gx::finals(both);
    assert forall|i:int| 0 <= i < 2 implies node_cert_from::<P>(P::init_of(k,i),#[trigger] logs[i],i) by {
        if i != 0 { assert(i == 1); }
    }
    assert(certs_ok::<P>(k,logs));
    gx::theorem_exec_run::<P,CaptureWire>(CaptureWire,k,both)
}

pub open spec fn result(k:Kind,v:Seq<Point>,worlds:Seq<World>) -> bool {
    let j = v.last().j();
    let local = trace_of_from::<P>(start(k),j.log@@);
    &&& distributed(k,worlds)
    &&& worlds.last().observer == v.last().view()
    &&& behavior(local) && local.last() == worlds.last().observer
    &&& forall|i:int,t:int| 0 <= i <= t < worlds.len() ==>
        #[trigger] keeps(worlds[i].observer,worlds[t].observer) && safe(worlds[t].observer)
    &&& forall|i:int,t:int| 0 <= i <= t < local.len() ==> #[trigger] keeps(local[i],local[t]) && safe(local[t])
    &&& forall|i:int| 0 <= i < v.len() ==> (#[trigger] v[i]).j().io_ok() && v[i].j().state() == v[i].view()
    &&& forall|i:int| 0 <= i < nsegs::<P>(j.log@@) ==>
        #[trigger] action(local[i],seg_label::<P>(j.log@@,i),local[i+1])
        && seg_sent::<P>(j.log@@,i) == burst(seg_label::<P>(j.log@@,i).output)
        && incoming(j.log@@,i) == seg_label::<P>(j.log@@,i).input
}

proof fn composed(k:Kind,logs:Seq<Log>,s:Seq<int>)
    requires certs_ok::<P>(k,logs), sched_ok::<P>(k,logs,s), causal::<P>(k,logs,s),
        count(s,1,s.len() as int) == nsegs::<P>(logs[1]),
    ensures ({
        let worlds = behavior_of::<P>(k,logs,s);
        &&& distributed(k,worlds)
        &&& worlds.last().observer == trace_of_from::<P>(start(k),logs[1]).last()
        &&& forall|i:int,t:int| 0 <= i <= t < worlds.len() ==>
            #[trigger] keeps(worlds[i].observer,worlds[t].observer) && safe(worlds[t].observer)
    }),
{
    theorem_compose::<P>(k,logs,s);
    let worlds = behavior_of::<P>(k,logs,s);
    let last = ds_at::<P>(k,logs,s,s.len() as int);
    assert(ds_props::<P>(k,logs,s,s.len() as int,last));
    assert(count(s,1,s.len() as int) == nsegs::<P>(logs[1]));
    assert(P::node_of(last,1) == last.observer);
    assert(distributed(k,worlds));
    lemma_boundaries_basic::<P>(logs[1]);
    assert(worlds.last() == last);
    assert(last.observer == replay_from::<P>(start(k),logs[1].take(seg_lo::<P>(logs[1],nsegs::<P>(logs[1])))));
    assert forall|i:int,t:int| 0 <= i <= t < worlds.len() implies
        #[trigger] keeps(worlds[i].observer,worlds[t].observer) && safe(worlds[t].observer) by {
        stable(k,worlds,i,t);
    }
}

proof fn local_result(k:Kind,v:Seq<Point>)
    requires chain_ok(k,v),
    ensures ({
        let j = v.last().j();
        let local = trace_of_from::<P>(start(k),j.log@@);
        &&& behavior(local) && local.last() == v.last().view()
        &&& forall|i:int,t:int| 0 <= i <= t < local.len() ==> #[trigger] keeps(local[i],local[t]) && safe(local[t])
        &&& forall|i:int| 0 <= i < v.len() ==> (#[trigger] v[i]).j().io_ok() && v[i].j().state() == v[i].view()
        &&& forall|i:int| 0 <= i < nsegs::<P>(j.log@@) ==>
            #[trigger] action(local[i],seg_label::<P>(j.log@@,i),local[i+1])
            && seg_sent::<P>(j.log@@,i) == burst(seg_label::<P>(j.log@@,i).output)
            && incoming(j.log@@,i) == seg_label::<P>(j.log@@,i).input
    }),
{
    let j = v.last().j();
    let l = j.log@@;
    assert(v[v.len()-1].coupled());
    assert(j.closed());
    lemma_boundaries_basic::<P>(l);
    lemma_replay_over_marks_from::<P>(start(k),l,boundaries::<P>(l).last(),l.len() as int);
    assert(l.take(l.len() as int) =~= l);
    assert(j.log@.start() == start(k));
    theorem_log_refines_from::<P>(start(k),l,1);
    let local = trace_of_from::<P>(start(k),l);
    assert(behavior(local));
    assert forall|i:int,t:int| 0 <= i <= t < local.len() implies
        #[trigger] keeps(local[i],local[t]) && safe(local[t]) by {
        theorem_safety(local,i,t);
    }
    assert forall|i:int| 0 <= i < v.len() implies (#[trigger] v[i]).j().io_ok() && v[i].j().state() == v[i].view() by {
        assert(v[i].coupled());
    }
    assert forall|i:int| 0 <= i < nsegs::<P>(l) implies
        #[trigger] action(local[i],seg_label::<P>(l,i),local[i+1])
        && seg_sent::<P>(l,i) == burst(seg_label::<P>(l,i).output)
        && incoming(l,i) == seg_label::<P>(l,i).input by {
        lemma_seg_facts::<P>(start(k),l,1,i);
    }
}

/// Every verified execution under per-packet delivery and host timing has a
/// distributed behavior, matching final state, and the phase 2 stream properties.
pub proof fn theorem_exec_pqsee(tracked execution:&Execution,h:Run,ts:Seq<int>,te:Seq<int>) -> (s:Seq<int>)
    requires host_ok(execution.cfg(),h,execution@,ts,te),
    ensures result(execution.cfg(),execution@,behavior_of::<P>(execution.cfg(),
        gx::finals(runs(h,execution@,ts,te)),s)),
{
    execution.facts();
    let v = execution@;
    let k = execution.cfg();
    let s = schedule(k,h,v,ts,te);
    let logs = gx::finals(runs(h,v,ts,te));
    composed(k,logs,s);
    local_result(k,v);
    s
}
} // verus!
