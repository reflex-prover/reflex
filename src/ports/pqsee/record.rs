//! One permission per abstract effect. No physical handler runs inside a segment.
use vstd::prelude::*;
use super::coupling::*;
use crate::protocol::Pqsee::{model::*, safety::step};
use crate::protocol::ghost_log_core::{Entry, LogProtocol, replay_from, log_grows, last_boundary, group_trigger, lemma_last_boundary_push_non_close};
use crate::protocol::ghost_log_local::*;
use crate::protocol::ghost_log_handle::{GLog, apply_all};
use crate::protocol::ghost_log_node::Perm;
use crate::protocol::ghost_log_exec::picks;

verus! {

pub open spec fn send_of() -> spec_fn(Entry<P>) -> Option<Msg> {
    |e:Entry<P>| match e { Entry::Send(_,m) => Some(m), _ => None }
}
pub open spec fn recv_of() -> spec_fn(Entry<P>) -> Option<Msg> {
    |e:Entry<P>| match e { Entry::Recv(_,m) => Some(m), _ => None }
}
pub open spec fn tx(l:Log) -> Seq<Msg> { picks(l,send_of()) }
pub open spec fn rx(l:Log) -> Seq<Msg> { picks(l,recv_of()) }

pub open spec fn grows(a: Journal, b: Journal) -> bool {
    &&& a.log@.start() == b.log@.start()
    &&& log_grows::<P>(a.log@@,b.log@@)
    &&& tx(a.log@@).is_prefix_of(tx(b.log@@))
    &&& rx(a.log@@).is_prefix_of(rx(b.log@@))
}

pub proof fn chain(a:Journal,b:Journal,c:Journal)
    requires grows(a,b), grows(b,c),
    ensures grows(a,c),
{
    crate::protocol::ghost_log_core::lemma_log_grows_trans::<P>(a.log@@,b.log@@,c.log@@);
}

proof fn projections(l:Log, e:Entry<P>)
    ensures tx(l.push(e)) == tx(l)+burst(send_of()(e)),
        rx(l.push(e)) == rx(l)+burst(recv_of()(e)),
{
    assert(l.push(e).drop_last() =~= l);
    match send_of()(e) {
        Some(m) => { assert(tx(l)+seq![m] =~= tx(l).push(m)); },
        None => { assert(tx(l)+seq![] =~= tx(l)); },
    }
    match recv_of()(e) {
        Some(m) => { assert(rx(l)+seq![m] =~= rx(l).push(m)); },
        None => { assert(rx(l)+seq![] =~= rx(l)); },
    }
}

pub open spec fn sent_last(l:Log,m:Msg) -> bool {
    l.len() >= 2 && l[l.len()-2] == Entry::<P>::Send(0,m) && l.last() is Close
}

impl Journal {
    pub fn record(&mut self, Ghost(e):Ghost<Act>, Ghost(post):Ghost<State>)
        requires old(self).closed(), !(old(self).state() is Host), action(old(self).state(),e,post),
        ensures self.sent == old(self).sent, self.received == old(self).received,
            self.closed(), self.state() == post, grows(*old(self),*self),
            self.log@@.len() > old(self).log@@.len(),
            tx(self.log@@) == tx(old(self).log@@)+burst(e.output),
            rx(self.log@@) == rx(old(self).log@@)+burst(e.input),
            e.output is Some ==> sent_last(self.log@@,e.output.unwrap()),
    {
        proof {
            let s0 = self.log@.start();
            let pre = self.state();
            let l0 = self.log@@;
            let tracked g = self.log.borrow_mut();
            step(pre,e,post);
            let opener = match e.input { Some(m) => Entry::<P>::Recv(0,m), None => Entry::<P>::Tick };
            let perm = Perm::<P> { label:e, post, sends:burst(e.output) };
            let writes = seq![((),post)];
            assert(apply_all::<P>(pre,writes) == post) by {
                reveal_with_fuel(apply_all,2);
                assert(writes.drop_first() =~= seq![]);
            }
            lemma_seg_open_from::<P>(s0,l0,opener,1);
            lemma_routed_push_non_close::<P>(l0,opener);
            projections(l0,opener);
            lemma_last_boundary_push_non_close::<P>(l0,opener);
            g.open_with(opener,perm,writes);
            let l1 = g@;
            let update = Entry::<P>::Set((),post);
            lemma_seg_set_from::<P>(s0,l1,(),post,1);
            lemma_routed_push_non_close::<P>(l1,update);
            projections(l1,update);
            lemma_last_boundary_push_non_close::<P>(l1,update);
            g.set_next((),post);
            let l2 = g@;
            if let Some(m) = e.output {
                lemma_seg_send_from::<P>(s0,l2,0,m,1);
                lemma_routed_push_non_close::<P>(l2,Entry::<P>::Send(0,m));
                projections(l2,Entry::<P>::Send(0,m));
                lemma_last_boundary_push_non_close::<P>(l2,Entry::<P>::Send(0,m));
                assert(!input(m));
                assert(seg_sends::<P>(l2) == seq![]);
                assert(perm.sends.take(0) =~= seq![]);
                g.send(0,m);
            }
            let l3 = g@;
            assert(seg_sends::<P>(l3) =~= burst(e.output));
            assert(last_boundary::<P>(l3) == l0.len());
            assert(l3[l0.len() as int] == opener && l3[l0.len() as int+1] == update);
            assert(seg_dsts_ok::<P>(l3,e)) by {
                assert forall|j:int| last_boundary::<P>(l3) <= j < l3.len() && (#[trigger] l3[j]) is Send
                    implies P::dst_ok(e,group_trigger::<P>(l3,l3.len() as int),l3[j]->Send_0) by {
                    assert(j == l0.len()+2);
                }
            }
            lemma_routed_push_close::<P>(l3,e);
            projections(l3,Entry::<P>::Close(e));
            assert(writes.drop_first() =~= seq![]);
            g.close_done();
            g.lemma_ok();
            lemma_seg_close_from::<P>(s0,l3,e,1);
            assert(g@.take(l0.len() as int) =~= l0);
            assert(tx(g@) =~= tx(l0)+burst(e.output));
            assert(rx(g@) =~= rx(l0)+burst(e.input));
        }
    }
}
} // verus!
