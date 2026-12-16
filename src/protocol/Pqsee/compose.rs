//! Node zero is a source of arbitrary capture fragments. Node one is the
//! selected observer. Inputs may be delayed, duplicated and reordered.
use vstd::prelude::*;
use super::{model::*,safety::*};
use crate::protocol::ghost_log_core::Entry;
use crate::protocol::ghost_log_compose::*;
use crate::protocol::ghost_log_run::RunProtocol;

verus! {

pub struct World { pub observer: State, pub network: Set<Msg> }

pub open spec fn movement(a:World,b:World,source:bool,e:Act) -> bool {
    &&& e.input is Some ==> a.network.contains(e.input.unwrap())
    &&& b.network == a.network + burst(e.output).to_set()
    &&& if source {
        action(State::Host,e,State::Host) && b.observer == a.observer
    } else {
        action(a.observer,e,b.observer)
    }
}

pub open spec fn incoming(l:Seq<Entry<P>>, k:int) -> Option<Msg> {
    match seg_trig::<P>(l,k) { Some(Entry::Recv(_,m)) => Some(m), _ => None }
}

impl ComposeProtocol for P {
    type Cfg = Kind;
    type DState = World;
    open spec fn n(cfg:Kind) -> int { 2 }
    open spec fn cfg_ok(cfg:Kind) -> bool { true }
    open spec fn consts(cfg:Kind,i:int) -> int { i }
    open spec fn init_of(cfg:Kind,i:int) -> State { if i == 0 { State::Host } else { start(cfg) } }
    open spec fn node_of(ds:World,i:int) -> State { if i == 0 { State::Host } else { ds.observer } }
    open spec fn dinit(cfg:Kind) -> World { World { observer:start(cfg), network:Set::empty() } }
    open spec fn dstep(cfg:Kind,ds:World,i:int,l:Seq<Entry<P>>,k:int) -> World {
        World { observer: if i == 0 { ds.observer } else { seg_post_from::<P>(start(cfg),l,k) },
            network: ds.network + seg_sent::<P>(l,k).to_set() }
    }
    open spec fn dnext(cfg:Kind,ds:World,post:World) -> bool {
        exists|source:bool,e:Act| #[trigger] movement(ds,post,source,e)
    }
    open spec fn dinv(cfg:Kind,ds:World) -> bool { safe(ds.observer) && !(ds.observer is Host) }
    open spec fn admits(cfg:Kind,ds:World,i:int,l:Seq<Entry<P>>,k:int) -> bool {
        incoming(l,k) matches Some(m) ==> ds.network.contains(m)
    }
    proof fn lemma_init(cfg:Kind) { initial(start(cfg)); }
    proof fn lemma_step(cfg:Kind,ds:World,i:int,l:Seq<Entry<P>>,k:int) {
        lemma_seg_facts::<P>(P::init_of(cfg,i),l,i,k);
        let e = seg_label::<P>(l,k);
        let post = P::dstep(cfg,ds,i,l,k);
        assert(incoming(l,k) == e.input);
        if i == 1 { step(ds.observer,e,post.observer); }
        assert(movement(ds,post,i == 0,e));
    }
}

impl RunProtocol for P {
    type Pkt = Msg;
    open spec fn consumed(cfg:Kind,i:int,l:Seq<Entry<P>>,k:int) -> Option<Msg> { incoming(l,k) }
    open spec fn emits(cfg:Kind,j:int,l:Seq<Entry<P>>,k:int,p:Msg) -> bool { seg_sent::<P>(l,k).contains(p) }
    open spec fn in_net(cfg:Kind,ds:World,p:Msg) -> bool { ds.network.contains(p) }
    open spec fn node_scope(cfg:Kind,i:int,l:Seq<Entry<P>>) -> bool { true }
    proof fn lemma_emits_in_net(cfg:Kind,ds:World,j:int,l:Seq<Entry<P>>,k:int,p:Msg) {
        assert(seg_sent::<P>(l,k).to_set().contains(p));
    }
    proof fn lemma_in_net_kept(cfg:Kind,ds:World,j:int,l:Seq<Entry<P>>,k:int,p:Msg) {}
    proof fn lemma_admits(cfg:Kind,ds:World,i:int,l:Seq<Entry<P>>,k:int) {}
}

pub open spec fn distributed(cfg:Kind,h:Seq<World>) -> bool {
    &&& h.len() > 0 && h[0] == P::dinit(cfg)
    &&& forall|i:int| 0 <= i < h.len()-1 ==> P::dnext(cfg,#[trigger] h[i],h[i+1])
}

proof fn observer_step(cfg:Kind,a:World,b:World)
    requires safe(a.observer), P::dnext(cfg,a,b),
    ensures safe(b.observer), keeps(a.observer,b.observer),
{
    let (src,e) = choose|src:bool,e:Act| #[trigger] movement(a,b,src,e);
    if !src { step(a.observer,e,b.observer); }
}

proof fn reflexive(s:State)
    ensures keeps(s,s),
{}

/// Lift the phase 2 proof to the distributed behavior, including source stutters.
pub proof fn stable(cfg:Kind,h:Seq<World>,i:int,j:int)
    requires distributed(cfg,h), 0 <= i <= j < h.len(),
    ensures safe(h[j].observer), keeps(h[i].observer,h[j].observer),
    decreases j,
{
    hide(keeps);
    hide(safe);
    if i == j { reflexive(h[i].observer); }
    if j == 0 { initial(start(cfg)); }
    else {
        stable(cfg,h,if i < j {i} else {j-1},j-1);
        let a = h[j-1];
        let b = h[j];
        assert(P::dnext(cfg,a,b));
        observer_step(cfg,a,b);
        if i < j { transitive(h[i].observer,a.observer,b.observer); }
    }
}
} // verus!
