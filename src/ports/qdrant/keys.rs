//! [QD19] The shard-key and peer operations (`CreateShardKey`, `DropShardKey`, `AddPeer`, `RemovePeer`): how the
//! model reads each, the premises its plan's refinement takes, and the lemmas the plans call. The reading of a
//! `CreateShardKey` takes the node's `is_distributed`: the replicas' default state depends on it. Port-owned.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::protocol::Qdrant::types as m;
use crate::protocol::Qdrant::actions as qa;
use crate::protocol::Qdrant::model as qm;
use crate::protocol::Qdrant::safety as qs;
use crate::ports::qdrant::couple::*;
use crate::ports::qdrant::reshard::{coll_apply, act_on, lemma_step2, lemma_start2};
use crate::ports::qdrant::csm::action::Action;
use crate::ports::qdrant::csm::state::{ClusterState, spec_all_peers_at_version};
use crate::ports::qdrant::deps::*;
use crate::ports::qdrant::ops::*;
use crate::ports::qdrant::support_specs::*;

verus! {

// ---------------------------------------------------------------------------------------------
// CreateShardKey
// ---------------------------------------------------------------------------------------------

/// The id of a new shard key's first shard: one past the largest id a key lists, 1 when none is listed.
pub open spec fn key_base(st: State) -> int {
    (match spec_max_id(st.shards_key_mapping.shard_key_to_shard_ids@) { Some(x) => x as int, None => 0 }) + 1
}

/// The new shards: the `i`-th placement entry is shard `base + i`, on that entry's peers.
pub open spec fn key_new_shards(base: int, placement: Seq<Vec<PeerId>>) -> Map<ShardId, Set<PeerId>> {
    Map::new(Seq::new(placement.len(), |i: int| (base + i) as ShardId).to_set(), |sh: ShardId| placement[sh - base]@.to_set())
}

/// The state the new replicas start in: the operation's, or the default (`Initializing` in a distributed
/// deployment whose peers are all new enough, `Active` otherwise).
pub open spec fn key_init(s: ClusterState, distributed: bool, op: CreateShardKey) -> ReplicaState {
    match op.initial_state {
        Some(x) => x,
        None => if distributed && spec_all_peers_at_version(s.peer_address_by_id@, s.peer_metadata_by_id@, spec_custom_init_version()) {
            ReplicaState::Initializing
        } else {
            ReplicaState::Active
        },
    }
}

/// `CreateShardKey` as the model's operation, on the resolved collection.
pub open spec fn create_key_view(s: ClusterState, distributed: bool, op: CreateShardKey) -> qm::Op {
    let c = resolve(s, op.collection_name@);
    qm::Op::CreateShardKey {
        c: c@,
        key: skey_id(op.shard_key),
        shards: key_new_shards(key_base(s.collections@[c]), op.placement@),
        state: rstate_view(key_init(s, distributed, op)),
    }
}

/// The premises of a `CreateShardKey`'s refinement (findings.md, L15 to L17):
/// - the ids fit (Qdrant's sum is unchecked);
/// - every placement entry lists a peer (the proposer's contract: Qdrant's planner does not check it, its own TODO);
/// - the replicas' state makes each a source of truth (`Partial`, which the API allows, does not);
/// - no shard has one of the new ids (Qdrant takes the largest id the keys list, not the largest shard id).
pub open spec fn create_key_pre(s: ClusterState, distributed: bool, op: CreateShardKey) -> bool {
    let st = s.collections@[resolve(s, op.collection_name@)];
    let base = key_base(st);
    let v = rstate_view(key_init(s, distributed, op));
    &&& base + op.placement@.len() - 1 <= u32::MAX
    &&& forall|i: int| 0 <= i < op.placement@.len() ==> (#[trigger] op.placement@[i])@.len() > 0
    &&& v.active() || v.founding()
    &&& forall|i: int| 0 <= i < op.placement@.len() ==> !st.shards@.contains_key(#[trigger] ((base + i) as ShardId))
}

/// Shards with consecutive ids put into a map: the map with those ids added or replaced.
pub proof fn lemma_ins_all_fresh(sh0: Map<ShardId, m::Replicas>, sv: Seq<(ShardId, m::Replicas)>, base: int)
    requires forall|i: int| 0 <= i < sv.len() ==> (#[trigger] sv[i]).0 == base + i,
    ensures
        forall|x: ShardId| #[trigger] ins_all(sh0, sv).contains_key(x) <==> sh0.contains_key(x) || base <= x < base + sv.len(),
        forall|x: ShardId| base <= x < base + sv.len() ==> #[trigger] ins_all(sh0, sv)[x] == sv[x - base].1,
        forall|x: ShardId| !(base <= x < base + sv.len()) && sh0.contains_key(x) ==> #[trigger] ins_all(sh0, sv)[x] == sh0[x],
    decreases sv.len(),
{
    reveal_with_fuel(ins_all, 2);
    if sv.len() > 0 {
        let d = sv.drop_last();
        let n = sv.len() as int;
        assert forall|i: int| 0 <= i < d.len() implies (#[trigger] d[i]).0 == base + i by { assert(d[i] == sv[i]); }
        lemma_ins_all_fresh(sh0, d, base);
        assert(sv.last() == sv[n - 1]);
        assert(sv[n - 1].0 == base + n - 1);
        let prev = ins_all(sh0, d);
        let cur = ins_all(sh0, sv);
        assert(cur == prev.insert(sv.last().0, sv.last().1));
        assert forall|x: ShardId| #[trigger] cur.contains_key(x) <==> sh0.contains_key(x) || base <= x < base + sv.len() by {
            assert(prev.contains_key(x) <==> sh0.contains_key(x) || base <= x < base + d.len());
        }
        assert forall|x: ShardId| base <= x < base + sv.len() implies #[trigger] cur[x] == sv[x - base].1 by {
            if x != base + n - 1 {
                assert(prev[x] == d[x - base].1);
                assert(d[x - base] == sv[x - base]);
            }
        }
        assert forall|x: ShardId| !(base <= x < base + sv.len()) && sh0.contains_key(x) implies #[trigger] cur[x] == sh0[x] by {
            assert(prev[x] == sh0[x]);
        }
    }
}

/// The plan of a `CreateShardKey`, one `CreateAndRegisterShards`, is the model's step under the premises.
pub proof fn lemma_create_key_refines(s: ClusterState, distributed: bool, op: CreateShardKey, cs: String, a: Action)
    requires
        cs == resolve(s, op.collection_name@),
        s.collections@.contains_key(cs),
        create_key_pre(s, distributed, op),
        // what the plan checked
        !auto(s.collections@[cs]),
        !s.collections@[cs].shards_key_mapping.shard_key_to_shard_ids@.contains_key(op.shard_key),
        op.placement@.len() > 0,
        forall|i: int, j: int| #![trigger op.placement@[i]@[j]]
            0 <= i < op.placement@.len() && 0 <= j < op.placement@[i]@.len() ==> s.peer_address_by_id@.contains_key(op.placement@[i]@[j]),
        // the action it built
        a is CreateAndRegisterShards,
        a->CreateAndRegisterShards_collection == cs,
        a->CreateAndRegisterShards_shard_key == Some(op.shard_key),
        a->shards@.len() == op.placement@.len(),
        forall|i: int| 0 <= i < op.placement@.len() ==> (#[trigger] a->shards@[i]).1@ == op.placement@[i]@
            && a->shards@[i].2 == key_init(s, distributed, op)
            && a->shards@[i].0 == key_base(s.collections@[cs]) + i,
    ensures refines_w(s, create_key_view(s, distributed, op), seq![a]),
{
    let st = s.collections@[cs];
    let coll = coll_view(st);
    let km = st.shards_key_mapping.shard_key_to_shard_ids@;
    let kid = skey_id(op.shard_key);
    let base = key_base(st);
    let pl = op.placement@;
    let n = pl.len() as int;
    let l = a->shards@;
    let sv = shards_seq_view(l);
    let init = key_init(s, distributed, op);
    let state = rstate_view(init);
    let smap = key_new_shards(base, pl);
    let dom = Seq::new(pl.len(), |i: int| (base + i) as ShardId);
    let mop = create_key_view(s, distributed, op);
    lemma_view_coll(s, cs);
    lemma_keys_view(km, op.shard_key);
    assert(!coll.keys.contains_key(kid));

    // the new shards' ids
    assert forall|x: ShardId| #[trigger] smap.contains_key(x) <==> base <= x < base + n by {
        if smap.contains_key(x) {
            let i = choose|i: int| 0 <= i < dom.len() && dom[i] == x;
        }
        if base <= x < base + n {
            assert(dom[x - base] == x);
            assert(dom.contains(x));
        }
    }
    assert forall|i: int| 0 <= i < sv.len() implies (#[trigger] sv[i]).0 == base + i by {
        assert(l[i].0 == base + i);
    }
    lemma_ins_all_fresh(coll.shards, sv, base);
    lemma_put_shards(coll, sv, Some(kid));
    let ids = sv.map_values(|x: (ShardId, m::Replicas)| x.0);
    assert(ids.to_set() =~= smap.dom()) by {
        assert forall|x: ShardId| ids.to_set().contains(x) <==> smap.dom().contains(x) by {
            if ids.contains(x) {
                let i = choose|i: int| 0 <= i < ids.len() && ids[i] == x;
                assert(sv[i].0 == base + i);
            }
            if base <= x < base + n {
                assert(ids[x - base] == x);
                assert(ids.contains(x));
            }
        }
    }
    let target = qm::add_key(coll, kid, smap, state);
    let closed = qa::put_shards(coll, sv, Some(kid));
    assert(key_listed(coll, kid).union(ids.to_set()) =~= smap.dom());
    assert(closed.shards =~= target.shards) by {
        let ks = qm::key_shards(smap, state);
        assert forall|x: ShardId| base <= x < base + n implies #[trigger] closed.shards[x] == ks[x] by {
            let i = x - base;
            assert(sv[i].1 == uniform(l[i].1@, l[i].2));
            assert(l[i].1@ == pl[i]@ && l[i].2 == init);
            assert(smap[x] == pl[i]@.to_set());
            assert(uniform(pl[i]@, init) =~= Map::new(smap[x], |p: PeerId| state));
        }
    }
    assert(closed == target);
    // the action's effect on the collection
    let x = coll_apply(coll, act_view_w(a).unwrap());
    if l.len() == 1 {
        assert(sv.drop_last() =~= Seq::<(ShardId, m::Replicas)>::empty());
        assert(sv.last() == (l[0].0, uniform(l[0].1@, l[0].2)));
        let b = qa::put_shards(coll, sv.drop_last(), Some(kid));
        assert(b == m::Coll { keys: coll.keys.insert(kid, Set::empty()), ..coll });
        assert(qm::put_shard(b, sv.last().0, sv.last().1, Some(kid)).keys =~= qm::put_shard(coll, sv.last().0, sv.last().1, Some(kid)).keys);
        assert(x == closed);
    }
    assert(x == target);
    // the model accepts
    assert(smap.contains_key(base as ShardId));
    assert forall|sh: ShardId| #![trigger smap.contains_key(sh)] smap.contains_key(sh) implies
        !coll.shards.contains_key(sh) && smap[sh] != Set::<PeerId>::empty() && smap[sh].subset_of(view(s).peers) by {
        let i = sh - base;
        assert(((base + i) as ShardId) == sh);
        assert(!st.shards@.contains_key(sh));
        assert(pl[i]@.len() > 0);
        assert(pl[i]@.contains(pl[i]@[0]));
        assert(smap[sh].contains(pl[i]@[0]));
        assert forall|p: PeerId| smap[sh].contains(p) implies view(s).peers.contains(p) by {
            let j = choose|j: int| 0 <= j < pl[i]@.len() && pl[i]@[j] == p;
            assert(s.peer_address_by_id@.contains_key(op.placement@[i]@[j]));
        }
    }
    assert(qm::coll_step(view(s), coll, mop) == Some(target));
    let e = Seq::<Action>::empty();
    assert(seq![a] =~= e.push(a));
    lemma_start2(view(s), cs@, e);
    lemma_step2(view(s), cs@, coll, e, seq![a], a);
    lemma_coll_refines_w(s, cs, mop, seq![a]);
}

// ---------------------------------------------------------------------------------------------
// DropShardKey
// ---------------------------------------------------------------------------------------------

/// `DropShardKey` as the model's operation, on the resolved collection.
pub open spec fn drop_key_view(s: ClusterState, op: DropShardKey) -> qm::Op {
    qm::Op::DropShardKey { c: resolve(s, op.collection_name@)@, key: skey_id(op.shard_key) }
}

/// The premises of a `DropShardKey`'s refinement (findings.md, K7):
/// - no resharding of the key's ring is in progress (the plan aborts one at any stage: not followed here);
/// - no registered transfer or move names a shard of the key (Qdrant's planner does not check it).
pub open spec fn drop_key_pre(s: ClusterState, op: DropShardKey) -> bool {
    let coll = coll_view(s.collections@[resolve(s, op.collection_name@)]);
    &&& !(coll.resharding is Some && coll.resharding.unwrap().k.key == Some(skey_id(op.shard_key)))
    &&& qm::key_unnamed(coll, skey_id(op.shard_key))
}

/// A shard of the dropped key dropped once more: nothing changes.
pub proof fn lemma_drop_dropped(coll: m::Coll, key: m::SKey, sh: ShardId)
    requires coll.keys.contains_key(key), coll.keys[key].contains(sh),
    ensures coll_apply(qm::remove_key(coll, key), qa::Act::DropShard { c: Seq::empty(), shard: sh }) == qm::remove_key(coll, key),
{
    let x = qm::remove_key(coll, key);
    assert(x.shards.remove(sh) =~= x.shards);
}

// ---------------------------------------------------------------------------------------------
// RemovePeer
// ---------------------------------------------------------------------------------------------

/// The peer takes part in nothing in the collection: it drives no resharding, and no registered transfer or move
/// has it as its source or its destination.
pub open spec fn peer_idle(coll: m::Coll, peer: PeerId) -> bool {
    &&& coll.resharding is Some ==> coll.resharding.unwrap().k.peer != peer
    &&& forall|t: m::Transfer| #![trigger coll.transfers.contains(t)] coll.transfers.contains(t) ==> t.from != peer && t.to != peer
    &&& !qm::peer_moves(coll, peer)
}

/// The peer's replicas removed from the shards `ids`.
pub open spec fn replicas_dropped(coll: m::Coll, ids: Set<ShardId>, peer: PeerId) -> m::Coll {
    m::Coll {
        shards: Map::new(coll.shards.dom(), |sh: ShardId| if ids.contains(sh) { coll.shards[sh].remove(peer) } else { coll.shards[sh] }),
        ..coll
    }
}

/// The premises of a `RemovePeer`'s refinement (findings.md, K6): in every collection
/// - the peer is idle (the plan aborts its resharding and its transfers: not followed here);
/// - no shard loses its last source of truth (Qdrant's planner does not check it; the API handler does, unless
///   `force` is given).
pub open spec fn remove_peer_pre(s: ClusterState, peer: PeerId) -> bool {
    forall|c: m::CId| #![trigger view(s).collections[c]] view(s).collections.contains_key(c) ==>
        peer_idle(view(s).collections[c], peer)
        && qm::keeps_sources(view(s).collections[c], qm::without_peer(view(s).collections[c], peer))
}

/// With the peer idle, the model's removal only removes its replicas.
pub proof fn lemma_idle_outcome(coll: m::Coll, peer: PeerId)
    requires peer_idle(coll, peer),
    ensures
        qm::remove_peer_outcome(coll, peer) == Some(qm::without_peer(coll, peer)),
        qm::without_peer(coll, peer) == replicas_dropped(coll, coll.shards.dom(), peer),
{
    let w = qm::without_peer(coll, peer);
    let d = replicas_dropped(coll, coll.shards.dom(), peer);
    assert forall|sh: ShardId| coll.shards.contains_key(sh) implies #[trigger] w.shards[sh] == d.shards[sh] by {
        if qm::involved(coll, sh, peer) {
            let t = choose|t: m::Transfer| #![trigger coll.transfers.contains(t)] coll.transfers.contains(t) && t.involves(sh, peer);
            assert(t.from != peer && t.to != peer);
        }
        assert(qm::abort_involving(coll, sh, peer, Some((sh, peer))) == coll);
        assert(qm::remove_after(coll, sh, peer).shards[sh] == coll.shards[sh].remove(peer));
    }
    assert(w.shards =~= d.shards);
    assert(coll.transfers.filter(|t: m::Transfer| t.from != peer && t.to != peer) =~= coll.transfers);
    assert(w == d);
}

/// The replicas of the shards that hold the peer removed: every replica of the peer removed.
pub proof fn lemma_dropped_all(coll: m::Coll, ids: Set<ShardId>, peer: PeerId)
    requires forall|sh: ShardId| #![trigger ids.contains(sh)] coll.shards.contains_key(sh) && coll.shards[sh].contains_key(peer) ==> ids.contains(sh),
    ensures replicas_dropped(coll, ids, peer) == replicas_dropped(coll, coll.shards.dom(), peer),
{
    let a = replicas_dropped(coll, ids, peer);
    let b = replicas_dropped(coll, coll.shards.dom(), peer);
    assert forall|sh: ShardId| coll.shards.contains_key(sh) implies #[trigger] a.shards[sh] == b.shards[sh] by {
        if !ids.contains(sh) {
            assert(!coll.shards[sh].contains_key(peer));
            assert(coll.shards[sh].remove(peer) =~= coll.shards[sh]);
        }
    }
    assert(a.shards =~= b.shards);
}

/// One more `RemoveReplica` of the peer, on a shard of the collection.
pub proof fn lemma_dropped_step(coll: m::Coll, ids: Seq<ShardId>, i: int, peer: PeerId)
    requires 0 <= i < ids.len(), coll.shards.contains_key(ids[i]),
    ensures
        coll_apply(replicas_dropped(coll, ids.take(i).to_set(), peer), qa::Act::RemoveReplica { c: Seq::empty(), shard: ids[i], peer })
            == replicas_dropped(coll, ids.take(i + 1).to_set(), peer),
{
    let a = replicas_dropped(coll, ids.take(i).to_set(), peer);
    let b = replicas_dropped(coll, ids.take(i + 1).to_set(), peer);
    let x = coll_apply(a, qa::Act::RemoveReplica { c: Seq::empty(), shard: ids[i], peer });
    assert(ids.take(i + 1) =~= ids.take(i).push(ids[i]));
    assert(ids.take(i + 1).contains(ids[i])) by { assert(ids.take(i + 1)[i] == ids[i]); }
    let t0 = ids.take(i);
    let t1 = ids.take(i + 1);
    assert forall|sh: ShardId| t1.to_set().contains(sh) <==> sh == ids[i] || t0.to_set().contains(sh) by {
        if t0.contains(sh) {
            let j = choose|j: int| 0 <= j < t0.len() && t0[j] == sh;
            assert(t1[j] == sh);
        }
        if t1.contains(sh) && sh != ids[i] {
            let j = choose|j: int| 0 <= j < t1.len() && t1[j] == sh;
            assert(t0[j] == sh);
        }
    }
    assert forall|sh: ShardId| coll.shards.contains_key(sh) implies #[trigger] x.shards[sh] == b.shards[sh] by {
        if sh == ids[i] {
            assert(coll.shards[sh].remove(peer).remove(peer) =~= coll.shards[sh].remove(peer));
        }
    }
    assert(x.shards =~= b.shards);
}

/// The collections of `names` without the peer's replicas.
pub open spec fn peer_dropped(g: m::CState, names: Set<m::CId>, peer: PeerId) -> m::CState {
    m::CState {
        collections: Map::new(g.collections.dom(), |c: m::CId| if names.contains(c) { qm::without_peer(g.collections[c], peer) } else { g.collections[c] }),
        ..g
    }
}

/// One more collection done.
pub proof fn lemma_peer_dropped_step(g: m::CState, names: Set<m::CId>, c: m::CId, peer: PeerId)
    requires g.collections.contains_key(c), !names.contains(c),
    ensures
        peer_dropped(g, names, peer).collections[c] == g.collections[c],
        qa::on_coll(peer_dropped(g, names, peer), c, qm::without_peer(g.collections[c], peer)) == peer_dropped(g, names.insert(c), peer),
{
    let a = qa::on_coll(peer_dropped(g, names, peer), c, qm::without_peer(g.collections[c], peer));
    let b = peer_dropped(g, names.insert(c), peer);
    assert(a.collections =~= b.collections);
}

/// The plan of a `RemovePeer` is the model's step under the premises: every collection done, then the peer removed.
pub proof fn lemma_remove_peer_refines(s: ClusterState, peer: PeerId, before: Seq<Action>, acts: Seq<Action>)
    requires
        remove_peer_pre(s, peer),
        in_slice_w(before),
        qa::apply_all(view(s), acts_view_w(before)) == peer_dropped(view(s), view(s).collections.dom(), peer),
        acts == before.push(Action::RemovePeer { peer_id: peer }),
    ensures refines_p(s, qm::Op::RemovePeer { peer }, acts),
{
    let g = view(s);
    let a = Action::RemovePeer { peer_id: peer };
    let mid = peer_dropped(g, g.collections.dom(), peer);
    lemma_slice_p(before);
    assert forall|i: int| 0 <= i < acts.len() implies #[trigger] act_view_p(acts[i]) is Some by {
        if i < before.len() { assert(acts[i] == before[i]); assert(act_view_p(before[i]) is Some); }
    }
    assert(acts_view_p(acts) =~= acts_view_p(before).push(act_view_p(a).unwrap()));
    lemma_apply_all_push(g, acts_view_p(before), act_view_p(a).unwrap());
    assert forall|c: m::CId| g.collections.contains_key(c) implies
        qm::remove_peer_step(#[trigger] g.collections[c], peer) == Some(qm::without_peer(g.collections[c], peer)) by {
        lemma_idle_outcome(g.collections[c], peer);
    }
    let target = qm::step(g, qm::Op::RemovePeer { peer }).unwrap();
    assert(mid.collections =~= target.collections);
    assert(qa::apply(mid, act_view_p(a).unwrap()) == target);
}

// ---------------------------------------------------------------------------------------------
// The four operations together: the model's operation, the premises, the refinement, P2
// ---------------------------------------------------------------------------------------------

/// The model's operation of a shard-key or peer operation (`None`: another operation).
pub open spec fn keys_view(s: ClusterState, distributed: bool, o: ConsensusOperations) -> Option<qm::Op> {
    match o {
        ConsensusOperations::CollectionMeta(mo) => match *mo {
            CollectionMetaOperations::CreateShardKey(op) => Some(create_key_view(s, distributed, op)),
            CollectionMetaOperations::DropShardKey(op) => Some(drop_key_view(s, op)),
            _ => None,
        },
        ConsensusOperations::AddPeer { peer_id, uri: _ } => Some(qm::Op::AddPeer { peer: peer_id }),
        ConsensusOperations::RemovePeer(peer_id) => Some(qm::Op::RemovePeer { peer: peer_id }),
        _ => None,
    }
}

/// The premises its refinement takes (`gate_w`: every registered transfer is ordinary or a move).
pub open spec fn keys_pre(s: ClusterState, distributed: bool, o: ConsensusOperations) -> bool {
    match o {
        ConsensusOperations::CollectionMeta(mo) => match *mo {
            CollectionMetaOperations::CreateShardKey(op) => create_key_pre(s, distributed, op),
            CollectionMetaOperations::DropShardKey(op) => gate_w(s) && drop_key_pre(s, op),
            _ => false,
        },
        ConsensusOperations::AddPeer { .. } => true,
        ConsensusOperations::RemovePeer(peer_id) => gate_w(s) && remove_peer_pre(s, peer_id),
        _ => false,
    }
}

/// What the plans of the four operations are proved to do (`ConsensusStateMachine::plan`'s postcondition): under
/// the premises, the accepted plan's actions lead where the model's step does.
pub open spec fn keys_refines(s: ClusterState, distributed: bool, o: ConsensusOperations, acts: Seq<Action>) -> bool {
    keys_view(s, distributed, o) is Some && keys_pre(s, distributed, o)
        ==> refines_p(s, keys_view(s, distributed, o).unwrap(), acts)
}

/// The same for a collection-meta operation.
pub open spec fn meta_keys_refines(s: ClusterState, distributed: bool, mo: CollectionMetaOperations, acts: Seq<Action>) -> bool {
    match mo {
        CollectionMetaOperations::CreateShardKey(op) => create_key_pre(s, distributed, op)
            ==> refines_w(s, create_key_view(s, distributed, op), acts),
        CollectionMetaOperations::DropShardKey(op) => gate_w(s) && drop_key_pre(s, op) ==> refines_w(s, drop_key_view(s, op), acts),
        _ => true,
    }
}

/// A refinement in the wide scope is one with the peers' actions in scope.
pub proof fn lemma_refines_w_p(s: ClusterState, op: qm::Op, acts: Seq<Action>)
    requires refines_w(s, op, acts),
    ensures refines_p(s, op, acts),
{
    lemma_slice_p(acts);
}

/// [QD19] P2 at the code for the four operations: from a state that satisfies the invariant, under the premises,
/// an accepted plan's actions lead to a state that satisfies it.
pub proof fn theorem_keys_p2(s: ClusterState, distributed: bool, o: ConsensusOperations, acts: Seq<Action>)
    requires
        qs::inv(view(s)),
        keys_view(s, distributed, o) is Some,
        keys_pre(s, distributed, o),
        keys_refines(s, distributed, o, acts),
    ensures
        in_slice_p(acts),
        qs::inv(qa::apply_all(view(s), acts_view_p(acts))),
{
    theorem_plan_keeps_p2_p(s, keys_view(s, distributed, o).unwrap(), acts);
}

} // verus!
