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

/// The premises of a `CreateShardKey`'s refinement (findings.md, O2 to O4 and D10):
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
    if sv.len() > 0 {
        let d = sv.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies (#[trigger] d[i]).0 == base + i by { assert(d[i] == sv[i]); }
        lemma_ins_all_fresh(sh0, d, base);
        let n = sv.len() as int;
        assert(sv.last() == sv[n - 1]);
        assert forall|x: ShardId| base <= x < base + sv.len() implies #[trigger] ins_all(sh0, sv)[x] == sv[x - base].1 by {
            if x != base + n - 1 { assert(d[x - base] == sv[x - base]); }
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

} // verus!
