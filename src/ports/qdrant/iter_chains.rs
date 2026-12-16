//! [QD18] Qdrant's iterator chains, as loops with the same result (port-audit.md, QD18): verified against the
//! contracts they had as trusted wrappers (QT8). Each function names the upstream expression it stands for. Loops
//! over hash tables run over std's own iterators, whose items vstd specifies; the first section says what those
//! items are in the form the loops use.
#![allow(unused_imports, unused_variables)]
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use vstd::prelude::*;
use vstd::std_specs::cmp::PartialEqSpec;
use vstd::std_specs::iter::IteratorSpec; // `remaining` of the std iterators the loops run over

use crate::ports::qdrant::deps::*;
use crate::ports::qdrant::support_specs::*;

verus! {

/// The items a hash set's iterator yields: the set's elements, each once.
pub open spec fn set_items<T>(all: Seq<&T>, s: Set<T>) -> bool {
    &&& forall|j: int| 0 <= j < all.len() ==> s.contains(*#[trigger] all[j])
    &&& forall|t: T| #[trigger] s.contains(t) ==> exists|j: int| 0 <= j < all.len() && *#[trigger] all[j] == t
    &&& forall|i: int, j: int| 0 <= i < j < all.len() ==> *#[trigger] all[i] != *#[trigger] all[j]
}

pub proof fn lemma_set_items<T>(all: Seq<&T>, s: Set<T>)
    requires all.unref().to_set() == s, all.no_duplicates(),
    ensures set_items(all, s),
{
    let u = all.unref();
    assert forall|j: int| 0 <= j < all.len() implies s.contains(*#[trigger] all[j]) by {
        assert(u[j] == *all[j]);
        assert(u.contains(u[j]));
    }
    assert forall|t: T| #[trigger] s.contains(t) implies exists|j: int| 0 <= j < all.len() && *#[trigger] all[j] == t by {
        assert(u.contains(t));
        let j = choose|j: int| 0 <= j < u.len() && u[j] == t;
        assert(*all[j] == t);
    }
}

/// The entries a hash map's iterator yields: the map's entries, each once.
pub open spec fn map_items<K, V>(all: Seq<(&K, &V)>, m: Map<K, V>) -> bool {
    &&& forall|j: int| 0 <= j < all.len() ==> m.contains_key(*(#[trigger] all[j]).0) && m[*all[j].0] == *all[j].1
    &&& forall|k: K| #[trigger] m.contains_key(k) ==> exists|j: int| 0 <= j < all.len() && *(#[trigger] all[j]).0 == k
    &&& forall|i: int, j: int| 0 <= i < j < all.len() ==> *(#[trigger] all[i]).0 != *(#[trigger] all[j]).0
}

pub proof fn lemma_map_items<K, V>(all: Seq<(&K, &V)>, m: Map<K, V>)
    requires
        forall|i: int| #![trigger m.contains_key(*all[i].0)] 0 <= i < all.len() ==> m.contains_key(*all[i].0) && m[*all[i].0] == *all[i].1,
        forall|k: K| #[trigger] m.contains_key(k) ==> all.contains((&k, &m[k])),
        all.no_duplicates(),
    ensures map_items(all, m),
{
    assert forall|j: int| 0 <= j < all.len() implies m.contains_key(*(#[trigger] all[j]).0) && m[*all[j].0] == *all[j].1 by {
        assert(m.contains_key(*all[j].0));
    }
    assert forall|k: K| #[trigger] m.contains_key(k) implies exists|j: int| 0 <= j < all.len() && *(#[trigger] all[j]).0 == k by {
        assert(all.contains((&k, &m[k])));
        let j = choose|j: int| 0 <= j < all.len() && all[j] == (&k, &m[k]);
        assert(*all[j].0 == k);
    }
    assert forall|i: int, j: int| 0 <= i < j < all.len() implies *(#[trigger] all[i]).0 != *(#[trigger] all[j]).0 by {
        assert(m.contains_key(*all[i].0) && m.contains_key(*all[j].0));
        if *all[i].0 == *all[j].0 { assert(all[i] == all[j]); }
    }
}

pub proof fn lemma_values<K, V>(m: Map<K, V>, v: V)
    requires m.values().contains(v),
    ensures exists|k: K| #[trigger] m.contains_key(k) && m[k] == v,
{
    let f = |k: K| m[k];
    assert(m.dom().map(f).contains(v));
    let k = choose|k: K| m.dom().contains(k) && v == f(k);
    assert(m.contains_key(k) && m[k] == v);
}

/// The key model of the four key types (`axiom_qdrant_keys`), as a lemma a proof calls: the axiom's trigger needs all
/// four terms at once.
pub proof fn lemma_qdrant_keys()
    ensures
        vstd::std_specs::hash::obeys_key_model::<String>(),
        vstd::std_specs::hash::obeys_key_model::<ShardTransfer>(),
        vstd::std_specs::hash::obeys_key_model::<ShardKey>(),
        vstd::std_specs::hash::obeys_key_model::<JsonPath>(),
{
    broadcast use axiom_qdrant_keys;
}

/// `axiom_string_ord` with what vstd's B-tree specifications ask of the key type, as a lemma a proof calls.
pub proof fn lemma_string_ord()
    ensures
        vstd::std_specs::btree::key_obeys_cmp_spec::<String>(),
        vstd::laws_cmp::obeys_cmp::<String>(),
        vstd::laws_cmp::obeys_cmp_concrete_eq::<String>(),
{
    broadcast use {axiom_string_ord, vstd::std_specs::btree::group_btree_axioms, crate::ports::hash_wf::group_tables_wf};
}

/// `peers.iter().map(|&peer_id| (peer_id, init_state)).collect()` (apply.rs, `CreateAndRegisterShards`).
pub fn replicas_with_state(peers: &Vec<PeerId>, init_state: ReplicaState) -> (r: HashMap<PeerId, ReplicaState>)
    ensures // [QD12-2] every listed peer, in the given state
        r@.dom() == peers@.to_set(),
        forall|p: PeerId| #[trigger] r@.contains_key(p) ==> r@[p] == init_state,
{
    broadcast use {vstd::std_specs::hash::group_hash_axioms, crate::ports::hash_wf::group_tables_wf};
    let mut r: HashMap<PeerId, ReplicaState> = HashMap::new();
    let mut i: usize = 0;
    while i < peers.len()
        invariant
            0 <= i <= peers.len(),
            r@.dom() == peers@.take(i as int).to_set(),
            forall|p: PeerId| #[trigger] r@.contains_key(p) ==> r@[p] == init_state,
        decreases peers.len() - i,
    {
        broadcast use {vstd::std_specs::hash::group_hash_axioms, crate::ports::hash_wf::group_tables_wf};
        let peer_id = peers[i];
        r.insert(peer_id, init_state);
        proof {
            assert(peers@.take(i as int + 1) == peers@.take(i as int).push(peer_id));
            peers@.take(i as int).lemma_push_to_set_commute(peer_id);
        }
        i += 1;
    }
    proof { assert(peers@.take(peers.len() as int) == peers@); }
    r
}

/// `state.shards_key_mapping.entry(shard_key.clone()).or_default().extend(shards.iter().map(|&(shard_id, _, _)| shard_id))`.
#[verifier::deprecated_postcondition_mut_ref_style(false)]
pub fn extend_key_mapping(mapping: &mut ShardKeyMapping, shard_key: &ShardKey, shards: &Vec<(ShardId, Vec<PeerId>, ReplicaState)>)
    ensures // [QD12-2] the key's list gains the shards' ids; the other keys keep theirs
        final(mapping).shard_key_to_shard_ids@.dom() == old(mapping).shard_key_to_shard_ids@.dom().insert(*shard_key),
        final(mapping).shard_key_to_shard_ids@[*shard_key]@ == listed_under(old(mapping).shard_key_to_shard_ids@, *shard_key)
            .union(shards@.map_values(|x: (ShardId, Vec<PeerId>, ReplicaState)| x.0).to_set()),
        forall|k: ShardKey| k != *shard_key && #[trigger] old(mapping).shard_key_to_shard_ids@.contains_key(k)
            ==> final(mapping).shard_key_to_shard_ids@[k] == old(mapping).shard_key_to_shard_ids@[k],
{
    broadcast use {vstd::std_specs::hash::group_hash_axioms, axiom_qdrant_keys, crate::ports::hash_wf::group_tables_wf};
    proof { lemma_qdrant_keys(); }
    let ghost ids = shards@.map_values(|x: (ShardId, Vec<PeerId>, ReplicaState)| x.0);
    let ghost under = listed_under(mapping.shard_key_to_shard_ids@, *shard_key);
    let shard_ids = mapping
        .shard_key_to_shard_ids
        .entry(shard_key.clone())
        .or_insert(HashSet::new());
    let mut i: usize = 0;
    while i < shards.len()
        invariant
            0 <= i <= shards.len(),
            ids == shards@.map_values(|x: (ShardId, Vec<PeerId>, ReplicaState)| x.0),
            shard_ids@ == under.union(ids.take(i as int).to_set()),
        decreases shards.len() - i,
    {
        broadcast use {vstd::std_specs::hash::group_hash_axioms, crate::ports::hash_wf::group_tables_wf};
        let (shard_id, _, _) = &shards[i];
        shard_ids.insert(*shard_id);
        proof {
            assert(ids.take(i as int + 1) == ids.take(i as int).push(ids[i as int]));
            ids.take(i as int).lemma_push_to_set_commute(ids[i as int]);
            assert(shard_ids@ =~= under.union(ids.take(i as int + 1).to_set()));
        }
        i += 1;
    }
    proof { assert(ids.take(ids.len() as int) == ids); }
}

/// `for shard_id in shard_ids { state.shards.remove(&shard_id); }` (apply.rs, `RemoveShardKey`).
#[verifier::deprecated_postcondition_mut_ref_style(false)]
pub fn remove_shards(shards: &mut AHashMap<ShardId, ShardInfo>, shard_ids: &HashSet<ShardId>)
    ensures final(shards)@ == old(shards)@.remove_keys(shard_ids@), // [QD19] the listed shards gone
{
    broadcast use {vstd::std_specs::hash::group_hash_axioms, axiom_qdrant_keys, crate::ports::hash_wf::group_tables_wf};
    let ghost s0 = shards@;
    let iter = shard_ids.iter();
    let ghost all = iter.remaining();
    let ghost u = all.unref();
    let ghost mut n = 0int;
    proof {
        assert(u.take(0).to_set() =~= Set::<ShardId>::empty());
        assert(shards@ =~= s0.remove_keys(u.take(0).to_set()));
    }
    for shard_id in it: iter
        invariant
            it.seq() == all, n == it.index(), u == all.unref(), u.to_set() == shard_ids@,
            shards@ == s0.remove_keys(u.take(n).to_set()),
    {
        broadcast use {vstd::std_specs::hash::group_hash_axioms, axiom_qdrant_keys, crate::ports::hash_wf::group_tables_wf};
        shards.remove(shard_id);
        proof {
            assert(u[n] == *all[n]);
            assert(u.take(n + 1) =~= u.take(n).push(u[n]));
            u.take(n).lemma_push_to_set_commute(u[n]);
            assert(shards@ =~= s0.remove_keys(u.take(n + 1).to_set()));
            n = n + 1;
        }
    }
    proof { assert(u.take(u.len() as int) =~= u); }
}

/// `state.transfers.iter().find(|transfer| key.check(transfer)).cloned()` (apply.rs, `SetTransferMethod`).
pub fn find_transfer(transfers: &HashSet<ShardTransfer>, key: ShardTransferKey) -> Option<ShardTransfer> {
    broadcast use {vstd::std_specs::hash::group_hash_axioms, axiom_qdrant_keys, crate::ports::hash_wf::group_tables_wf};
    proof { lemma_qdrant_keys(); }
    for transfer in transfers.iter() {
        if key.check(transfer) {
            return Some(transfer.clone());
        }
    }
    None
}

/// `state.transfers.retain(|transfer| !key.check(transfer))` (apply.rs, `UnregisterTransfer`).
#[verifier::deprecated_postcondition_mut_ref_style(false)]
pub fn retain_other_transfers(transfers: &mut HashSet<ShardTransfer>, key: ShardTransferKey)
    ensures final(transfers)@ == old(transfers)@.filter(|t: ShardTransfer| spec_key(t) != key), // std `retain`
{
    broadcast use {vstd::std_specs::hash::group_hash_axioms, axiom_qdrant_keys, crate::ports::hash_wf::group_tables_wf};
    let mut dropped: Vec<ShardTransfer> = Vec::new();
    let iter = transfers.iter();
    let ghost all = iter.remaining();
    let ghost mut n = 0int;
    proof { lemma_set_items(all, transfers@); }
    for transfer in it: iter
        invariant
            it.seq() == all, n == it.index(), set_items(all, transfers@),
            forall|i: int| 0 <= i < dropped.len() ==> spec_key(#[trigger] dropped@[i]) == key,
            forall|j: int| 0 <= j < n && spec_key(*#[trigger] all[j]) == key ==> dropped@.contains(*all[j]),
    {
        let ghost d0 = dropped@;
        if key.check(transfer) {
            dropped.push(transfer.clone());
            proof {
                assert forall|j: int| 0 <= j < n + 1 && spec_key(*#[trigger] all[j]) == key implies dropped@.contains(*all[j]) by {
                    if j < n {
                        let i = choose|i: int| 0 <= i < d0.len() && d0[i] == *all[j];
                        assert(dropped@[i] == d0[i]);
                    } else {
                        assert(dropped@[d0.len() as int] == *all[j]);
                    }
                }
            }
        }
        proof { n = n + 1; }
    }
    let ghost s0 = transfers@;
    let mut i: usize = 0;
    while i < dropped.len()
        invariant
            0 <= i <= dropped.len(),
            forall|t: ShardTransfer| #[trigger] transfers@.contains(t) <==> s0.contains(t) && !dropped@.take(i as int).contains(t),
        decreases dropped.len() - i,
    {
        let ghost before = transfers@;
        proof { lemma_qdrant_keys(); }
        broadcast use {vstd::std_specs::hash::group_hash_axioms, crate::ports::hash_wf::group_tables_wf};
        transfers.remove(&dropped[i]);
        proof {
            let d1 = dropped@.take(i as int);
            let d2 = dropped@.take(i as int + 1);
            assert(d2 == d1.push(dropped@[i as int]));
            assert(transfers@ == before.remove(dropped@[i as int]));
            assert forall|t: ShardTransfer| #[trigger] transfers@.contains(t) <==> s0.contains(t) && !d2.contains(t) by {
                if d1.contains(t) {
                    let k = choose|k: int| 0 <= k < d1.len() && d1[k] == t;
                    assert(d2[k] == t);
                }
                if d2.contains(t) {
                    let k = choose|k: int| 0 <= k < d2.len() && d2[k] == t;
                    if k < i { assert(d1[k] == t); }
                }
                if t == dropped@[i as int] { assert(d2[i as int] == t); }
            }
        }
        i += 1;
    }
    proof {
        assert(dropped@.take(dropped.len() as int) == dropped@);
        assert forall|t: ShardTransfer| #![trigger transfers@.contains(t)] #![trigger s0.contains(t)]
            transfers@.contains(t) <==> s0.contains(t) && spec_key(t) != key by {
            if s0.contains(t) && spec_key(t) == key {
                let j = choose|j: int| 0 <= j < all.len() && *#[trigger] all[j] == t;
            }
            if dropped@.contains(t) {
                let k = choose|k: int| 0 <= k < dropped@.len() && dropped@[k] == t;
            }
        }
        assert(transfers@ =~= s0.filter(|t: ShardTransfer| spec_key(t) != key));
    }
}

/// `for alias in remove { self.aliases.remove(alias); } for (alias, collection) in set { self.aliases.insert(..) }`.
#[verifier::deprecated_postcondition_mut_ref_style(false)]
pub fn update_aliases(aliases: &mut AliasMapping, remove: &BTreeSet<String>, set: &BTreeMap<String, CollectionId>)
    ensures final(aliases).0@ == spec_update_aliases(old(aliases).0@, *remove, *set), // [QD5a] a function of its inputs
{
    broadcast use {vstd::std_specs::hash::group_hash_axioms, axiom_qdrant_keys, crate::ports::hash_wf::group_tables_wf, group_string_keys,
        vstd::std_specs::btree::group_btree_axioms, axiom_string_ord};
    let ghost a0 = aliases.0@;
    let iter = remove.iter();
    let ghost all = iter.remaining();
    let ghost mut n = 0int;
    proof { lemma_set_items(all, remove@); }
    for alias in it: iter
        invariant
            it.seq() == all, n == it.index(), set_items(all, remove@),
            aliases.0@ == a0.remove_keys(all.take(n).unref().to_set()),
    {
        broadcast use {group_string_keys};
        aliases.remove(alias);
        proof {
            let d0 = all.take(n).unref();
            let d1 = all.take(n + 1).unref();
            assert(d1 == d0.push(*alias));
            d0.lemma_push_to_set_commute(*alias);
            assert(str_key(alias@) == *alias);
            assert(aliases.0@ =~= a0.remove_keys(d1.to_set()));
            n = n + 1;
        }
    }
    proof {
        assert(all.take(all.len() as int) == all);
        assert(all.unref().to_set() =~= remove@) by {
            assert forall|x: String| #![trigger all.unref().to_set().contains(x)] #![trigger remove@.contains(x)]
                all.unref().to_set().contains(x) <==> remove@.contains(x) by {
                if all.unref().contains(x) { let j = choose|j: int| 0 <= j < all.unref().len() && all.unref()[j] == x; assert(*all[j] == x); }
                if remove@.contains(x) { let j = choose|j: int| 0 <= j < all.len() && *#[trigger] all[j] == x; assert(all.unref()[j] == x); }
            }
        }
    }
    let ghost a1 = aliases.0@;
    let iter2 = set.iter();
    let ghost ents = iter2.remaining();
    let ghost mut m = 0int;
    proof { lemma_map_items(ents, set@); }
    for (alias, collection) in it2: iter2
        invariant
            it2.seq() == ents, m == it2.index(), map_items(ents, set@), 0 <= m <= ents.len(),
            forall|k: String| #![trigger aliases.0@.contains_key(k)] aliases.0@.contains_key(k)
                <==> a1.contains_key(k) || (exists|j: int| 0 <= j < m && *(#[trigger] ents[j]).0 == k),
            forall|k: String| #![trigger aliases.0@[k]] aliases.0@.contains_key(k) ==> aliases.0@[k] ==
                if exists|j: int| 0 <= j < m && *(#[trigger] ents[j]).0 == k { set@[k] } else { a1[k] },
    {
        let ghost b0 = aliases.0@;
        aliases.insert(alias.clone(), collection.clone());
        proof {
            assert(aliases.0@ == b0.insert(*alias, *collection));
            assert forall|k: String| #![trigger aliases.0@.contains_key(k)] aliases.0@.contains_key(k)
                <==> a1.contains_key(k) || (exists|j: int| 0 <= j < m + 1 && *(#[trigger] ents[j]).0 == k) by {
                if exists|j: int| 0 <= j < m + 1 && *(#[trigger] ents[j]).0 == k {
                    let j = choose|j: int| 0 <= j < m + 1 && *(#[trigger] ents[j]).0 == k;
                    if j < m { assert(b0.contains_key(k)); }
                }
                if b0.contains_key(k) && !a1.contains_key(k) {
                    let j = choose|j: int| 0 <= j < m && *(#[trigger] ents[j]).0 == k;
                }
                if k == *alias { assert(*ents[m].0 == k); }
            }
            assert forall|k: String| #![trigger aliases.0@[k]] aliases.0@.contains_key(k) implies aliases.0@[k] ==
                if exists|j: int| 0 <= j < m + 1 && *(#[trigger] ents[j]).0 == k { set@[k] } else { a1[k] } by {
                if k == *alias {
                    assert(*ents[m].0 == k);
                } else {
                    if exists|j: int| 0 <= j < m + 1 && *(#[trigger] ents[j]).0 == k {
                        let j = choose|j: int| 0 <= j < m + 1 && *(#[trigger] ents[j]).0 == k;
                        assert(j < m);
                    }
                    if exists|j: int| 0 <= j < m && *(#[trigger] ents[j]).0 == k {
                        let j = choose|j: int| 0 <= j < m && *(#[trigger] ents[j]).0 == k;
                    }
                }
            }
            m = m + 1;
        }
    }
    proof {
        let goal = spec_update_aliases(a0, *remove, *set);
        assert forall|k: String| #![trigger aliases.0@.contains_key(k)] #![trigger goal.contains_key(k)]
            aliases.0@.contains_key(k) == goal.contains_key(k) by {
            if set@.contains_key(k) { let j = choose|j: int| 0 <= j < ents.len() && *(#[trigger] ents[j]).0 == k; }
            if exists|j: int| 0 <= j < m && *(#[trigger] ents[j]).0 == k { let j = choose|j: int| 0 <= j < m && *(#[trigger] ents[j]).0 == k; }
        }
        assert forall|k: String| #![trigger aliases.0@[k]] #![trigger goal[k]] aliases.0@.contains_key(k) implies aliases.0@[k] == goal[k] by {
            if set@.contains_key(k) { let j = choose|j: int| 0 <= j < ents.len() && *(#[trigger] ents[j]).0 == k; }
            if exists|j: int| 0 <= j < m && *(#[trigger] ents[j]).0 == k { let j = choose|j: int| 0 <= j < m && *(#[trigger] ents[j]).0 == k; }
        }
        assert(aliases.0@ =~= goal);
    }
}

/// `state.transfers.iter().find(|transfer| transfer.key() == key)` (plan.rs, `transfer_by_key`).
pub fn transfer_set_find(transfers: &HashSet<ShardTransfer>, key: ShardTransferKey) -> (r: Option<&ShardTransfer>)
    ensures // [QD3-3] std `find`
        r is Some ==> transfers@.contains(*r.unwrap()) && spec_key(*r.unwrap()) == key,
        r is None ==> forall|t: ShardTransfer| #[trigger] transfers@.contains(t) ==> spec_key(t) != key,
{
    broadcast use {vstd::std_specs::hash::group_hash_axioms, axiom_qdrant_keys, crate::ports::hash_wf::group_tables_wf};
    let iter = transfers.iter();
    let ghost all = iter.remaining();
    let ghost mut n = 0int;
    proof { lemma_set_items(all, transfers@); }
    for transfer in it: iter
        invariant
            it.seq() == all, n == it.index(), set_items(all, transfers@),
            forall|j: int| 0 <= j < n ==> spec_key(*#[trigger] all[j]) != key,
    {
        if transfer.key() == key {
            return Some(transfer);
        }
        proof { n = n + 1; }
    }
    None
}

/// `replicas.iter().filter_map(|(&peer_id, &state)| state.is_active().then_some(peer_id)).collect()` (plan.rs,
/// `is_last_source_of_truth`).
pub fn active_replica_peers(replicas: &HashMap<PeerId, ReplicaState>) -> (r: Vec<PeerId>)
    ensures // [QD4-2] std `iter`, `filter_map`, `collect`: each active replica's peer, once
        r@.no_duplicates(),
        forall|p: PeerId| #[trigger] r@.contains(p) <==> replicas@.contains_key(p)
            && (replicas@[p] is Active || replicas@[p] is ReshardingScaleDown),
{
    broadcast use {vstd::std_specs::hash::group_hash_axioms, axiom_qdrant_keys, crate::ports::hash_wf::group_tables_wf};
    let mut r: Vec<PeerId> = Vec::new();
    let iter = replicas.iter();
    let ghost all = iter.remaining();
    let ghost mut n = 0int;
    for (peer_id, state) in it: iter
        invariant
            it.seq() == all, n == it.index(),
            all.no_duplicates(),
            forall|j: int| #![trigger all[j]] 0 <= j < all.len() ==> replicas@.contains_key(*all[j].0) && replicas@[*all[j].0] == *all[j].1,
            forall|k: PeerId| #[trigger] replicas@.contains_key(k) ==> all.contains((&k, &replicas@[k])),
            r@.no_duplicates(),
            forall|p: PeerId| #[trigger] r@.contains(p) <==> (exists|j: int| 0 <= j < n && *(#[trigger] all[j]).0 == p
                && (*all[j].1 is Active || *all[j].1 is ReshardingScaleDown)),
    {
        let ghost r0 = r@;
        if state.is_active() {
            r.push(*peer_id);
            proof {
                if r0.contains(*peer_id) {
                    let j = choose|j: int| 0 <= j < n && *(#[trigger] all[j]).0 == *peer_id;
                    assert(all[j] == all[n]);
                }
                assert(r@ == r0.push(*peer_id));
                assert forall|p: PeerId| #[trigger] r@.contains(p) <==> (exists|j: int| 0 <= j < n + 1 && *(#[trigger] all[j]).0 == p
                    && (*all[j].1 is Active || *all[j].1 is ReshardingScaleDown)) by {
                    if r@.contains(p) {
                        if r0.contains(p) {
                            let j = choose|j: int| 0 <= j < n && *(#[trigger] all[j]).0 == p && (*all[j].1 is Active || *all[j].1 is ReshardingScaleDown);
                        } else {
                            assert(*all[n].0 == p);
                        }
                    }
                    if exists|j: int| 0 <= j < n + 1 && *(#[trigger] all[j]).0 == p && (*all[j].1 is Active || *all[j].1 is ReshardingScaleDown) {
                        let j = choose|j: int| 0 <= j < n + 1 && *(#[trigger] all[j]).0 == p && (*all[j].1 is Active || *all[j].1 is ReshardingScaleDown);
                        if j < n { assert(r0.contains(p)); let i = choose|i: int| 0 <= i < r0.len() && r0[i] == p; assert(r@[i] == p); }
                        else { assert(r@[r0.len() as int] == p); }
                    }
                }
            }
        }
        proof { n = n + 1; }
    }
    proof {
        assert forall|p: PeerId| #[trigger] r@.contains(p) <==> replicas@.contains_key(p)
            && (replicas@[p] is Active || replicas@[p] is ReshardingScaleDown) by {
            if replicas@.contains_key(p) {
                assert(all.contains((&p, &replicas@[p])));
                let j = choose|j: int| 0 <= j < all.len() && all[j] == (&p, &replicas@[p]);
                assert(*all[j].0 == p);
            }
        }
    }
    r
}

pub fn transfers_of_replica(
    transfers: &HashSet<ShardTransfer>,
    peer_id: PeerId,
    shard_id: ShardId,
    fixed_cancellation: bool,
) -> (r: Vec<ShardTransferKey>)
    ensures // [QD3-3] std `filter`, `map`, `collect`: the keys of exactly the matching transfers
        forall|i: int| #![trigger r@[i]] 0 <= i < r.len() ==> replica_key(transfers@, r@[i], peer_id, shard_id, fixed_cancellation),
        forall|t: ShardTransfer| #[trigger] transfers@.contains(t) && replica_filter(t, peer_id, shard_id, fixed_cancellation)
            ==> r@.contains(spec_key(t)),
        // [QD4-2] each matching transfer once: when no two matching registered transfers share a name, no key repeats
        // ([QD12-5d] stated of the matching ones: moves may share a name)
        (forall|t1: ShardTransfer, t2: ShardTransfer| #![trigger transfers@.contains(t1), transfers@.contains(t2)]
            transfers@.contains(t1) && transfers@.contains(t2)
                && replica_filter(t1, peer_id, shard_id, fixed_cancellation) && replica_filter(t2, peer_id, shard_id, fixed_cancellation)
                && spec_key(t1) == spec_key(t2) ==> t1 == t2)
            ==> r@.no_duplicates(),
{
    broadcast use {vstd::std_specs::hash::group_hash_axioms, axiom_qdrant_keys, crate::ports::hash_wf::group_tables_wf};
    let mut r: Vec<ShardTransferKey> = Vec::new();
    let iter = transfers.iter();
    let ghost all = iter.remaining();
    let ghost mut n = 0int;
    let ghost once = forall|t1: ShardTransfer, t2: ShardTransfer| #![trigger transfers@.contains(t1), transfers@.contains(t2)]
            transfers@.contains(t1) && transfers@.contains(t2)
                && replica_filter(t1, peer_id, shard_id, fixed_cancellation) && replica_filter(t2, peer_id, shard_id, fixed_cancellation)
                && spec_key(t1) == spec_key(t2) ==> t1 == t2;
    proof { lemma_set_items(all, transfers@); }
    for transfer in it: iter
        invariant
            it.seq() == all, n == it.index(), set_items(all, transfers@),
            forall|i: int| #![trigger r@[i]] 0 <= i < r.len() ==> exists|j: int| 0 <= j < n && spec_key(*#[trigger] all[j]) == r@[i]
                && replica_filter(*all[j], peer_id, shard_id, fixed_cancellation),
            forall|j: int| 0 <= j < n && replica_filter(*#[trigger] all[j], peer_id, shard_id, fixed_cancellation)
                ==> r@.contains(spec_key(*all[j])),
            once == (forall|t1: ShardTransfer, t2: ShardTransfer| #![trigger transfers@.contains(t1), transfers@.contains(t2)]
                transfers@.contains(t1) && transfers@.contains(t2)
                    && replica_filter(t1, peer_id, shard_id, fixed_cancellation) && replica_filter(t2, peer_id, shard_id, fixed_cancellation)
                    && spec_key(t1) == spec_key(t2) ==> t1 == t2),
            once ==> r@.no_duplicates(),
    {
        let ghost r0 = r@;
        let keep = if fixed_cancellation {
            transfer.is_source_or_target(peer_id, shard_id)
        } else {
            transfer.shard_id == shard_id
                && (transfer.from == peer_id || transfer.to == peer_id)
        };
        if keep {
            r.push(transfer.key());
            proof {
                assert(r@.last() == spec_key(*all[n]));
                assert forall|i: int| #![trigger r@[i]] 0 <= i < r.len() implies exists|j: int| 0 <= j < n + 1 && spec_key(*#[trigger] all[j]) == r@[i]
                    && replica_filter(*all[j], peer_id, shard_id, fixed_cancellation) by {
                    if i < r0.len() { assert(r@[i] == r0[i]); } else { assert(r@[i] == spec_key(*all[n])); }
                }
                assert forall|j: int| 0 <= j < n + 1 && replica_filter(*#[trigger] all[j], peer_id, shard_id, fixed_cancellation)
                    implies r@.contains(spec_key(*all[j])) by {
                    if j < n {
                        let i = choose|i: int| 0 <= i < r0.len() && r0[i] == spec_key(*all[j]);
                        assert(r@[i] == r0[i]);
                    } else {
                        assert(r@[r0.len() as int] == spec_key(*all[j]));
                    }
                }
                if once {
                    if r0.contains(spec_key(*all[n])) {
                        let i = choose|i: int| 0 <= i < r0.len() && r0[i] == spec_key(*all[n]);
                        let j = choose|j: int| 0 <= j < n && spec_key(*#[trigger] all[j]) == r0[i]
                            && replica_filter(*all[j], peer_id, shard_id, fixed_cancellation);
                        assert(transfers@.contains(*all[j]) && transfers@.contains(*all[n]));
                        assert(false);
                    }
                    assert(r@ == r0.push(spec_key(*all[n])));
                }
            }
        }
        proof { n = n + 1; }
    }
    proof {
        assert forall|i: int| #![trigger r@[i]] 0 <= i < r.len() implies replica_key(transfers@, r@[i], peer_id, shard_id, fixed_cancellation) by {
            let j = choose|j: int| 0 <= j < n && spec_key(*#[trigger] all[j]) == r@[i]
                && replica_filter(*all[j], peer_id, shard_id, fixed_cancellation);
            assert(transfers@.contains(*all[j]));
        }
    }
    r
}

/// plan.rs, `plan_replica_changes`: the transfers a removed replica takes part in, verbatim. (Unlike
/// `transfers_of_replica`, the pre-fix branch matches the peer in any shard.)
pub fn transfers_of_removed_replica(
    transfers: &HashSet<ShardTransfer>,
    peer_id: PeerId,
    shard_id: ShardId,
    fixed_cancellation: bool,
) -> (r: Vec<ShardTransferKey>)
    ensures // [QD3-3] std `filter`, `map`, `collect`: the keys of exactly the matching transfers
        forall|i: int| #![trigger r@[i]] 0 <= i < r.len()
            ==> removed_replica_key(transfers@, r@[i], peer_id, shard_id, fixed_cancellation),
        forall|t: ShardTransfer| #[trigger] transfers@.contains(t)
            && removed_replica_filter(t, peer_id, shard_id, fixed_cancellation) ==> r@.contains(spec_key(t)),
{
    broadcast use {vstd::std_specs::hash::group_hash_axioms, axiom_qdrant_keys, crate::ports::hash_wf::group_tables_wf};
    let mut r: Vec<ShardTransferKey> = Vec::new();
    let iter = transfers.iter();
    let ghost all = iter.remaining();
    let ghost mut n = 0int;
    proof { lemma_qdrant_keys(); lemma_set_items(all, transfers@); }
    for transfer in it: iter
        invariant
            it.seq() == all, n == it.index(), set_items(all, transfers@),
            forall|i: int| #![trigger r@[i]] 0 <= i < r.len() ==> exists|j: int| 0 <= j < n && spec_key(*#[trigger] all[j]) == r@[i]
                && removed_replica_filter(*all[j], peer_id, shard_id, fixed_cancellation),
            forall|j: int| 0 <= j < n && removed_replica_filter(*#[trigger] all[j], peer_id, shard_id, fixed_cancellation)
                ==> r@.contains(spec_key(*all[j])),
    {
        let ghost r0 = r@;
        let keep = if fixed_cancellation {
            transfer.is_source_or_target(peer_id, shard_id)
        } else {
            transfer.from == peer_id || transfer.to == peer_id
        };
        if keep {
            r.push(transfer.key());
            proof {
                assert(r@.last() == spec_key(*all[n]));
                assert forall|i: int| #![trigger r@[i]] 0 <= i < r.len() implies exists|j: int| 0 <= j < n + 1 && spec_key(*#[trigger] all[j]) == r@[i]
                    && removed_replica_filter(*all[j], peer_id, shard_id, fixed_cancellation) by {
                    if i < r0.len() { assert(r@[i] == r0[i]); } else { assert(r@[i] == spec_key(*all[n])); }
                }
                assert forall|j: int| 0 <= j < n + 1 && removed_replica_filter(*#[trigger] all[j], peer_id, shard_id, fixed_cancellation)
                    implies r@.contains(spec_key(*all[j])) by {
                    if j < n {
                        let i = choose|i: int| 0 <= i < r0.len() && r0[i] == spec_key(*all[j]);
                        assert(r@[i] == r0[i]);
                    } else {
                        assert(r@[r0.len() as int] == spec_key(*all[j]));
                    }
                }
            }
        }
        proof { n = n + 1; }
    }
    proof {
        assert forall|i: int| #![trigger r@[i]] 0 <= i < r.len() implies removed_replica_key(transfers@, r@[i], peer_id, shard_id, fixed_cancellation) by {
            let j = choose|j: int| 0 <= j < n && spec_key(*#[trigger] all[j]) == r@[i]
                && removed_replica_filter(*all[j], peer_id, shard_id, fixed_cancellation);
            assert(transfers@.contains(*all[j]));
        }
    }
    r
}

/// plan.rs, `plan_create_collection`: every listed replica `Initializing`, verbatim.
pub fn initializing_shards(distribution: Vec<(ShardId, Vec<PeerId>)>) -> (r: AHashMap<ShardId, ShardInfo>)
    ensures // [QD3-3] std `map`, `collect` into maps
        r@.dom() == dist_view(distribution@).dom(),
        forall|sh: ShardId| #[trigger] r@.contains_key(sh) ==> r@[sh].replicas@.dom() == dist_view(distribution@)[sh],
        forall|sh: ShardId, p: PeerId| #![trigger r@[sh].replicas@[p]]
            r@.contains_key(sh) && r@[sh].replicas@.contains_key(p) ==> r@[sh].replicas@[p] == ReplicaState::Initializing,
{
    broadcast use {vstd::std_specs::hash::group_hash_axioms, crate::ports::hash_wf::group_tables_wf};
    let mut r: AHashMap<ShardId, ShardInfo> = AHashMap::new();
    let ghost d = distribution@;
    let ghost mut n = 0int;
    for (shard_id, peers) in it: distribution
        invariant
            it.seq() == d, n == it.index(), 0 <= n <= d.len(),
            r@.dom() == dist_view(d.take(n)).dom(),
            forall|sh: ShardId| #[trigger] r@.contains_key(sh) ==> r@[sh].replicas@.dom() == dist_view(d.take(n))[sh],
            forall|sh: ShardId, p: PeerId| #![trigger r@[sh].replicas@[p]]
                r@.contains_key(sh) && r@[sh].replicas@.contains_key(p) ==> r@[sh].replicas@[p] == ReplicaState::Initializing,
    {
        broadcast use {vstd::std_specs::hash::group_hash_axioms, crate::ports::hash_wf::group_tables_wf};
        let mut replicas: HashMap<PeerId, ReplicaState> = HashMap::new();
        let ghost ps = peers@;
        let ghost mut m = 0int;
        for peer_id in it2: peers
            invariant
                it2.seq() == ps, m == it2.index(), 0 <= m <= ps.len(),
                replicas@.dom() == ps.take(m).to_set(),
                forall|p: PeerId| #[trigger] replicas@.contains_key(p) ==> replicas@[p] == ReplicaState::Initializing,
        {
            broadcast use {vstd::std_specs::hash::group_hash_axioms, crate::ports::hash_wf::group_tables_wf};
            replicas.insert(peer_id, ReplicaState::Initializing);
            proof {
                assert(ps.take(m + 1) == ps.take(m).push(peer_id));
                ps.take(m).lemma_push_to_set_commute(peer_id);
                m = m + 1;
            }
        }
        proof { assert(ps.take(ps.len() as int) == ps); }
        let ghost r0 = r@;
        r.insert(shard_id, ShardInfo { replicas });
        proof {
            assert(d.take(n + 1).drop_last() == d.take(n));
            assert(d.take(n + 1).last() == d[n]);
            assert(r@.dom() =~= dist_view(d.take(n + 1)).dom());
            n = n + 1;
        }
    }
    proof { assert(d.take(d.len() as int) == d); }
    r
}

/// plan.rs, `plan_delete_collection`: `self.aliases.collection_aliases(collection).collect()`.
pub fn aliases_of(aliases: &AliasMapping, collection: &str) -> (r: BTreeSet<String>)
    ensures r@ == spec_aliases_of(aliases.0@, collection@), // [QD5c-3]
{
    broadcast use {vstd::std_specs::hash::group_hash_axioms, axiom_qdrant_keys, crate::ports::hash_wf::group_tables_wf, group_string_keys,
        vstd::std_specs::btree::group_btree_axioms, axiom_string_ord};
    proof { lemma_qdrant_keys(); }
    let mut r: BTreeSet<String> = BTreeSet::new();
    let iter = aliases.0.iter();
    let ghost all = iter.remaining();
    let ghost mut n = 0int;
    proof { lemma_map_items(all, aliases.0@); }
    for (alias, target) in it: iter
        invariant
            it.seq() == all, n == it.index(), map_items(all, aliases.0@),
            forall|a: String| #[trigger] r@.contains(a) <==> (exists|j: int| 0 <= j < n && *(#[trigger] all[j]).0 == a
                && (*all[j].1)@ == collection@),
    {
        broadcast use {vstd::std_specs::btree::group_btree_axioms, axiom_string_ord, crate::ports::hash_wf::group_tables_wf};
        let ghost r0 = r@;
        proof { lemma_string_ord(); }
        if target.as_str() == collection {
            r.insert(alias.clone());
            proof {
                assert(r@ == r0.insert(*alias));
                assert forall|a: String| #[trigger] r@.contains(a) <==> (exists|j: int| 0 <= j < n + 1 && *(#[trigger] all[j]).0 == a
                    && (*all[j].1)@ == collection@) by {
                    if r0.contains(a) { let j = choose|j: int| 0 <= j < n && *(#[trigger] all[j]).0 == a && (*all[j].1)@ == collection@; }
                    if a == *alias { assert(*all[n].0 == a); }
                    if exists|j: int| 0 <= j < n + 1 && *(#[trigger] all[j]).0 == a && (*all[j].1)@ == collection@ {
                        let j = choose|j: int| 0 <= j < n + 1 && *(#[trigger] all[j]).0 == a && (*all[j].1)@ == collection@;
                        if j < n { assert(r0.contains(a)); }
                    }
                }
            }
        }
        proof { n = n + 1; }
    }
    proof {
        let goal = spec_aliases_of(aliases.0@, collection@);
        assert forall|a: String| #![trigger r@.contains(a)] #![trigger goal.contains(a)] r@.contains(a) <==> goal.contains(a) by {
            if r@.contains(a) { let j = choose|j: int| 0 <= j < n && *(#[trigger] all[j]).0 == a && (*all[j].1)@ == collection@; }
            if goal.contains(a) { let j = choose|j: int| 0 <= j < all.len() && *(#[trigger] all[j]).0 == a; }
        }
        assert(r@ =~= goal);
    }
    r
}

/// plan.rs, `validate_transfer`: another transfer of the shard sharing a peer, verbatim.
pub fn conflicting_transfer<'a>(transfers: &'a HashSet<ShardTransfer>, transfer: &ShardTransfer) -> (r: Option<&'a ShardTransfer>)
    ensures // [QD3-3] std `filter`, `find`
        r is None ==> forall|e: ShardTransfer| #[trigger] transfers@.contains(e) ==> !conflicts(e, *transfer),
        r is Some ==> transfers@.contains(*r.unwrap()) && conflicts(*r.unwrap(), *transfer), // [QD4-2]
{
    broadcast use {vstd::std_specs::hash::group_hash_axioms, axiom_qdrant_keys, crate::ports::hash_wf::group_tables_wf};
    let iter = transfers.iter();
    let ghost all = iter.remaining();
    let ghost mut n = 0int;
    proof { lemma_set_items(all, transfers@); }
    for existing in it: iter
        invariant
            it.seq() == all, n == it.index(), set_items(all, transfers@),
            forall|j: int| 0 <= j < n ==> !conflicts(*#[trigger] all[j], *transfer),
    {
        if existing.key() != transfer.key() && existing.shard_id == transfer.shard_id {
            if existing.from == transfer.from
                || existing.to == transfer.from
                || existing.from == transfer.to
                || existing.to == transfer.to
            {
                return Some(existing);
            }
        }
        proof { n = n + 1; }
    }
    None
}

/// plan.rs, `validate_transfer`: the shard key a shard belongs to, verbatim.
pub fn shard_key_of(mapping: &ShardKeyMapping, shard_id: ShardId) -> (r: Option<&ShardKey>)
    ensures // [QD13-1] std `find`: a key whose list holds the shard, or none when no list does
        r is Some ==> mapping.shard_key_to_shard_ids@.contains_key(*r.unwrap())
            && mapping.shard_key_to_shard_ids@[*r.unwrap()]@.contains(shard_id),
        r is None ==> forall|k: ShardKey| #![trigger mapping.shard_key_to_shard_ids@[k]]
            mapping.shard_key_to_shard_ids@.contains_key(k) ==> !mapping.shard_key_to_shard_ids@[k]@.contains(shard_id),
{
    broadcast use {vstd::std_specs::hash::group_hash_axioms, axiom_qdrant_keys, crate::ports::hash_wf::group_tables_wf};
    let iter = mapping.shard_key_to_shard_ids.iter();
    let ghost all = iter.remaining();
    let ghost mut n = 0int;
    proof { lemma_qdrant_keys(); lemma_map_items(all, mapping.shard_key_to_shard_ids@); }
    for (key, shard_ids) in it: iter
        invariant
            it.seq() == all, n == it.index(), map_items(all, mapping.shard_key_to_shard_ids@),
            forall|j: int| 0 <= j < n ==> !(*(#[trigger] all[j]).1)@.contains(shard_id),
    {
        broadcast use {vstd::std_specs::hash::group_hash_axioms, crate::ports::hash_wf::group_tables_wf};
        if shard_ids.contains(&shard_id) {
            return Some(key);
        }
        proof { n = n + 1; }
    }
    proof {
        let km = mapping.shard_key_to_shard_ids@;
        assert forall|k: ShardKey| #![trigger km[k]] km.contains_key(k) implies !km[k]@.contains(shard_id) by {
            let j = choose|j: int| 0 <= j < all.len() && *(#[trigger] all[j]).0 == k;
        }
    }
    None
}

/// `transfers.sort_by_key(|&key| transfer_sort_key(key))`.
#[verifier::deprecated_postcondition_mut_ref_style(false)]
pub fn sort_transfer_keys(transfers: &mut Vec<ShardTransferKey>)
    ensures // [QD3-3] std `sort_by_key` permutes: the same keys
        final(transfers)@.len() == old(transfers)@.len(),
        forall|k: ShardTransferKey| #![trigger final(transfers)@.contains(k)] #![trigger old(transfers)@.contains(k)]
            final(transfers)@.contains(k) <==> old(transfers)@.contains(k),
{
    broadcast use vstd::laws_cmp::group_laws_cmp;
    let ghost s0 = transfers@;
    transfers.sort_by_key(|key: &ShardTransferKey| -> (k: (ShardId, Option<ShardId>, PeerId, PeerId))
        ensures k == (key.shard_id, key.to_shard_id, key.from, key.to)
        { (key.shard_id, key.to_shard_id, key.from, key.to) });
    proof {
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        assert forall|k: ShardTransferKey| #![trigger transfers@.contains(k)] #![trigger s0.contains(k)]
            transfers@.contains(k) <==> s0.contains(k) by {
            assert(transfers@.to_multiset().count(k) == s0.to_multiset().count(k));
        }
    }
}

// ---- [QD19] the chains of the shard-key and peer plans (plan.rs)

/// [QD19] Some shard key lists the shard.
pub open spec fn listed_id(km: Map<ShardKey, HashSet<ShardId>>, sh: ShardId) -> bool {
    exists|k: ShardKey| #![trigger km[k]] km.contains_key(k) && km[k]@.contains(sh)
}

/// [QD19] `m` is the largest listed shard id.
pub open spec fn is_max_id(km: Map<ShardKey, HashSet<ShardId>>, m: ShardId) -> bool {
    listed_id(km, m) && forall|sh: ShardId| listed_id(km, sh) ==> sh <= m
}

/// [QD19] `ShardKeyMapping::iter_shard_ids().max()`: the largest listed shard id, if any.
pub open spec fn spec_max_id(km: Map<ShardKey, HashSet<ShardId>>) -> Option<ShardId> {
    if exists|m: ShardId| is_max_id(km, m) { Some(choose|m: ShardId| is_max_id(km, m)) } else { None }
}

/// `placement.iter().flatten().filter(|peer_id| !self.peer_address_by_id.contains_key(peer_id)).collect()` (plan.rs,
/// `plan_create_shard_key`).
pub fn unknown_peers<'a>(placement: &'a Vec<Vec<PeerId>>, peers: &HashMap<PeerId, Uri>) -> (r: Vec<&'a PeerId>)
    ensures // [QD19] none exactly when every placed peer is known
        r@.len() == 0 <==> forall|i: int, j: int| #![trigger placement@[i]@[j]]
            0 <= i < placement@.len() && 0 <= j < placement@[i]@.len() ==> peers@.contains_key(placement@[i]@[j]),
{
    broadcast use {vstd::std_specs::hash::group_hash_axioms, axiom_qdrant_keys, crate::ports::hash_wf::group_tables_wf};
    let mut r: Vec<&'a PeerId> = Vec::new();
    let mut i: usize = 0;
    while i < placement.len()
        invariant
            0 <= i <= placement.len(),
            r@.len() == 0 <==> forall|a: int, b: int| #![trigger placement@[a]@[b]]
                0 <= a < i && 0 <= b < placement@[a]@.len() ==> peers@.contains_key(placement@[a]@[b]),
        decreases placement.len() - i,
    {
        let list = &placement[i];
        let mut j: usize = 0;
        while j < list.len()
            invariant
                0 <= i < placement.len(), 0 <= j <= list.len(), *list == placement@[i as int],
                r@.len() == 0 <==> forall|a: int, b: int| #![trigger placement@[a]@[b]]
                    0 <= a <= i && 0 <= b < placement@[a]@.len() && (a == i ==> b < j) ==> peers@.contains_key(placement@[a]@[b]),
            decreases list.len() - j,
        {
            let peer_id = &list[j];
            broadcast use {vstd::std_specs::hash::group_hash_axioms, axiom_qdrant_keys, crate::ports::hash_wf::group_tables_wf};
            proof { assert(vstd::std_specs::hash::obeys_key_model::<PeerId>()); } // the key type's model, for the lookup
            if !peers.contains_key(peer_id) {
                r.push(peer_id);
                proof { assert(list@[j as int] == placement@[i as int]@[j as int]); assert(!peers@.contains_key(placement@[i as int]@[j as int])); }
            } else {
                proof { assert(peers@.contains_key(placement@[i as int]@[j as int])); }
            }
            j += 1;
        }
        i += 1;
    }
    r
}

/// `collection_state.shards_key_mapping.iter_shard_ids().max()` (plan.rs, `plan_create_shard_key`).
pub fn max_shard_id(mapping: &ShardKeyMapping) -> (r: Option<ShardId>)
    ensures r == spec_max_id(mapping.shard_key_to_shard_ids@), // [QD19] std `max`
{
    broadcast use {vstd::std_specs::hash::group_hash_axioms, axiom_qdrant_keys, crate::ports::hash_wf::group_tables_wf};
    let ghost km = mapping.shard_key_to_shard_ids@;
    let mut r: Option<ShardId> = None;
    let iter = mapping.shard_key_to_shard_ids.iter();
    let ghost all = iter.remaining();
    let ghost mut n = 0int;
    proof { lemma_qdrant_keys(); lemma_map_items(all, km); }
    for (key, shard_ids) in it: iter
        invariant
            it.seq() == all, n == it.index(), map_items(all, km), km == mapping.shard_key_to_shard_ids@,
            r is Some ==> listed_id(km, r.unwrap()),
            forall|j: int, sh: ShardId| #![trigger (*all[j].1)@.contains(sh)] 0 <= j < n && (*all[j].1)@.contains(sh)
                ==> r is Some && sh <= r.unwrap(),
    {
        broadcast use {vstd::std_specs::hash::group_hash_axioms, crate::ports::hash_wf::group_tables_wf};
        let iter2 = shard_ids.iter();
        let ghost all2 = iter2.remaining();
        let ghost mut n2 = 0int;
        proof { lemma_set_items(all2, shard_ids@); }
        for shard_id in it2: iter2
            invariant
                it2.seq() == all2, n2 == it2.index(), set_items(all2, shard_ids@),
                0 <= n < all.len(), *all[n].1 == *shard_ids, map_items(all, km),
                r is Some ==> listed_id(km, r.unwrap()),
                forall|j: int, sh: ShardId| #![trigger (*all[j].1)@.contains(sh)] 0 <= j < n && (*all[j].1)@.contains(sh)
                    ==> r is Some && sh <= r.unwrap(),
                forall|j: int| 0 <= j < n2 ==> r is Some && *#[trigger] all2[j] <= r.unwrap(),
        {
            let shard_id = *shard_id;
            proof {
                assert(shard_ids@.contains(*all2[n2]));
                assert(km.contains_key(*all[n].0) && km[*all[n].0] == *all[n].1);
                assert(listed_id(km, shard_id));
            }
            r = match r {
                None => Some(shard_id),
                Some(m) => if shard_id >= m { Some(shard_id) } else { Some(m) },
            };
            proof { n2 = n2 + 1; }
        }
        proof {
            assert forall|sh: ShardId| (*all[n].1)@.contains(sh) implies r is Some && sh <= r.unwrap() by {
                let j = choose|j: int| 0 <= j < all2.len() && *#[trigger] all2[j] == sh;
            }
            n = n + 1;
        }
    }
    proof {
        assert forall|sh: ShardId| listed_id(km, sh) implies r is Some && sh <= r.unwrap() by {
            let k = choose|k: ShardKey| #![trigger km[k]] km.contains_key(k) && km[k]@.contains(sh);
            let j = choose|j: int| 0 <= j < all.len() && *(#[trigger] all[j]).0 == k;
            assert((*all[j].1)@.contains(sh));
        }
        match r {
            Some(m) => {
                assert(is_max_id(km, m));
                let c = choose|x: ShardId| is_max_id(km, x);
                assert(c <= m && m <= c);
            },
            None => {
                assert forall|x: ShardId| !is_max_id(km, x) by {}
            },
        }
    }
    r
}

/// `placement.iter().enumerate().map(|(idx, replicas)| (base_id + idx as ShardId, replicas.clone(), init_state)).collect()`
/// (plan.rs, `plan_create_shard_key`).
pub fn new_key_shards(placement: &Vec<Vec<PeerId>>, base_id: ShardId, init_state: ReplicaState)
    -> (r: Vec<(ShardId, Vec<PeerId>, ReplicaState)>)
    ensures // [QD19] one shard per placement entry, in order; its id where the sum fits
        r@.len() == placement@.len(),
        forall|i: int| 0 <= i < r@.len() ==> (#[trigger] r@[i]).1@ == placement@[i]@ && r@[i].2 == init_state
            && (base_id + i <= u32::MAX ==> r@[i].0 == base_id + i),
{
    let mut r: Vec<(ShardId, Vec<PeerId>, ReplicaState)> = Vec::new();
    let mut idx: usize = 0;
    while idx < placement.len()
        invariant
            0 <= idx <= placement.len(), r@.len() == idx,
            forall|i: int| 0 <= i < r@.len() ==> (#[trigger] r@[i]).1@ == placement@[i]@ && r@[i].2 == init_state
                && (base_id + i <= u32::MAX ==> r@[i].0 == base_id + i),
        decreases placement.len() - idx,
    {
        let replicas = &placement[idx];
        let cloned = replicas.clone();
        proof { assert(cloned@ =~= replicas@); }
        r.push((shard_id_add(base_id, idx as ShardId), cloned, init_state));
        idx += 1;
    }
    r
}

/// `self.collections.keys().cloned().collect()`, then `collections.sort()` (plan.rs, `plan_remove_peer`).
pub fn sorted_collection_names(collections: &HashMap<CollectionId, State>) -> (r: Vec<CollectionId>)
    ensures // [QD19] std `keys`, `cloned`, `collect`, `sort`: every collection's name, once
        r@.no_duplicates(),
        forall|k: String| #[trigger] r@.contains(k) <==> collections@.contains_key(k),
{
    broadcast use {vstd::std_specs::hash::group_hash_axioms, axiom_qdrant_keys, crate::ports::hash_wf::group_tables_wf};
    let mut r: Vec<CollectionId> = Vec::new();
    let iter = collections.keys();
    let ghost all = iter.remaining();
    let ghost mut n = 0int;
    proof { lemma_qdrant_keys(); lemma_set_items(all, collections@.dom()); }
    for name in it: iter
        invariant
            it.seq() == all, n == it.index(), set_items(all, collections@.dom()),
            r@.len() == n,
            forall|j: int| 0 <= j < n ==> #[trigger] r@[j] == *all[j],
    {
        r.push(name.clone());
        proof { n = n + 1; }
    }
    let ghost unsorted = r@;
    proof { lemma_string_ord(); broadcast use vstd::laws_cmp::group_laws_cmp; }
    r.sort();
    proof {
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        assert(unsorted.no_duplicates()) by {
            assert forall|i: int, j: int| 0 <= i < j < unsorted.len() implies unsorted[i] != unsorted[j] by {
                assert(*all[i] != *all[j]);
            }
        }
        unsorted.lemma_multiset_has_no_duplicates();
        assert(r@.to_multiset() == unsorted.to_multiset());
        r@.lemma_multiset_has_no_duplicates_conv();
        assert forall|k: String| #[trigger] r@.contains(k) <==> collections@.contains_key(k) by {
            assert(r@.to_multiset().count(k) == unsorted.to_multiset().count(k));
            if collections@.contains_key(k) {
                let j = choose|j: int| 0 <= j < all.len() && *#[trigger] all[j] == k;
                assert(unsorted[j] == k);
            }
            if unsorted.contains(k) {
                let j = choose|j: int| 0 <= j < unsorted.len() && unsorted[j] == k;
                assert(collections@.dom().contains(*all[j]));
            }
        }
    }
    r
}

/// `.transfers.iter().filter(|transfer| transfer.from == peer_id || transfer.to == peer_id).map(ShardTransfer::key).collect()`
/// (plan.rs, `plan_remove_peer_from_collection`).
pub fn transfers_of_peer(transfers: &HashSet<ShardTransfer>, peer_id: PeerId) -> (r: Vec<ShardTransferKey>)
    ensures // [QD19] none when no registered transfer has the peer as its source or its destination
        (forall|t: ShardTransfer| #[trigger] transfers@.contains(t) ==> t.from != peer_id && t.to != peer_id) ==> r@.len() == 0,
{
    broadcast use {vstd::std_specs::hash::group_hash_axioms, axiom_qdrant_keys, crate::ports::hash_wf::group_tables_wf};
    let mut r: Vec<ShardTransferKey> = Vec::new();
    let iter = transfers.iter();
    let ghost all = iter.remaining();
    let ghost mut n = 0int;
    proof { lemma_qdrant_keys(); lemma_set_items(all, transfers@); }
    for transfer in it: iter
        invariant
            it.seq() == all, n == it.index(), set_items(all, transfers@),
            (forall|t: ShardTransfer| #[trigger] transfers@.contains(t) ==> t.from != peer_id && t.to != peer_id) ==> r@.len() == 0,
    {
        if transfer.from == peer_id || transfer.to == peer_id {
            proof { assert(transfers@.contains(*all[n])); }
            r.push(transfer.key());
        }
        proof { n = n + 1; }
    }
    r
}

/// `.shards.iter().filter_map(|(&shard_id, shard)| shard.replicas.contains_key(&peer_id).then_some(shard_id)).collect()`,
/// then `shards.sort_unstable()` (plan.rs, `plan_remove_peer_from_collection`).
pub fn shards_of_peer(shards: &AHashMap<ShardId, ShardInfo>, peer_id: PeerId) -> (r: Vec<ShardId>)
    ensures // [QD19] exactly the shards with a replica on the peer
        forall|x: ShardId| #[trigger] r@.contains(x) <==> shards@.contains_key(x) && shards@[x].replicas@.contains_key(peer_id),
{
    broadcast use {vstd::std_specs::hash::group_hash_axioms, axiom_qdrant_keys, crate::ports::hash_wf::group_tables_wf};
    let mut r: Vec<ShardId> = Vec::new();
    let iter = shards.iter();
    let ghost all = iter.remaining();
    let ghost mut n = 0int;
    proof { lemma_map_items(all, shards@); }
    for (shard_id, shard) in it: iter
        invariant
            it.seq() == all, n == it.index(), map_items(all, shards@),
            forall|x: ShardId| #[trigger] r@.contains(x) <==> (exists|j: int| 0 <= j < n && *(#[trigger] all[j]).0 == x
                && (*all[j].1).replicas@.contains_key(peer_id)),
    {
        let ghost r0 = r@;
        let shard_id = *shard_id;
        broadcast use {vstd::std_specs::hash::group_hash_axioms, axiom_qdrant_keys, crate::ports::hash_wf::group_tables_wf};
        proof { assert(vstd::std_specs::hash::obeys_key_model::<PeerId>()); } // the key type's model, for the lookup
        if shard.replicas.contains_key(&peer_id) {
            r.push(shard_id);
            proof {
                assert(r@ == r0.push(shard_id));
                assert forall|x: ShardId| #[trigger] r@.contains(x) <==> (exists|j: int| 0 <= j < n + 1 && *(#[trigger] all[j]).0 == x
                    && (*all[j].1).replicas@.contains_key(peer_id)) by {
                    if r@.contains(x) {
                        if r0.contains(x) {
                            let j = choose|j: int| 0 <= j < n && *(#[trigger] all[j]).0 == x && (*all[j].1).replicas@.contains_key(peer_id);
                        } else {
                            assert(*all[n].0 == x);
                        }
                    }
                    if exists|j: int| 0 <= j < n + 1 && *(#[trigger] all[j]).0 == x && (*all[j].1).replicas@.contains_key(peer_id) {
                        let j = choose|j: int| 0 <= j < n + 1 && *(#[trigger] all[j]).0 == x && (*all[j].1).replicas@.contains_key(peer_id);
                        if j < n { assert(r0.contains(x)); let i = choose|i: int| 0 <= i < r0.len() && r0[i] == x; assert(r@[i] == x); }
                        else { assert(r@[r0.len() as int] == x); }
                    }
                }
            }
        }
        proof { n = n + 1; }
    }
    let ghost unsorted = r@;
    proof {
        assert forall|x: ShardId| #[trigger] unsorted.contains(x) <==> shards@.contains_key(x) && shards@[x].replicas@.contains_key(peer_id) by {
            if shards@.contains_key(x) {
                let j = choose|j: int| 0 <= j < all.len() && *(#[trigger] all[j]).0 == x;
            }
            if unsorted.contains(x) {
                let j = choose|j: int| 0 <= j < n && *(#[trigger] all[j]).0 == x && (*all[j].1).replicas@.contains_key(peer_id);
            }
        }
        broadcast use vstd::laws_cmp::group_laws_cmp;
    }
    r.sort_unstable();
    proof {
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        assert forall|x: ShardId| #[trigger] r@.contains(x) <==> unsorted.contains(x) by {
            assert(r@.to_multiset().count(x) == unsorted.to_multiset().count(x));
        }
    }
    r
}

/// `shard_ids.iter().copied().collect()`, then `shard_ids.sort_unstable()` (plan.rs, `plan_drop_shard_key`).
pub fn sorted_shard_ids(shard_ids: &HashSet<ShardId>) -> (r: Vec<ShardId>)
    ensures forall|x: ShardId| #[trigger] r@.contains(x) <==> shard_ids@.contains(x), // [QD19] the same ids
{
    broadcast use {vstd::std_specs::hash::group_hash_axioms, crate::ports::hash_wf::group_tables_wf};
    let mut r: Vec<ShardId> = Vec::new();
    let iter = shard_ids.iter();
    let ghost all = iter.remaining();
    let ghost mut n = 0int;
    proof { lemma_set_items(all, shard_ids@); }
    for shard_id in it: iter
        invariant
            it.seq() == all, n == it.index(), set_items(all, shard_ids@),
            r@.len() == n,
            forall|j: int| 0 <= j < n ==> #[trigger] r@[j] == *all[j],
    {
        r.push(*shard_id);
        proof { n = n + 1; }
    }
    let ghost unsorted = r@;
    proof { broadcast use vstd::laws_cmp::group_laws_cmp; }
    r.sort_unstable();
    proof {
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        assert forall|x: ShardId| #[trigger] r@.contains(x) <==> shard_ids@.contains(x) by {
            assert(r@.to_multiset().count(x) == unsorted.to_multiset().count(x));
            if shard_ids@.contains(x) {
                let j = choose|j: int| 0 <= j < all.len() && *#[trigger] all[j] == x;
                assert(unsorted[j] == x);
            }
            if unsorted.contains(x) {
                let j = choose|j: int| 0 <= j < unsorted.len() && unsorted[j] == x;
                assert(shard_ids@.contains(*all[j]));
            }
        }
    }
    r
}

} // verus!
