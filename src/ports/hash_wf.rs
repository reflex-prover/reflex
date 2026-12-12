//! Hash tables and B-trees under Verus 0.2026.12 and later, for every port.
//!
//! vstd specifies `HashMap` and `HashSet` operations for tables that satisfy `hash_map_inv` / `hash_set_inv`: the
//! table is well formed (`hash_*_wf`, an uninterpreted fact the constructors give and the operations keep) and no two
//! of its keys are `eq_spec`. For a key type whose `eq_spec` is equality of values (`obeys_concrete_eq`), the second
//! part holds of every table. The two lemmas below say so, so that a port carries `hash_*_wf` in its invariants and
//! gets vstd's invariant from it. `BTreeMap` and `BTreeSet` follow the same scheme with `btree_*_wf`, `btree_*_inv`
//! and `obeys_cmp_concrete_eq`.
use vstd::prelude::*;
use vstd::std_specs::hash::{hash_map_inv, hash_map_wf, hash_set_inv, hash_set_wf};
use vstd::laws_eq::obeys_concrete_eq;
use vstd::laws_cmp::obeys_cmp_concrete_eq;
use vstd::std_specs::btree::{btree_map_inv, btree_map_wf, btree_set_inv, btree_set_wf};
use std::collections::{BTreeMap, BTreeSet};
use core::alloc::Allocator;
use core::hash::Hash;
use std::collections::{HashMap, HashSet};

verus! {

pub broadcast proof fn lemma_hash_map_inv_of_wf<Key: Eq + Hash, Value, S, A: Allocator>(m: &HashMap<Key, Value, S, A>)
    requires
        #[trigger] hash_map_wf(m),
        obeys_concrete_eq::<Key>(),
    ensures
        hash_map_inv(m),
{
    reveal(obeys_concrete_eq);
}

pub broadcast proof fn lemma_hash_set_inv_of_wf<Key: Eq + Hash, S, A: Allocator>(m: &HashSet<Key, S, A>)
    requires
        #[trigger] hash_set_wf(m),
        obeys_concrete_eq::<Key>(),
    ensures
        hash_set_inv(m),
{
    reveal(obeys_concrete_eq);
}

pub broadcast proof fn lemma_btree_map_inv_of_wf<Key: Ord, Value>(m: &BTreeMap<Key, Value>)
    requires
        #[trigger] btree_map_wf(m),
        obeys_cmp_concrete_eq::<Key>(),
    ensures
        btree_map_inv(m),
{
}

pub broadcast proof fn lemma_btree_set_inv_of_wf<Key: Ord>(m: &BTreeSet<Key>)
    requires
        #[trigger] btree_set_wf(m),
        obeys_cmp_concrete_eq::<Key>(),
    ensures
        btree_set_inv(m),
{
}

pub broadcast group group_hash_wf {
    lemma_hash_map_inv_of_wf,
    lemma_hash_set_inv_of_wf,
    lemma_btree_map_inv_of_wf,
    lemma_btree_set_inv_of_wf,
}

} // verus!
