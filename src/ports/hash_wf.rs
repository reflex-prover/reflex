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

/// [trusted, Verus 0.2026.12] Every hash table and B-tree the ports hold is well formed.
///
/// Verus releases up to 0.2026.10 assumed this of every table; newer ones track it (`hash_map_wf` and the others are
/// uninterpreted, given by the constructors and kept by the operations). These four axioms state the old assumption
/// for the ports, so that the proofs written against it keep their meaning. They are to be replaced, case by case,
/// by invariants that carry the facts (as `StreamsState::wf_open` and `RangeSet::wf` in the quinn port already do).
/// Each also fires on the table's view (`m@`): a proof that only reads a table never mentions `hash_map_wf` itself.
/// What they exclude is a table built by unverified code with a key type whose `Clone`, `Hash` or `Borrow`
/// disagrees with its `Eq`/`Ord`; the ports' key types derive these.
pub broadcast axiom fn axiom_hash_map_wf<Key, Value, S, A: Allocator>(m: &HashMap<Key, Value, S, A>)
    ensures
        #![trigger hash_map_wf(m)]
        #![trigger m@]
        hash_map_wf(m),
;

pub broadcast axiom fn axiom_hash_set_wf<Key, S, A: Allocator>(m: &HashSet<Key, S, A>)
    ensures
        #![trigger hash_set_wf(m)]
        #![trigger m@]
        hash_set_wf(m),
;

pub broadcast axiom fn axiom_btree_map_wf<Key, Value>(m: &BTreeMap<Key, Value>)
    ensures
        #![trigger btree_map_wf(m)]
        #![trigger m@]
        btree_map_wf(m),
;

pub broadcast axiom fn axiom_btree_set_wf<Key>(m: &BTreeSet<Key>)
    ensures
        #![trigger btree_set_wf(m)]
        #![trigger m@]
        btree_set_wf(m),
;

/// [trusted, Verus 0.2026.12] A key type that obeys vstd's hash-table key model has `==` by value.
///
/// Up to Verus 0.2026.10 the table operations were specified with `==` on keys, so `obeys_key_model` was read as
/// "the type's `Eq` is equality of values". Newer releases specify the operations with `eq_spec` and ask for
/// `obeys_concrete_eq` apart. This axiom restates the old reading, so each key-model axiom a port already lists keeps
/// the meaning it was written with.
pub broadcast axiom fn axiom_key_model_concrete_eq<Key: Eq + Hash>()
    requires
        #[trigger] vstd::std_specs::hash::obeys_key_model::<Key>(),
    ensures
        obeys_concrete_eq::<Key>(),
;

/// [trusted, Verus 0.2026.12] An ordered key type compares `Equal` exactly on equal values.
///
/// The B-tree counterpart of `axiom_key_model_concrete_eq`: up to Verus 0.2026.10 the B-tree operations were
/// specified with `==` on keys for every key type that obeys the ordering laws.
pub broadcast axiom fn axiom_cmp_concrete_eq<Key: Ord>()
    requires
        vstd::std_specs::btree::key_obeys_cmp_spec::<Key>() || vstd::laws_cmp::obeys_cmp::<Key>(),
    ensures
        #![trigger vstd::std_specs::btree::key_obeys_cmp_spec::<Key>()]
        #![trigger vstd::laws_cmp::obeys_cmp::<Key>()]
        obeys_cmp_concrete_eq::<Key>(),
;

/// [trusted, Verus 0.2026.12] The elements of a cloned table are equal to the originals.
///
/// Up to Verus 0.2026.10 a table's `clone` was specified to return a table with the same view. Newer releases say so
/// only for element types whose `clone` returns an equal value (`obeys_clone_eq`). The axiom fires where vstd's
/// specifications of `clone` on a table ask for that fact, and nowhere else; a proof that needs it of a value type
/// asserts `obeys_clone_eq` of that type.
pub broadcast axiom fn axiom_table_clone_eq<T: Clone>()
    ensures
        #[trigger] vstd::pervasive::obeys_clone_eq::<T>(),
;

/// The lemmas above with the four trusted axioms: what a module that has not yet been moved to carried invariants
/// uses.
pub broadcast group group_tables_wf {
    axiom_hash_map_wf,
    axiom_hash_set_wf,
    axiom_btree_map_wf,
    axiom_btree_set_wf,
    axiom_key_model_concrete_eq,
    axiom_cmp_concrete_eq,
    axiom_table_clone_eq,
    lemma_hash_map_inv_of_wf,
    lemma_hash_set_inv_of_wf,
    lemma_btree_map_inv_of_wf,
    lemma_btree_set_inv_of_wf,
}

pub broadcast group group_hash_wf {
    lemma_hash_map_inv_of_wf,
    lemma_hash_set_inv_of_wf,
    lemma_btree_map_inv_of_wf,
    lemma_btree_set_inv_of_wf,
}

} // verus!
