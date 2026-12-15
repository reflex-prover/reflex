//! Contracts for std iterator operations outside the protocol.
use std::collections::BTreeMap;
use vstd::prelude::*;
use vstd::std_specs::btree::btree_map_wf;
verus! {
pub type Blocks = BTreeMap<u64,Vec<u8>>;
pub type BlocksView = Map<u64,Vec<u8>>;

#[verifier::external_body]
pub fn first(m: &Blocks) -> (r: Option<u64>)
    requires btree_map_wf(m),
    ensures match r {
        Some(k) => m@.contains_key(k) && forall|j: u64| #[trigger] m@.contains_key(j) ==> k <= j,
        None => m@.dom().len() == 0,
    },
{ m.first_key_value().map(|(&at, _)| at) }

#[verifier::external_body]
pub fn predecessor(m: &Blocks, at: u64) -> (r: Option<(u64, usize)>)
    requires btree_map_wf(m),
    ensures match r {
        Some((k,n)) => k <= at && m@.contains_key(k) && n == m@[k]@.len()
            && forall|j: u64| #[trigger] m@.contains_key(j) && j <= at ==> j <= k,
        None => forall|j: u64| #[trigger] m@.contains_key(j) ==> j > at,
    },
{ m.range(..=at).next_back().map(|(&o,d)| (o,d.len())) }

#[verifier::external_body]
pub fn successor(m: &Blocks, at: u64) -> (r: Option<u64>)
    requires btree_map_wf(m),
    ensures match r {
        Some(k) => at <= k && m@.contains_key(k)
            && forall|j: u64| #[trigger] m@.contains_key(j) && j >= at ==> k <= j,
        None => forall|j: u64| #[trigger] m@.contains_key(j) ==> j < at,
    },
{ m.range(at..).next().map(|(&o,_)| o) }
pub fn copy_bytes(b: &[u8]) -> (r: Vec<u8>)
    ensures r@ == b@,
{
    let mut v = Vec::new();
    v.extend_from_slice(b);
    v
}
} // verus!
