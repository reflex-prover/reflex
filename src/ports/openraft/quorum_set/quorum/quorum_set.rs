//! Port of quorum-set 0.2.0 `src/quorum/quorum_set.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use std::collections::BTreeSet;
use std::sync::Arc;

#[cfg(doc)]
use crate::ports::openraft::quorum_set::QuorumTree;
#[cfg(doc)]
use crate::ports::openraft::quorum_set::VecProgress;
#[cfg(doc)]
use crate::ports::openraft::quorum_set::verify_intersection;
use vstd::prelude::*;

verus! {


broadcast use crate::ports::hash_wf::group_tables_wf; // [trusted, Verus 0.2026.12] see ports/hash_wf.rs
/// Common interface for every quorum rule supported by this crate.
///
/// A quorum is a collection of nodes that a read or write operation in a distributed system has to
/// contact. See: <http://web.mit.edu/6.033/2005/wwwdocs/quorum_note.html>
///
/// Every implementation must follow three rules:
///
/// - Upward-closed: adding IDs to an accepted quorum keeps it accepted. [`VecProgress`] and
///   [`verify_intersection`] rely on this rule.
/// - Closed over [`ids()`](Self::ids): an ID that `ids()` does not yield never changes the result
///   of [`is_quorum()`](Self::is_quorum). [`verify_intersection`] enumerates only the IDs that
///   `ids()` yields, so it relies on this rule.
/// - Duplicate-safe: an ID that appears more than once in the `is_quorum()` input counts once, so
///   callers may pass an iterator with repeats.
///
/// The crate provides implementations for flat majority sets, joint quorum sets, and hierarchical
/// [`QuorumTree`] rules.
pub trait QuorumSet {
    /// Node ID type in this quorum set.
    type Id;

    /// Iterator over every voter ID tracked by this quorum set.
    ///
    /// Implementations that combine multiple sub-rules return each ID once.
    /// Return `true` if the candidate IDs satisfy this quorum rule.
    ///
    /// Repeated IDs count once, and IDs that [`ids()`](Self::ids) does not yield are ignored.
    /// [O4-Q] Whether the ids form a quorum, in specifications.
    spec fn is_quorum_spec(&self, ids: Set<Self::Id>) -> bool;

    /// [O4-Q] A superset of a quorum is a quorum.
    proof fn lemma_quorum_monotone(&self, a: Set<Self::Id>, b: Set<Self::Id>)
        requires self.is_quorum_spec(a), a.subset_of(b),
        ensures self.is_quorum_spec(b);

    fn is_quorum<'a, I>(&self, ids: I) -> (r: bool)
    where
        Self::Id: 'a,
        I: Iterator<Item = &'a Self::Id> + Clone,
        ensures r == self.is_quorum_spec(vstd::std_specs::iter::IteratorSpec::remaining(&ids).unref().to_set()),
    ;

    /// [contract audit, B row 51] The voter ids, in specifications.
    spec fn ids_spec(&self) -> Set<Self::Id>;

    /// [contract audit, B row 51] When `ids` returns exactly `ids_spec`: the id type's order and clone are the
    /// specified ones (`BTreeSet::insert` is specified under `obeys_cmp`).
    #[verifier::prophetic] // Verus 0.2026.12: `call_ensures` (in `clone_is_identity`) is prophetic
    spec fn ids_cond() -> bool;

    /// Return all voter IDs in this quorum set.
    fn ids(&self) -> (r: BTreeSet<Self::Id>)
        ensures Self::ids_cond() ==> r@ == self.ids_spec(),   // [contract audit, B row 51]
    ;
}

impl<T> QuorumSet for Arc<T>
where T: QuorumSet
{
    type Id = T::Id;

    open spec fn is_quorum_spec(&self, ids: Set<Self::Id>) -> bool { (**self).is_quorum_spec(ids) }   // [O4-Q]

    proof fn lemma_quorum_monotone(&self, a: Set<Self::Id>, b: Set<Self::Id>) { (**self).lemma_quorum_monotone(a, b); }   // [O4-Q]

    fn is_quorum<'a, I>(&self, ids: I) -> bool
    where
        Self::Id: 'a,
        I: Iterator<Item = &'a Self::Id> + Clone,
    {
        (**self).is_quorum(ids)   // [O4, T3] `Arc::as_ref` has no specification in Verus; the deref is the same reference
    }

    open spec fn ids_spec(&self) -> Set<Self::Id> { (**self).ids_spec() }   // [contract audit, B row 51]

    #[verifier::prophetic]
    open spec fn ids_cond() -> bool { T::ids_cond() }   // [contract audit, B row 51]

    fn ids(&self) -> BTreeSet<Self::Id> {
        (**self).ids()   // [contract audit, T3] as `is_quorum` above: `Arc::as_ref` has no specification in Verus; the deref is the same reference
    }
}

} // verus!
