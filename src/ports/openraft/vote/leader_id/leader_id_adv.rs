//! Port of openraft `openraft/src/vote/leader_id/leader_id_adv.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

//! [`RaftLeaderId`] implementation that allows multiple leaders per term.

use std::fmt;

use crate::ports::openraft::NodeId;
use crate::ports::openraft::vote::RaftLeaderId;
use crate::ports::openraft::vote::RaftTerm;
use vstd::prelude::*;

verus! {

/// ID of a `leader`, allowing multiple leaders per term.
///
/// It includes the `term` and the `node_id`.
///
/// This is totally ordered to enable multiple leaders per term.
#[derive(Debug, Copy, PartialEq, Eq)]
#[derive(PartialOrd, Ord)]
#[cfg_attr(feature = "serde", derive(serde::Deserialize, serde::Serialize), serde(bound = ""))]
#[verifier::external_derive(PartialEq)] // the derived impls stay trusted against their hand-written specs (Verus 0.2026.12 verifies derives)
#[verifier::external_derive(PartialOrd)]
#[verifier::external_derive(Ord)]
pub struct LeaderId<Term, NID>
where
    Term: RaftTerm,
    NID: NodeId,
{
    /// The term of the leader.
    pub term: Term,
    /// The node ID of the leader.
    pub node_id: NID,
}

#[verifier::external]
impl<Term, NID> fmt::Display for LeaderId<Term, NID>
where
    Term: RaftTerm,
    NID: NodeId,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "T{}-N{}", self.term, self.node_id)
    }
}

/// The unique identifier of a leader that is already granted by a quorum in phase-1(voting).
///
/// [`CommittedLeaderId`] may contain less information than [`LeaderId`], because it implies the
/// constraint that **a quorum has granted it**.
///
/// For a total order `LeaderId`, the [`CommittedLeaderId`] is the same.
///
/// For a partial order `LeaderId`, we know that all the granted
/// leader-id must be a total order set. Therefore, once it is granted by a quorum, it only keeps
/// the information that makes leader-ids a correct total order set, e.g., in standard raft,
/// `voted_for: Option<node_id>` can be removed from `(term, voted_for)` once it is granted. This is
/// why standard raft stores just a `term` in log entry.
pub type CommittedLeaderId<Term, NID> = LeaderId<Term, NID>;

impl<Term, NID> RaftLeaderId for LeaderId<Term, NID>
where
    Term: RaftTerm,
    NID: NodeId,
{
    type Term = Term;
    type NodeId = NID;
    type Committed = Self;

    fn new(term: Term, node_id: NID) -> (r: Self)
        ensures r.term_spec() == term, r.node_id_spec() == node_id,
    {
        Self { term, node_id }
    }

    open spec fn term_spec(&self) -> Term { self.term }

    fn term(&self) -> (r: Term)
        ensures r == self.term_spec(),
    {
        self.term
    }

    open spec fn node_id_spec(&self) -> NID { self.node_id }

    fn node_id(&self) -> (r: &NID)
        ensures *r == self.node_id_spec(),
    {
        &self.node_id
    }

    open spec fn to_committed_spec(&self) -> Self { *self }

    fn to_committed(&self) -> (r: Self::Committed)
        ensures r == self.to_committed_spec(),
    {
        self.clone()
    }
}

#[cfg(test)]
#[verifier::external]
mod tests {
    use super::LeaderId;
    use crate::ports::openraft::vote::RaftLeaderId;

    #[cfg(feature = "serde")]
    #[test]
    fn test_committed_leader_id_serde() -> anyhow::Result<()> {
        use crate::ports::openraft::vote::RaftLeaderIdExt;

        let c = LeaderId::<u64, u64>::new_committed(5, 10);
        let s = serde_json::to_string(&c)?;
        assert_eq!(r#"{"term":5,"node_id":10}"#, s);

        let c2: LeaderId<u64, u64> = serde_json::from_str(&s)?;
        assert_eq!(LeaderId::<u64, u64>::new_committed(5, 10), c2);

        Ok(())
    }

    #[test]
    fn test_adv_leader_id_partial_order() -> anyhow::Result<()> {
        #[allow(clippy::redundant_closure)]
        let lid = |term, node_id| LeaderId::<u64, u64>::new(term, node_id);

        // Compare term first
        assert!(lid(2, 2) > lid(1, 2));
        assert!(lid(1, 2) < lid(2, 2));

        // Equal term
        assert!(lid(2, 2) > lid(2, 1));
        assert!(lid(2, 1) < lid(2, 2));

        // Equal term, node_id
        assert!(lid(2, 2) == lid(2, 2));
        assert!(lid(2, 2) >= lid(2, 2));
        assert!(lid(2, 2) <= lid(2, 2));

        Ok(())
    }
}

// [O3] The derived order (std's `derive(PartialOrd)`: lexicographic over the fields; trusted)
#[verifier::assume_external_impl]
impl<Term, NID> vstd::std_specs::cmp::PartialOrdSpecImpl<LeaderId<Term, NID>> for LeaderId<Term, NID>
where
    Term: RaftTerm,
    NID: NodeId,
{
    open spec fn obeys_partial_cmp_spec() -> bool { <Term as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec() && <NID as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec() }
    open spec fn partial_cmp_spec(&self, other: &LeaderId<Term, NID>) -> Option<core::cmp::Ordering> {
        match <Term as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&self.term, &other.term) { Some(core::cmp::Ordering::Equal) => <NID as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&self.node_id, &other.node_id), o => o }
    }
}

// [O3] The derived total order (std's `derive(Ord)`: lexicographic over the fields; trusted)
#[verifier::assume_external_impl]
impl<Term, NID> vstd::std_specs::cmp::OrdSpecImpl for LeaderId<Term, NID>
where
    Term: RaftTerm,
    NID: NodeId,
{
    open spec fn obeys_cmp_spec() -> bool { <Term as vstd::std_specs::cmp::OrdSpec>::obeys_cmp_spec() && <NID as vstd::std_specs::cmp::OrdSpec>::obeys_cmp_spec() }
    open spec fn cmp_spec(&self, other: &LeaderId<Term, NID>) -> core::cmp::Ordering {
        match <Term as vstd::std_specs::cmp::OrdSpec>::cmp_spec(&self.term, &other.term) { core::cmp::Ordering::Equal => <NID as vstd::std_specs::cmp::OrdSpec>::cmp_spec(&self.node_id, &other.node_id), o => o }
    }
}

// [O3, T16] the derived `Clone` written out as the copy it is, with its specification (Verus specifies
// no derived `Clone` of a generic type)
impl<Term, NID> Clone for LeaderId<Term, NID>
where
    Term: RaftTerm,
    NID: NodeId,
{
    fn clone(&self) -> (r: Self)
        ensures r == *self,
    {
        *self
    }
}

// [O3] The derived equality (std's `derive(PartialEq)`: field-wise; trusted)
#[verifier::assume_external_impl]
impl<Term, NID> vstd::std_specs::cmp::PartialEqSpecImpl<LeaderId<Term, NID>> for LeaderId<Term, NID>
where
    Term: RaftTerm,
    NID: NodeId,
{
    open spec fn obeys_eq_spec() -> bool { <Term as vstd::std_specs::cmp::PartialEqSpec>::obeys_eq_spec() && <NID as vstd::std_specs::cmp::PartialEqSpec>::obeys_eq_spec() }
    open spec fn eq_spec(&self, other: &LeaderId<Term, NID>) -> bool {
        <Term as vstd::std_specs::cmp::PartialEqSpec>::eq_spec(&self.term, &other.term) && <NID as vstd::std_specs::cmp::PartialEqSpec>::eq_spec(&self.node_id, &other.node_id)
    }
}

} // verus!
