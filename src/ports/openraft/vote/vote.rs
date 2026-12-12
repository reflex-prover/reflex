//! Port of openraft `openraft/src/vote/vote.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use std::cmp::Ordering;
use std::fmt::Formatter;


use crate::ports::openraft::vote::RaftLeaderId;
use crate::ports::openraft::vote::RaftVote;
use crate::ports::openraft::vote::ref_vote::RefVote;
use vstd::prelude::*;

verus! {

/// `Vote` represent the privilege of a node.
#[derive(Debug, Copy, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Deserialize, serde::Serialize), serde(bound = ""))]
#[verifier::external_derive(PartialEq)] // the derived impls stay trusted against their hand-written specs (Verus 0.2026.12 verifies derives)
pub struct Vote<LID>
where LID: RaftLeaderId
{
    /// The id of the node that tries to become the leader.
    pub leader_id: LID,

    /// Whether this vote has been committed (granted by a quorum).
    pub committed: bool,
}

impl<LID> PartialOrd for Vote<LID>
where LID: RaftLeaderId
{
    #[inline]
    fn partial_cmp(&self, other: &Vote<LID>) -> Option<Ordering> {
        let self_ref = RefVote::new(&self.leader_id, self.committed);
        let other_ref = RefVote::new(&other.leader_id, other.committed);
        PartialOrd::partial_cmp(&self_ref, &other_ref)
    }
}

#[verifier::external]
impl<LID> std::fmt::Display for Vote<LID>
where LID: RaftLeaderId
{
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        let ref_vote = RefVote::new(&self.leader_id, self.committed);
        ref_vote.fmt(f)
    }
}

impl<LID> RaftVote for Vote<LID>
where LID: RaftLeaderId
{
    type LeaderId = LID;

    open spec fn constructible() -> bool { true }

    open spec fn leader_id_spec(&self) -> LID { self.leader_id }

    open spec fn committed_spec(&self) -> bool { self.committed }

    fn from_leader_id(leader_id: LID, committed: bool) -> (r: Self)
        ensures r.leader_id_spec() == leader_id, r.committed_spec() == committed,
    {
        Self { leader_id, committed }
    }

    fn leader_id(&self) -> &LID {
        &self.leader_id
    }

    fn is_committed(&self) -> bool {
        self.committed
    }
}

impl<LID> Vote<LID>
where LID: RaftLeaderId
{
    /// Create a new uncommitted vote for the given term and node.
    pub fn new(term: LID::Term, node_id: LID::NodeId) -> Self {
        Self {
            leader_id: LID::new(term, node_id),
            committed: false,
        }
    }

    /// Create a new committed vote for the given term and node.
    pub fn new_committed(term: LID::Term, node_id: LID::NodeId) -> Self {
        Self {
            leader_id: LID::new(term, node_id),
            committed: true,
        }
    }

    /// Mark this vote as committed (deprecated).
    #[deprecated(note = "use `to_committed()` instead", since = "0.10.0")]
    pub fn commit(&mut self) {
        self.committed = true
    }

    /// Check if this vote has been committed.
    pub fn is_committed(&self) -> (r: bool)
        ensures r == self.committed,
    {
        self.committed
    }

    /// Return the `LeaderId` this vote represents for.
    ///
    /// The leader may or may not be granted by a quorum.
    pub fn leader_id(&self) -> (r: &LID)
        ensures *r == self.leader_id,
    {
        &self.leader_id
    }
}

#[cfg(test)]
mod vote_test;

#[cfg(test)]
#[verifier::external]
#[allow(clippy::nonminimal_bool)]
mod tests {
    mod feature_no_single_term_leader {
        use crate::ports::openraft::Vote;
        use crate::ports::openraft::engine::testing::UTLeaderId;

        #[cfg(feature = "serde")]
        #[test]
        fn test_vote_serde() -> anyhow::Result<()> {
            let v = Vote::new(1, 2);
            let s = serde_json::to_string(&v)?;
            assert_eq!(r#"{"leader_id":{"term":1,"node_id":2},"committed":false}"#, s);

            let v2: Vote<UTLeaderId> = serde_json::from_str(&s)?;
            assert_eq!(v, v2);

            Ok(())
        }

        #[test]
        fn test_vote_total_order() -> anyhow::Result<()> {
            #[allow(clippy::redundant_closure)]
            let vote = |term, node_id| Vote::<UTLeaderId>::new(term, node_id);

            #[allow(clippy::redundant_closure)]
            let committed = |term, node_id| Vote::<UTLeaderId>::new_committed(term, node_id);

            // Compare term first
            assert!(vote(2, 2) > vote(1, 2));
            assert!(vote(1, 2) < vote(2, 2));

            // Equal term
            assert!(vote(2, 2) > vote(2, 1));
            assert!(vote(2, 1) < vote(2, 2));

            // Equal term, node_id
            assert!(vote(2, 2) == vote(2, 2));
            assert!(vote(2, 2) >= vote(2, 2));
            assert!(vote(2, 2) <= vote(2, 2));

            assert!(committed(2, 2) > vote(2, 2));
            assert!(vote(2, 2) < committed(2, 2));
            Ok(())
        }

        #[test]
        fn test_to_committed_leader_id() -> anyhow::Result<()> {
            use crate::ports::openraft::type_config::alias::LeaderIdOf;
            use crate::ports::openraft::vote::RaftLeaderId;
            use crate::ports::openraft::vote::raft_vote::RaftVoteExt;

            let vote = Vote::<UTLeaderId>::new(1, 2);
            assert_eq!(None, vote.try_to_committed_leader_id());

            let committed = Vote::<UTLeaderId>::new_committed(1, 2);
            let leader_id = committed.try_to_committed_leader_id();
            let expected = LeaderIdOf::new(1, 2).to_committed();
            assert_eq!(Some(expected), leader_id);

            Ok(())
        }
    }

    mod feature_single_term_leader {
        use crate::ports::openraft::Vote;
        use crate::ports::openraft::vote::leader_id_std::LeaderId;

        type TCLeaderId = LeaderId<u64, u64>;

        #[cfg(feature = "serde")]
        #[test]
        fn test_vote_serde() -> anyhow::Result<()> {
            let v = Vote::<TCLeaderId>::new(1, 2);
            let s = serde_json::to_string(&v)?;
            assert_eq!(r#"{"leader_id":{"term":1,"voted_for":2},"committed":false}"#, s);

            let v2: Vote<TCLeaderId> = serde_json::from_str(&s)?;
            assert_eq!(v, v2);

            Ok(())
        }

        #[test]
        #[allow(clippy::neg_cmp_op_on_partial_ord)]
        fn test_vote_partial_order() -> anyhow::Result<()> {
            #[allow(clippy::redundant_closure)]
            let vote = |term, node_id| Vote::<TCLeaderId>::new(term, node_id);

            #[allow(clippy::redundant_closure)]
            let committed = |term, node_id| Vote::<TCLeaderId>::new_committed(term, node_id);

            // Compare term first
            assert!(vote(2, 2) > vote(1, 2));
            assert!(vote(2, 2) >= vote(1, 2));
            assert!(vote(1, 2) < vote(2, 2));
            assert!(vote(1, 2) <= vote(2, 2));

            // Committed greater than non-committed if leader_id is incomparable
            assert!(committed(2, 2) > vote(2, 2));
            assert!(committed(2, 2) >= vote(2, 2));
            assert!(committed(2, 1) > vote(2, 2));
            assert!(committed(2, 1) >= vote(2, 2));

            // Lower term committed is not greater
            assert!(!(committed(1, 1) > vote(2, 1)));
            assert!(!(committed(1, 1) >= vote(2, 1)));

            // Compare to itself
            assert!(committed(1, 1) >= committed(1, 1));
            assert!(committed(1, 1) <= committed(1, 1));
            assert!(committed(1, 1) == committed(1, 1));

            // Equal
            assert!(vote(2, 2) == vote(2, 2));
            assert!(vote(2, 2) >= vote(2, 2));
            assert!(vote(2, 2) <= vote(2, 2));

            // Incomparable
            assert!(!(vote(2, 2) > vote(2, 3)));
            assert!(!(vote(2, 2) >= vote(2, 3)));
            assert!(!(vote(2, 2) < vote(2, 3)));
            assert!(!(vote(2, 2) <= vote(2, 3)));
            assert!(!(vote(2, 2) == vote(2, 3)));

            // Incomparable committed: returns None, not panic
            assert!(!(committed(2, 2) > committed(2, 3)));
            assert!(!(committed(2, 2) >= committed(2, 3)));
            assert!(!(committed(2, 2) < committed(2, 3)));
            assert!(!(committed(2, 2) <= committed(2, 3)));
            assert!(!(committed(2, 2) == committed(2, 3)));
            assert_eq!(committed(2, 2).partial_cmp(&committed(2, 3)), None);

            Ok(())
        }

        #[test]
        fn test_to_committed_leader_id() -> anyhow::Result<()> {
            use crate::ports::openraft::vote::RaftLeaderId;
            use crate::ports::openraft::vote::raft_vote::RaftVoteExt;

            let vote = Vote::<TCLeaderId>::new(1, 2);
            assert_eq!(None, vote.try_to_committed_leader_id());

            let committed = Vote::<TCLeaderId>::new_committed(1, 2);
            let leader_id = committed.try_to_committed_leader_id();
            let expected = LeaderId { term: 1, voted_for: 2 }.to_committed();
            assert_eq!(Some(expected), leader_id);

            Ok(())
        }
    }
}

// [O3] `Vote`'s order is the vote order (its `partial_cmp` goes through `RefVote`), verified.
impl<LID> vstd::std_specs::cmp::PartialOrdSpecImpl<Vote<LID>> for Vote<LID>
where LID: RaftLeaderId
{
    open spec fn obeys_partial_cmp_spec() -> bool { <LID as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec() }
    open spec fn partial_cmp_spec(&self, other: &Vote<LID>) -> Option<core::cmp::Ordering> {
        crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(self.leader_id, self.committed, other.leader_id, other.committed)
    }
}

// [O3, T16] the derived `Clone` written out as the copy it is, with its specification (Verus specifies
// no derived `Clone` of a generic type)
impl<LID> Clone for Vote<LID>
where LID: RaftLeaderId
{
    fn clone(&self) -> (r: Self)
        ensures r == *self,
    {
        *self
    }
}

// [O3] The derived equality (std's `derive(PartialEq)`: field-wise; trusted)
#[verifier::assume_external_impl]
impl<LID> vstd::std_specs::cmp::PartialEqSpecImpl<Vote<LID>> for Vote<LID>
where LID: RaftLeaderId
{
    open spec fn obeys_eq_spec() -> bool { <LID as vstd::std_specs::cmp::PartialEqSpec>::obeys_eq_spec() }
    open spec fn eq_spec(&self, other: &Vote<LID>) -> bool {
        <LID as vstd::std_specs::cmp::PartialEqSpec>::eq_spec(&self.leader_id, &other.leader_id) && <bool as vstd::std_specs::cmp::PartialEqSpec>::eq_spec(&self.committed, &other.committed)
    }
}

} // verus!
