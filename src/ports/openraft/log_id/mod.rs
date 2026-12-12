//! Port of openraft `openraft/src/log_id/mod.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

//! Log identification and comparison.
//!
//! This module defines [`LogId`], the unique identifier for Raft log entries, and utilities for
//! working with log IDs.
//!
//! ## Key Types
//!
//! - [`LogId`] - Unique identifier for a log entry `(leader_id, index)`
//! - [`LogIdOptionExt`] - Extension trait for `Option<LogId>` comparisons
//! - [`LogIndexOptionExt`] - Extension trait for `Option<u64>` index comparisons
//!
//! ## Overview
//!
//! Each log entry is uniquely identified by a [`LogId`] containing:
//! - **Leader ID**: `(term, node_id)` of the leader that proposed the log
//! - **Index**: Consecutive integer position in the log
//!
//! ## Log ID Ordering
//!
//! Log IDs are ordered by:
//! 1. Leader ID (term, then node_id)
//! 2. Index
//!
//! This ordering ensures that logs from higher terms always supersede logs from lower terms,
//! which is fundamental to Raft's consistency guarantees.

mod log_id_option_ext;
mod log_index_option_ext;
pub(crate) mod option_raft_log_id_ext;
pub(crate) mod option_ref_log_id_ext;
pub(crate) mod raft_log_id;
pub(crate) mod raft_log_id_ext;
pub(crate) mod ref_log_id;

use std::fmt::Display;
use std::fmt::Formatter;

pub use log_id_option_ext::LogIdOptionExt;
pub use log_index_option_ext::LogIndexOptionExt;

pub use self::raft_log_id::RaftLogId;
use crate::ports::openraft::vote::RaftCommittedLeaderId;
use crate::ports::openraft::vote::RaftTerm;
use crate::ports::openraft::vote::leader_id_std;
use vstd::prelude::*;

verus! {

/// The identity of a raft log.
///
/// The log id serves as a unique identifier for a log entry across the system. It is composed of
/// two parts: a leader id, which refers to the leader that proposed this log, and an integer index.
#[derive(Debug, Copy, PartialOrd, Ord, PartialEq, Eq)]
#[cfg_attr(feature = "serde", derive(serde::Deserialize, serde::Serialize), serde(bound = ""))]
#[verifier::external_derive(PartialEq)] // the derived impls stay trusted against their hand-written specs (Verus 0.2026.12 verifies derives)
#[verifier::external_derive(PartialOrd)]
#[verifier::external_derive(Ord)]
pub struct LogId<CLID>
where CLID: RaftCommittedLeaderId
{
    /// The id of the leader that proposed this log
    pub leader_id: CLID,
    /// The index of a log in the storage.
    ///
    /// Log index is a consecutive integer.
    pub index: u64,
}


impl<CLID> RaftLogId for LogId<CLID>
where CLID: RaftCommittedLeaderId
{
    type CommittedLeaderId = CLID;

    open spec fn constructible() -> bool { true }

    open spec fn leader_id_spec(&self) -> CLID { self.leader_id }

    open spec fn index_spec(&self) -> u64 { self.index }

    fn new(leader_id: CLID, index: u64) -> (r: Self)
        ensures r.leader_id_spec() == leader_id, r.index_spec() == index,
    {
        LogId { leader_id, index }
    }

    fn committed_leader_id(&self) -> (r: &CLID)
        ensures *r == self.leader_id_spec(),
    {
        &self.leader_id
    }

    fn index(&self) -> (r: u64)
        ensures r == self.index_spec(),
    {
        self.index
    }
}

#[verifier::external]
impl<CLID> Display for LogId<CLID>
where CLID: RaftCommittedLeaderId
{
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}.{}", self.committed_leader_id(), self.index())
    }
}

/// Inherent counterparts of the [`RaftLogId`] methods, so callers do not have to import the trait.
///
/// Each one delegates rather than reimplementing, so the trait impl stays the only definition. An
/// inherent method shadows the trait method at every call site, so a second copy here would let the
/// two drift apart without any call site changing.
impl<CLID> LogId<CLID>
where CLID: RaftCommittedLeaderId
{
    /// Creates a log id proposed by a committed leader with `leader_id` at the given index.
    pub fn new(leader_id: CLID, index: u64) -> (r: Self)
        ensures r.leader_id == leader_id, r.index == index,
    {
        LogId { leader_id, index }
    }

    /// Returns the leader id that proposed this log.
    pub fn committed_leader_id(&self) -> (r: &CLID)
        ensures *r == self.leader_id,
    {
        RaftLogId::committed_leader_id(self)
    }

    /// Get the established(committed) leader ID of this log entry.
    #[deprecated(since = "0.10.0", note = "Use `committed_leader_id` instead.")]
    pub fn leader_id(&self) -> &CLID {
        RaftLogId::committed_leader_id(self)
    }

    /// Get the log index.
    pub fn index(&self) -> (r: u64)
        ensures r == self.index,
    {
        RaftLogId::index(self)
    }
}

/// Methods available only when using `leader_id_std::LeaderId`.
///
/// `Term` and `NID` are extracted as separate type parameters to avoid a rustc cycle error
/// that occurs when using `C::Term` or `C::NodeId` inside an associated type equality constraint
/// (e.g., `LeaderId = LeaderId<C::Term, C::NodeId>`).
impl<Term> LogId<leader_id_std::CommittedLeaderId<Term>>
where Term: RaftTerm
{
    /// Creates a log id from a term and index.
    ///
    /// This is a convenience method for standard Raft where `CommittedLeaderId` is
    /// just a wrapper around the term.
    ///
    /// # Example
    ///
    /// ```ignore
    /// // Equivalent to: LogId::new(CommittedLeaderId::new(5), 100)
    /// let log_id = LogId::new_term_index(5, 100);
    /// ```
    pub fn new_term_index(term: Term, index: u64) -> Self {
        LogId {
            leader_id: leader_id_std::CommittedLeaderId::new(term),
            index,
        }
    }
}

#[cfg(any())]   // [O6] upstream test not run in the port: needs the generic `RaftLogId::to_type` (removed in the port, T4)
mod tests {
    use crate::ports::openraft::log_id::raft_log_id::RaftLogId;
    use crate::ports::openraft::vote::leader_id_std;

    type TestCLID = leader_id_std::CommittedLeaderId<u64>;

    #[test]
    fn test_new_term_index() {
        let log_id = super::LogId::<TestCLID>::new_term_index(5, 100);
        crate::ports::openraft::shims::verus_glue::assert_eq!(100, log_id.index());
        crate::ports::openraft::shims::verus_glue::assert_eq!(5u64, **log_id.committed_leader_id());
    }

    #[test]
    fn test_new_term_index_equivalence() {
        let log_id1 = super::LogId::<TestCLID>::new_term_index(5, 100);
        let log_id2 = super::LogId::<TestCLID>::new(TestCLID::new(5), 100);
        crate::ports::openraft::shims::verus_glue::assert_eq!(log_id1.index(), log_id2.index());
        crate::ports::openraft::shims::verus_glue::assert_eq!(**log_id1.committed_leader_id(), **log_id2.committed_leader_id());
    }

    #[test]
    fn test_to_type_log_id_to_tuple() {
        let log_id = super::LogId::<TestCLID>::new_term_index(5, 100);
        let tuple: (u64, u64) = log_id.to_type();
        crate::ports::openraft::shims::verus_glue::assert_eq!((5, 100), tuple);
    }

    #[test]
    fn test_to_type_tuple_to_log_id() {
        let tuple: (u64, u64) = (5, 100);
        let log_id: super::LogId<TestCLID> = tuple.to_type();
        crate::ports::openraft::shims::verus_glue::assert_eq!(100, log_id.index());
        crate::ports::openraft::shims::verus_glue::assert_eq!(5, **log_id.committed_leader_id());
    }

    #[test]
    fn test_log_id_parts() {
        let log_id = super::LogId::<TestCLID>::new_term_index(5, 100);
        let (leader_id, index) = log_id.log_id_parts();
        crate::ports::openraft::shims::verus_glue::assert_eq!(5, **leader_id);
        crate::ports::openraft::shims::verus_glue::assert_eq!(100, index);
    }
}

// [O3] a log id's value, for any form of a log id (owned, borrowed, reference form)
pub open spec fn log_id_of<LID: RaftLogId>(x: LID) -> LogId<LID::CommittedLeaderId> {
    LogId { leader_id: x.leader_id_spec(), index: x.index_spec() }
}

// [O3] The derived order (std's `derive(PartialOrd)`: lexicographic over the fields; trusted)
#[verifier::assume_external_impl]
impl<CLID> vstd::std_specs::cmp::PartialOrdSpecImpl<LogId<CLID>> for LogId<CLID>
where CLID: RaftCommittedLeaderId
{
    open spec fn obeys_partial_cmp_spec() -> bool { <CLID as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec() }
    open spec fn partial_cmp_spec(&self, other: &LogId<CLID>) -> Option<core::cmp::Ordering> {
        match <CLID as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&self.leader_id, &other.leader_id) { Some(core::cmp::Ordering::Equal) => <u64 as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&self.index, &other.index), o => o }
    }
}

// [O3] The derived total order (std's `derive(Ord)`: lexicographic over the fields; trusted)
#[verifier::assume_external_impl]
impl<CLID> vstd::std_specs::cmp::OrdSpecImpl for LogId<CLID>
where CLID: RaftCommittedLeaderId
{
    open spec fn obeys_cmp_spec() -> bool { <CLID as vstd::std_specs::cmp::OrdSpec>::obeys_cmp_spec() }
    open spec fn cmp_spec(&self, other: &LogId<CLID>) -> core::cmp::Ordering {
        match <CLID as vstd::std_specs::cmp::OrdSpec>::cmp_spec(&self.leader_id, &other.leader_id) { core::cmp::Ordering::Equal => <u64 as vstd::std_specs::cmp::OrdSpec>::cmp_spec(&self.index, &other.index), o => o }
    }
}

// [O3, T16] the derived `Clone` written out as the copy it is, with its specification (Verus specifies
// no derived `Clone` of a generic type)
impl<CLID> Clone for LogId<CLID>
where CLID: RaftCommittedLeaderId
{
    fn clone(&self) -> (r: Self)
        ensures r == *self,
    {
        *self
    }
}

// [O3] The derived equality (std's `derive(PartialEq)`: field-wise; trusted)
#[verifier::assume_external_impl]
impl<CLID> vstd::std_specs::cmp::PartialEqSpecImpl<LogId<CLID>> for LogId<CLID>
where CLID: RaftCommittedLeaderId
{
    open spec fn obeys_eq_spec() -> bool { <CLID as vstd::std_specs::cmp::PartialEqSpec>::obeys_eq_spec() }
    open spec fn eq_spec(&self, other: &LogId<CLID>) -> bool {
        <CLID as vstd::std_specs::cmp::PartialEqSpec>::eq_spec(&self.leader_id, &other.leader_id) && <u64 as vstd::std_specs::cmp::PartialEqSpec>::eq_spec(&self.index, &other.index)
    }
}

} // verus!
