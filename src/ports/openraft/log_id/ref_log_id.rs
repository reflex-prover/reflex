//! Port of openraft `openraft/src/log_id/ref_log_id.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use std::fmt::Display;
use std::fmt::Formatter;

use crate::ports::openraft::LogId;
use crate::ports::openraft::log_id::raft_log_id::RaftLogId;
use crate::ports::openraft::vote::RaftCommittedLeaderId;
use vstd::prelude::*;

verus! {

/// A reference to a log id, combining a reference to a committed leader ID and an index.
/// Committed leader ID is the `term` in standard Raft.
#[derive(Debug, Copy, PartialEq, Eq, PartialOrd, Ord)]
#[verifier::external_derive(PartialEq)] // the derived impls stay trusted against their hand-written specs (Verus 0.2026.12 verifies derives)
#[verifier::external_derive(PartialOrd)]
pub struct RefLogId<'k, CLID>
where CLID: RaftCommittedLeaderId
{
    pub leader_id: &'k CLID,
    pub index: u64,
}

impl<'l, CLID> RefLogId<'l, CLID>
where CLID: RaftCommittedLeaderId
{
    /// Create a new reference log id.
    pub(crate) fn new(leader_id: &'l CLID, index: u64) -> (r: Self)
        ensures r.leader_id == leader_id, r.index == index,
    {
        RefLogId { leader_id, index }
    }

    /// Return the committed leader ID of this log id, which is `term` in standard Raft.
    pub(crate) fn committed_leader_id(&self) -> (r: &'l CLID)
        ensures r == self.leader_id,
    {
        self.leader_id
    }

    /// Return the index of this log id.
    pub(crate) fn index(&self) -> (r: u64)
        ensures r == self.index,
    {
        self.index
    }

    /// Convert this reference type to an owned log id.
    pub(crate) fn into_log_id(self) -> (r: LogId<CLID>)
        ensures r.leader_id == *self.leader_id, r.index == self.index,
    {
        LogId { leader_id: *self.leader_id, index: self.index }
    }
}

#[verifier::external]
impl<CLID> Display for RefLogId<'_, CLID>
where CLID: RaftCommittedLeaderId
{
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}.{}", self.committed_leader_id(), self.index())
    }
}

impl<CLID> RaftLogId for RefLogId<'_, CLID>
where CLID: RaftCommittedLeaderId
{
    type CommittedLeaderId = CLID;

    open spec fn constructible() -> bool { false }

    open spec fn leader_id_spec(&self) -> CLID { *self.leader_id }

    open spec fn index_spec(&self) -> u64 { self.index }

    fn new(_leader_id: CLID, _index: u64) -> Self {
        proof { assert(Self::constructible()); }   // [O3] the precondition is false: unreachable
        crate::ports::openraft::shims::verus_glue::unreachable!("RefLogId does not own the leader id, so it cannot be created from it.")
    }

    fn committed_leader_id(&self) -> (r: &CLID)
        ensures *r == self.leader_id_spec(),
    {
        self.leader_id
    }

    fn index(&self) -> (r: u64)
        ensures r == self.index_spec(),
    {
        self.index
    }
}

// [O3] The derived order (std's `derive(PartialOrd)`: lexicographic over the fields; trusted)
#[verifier::assume_external_impl]
impl<'k, CLID> vstd::std_specs::cmp::PartialOrdSpecImpl<RefLogId<'k, CLID>> for RefLogId<'k, CLID>
where CLID: RaftCommittedLeaderId
{
    open spec fn obeys_partial_cmp_spec() -> bool { <CLID as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec() }
    open spec fn partial_cmp_spec(&self, other: &RefLogId<'k, CLID>) -> Option<core::cmp::Ordering> {
        match <CLID as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(self.leader_id, other.leader_id) { Some(core::cmp::Ordering::Equal) => <u64 as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&self.index, &other.index), o => o }
    }
}

// [O3] The derived total order (std's `derive(Ord)`: lexicographic over the fields; trusted)
impl<'k, CLID> vstd::std_specs::cmp::OrdSpecImpl for RefLogId<'k, CLID>
where CLID: RaftCommittedLeaderId
{
    open spec fn obeys_cmp_spec() -> bool { <CLID as vstd::std_specs::cmp::OrdSpec>::obeys_cmp_spec() }
    open spec fn cmp_spec(&self, other: &RefLogId<'k, CLID>) -> core::cmp::Ordering {
        match <CLID as vstd::std_specs::cmp::OrdSpec>::cmp_spec(self.leader_id, other.leader_id) { core::cmp::Ordering::Equal => <u64 as vstd::std_specs::cmp::OrdSpec>::cmp_spec(&self.index, &other.index), o => o }
    }
}

// [O3, T16] the derived `Clone` written out as the copy it is, with its specification (Verus specifies
// no derived `Clone` of a generic type)
impl<'k, CLID> Clone for RefLogId<'k, CLID>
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
impl<'k, CLID> vstd::std_specs::cmp::PartialEqSpecImpl<RefLogId<'k, CLID>> for RefLogId<'k, CLID>
where CLID: RaftCommittedLeaderId
{
    open spec fn obeys_eq_spec() -> bool { <CLID as vstd::std_specs::cmp::PartialEqSpec>::obeys_eq_spec() }
    open spec fn eq_spec(&self, other: &RefLogId<'k, CLID>) -> bool {
        <CLID as vstd::std_specs::cmp::PartialEqSpec>::eq_spec(self.leader_id, other.leader_id) && <u64 as vstd::std_specs::cmp::PartialEqSpec>::eq_spec(&self.index, &other.index)
    }
}

} // verus!
