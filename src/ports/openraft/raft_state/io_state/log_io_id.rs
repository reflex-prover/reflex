//! Port of openraft `openraft/src/raft_state/io_state/log_io_id.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use std::fmt;

use crate::ports::openraft::shims::display_more::DisplayOptionExt;

use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::raft_state::io_state::IOId;
use crate::ports::openraft::type_config::alias::CommittedVoteOf;
use crate::ports::openraft::type_config::alias::LeaderIdOf;
use crate::ports::openraft::type_config::alias::LogIdOf;
use crate::ports::openraft::vote::RaftVote;
use vstd::prelude::*;

verus! {

/// Monotonic increasing identifier for log append I/O operations.
///
/// `LogIOId = (CommittedVote, LogId)` ensures monotonicity even when the same [`LogId`] is
/// truncated and appended multiple times by different leaders.
///
/// For a comprehensive explanation, see: [`LogIOId` documentation](crate::ports::openraft::docs::data::log_io_id).
///
/// [`LogId`]: crate::ports::openraft::log_id::LogId
#[derive(Debug, Clone, Copy)]
#[derive(PartialEq, Eq)]
#[derive(PartialOrd, Ord)]
#[verifier::external_derive(PartialOrd)] // the derived impls stay trusted against their hand-written specs (Verus 0.2026.12 verifies derives)
pub struct LogIOId
{
    /// The id of the leader that performs the log io operation.
    pub committed_vote: CommittedVoteOf,

    /// The last log id that has been flushed to storage.
    pub log_id: Option<LogIdOf>,
}

#[verifier::external]
impl fmt::Display for LogIOId
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "by:{}, {}", self.committed_vote, self.log_id.display())
    }
}

impl LogIOId
{
    pub(crate) fn new(committed_vote: CommittedVoteOf, log_id: Option<LogIdOf>) -> (r: Self)
        ensures r.committed_vote == committed_vote, r.log_id == log_id,
    {
        Self { committed_vote, log_id }
    }

    #[allow(dead_code)]
    pub(crate) fn committed_vote(&self) -> &CommittedVoteOf {
        &self.committed_vote
    }

    pub(crate) fn to_committed_vote(&self) -> (r: CommittedVoteOf)
        ensures r == self.committed_vote,   // [O4-4]
    {
        self.committed_vote.clone()
    }

    pub(crate) fn leader_id(&self) -> (r: &LeaderIdOf)
        ensures *r == self.committed_vote.leader_id,   // [fix, F-O1]
    {
        self.committed_vote.leader_id()
    }

    /// Return the last log id included in this io operation.
    pub(crate) fn last_log_id(&self) -> (r: Option<&LogIdOf>)
        ensures match r { Some(x) => self.log_id == Some(*x), None => self.log_id is None },   // [O4-4]
    {
        self.log_id.as_ref()
    }

    pub(crate) fn to_io_id(&self) -> (r: IOId)
        ensures r == IOId::Log(*self),
    {
        IOId::Log(self.clone())
    }
}

// [O3] The derived order (std's `derive(PartialOrd)`: lexicographic over the fields; trusted)
#[verifier::assume_external_impl]
impl vstd::std_specs::cmp::PartialOrdSpecImpl<LogIOId> for LogIOId
{
    open spec fn obeys_partial_cmp_spec() -> bool { <CommittedVoteOf as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec() && <LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec() }
    open spec fn partial_cmp_spec(&self, other: &LogIOId) -> Option<core::cmp::Ordering> {
        match <CommittedVoteOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&self.committed_vote, &other.committed_vote) { Some(core::cmp::Ordering::Equal) => <Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&self.log_id, &other.log_id), o => o }
    }
}

} // verus!
