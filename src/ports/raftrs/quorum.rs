//! Port of raft-rs `src/quorum.rs` (pinned: third_party/raft-rs.lock).
//! Seeded verbatim by scripts/port_seed.py (import re-anchoring only);
//! every further edit is logged in docs/ghost-log/raftrs/port-audit.md §4.
//! Measure against the original with scripts/port_diff.sh.

// Copyright 2020 TiKV Project Authors. Licensed under Apache-2.0.
#[cfg(test)]
pub mod datadriven_test;
pub mod joint;
pub mod majority;

use std::collections::HashMap;
use std::fmt::{self, Debug, Display, Formatter};
use vstd::prelude::*;

verus! {


broadcast use crate::ports::hash_wf::group_tables_wf; // [trusted, Verus 0.2026.12] see ports/hash_wf.rs
/// VoteResult indicates the outcome of a vote.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Structural)] // [port, T9] Structural: exec `==` visible to specs
pub enum VoteResult {
    /// Pending indicates that the decision of the vote depends on future
    /// votes, i.e. neither "yes" or "no" has reached quorum yet.
    Pending,
    // Lost indicates that the quorum has voted "no".
    Lost,
    // Won indicates that the quorum has voted "yes".
    Won,
}

} // verus!

impl Display for VoteResult {
    #[inline]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self {
            VoteResult::Won => write!(f, "VoteWon"),
            VoteResult::Lost => write!(f, "VoteLost"),
            VoteResult::Pending => write!(f, "VotePending"),
        }
    }
}

verus! {

/// Index is a Raft log position.
#[derive(Clone, Copy)]
pub struct Index {
    pub index: u64,
    pub group_id: u64,
}

/// proto-style default (hand-written: derived `Default` is external to Verus).
impl Default for Index {
    fn default() -> (out: Index)
        ensures out.index == 0, out.group_id == 0,
    {
        Index { index: 0, group_id: 0 }
    }
}

} // verus!

impl Display for Index {
    #[inline]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        match self.group_id {
            0 => match self.index {
                u64::MAX => write!(f, "∞"),
                index => write!(f, "{index}"),
            },
            group_id => match self.index {
                u64::MAX => write!(f, "[{group_id}]∞"),
                index => write!(f, "[{group_id}]{index}"),
            },
        }
    }
}

impl Debug for Index {
    #[inline]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        Display::fmt(self, f)
    }
}

verus! {

pub trait AckedIndexer {
    /// [port, A3] The answer `acked_index` gives, as a spec.
    spec fn spec_acked_index(&self, voter_id: u64) -> Option<Index>;
    fn acked_index(&self, voter_id: u64) -> (r: Option<Index>)
        ensures r == self.spec_acked_index(voter_id);
}

/// [port, A3] The acknowledged position of a voter, 0 when unknown (what
/// `committed_index` counts).
pub open spec fn acked_idx<L: AckedIndexer>(l: &L, voter_id: u64) -> u64 {
    match l.spec_acked_index(voter_id) {
        Some(i) => i.index,
        None => 0,
    }
}

pub type AckIndexer = HashMap<u64, Index>;

impl AckedIndexer for AckIndexer {
    open spec fn spec_acked_index(&self, voter: u64) -> Option<Index> {
        if self@.contains_key(voter) { Some(self@[voter]) } else { None }
    }
    #[inline]
    fn acked_index(&self, voter: u64) -> (r: Option<Index>)
        ensures r == self.spec_acked_index(voter),
    {
        // [port, T3] `.cloned()` as a match (Index is Copy)
        match self.get(&voter) { Some(i) => Some(*i), None => None }
    }
}

} // verus!
