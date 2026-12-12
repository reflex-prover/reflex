//! Port of raft-rs `src/quorum/joint.rs` (pinned: third_party/raft-rs.lock).
//! Seeded verbatim by scripts/port_seed.py (import re-anchoring only);
//! every further edit is logged in docs/ghost-log/raftrs/port-audit.md §4.
//! Measure against the original with scripts/port_diff.sh.

// Copyright 2020 TiKV Project Authors. Licensed under Apache-2.0.

use super::{AckedIndexer, VoteResult};
use crate::ports::raftrs::util::Union;
use crate::ports::raftrs::HashSet;
use crate::ports::raftrs::MajorityConfig;
use crate::ports::raftrs::shims::cmp;
use vstd::prelude::*;

verus! {

broadcast use {crate::ports::raftrs::shims::fx::axiom_fx_builds_valid_hashers, crate::ports::hash_wf::group_tables_wf}; // group_tables_wf: [trusted, Verus 0.2026.12] see ports/hash_wf.rs // [port, T7] the hasher's validity axiom

/// A configuration of two groups of (possibly overlapping) majority configurations.
/// Decisions require the support of both majorities.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Configuration {
    pub(crate) incoming: MajorityConfig,
    pub(crate) outgoing: MajorityConfig,
}

impl Configuration {
    /// [port, A3] The two halves as seen by specifications (the fields are
    /// crate-private, which Verus reads as opaque outside this module).
    pub closed spec fn incoming_view(&self) -> Set<u64> {
        self.incoming.voters_view()
    }

    pub closed spec fn outgoing_view(&self) -> Set<u64> {
        self.outgoing.voters_view()
    }

    /// [A10] The two views are the halves' own (for callers outside this module).
    pub(crate) proof fn lemma_views(&self)
        ensures self.incoming_view() == self.incoming.voters_view(), self.outgoing_view() == self.outgoing.voters_view(),
    {
    }

    /// [A13] Whether the incoming half is empty (the Changer's "removed all voters").
    // [port, T3] `incoming.is_empty()` with a contract
    pub fn incoming_is_empty(&self) -> (b: bool)
        ensures b == (self.incoming_view() == Set::<u64>::empty()),
    {
        let b = (*self.incoming).is_empty();
        proof { if b { self.incoming.voters_view().lemma_len0_is_empty(); } }
        b
    }

    /// [port, A3] Whether the outgoing half is empty, i.e. the configuration
    /// is not joint (what `RawNode::new_gated` checks).
    pub fn outgoing_is_empty(&self) -> (b: bool)
        ensures b == (self.outgoing_view() == Set::<u64>::empty()),
    {
        let b = (*self.outgoing).is_empty();
        proof {
            if b {
                self.outgoing.voters_view().lemma_len0_is_empty();
                assert(self.outgoing.voters_view() =~= Set::<u64>::empty());
            } else {
                assert(Set::<u64>::empty().len() == 0);
            }
        }
        b
    }

    /// Creates a new configuration using the given IDs.
    pub fn new(voters: HashSet<u64>) -> Configuration {
        Configuration {
            incoming: MajorityConfig::new(voters),
            outgoing: MajorityConfig::default(),
        }
    }

    #[cfg(test)]
    pub(crate) fn new_joint_from_majorities(
        incoming: MajorityConfig,
        outgoing: MajorityConfig,
    ) -> Self {
        Self { incoming, outgoing }
    }

    /// Creates an empty configuration with given capacity.
    pub fn with_capacity(cap: usize) -> (out: Configuration)
        ensures out.incoming_view() == Set::<u64>::empty(), out.outgoing_view() == Set::<u64>::empty(), // [A11-2]
    {
        Configuration {
            incoming: MajorityConfig::with_capacity(cap),
            outgoing: MajorityConfig::with_capacity(0), // [port, T3] `MajorityConfig::default()` (a derived `Default` has no contract)
        }
    }

    /// Returns the largest committed index for the given joint quorum. An index is
    /// jointly committed if it is committed in both constituent majorities.
    ///
    /// The bool flag indicates whether the index is computed by group commit algorithm
    /// successfully. It's true only when both majorities use group commit.
    pub fn committed_index(&self, use_group_commit: bool, l: &impl AckedIndexer) -> (r: (u64, bool))
        ensures
            // [port, A3] the answer is acknowledged by a majority of the incoming half
            // ([A7-3] with or without group commit) and [A9-2] of the outgoing half
            // when there is one (the minimum of the two halves' answers)
            self.incoming_view().len() > 0 ==>
                exists|w: Set<u64>| #[trigger] w.subset_of(self.incoming_view())
                    && w.len() >= self.incoming_view().len() / 2 + 1
                    && forall|v: u64| #[trigger] w.contains(v) ==> super::acked_idx(l, v) >= r.0,
            self.outgoing_view().len() > 0 ==>
                exists|w: Set<u64>| #[trigger] w.subset_of(self.outgoing_view())
                    && w.len() >= self.outgoing_view().len() / 2 + 1
                    && forall|v: u64| #[trigger] w.contains(v) ==> super::acked_idx(l, v) >= r.0,
    {
        let (i_idx, i_use_gc) = self.incoming.committed_index(use_group_commit, l);
        let (o_idx, o_use_gc) = self.outgoing.committed_index(use_group_commit, l);
        (cmp::min(i_idx, o_idx), i_use_gc && o_use_gc)
    }

    /// Takes a mapping of voters to yes/no (true/false) votes and returns a result
    /// indicating whether the vote is pending, lost, or won. A joint quorum requires
    /// both majority quorums to vote in favor.
    pub fn vote_result(&self, check: impl Fn(u64) -> Option<bool>, Ghost(f): Ghost<spec_fn(u64) -> Option<bool>>) -> (r: VoteResult)
        requires
            forall|id: u64| #[trigger] check.requires((id,)),
            forall|id: u64, o: Option<bool>| #[trigger] check.ensures((id,), o) ==> o == f(id),
        ensures
            // [port, A3 / A9-2] a joint win is exactly a win of both halves (an empty
            // half wins by convention: a stable configuration is decided by the incoming one)
            r == VoteResult::Won <==> ((self.incoming_view().len() == 0
                || super::majority::granted_set(self.incoming_view(), f).len() >= self.incoming_view().len() / 2 + 1)
                && (self.outgoing_view().len() == 0
                || super::majority::granted_set(self.outgoing_view(), f).len() >= self.outgoing_view().len() / 2 + 1)),
    {
        let i = self.incoming.vote_result(&check, Ghost(f));
        let o = self.outgoing.vote_result(check, Ghost(f));
        match (i, o) {
            // It won if won in both.
            (VoteResult::Won, VoteResult::Won) => VoteResult::Won,
            // It lost if lost in either.
            (VoteResult::Lost, _) | (_, VoteResult::Lost) => VoteResult::Lost,
            // It remains pending if pending in both or just won in one side.
            _ => VoteResult::Pending,
        }
    }

    /// Clears all IDs.
    pub fn clear(&mut self) {
        self.incoming.clear();
        self.outgoing.clear();
    }

    /// Returns true if (and only if) there is only one voting member
    /// (i.e. the leader) in the current configuration.
    // [A8] with no outgoing half (the gate): exactly one voter
    pub fn is_singleton(&self) -> (r: bool)
        ensures self.outgoing_view().len() == 0 ==> r == (self.incoming_view().len() == 1),
    {
        self.outgoing.is_empty() && self.incoming.len() == 1
    }

    /// [0b-0] The incoming voter count (what `Raft::valid_incoming` decides
    /// `singleton_persisted` from).
    pub fn incoming_len(&self) -> (n: usize)
        ensures n == self.incoming_view().len(),
    {
        self.incoming.len()
    }

    /// Returns an iterator over two hash set without cloning.
    pub fn ids(&self) -> Union<'_> {
        Union::new(&*self.incoming, &*self.outgoing) // [port, T3] explicit deref (no deref coercion in Verus)
    }

    /// Check if an id is a voter.
    #[inline]
    pub fn contains(&self, id: u64) -> (r: bool)
        ensures r == (self.incoming_view().contains(id) || self.outgoing_view().contains(id)), // [A9]
    {
        self.incoming.contains(&id) || self.outgoing.contains(&id)
    }

    /// Describe returns a (multi-line) representation of the commit indexes for the
    /// given lookuper.
    #[cfg(test)]
    pub(crate) fn describe(&self, l: &impl AckedIndexer) -> String {
        MajorityConfig::new(self.ids().iter().collect()).describe(l)
    }
}

} // verus!
