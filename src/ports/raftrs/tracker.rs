//! Port of raft-rs `src/tracker.rs` (pinned: third_party/raft-rs.lock).
//! Seeded verbatim by scripts/port_seed.py (import re-anchoring only);
//! every further edit is logged in docs/ghost-log/raftrs/port-audit.md §4.
//! Measure against the original with scripts/port_diff.sh.

// Copyright 2019 TiKV Project Authors. Licensed under Apache-2.0.

// Copyright 2015 The etcd Authors
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

mod inflights;
mod progress;
mod state;

pub use self::inflights::Inflights;
pub use self::progress::Progress;
pub use self::state::ProgressState;

use crate::ports::raftrs::confchange::{MapChange, MapChangeType};
use crate::ports::raftrs::eraftpb::ConfState;
use crate::ports::raftrs::quorum::{AckedIndexer, Index, VoteResult};
use crate::ports::raftrs::{DefaultHashBuilder, HashMap, HashSet, JointConfig};
use std::fmt::Debug;
use crate::ports::raftrs::shims::{keys_of, set_to_vec};
use vstd::prelude::*;

verus! {

broadcast use {crate::ports::raftrs::shims::fx::axiom_fx_builds_valid_hashers, crate::ports::hash_wf::group_tables_wf}; // group_tables_wf: [trusted, Verus 0.2026.12] see ports/hash_wf.rs // [port, T7] the hasher's validity axiom

/// Config reflects the configuration tracked in a ProgressTracker.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
// [port, T9] fields `pub` (`auto_leave` appears in `commit_apply`'s contract)
pub struct Configuration {
    pub voters: JointConfig,
    /// Learners is a set of IDs corresponding to the learners active in the
    /// current configuration.
    ///
    /// Invariant: Learners and Voters does not intersect, i.e. if a peer is in
    /// either half of the joint config, it can't be a learner; if it is a
    /// learner it can't be in either half of the joint config. This invariant
    /// simplifies the implementation since it allows peers to have clarity about
    /// its current role without taking into account joint consensus.
    pub learners: HashSet<u64>,
    /// When we turn a voter into a learner during a joint consensus transition,
    /// we cannot add the learner directly when entering the joint state. This is
    /// because this would violate the invariant that the intersection of
    /// voters and learners is empty. For example, assume a Voter is removed and
    /// immediately re-added as a learner (or in other words, it is demoted):
    ///
    /// Initially, the configuration will be
    ///
    ///   voters:   {1 2 3}
    ///   learners: {}
    ///
    /// and we want to demote 3. Entering the joint configuration, we naively get
    ///
    ///   voters:   {1 2} & {1 2 3}
    ///   learners: {3}
    ///
    /// but this violates the invariant (3 is both voter and learner). Instead,
    /// we get
    ///
    ///   voters:   {1 2} & {1 2 3}
    ///   learners: {}
    ///   next_learners: {3}
    ///
    /// Where 3 is now still purely a voter, but we are remembering the intention
    /// to make it a learner upon transitioning into the final configuration:
    ///
    ///   voters:   {1 2}
    ///   learners: {3}
    ///   next_learners: {}
    ///
    /// Note that next_learners is not used while adding a learner that is not
    /// also a voter in the joint config. In this case, the learner is added
    /// right away when entering the joint configuration, so that it is caught up
    /// as soon as possible.
    pub learners_next: HashSet<u64>,
    /// True if the configuration is joint and a transition to the incoming
    /// configuration should be carried out automatically by Raft when this is
    /// possible. If false, the configuration will be joint until the application
    /// initiates the transition manually.
    pub auto_leave: bool,
}

// getset `#[get = "pub"]` getters, written out (audit §4, T9).
impl Configuration {
    pub fn voters(&self) -> &JointConfig { &self.voters }
    pub fn learners(&self) -> &HashSet<u64> { &self.learners }
    pub fn learners_next(&self) -> &HashSet<u64> { &self.learners_next }
    pub fn auto_leave(&self) -> &bool { &self.auto_leave }
}

} // verus!

// Display and crate::ports::raftrs::itertools used only for test
#[cfg(test)]
impl std::fmt::Display for Configuration {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        use itertools::Itertools;
        if self.voters.outgoing.is_empty() {
            write!(f, "voters={}", self.voters.incoming)?
        } else {
            write!(
                f,
                "voters={}&&{}",
                self.voters.incoming, self.voters.outgoing
            )?
        }
        if !self.learners.is_empty() {
            write!(
                f,
                " learners=({})",
                self.learners
                    .iter()
                    .sorted_by(|&a, &b| a.cmp(b))
                    .map(|x| x.to_string())
                    .collect::<Vec<String>>()
                    .join(" ")
            )?
        }
        if !self.learners_next.is_empty() {
            write!(
                f,
                " learners_next=({})",
                self.learners_next
                    .iter()
                    .map(|x| x.to_string())
                    .collect::<Vec<String>>()
                    .join(" ")
            )?
        }
        if self.auto_leave {
            write!(f, " autoleave")?
        }
        Ok(())
    }
}

// [port, A2] `Configuration::new` takes `impl IntoIterator` (outside the Verus
// subset) and has no non-test caller; it stays outside the verified region.
impl Configuration {
    /// Create a new configuration with the given configuration.
    pub fn new(
        voters: impl IntoIterator<Item = u64>,
        learners: impl IntoIterator<Item = u64>,
    ) -> Self {
        Self {
            voters: JointConfig::new(voters.into_iter().collect()),
            auto_leave: false,
            learners: learners.into_iter().collect(),
            // [port, T7] the port's hasher (fxhash, §9.2)
            learners_next: HashSet::default(),
        }
    }

}

verus! {

impl Configuration {
    fn with_capacity(voters: usize, learners: usize) -> (out: Self)
        ensures // [A11-2] an empty configuration (what `restore_gated` starts from)
            out.voters.incoming_view() == Set::<u64>::empty(), out.voters.outgoing_view() == Set::<u64>::empty(),
            out.learners@ == Set::<u64>::empty(), out.learners_next@ == Set::<u64>::empty(), !out.auto_leave,
    {
        Self {
            voters: JointConfig::with_capacity(voters),
            // [port, T7] `with_capacity_and_hasher(.., DefaultHashBuilder::default())`: std hasher
            learners: HashSet::with_capacity_and_hasher(learners, DefaultHashBuilder::default()),
            learners_next: HashSet::with_capacity_and_hasher(0, DefaultHashBuilder::default()), // [port, T3] `HashSet::default()` (a derived `Default` has no contract)
            auto_leave: false,
        }
    }

    /// Create a new `ConfState` from the configuration itself.
    /// [A10] The `ConfState` carries the configuration's sets (in some order).
    pub fn to_conf_state(&self) -> (state: ConfState)
        ensures
            state.voters@.to_set() == self.voters.incoming_view(),
            state.voters_outgoing@.to_set() == self.voters.outgoing_view(),
            state.learners@.to_set() == self.learners@,
            state.learners_next@.to_set() == self.learners_next@,
            state.auto_leave == self.auto_leave,
    {
        proof { self.voters.lemma_views(); }
        // Note: Different from etcd, we don't sort.
        let mut state = ConfState::default();
        state.set_voters(self.voters.incoming.raw_slice());
        state.set_voters_outgoing(self.voters.outgoing.raw_slice());
        state.set_learners(set_to_vec(&self.learners)); // [port, T3] `iter().cloned().collect()`
        state.set_learners_next(set_to_vec(&self.learners_next));
        state.auto_leave = self.auto_leave;
        state
    }

    fn clear(&mut self) {
        self.voters.clear();
        self.learners.clear();
        self.learners_next.clear();
        self.auto_leave = false;
    }
}

pub type ProgressMap = HashMap<u64, Progress>;

impl AckedIndexer for ProgressMap {
    open spec fn spec_acked_index(&self, voter_id: u64) -> Option<Index> {
        if self@.contains_key(voter_id) {
            Some(Index { index: self@[voter_id].matched, group_id: self@[voter_id].commit_group_id })
        } else {
            None
        }
    }
    fn acked_index(&self, voter_id: u64) -> (r: Option<Index>)
        ensures r == self.spec_acked_index(voter_id),
    {
        // [port, T3] `Option::map(closure)` as a match
        match self.get(&voter_id) {
            Some(p) => Some(Index {
                index: p.matched,
                group_id: p.commit_group_id,
            }),
            None => None,
        }
    }
}

/// `ProgressTracker` contains several `Progress`es,
/// which could be `Leader`, `Follower` and `Learner`.
// [port, T9] Fields made `pub`: Verus treats a struct with any private field
// as opaque to open specifications, and the specifications in raft.rs need
// to talk about the progress map. Widening visibility breaks no caller.
#[derive(Clone)]
pub struct ProgressTracker {
    pub progress: ProgressMap,

    /// The current configuration state of the cluster.
    pub conf: Configuration,
    #[doc(hidden)]
    pub votes: HashMap<u64, bool>,
    pub max_inflight: usize,

    pub group_commit: bool,
}

impl ProgressTracker {
    /// [port, A2] Every tracked progress is well-formed and the inflight
    /// window size fits `Inflights::new`'s bound.
    pub open spec fn wf(&self) -> bool {
        &&& self.max_inflight <= usize::MAX / 2
        &&& forall|id: u64| #[trigger] self.progress@.contains_key(id) ==> self.progress@[id].wf()
    }
}

// getset getters, written out (audit §4, T9).
impl ProgressTracker {
    pub fn conf(&self) -> (out: &Configuration) ensures *out == self.conf { &self.conf }
    #[doc(hidden)]
    pub fn votes(&self) -> &HashMap<u64, bool> { &self.votes }
    pub(crate) fn max_inflight(&self) -> &usize { &self.max_inflight }
}

impl ProgressTracker {
    /// Creates a new ProgressTracker.
    pub fn new(max_inflight: usize) -> (out: Self)
        requires max_inflight <= usize::MAX / 2,
        ensures out.wf(),
    {
        Self::with_capacity(0, 0, max_inflight)
    }

    /// Create a progress set with the specified sizes already reserved.
    pub fn with_capacity(voters: usize, learners: usize, max_inflight: usize) -> (out: Self)
        requires max_inflight <= usize::MAX / 2,
        ensures out.wf(), out.group_commit == false, out.max_inflight == max_inflight,
            // [A11-2] empty: what `restore_gated` starts from
            out.progress@ == Map::<u64, Progress>::empty(), out.votes@ == Map::<u64, bool>::empty(),
            out.conf.voters.incoming_view() == Set::<u64>::empty(), out.conf.voters.outgoing_view() == Set::<u64>::empty(),
            out.conf.learners@ == Set::<u64>::empty(), out.conf.learners_next@ == Set::<u64>::empty(), !out.conf.auto_leave,
    {
        ProgressTracker {
            // [port, T7] `with_capacity_and_hasher(.., DefaultHashBuilder::default())`: std hasher
            progress: HashMap::with_capacity_and_hasher(voters.saturating_add(learners), DefaultHashBuilder::default()), // [port, T3] a capacity hint; `voters + learners` is raft-rs's latent overflow
            conf: Configuration::with_capacity(voters, learners),
            votes: HashMap::with_capacity_and_hasher(voters, DefaultHashBuilder::default()),
            max_inflight,
            group_commit: false,
        }
    }

    /// Configures group commit.
    pub fn enable_group_commit(&mut self, enable: bool)
        ensures *self == (ProgressTracker { group_commit: enable, ..*old(self) }),
    {
        self.group_commit = enable;
    }

    /// Whether enable group commit.
    pub fn group_commit(&self) -> (r: bool)
        ensures r == self.group_commit,
    {
        self.group_commit
    }

    /// [A10] Trusted body (`HashMap::clear` / `HashSet::clear` reached through
    /// `DerefMut` have no vstd model here): the tracker is emptied, what
    /// `confchange::restore` starts from.
    #[verifier::external_body]
    pub(crate) fn clear(&mut self)
        ensures
            self.wf(),
            self.progress@ == Map::<u64, Progress>::empty(),
            self.votes@ == Map::<u64, bool>::empty(),
            self.conf.voters.incoming_view() == Set::<u64>::empty(),
            self.conf.voters.outgoing_view() == Set::<u64>::empty(),
            self.conf.learners@ == Set::<u64>::empty(),
            self.conf.learners_next@ == Set::<u64>::empty(),
            !self.conf.auto_leave,
            self.max_inflight == old(self).max_inflight,
            self.group_commit == old(self).group_commit,
    {
        self.progress.clear();
        self.conf.clear();
        self.votes.clear();
    }

    /// Returns true if (and only if) there is only one voting member
    /// (i.e. the leader) in the current configuration.
    pub fn is_singleton(&self) -> (r: bool)
        ensures self.conf.voters.outgoing_view().len() == 0 ==> r == (self.conf.voters.incoming_view().len() == 1), // [A8]
    {
        self.conf.voters.is_singleton()
    }

    /// Grabs a reference to the progress of a node.
    #[inline]
    pub fn get(&self, id: u64) -> (r: Option<&Progress>)
        ensures
            r.is_some() == self.progress@.contains_key(id),
            r.is_some() ==> *r.unwrap() == self.progress@[id],
    {
        self.progress.get(&id)
    }

    /// Grabs a mutable reference to the progress of a node.
    /// [port, A2] final-style contract (see `shims::get_mut`): the reference
    /// starts at the stored progress and the map keeps whatever the caller left.
    #[inline]
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub fn get_mut(&mut self, id: u64) -> (r: Option<&mut Progress>)
        ensures
            r.is_some() == old(self).progress@.contains_key(id),
            r.is_some() ==> *r.unwrap() == old(self).progress@[id]
                && final(self).progress@ == old(self).progress@.insert(id, *final(r.unwrap())),
            r.is_none() ==> final(self).progress@ == old(self).progress@,
            *final(self) == (ProgressTracker { progress: final(self).progress, ..*old(self) }),
            // well-formedness survives the borrow when the caller leaves a well-formed progress
            r.is_some() ==> final(self).progress@.dom() == old(self).progress@.dom(),
            r.is_some() && old(self).wf() && (*final(r.unwrap())).wf() ==> final(self).wf(),
    {
        proof { crate::ports::raftrs::shims::axiom_key_of::<u64>(&id); }
        self.progress.get_mut(&id)
    }

    /// [port, A2] Well-formedness survives writing back one well-formed
    /// progress under an existing key (the `get_mut` loops' step lemma).
    pub proof fn lemma_wf_insert(t0: ProgressTracker, t1: ProgressTracker, id: u64, pr: Progress)
        requires
            t0.wf(),
            t0.progress@.contains_key(id),
            t1.progress@ == t0.progress@.insert(id, pr),
            t1.max_inflight == t0.max_inflight,
            pr.wf(),
        ensures t1.wf(), t1.progress@.dom() == t0.progress@.dom(),
    {
        assert forall|k: u64| #[trigger] t1.progress@.contains_key(k) implies t1.progress@[k].wf() by {
            if k != id { assert(t0.progress@.contains_key(k)); }
        }
        assert(t1.progress@.dom() =~= t0.progress@.dom());
    }

    /// Returns an iterator across all the nodes and their progress.
    ///
    /// **Note:** Do not use this for majority/quorum calculation. The Raft node may be
    /// transitioning to a new configuration and have two quorums. Use `has_quorum` instead.
    #[inline]
    // [port, T3] concrete iterator type instead of `impl ExactSizeIterator`
    // (named lifetime: the verus! parser rejects `'_` here)
    pub fn iter<'a>(&'a self) -> std::collections::hash_map::Iter<'a, u64, Progress> {
        self.progress.iter()
    }

}

} // verus!

// [port, A2] `iter_mut` (an iterator of `&mut Progress`) cannot be modelled;
// the verified callers in raft.rs iterate a key snapshot + `get_mut` instead
// (T3). Kept outside the verified region for API compatibility.
impl ProgressTracker {
    /// Returns a mutable iterator across all the nodes and their progress.
    ///
    /// **Note:** Do not use this for majority/quorum calculation. The Raft node may be
    /// transitioning to a new configuration and have two quorums. Use `has_quorum` instead.
    #[inline]
    pub fn iter_mut(&mut self) -> impl ExactSizeIterator<Item = (&u64, &mut Progress)> {
        self.progress.iter_mut()
    }
}

verus! {

impl ProgressTracker {

    /// Returns the maximal committed index for the cluster. The bool flag indicates whether
    /// the index is computed by group commit algorithm successfully.
    ///
    /// Eg. If the matched indexes are `[2,2,2,4,5]`, it will return `2`.
    /// If the matched indexes and groups are `[(1, 1), (2, 2), (3, 2)]`, it will return `1`.
    // [port, A3] Inside the gate (simple configuration) the result is
    // acknowledged by a majority of the voters: the quorum witness of the
    // spec's LAdvanceCommitIndex. [A7-3] Group commit only lowers the answer.
    pub fn maximal_committed_index(&mut self) -> (r: (u64, bool))
        ensures
            *self == *old(self),
            Self::committed_witness(self.conf.voters.incoming_view(), self.progress@, r.0),
            Self::committed_witness(self.conf.voters.outgoing_view(), self.progress@, r.0), // [A9-2]
    {
        let r = self.conf
            .voters
            .committed_index(self.group_commit, &self.progress);
        proof {
            Self::lemma_committed_witness(self.conf.voters.incoming_view(), &self.progress, r.0);
            Self::lemma_committed_witness(self.conf.voters.outgoing_view(), &self.progress, r.0);
        }
        r
    }

    /// [A9-2] `idx` is acknowledged by a majority of `voters` (a non-empty half): a set
    /// of voters whose matched position reaches it.
    pub open spec fn committed_witness(voters: Set<u64>, progress: Map<u64, Progress>, idx: u64) -> bool {
        voters.len() > 0 ==>
            exists|w: Set<u64>| #[trigger] w.subset_of(voters)
                && w.len() >= voters.len() / 2 + 1
                && forall|v: u64| #[trigger] w.contains(v) ==> (idx > 0 ==> progress.contains_key(v) && progress[v].matched >= idx)
    }

    proof fn lemma_committed_witness(voters: Set<u64>, progress: &ProgressMap, idx: u64)
        requires
            voters.len() > 0 ==>
                exists|w: Set<u64>| #[trigger] w.subset_of(voters)
                    && w.len() >= voters.len() / 2 + 1
                    && forall|v: u64| #[trigger] w.contains(v) ==> crate::ports::raftrs::quorum::acked_idx(progress, v) >= idx,
        ensures Self::committed_witness(voters, progress@, idx),
    {
        if voters.len() > 0 {
            let w = choose|w: Set<u64>| #[trigger] w.subset_of(voters)
                && w.len() >= voters.len() / 2 + 1
                && forall|v: u64| #[trigger] w.contains(v) ==> crate::ports::raftrs::quorum::acked_idx(progress, v) >= idx;
            assert forall|v: u64| #[trigger] w.contains(v) implies (idx > 0 ==> progress@.contains_key(v) && progress@[v].matched >= idx) by {
                assert(crate::ports::raftrs::quorum::acked_idx(progress, v) >= idx);
            }
        }
    }

    /// Prepares for a new round of vote counting via recordVote.
    pub fn reset_votes(&mut self)
        ensures
            *self == (ProgressTracker { votes: self.votes, ..*old(self) }),
            self.votes@ == Map::<u64, bool>::empty(),
    {
        self.votes.clear();
    }

    /// Records that the node with the given id voted for this Raft
    /// instance if v == true (and declined it otherwise).
    // [port, T3/A3] `entry(id).or_insert(vote)` as the check-then-insert it
    // is (the Entry API has no vstd specification); the first vote recorded
    // for an id is the one that counts.
    pub fn record_vote(&mut self, id: u64, vote: bool)
        ensures
            *self == (ProgressTracker { votes: self.votes, ..*old(self) }),
            self.votes@ == (if old(self).votes@.contains_key(id) { old(self).votes@ } else { old(self).votes@.insert(id, vote) }),
    {
        if !self.votes.contains_key(&id) {
            self.votes.insert(id, vote);
        }
    }

    /// TallyVotes returns the number of granted and rejected Votes, and whether the
    /// election outcome is known.
    pub fn tally_votes(&self) -> (r: (usize, usize, VoteResult))
        ensures r.2 == VoteResult::Won <==> Self::joint_won_spec(self.conf.voters, self.votes@),
    {
        // Make sure to populate granted/rejected correctly even if the Votes slice
        // contains members no longer part of the configuration. This doesn't really
        // matter in the way the numbers are used (they're informational), but might
        // as well get it right.
        let (mut granted, mut rejected) = (0usize, 0usize); // [port, T9] literal types (loop invariant)
        // [port, T3] `for .. in &self.votes` as `.iter()` (the &HashMap IntoIterator has no vstd spec)
        for kv in it: self.votes.iter()
            invariant
                granted + rejected <= it.index(),
                it.seq().len() == self.votes.len(),
        {
            let (id, vote) = kv; // (tuple patterns are not accepted in Verus for-loop heads)
            // [port, T3] `continue` (unsupported in Verus for-loops) as an if-guard
            if self.conf.voters.contains(*id) {
                if *vote {
                    granted += 1;
                } else {
                    rejected += 1;
                }
            }
        }
        let result = self.vote_result(&self.votes);
        (granted, rejected, result)
    }

    /// Returns the Candidate's eligibility in the current election.
    ///
    /// If it is still eligible, it should continue polling nodes and checking.
    /// Eventually, the election will result in this returning either `Elected`
    /// or `Ineligible`, meaning the election can be concluded.
    /// [A9-2] The nodes the tracker follows: the voters of both halves and the
    /// learners (a staged learner, `learners_next`, is a voter of the outgoing half).
    pub open spec fn tracked_ids(&self) -> Set<u64> {
        self.conf.voters.incoming_view().union(self.conf.voters.outgoing_view()).union(self.conf.learners@)
    }

    /// [A9-2] The shape of a configuration raft-rs's `Changer` accepts and returns
    /// (`check_invariants`), with the progress table it goes with: a progress exactly
    /// for the tracked nodes; learners are no voters; a staged learner is a voter of
    /// the outgoing half only, and not yet a learner; a stable configuration stages
    /// nothing and leaves nothing automatically.
    pub open spec fn conf_shape_ok(&self) -> bool {
        let inc = self.conf.voters.incoming_view();
        let out = self.conf.voters.outgoing_view();
        let l = self.conf.learners@;
        let ln = self.conf.learners_next@;
        &&& self.progress@.dom() == self.tracked_ids()
        &&& l.disjoint(inc) && l.disjoint(out)
        &&& ln.subset_of(out) && ln.disjoint(inc) && ln.disjoint(l)
        &&& out == Set::<u64>::empty() ==> ln == Set::<u64>::empty() && !self.conf.auto_leave
    }

    /// [A9-2] `q` holds a majority of `voters` (or the set is empty: raft-rs's
    /// convention for the missing half of a stable configuration).
    pub open spec fn majority_spec(voters: Set<u64>, q: Set<u64>) -> bool {
        voters.len() == 0 || voters.filter(|id: u64| q.contains(id)).len() >= voters.len() / 2 + 1
    }

    /// [A9-2] `q` is a quorum of the joint configuration: a majority of each half.
    pub open spec fn quorum_spec(conf: JointConfig, q: Set<u64>) -> bool {
        Self::majority_spec(conf.incoming_view(), q) && Self::majority_spec(conf.outgoing_view(), q)
    }

    /// [port, A3] What a Won tally says about the vote map: the voters that
    /// granted are a majority of the voter set (or the set is empty).
    pub open spec fn won_spec(voters: Set<u64>, votes: Map<u64, bool>) -> bool {
        voters.len() == 0 || voters.filter(|id: u64| votes.contains_key(id) && votes[id]).len() >= voters.len() / 2 + 1
    }

    /// [A9-2] A Won tally of the joint configuration: both halves won (an empty
    /// outgoing half wins by convention).
    pub open spec fn joint_won_spec(conf: JointConfig, votes: Map<u64, bool>) -> bool {
        Self::won_spec(conf.incoming_view(), votes) && Self::won_spec(conf.outgoing_view(), votes)
    }

    pub fn vote_result(&self, votes: &HashMap<u64, bool>) -> (r: VoteResult)
        ensures r == VoteResult::Won <==> Self::joint_won_spec(self.conf.voters, votes@),
    {
        let ghost f = |id: u64| if votes@.contains_key(id) { Some(votes@[id]) } else { None::<bool> };
        // [port, T3] `votes.get(&id).cloned()` as a match (`Option::cloned` on a
        // borrowed bool has no exact vstd specification)
        let r = self.conf.voters.vote_result(
            |id: u64| -> (o: Option<bool>)
                ensures o == (if votes@.contains_key(id) { Some(votes@[id]) } else { None::<bool> })
            { match votes.get(&id) { Some(v) => Some(*v), None => None } },
            Ghost(f),
        );
        proof {
            let inc = self.conf.voters.incoming_view();
            let out = self.conf.voters.outgoing_view();
            assert(crate::ports::raftrs::quorum::majority::granted_set(inc, f) =~= inc.filter(|id: u64| votes@.contains_key(id) && votes@[id]));
            assert(crate::ports::raftrs::quorum::majority::granted_set(out, f) =~= out.filter(|id: u64| votes@.contains_key(id) && votes@[id]));
        }
        r
    }

    /// Determines if the current quorum is active according to the this raft node.
    /// Doing this will set the `recent_active` of each peer to false.
    ///
    /// This should only be called by the leader.
    pub fn quorum_recently_active(&mut self, perspective_of: u64) -> bool
        requires old(self).wf(),
        ensures self.wf(), self.progress@.dom() == old(self).progress@.dom(),
            // [A7-4] only `recent_active` moves
            *self == (ProgressTracker { progress: self.progress, ..*old(self) }),
            forall|id: u64| #[trigger] self.progress@.contains_key(id) ==>
                self.progress@[id] == (Progress { recent_active: self.progress@[id].recent_active, ..old(self).progress@[id] }),
    {
        broadcast use crate::ports::raftrs::shims::group_get_mut, crate::ports::hash_wf::group_hash_wf;
        // [port, T7] `with_capacity_and_hasher(.., DefaultHashBuilder::default())`: std hasher
        let mut active = HashSet::with_capacity_and_hasher(self.progress.len(), DefaultHashBuilder::default());
        // [port, T3] `for (id, pr) in &mut self.progress` (a `&mut` iterator) as a
        // key snapshot walked by index, each entry reached through `get_mut`.
        let ids = keys_of(&self.progress);
        let mut k: usize = 0;
        while k < ids.len()
            invariant
                k <= ids.len(),
                ids@.to_set() == self.progress@.dom(),
                self.wf(),
                self.conf == old(self).conf,
                self.group_commit == old(self).group_commit,
                *self == (ProgressTracker { progress: self.progress, ..*old(self) }),
                self.progress@.dom() == old(self).progress@.dom(),
                forall|id: u64| #[trigger] self.progress@.contains_key(id) ==>
                    self.progress@[id] == (Progress { recent_active: self.progress@[id].recent_active, ..old(self).progress@[id] }),
            decreases ids.len() - k,
        {
            let id = ids[k];
            k += 1;
            proof { assert(ids@.to_set().contains(id)); }
            let ghost before = self.progress@;
            let pr = self.progress.get_mut(&id).unwrap();
            if id == perspective_of {
                pr.recent_active = true;
                active.insert(id);
            } else if pr.recent_active {
                // It doesn't matter whether it's learner. As we calculate quorum
                // by actual ids instead of count.
                active.insert(id);
                pr.recent_active = false;
            }
            proof {
                // only `recent_active` changed on an existing key: same domain, still wf
                crate::ports::raftrs::shims::axiom_key_of::<u64>(&id);
                assert(self.progress@ == before.insert(id, self.progress@[id]));
                assert(self.progress@.dom() =~= before.dom());
                assert(self.progress@[id].wf());
                assert forall|x: u64| #[trigger] self.progress@.contains_key(x) implies
                    self.progress@[x] == (Progress { recent_active: self.progress@[x].recent_active, ..old(self).progress@[x] }) by {
                    if x != id { assert(self.progress@[x] == before[x]); }
                }
            }
        }
        self.has_quorum(&active)
    }

    /// Determine if a quorum is formed from the given set of nodes.
    ///
    /// This is the only correct way to verify you have reached a quorum for the whole group.
    #[inline]
    // [A8 / A9-2] Exactly whether the acknowledgers among the voters are a majority
    // of each half of the configuration.
    pub fn has_quorum(&self, potential_quorum: &HashSet<u64>) -> (r: bool)
        ensures r <==> Self::quorum_spec(self.conf.voters, potential_quorum@),
    {
        proof {
            let f = |id: u64| if potential_quorum@.contains(id) { Some(true) } else { None::<bool> };
            assert(crate::ports::raftrs::quorum::majority::granted_set(self.conf.voters.incoming_view(), f)
                =~= self.conf.voters.incoming_view().filter(|id: u64| potential_quorum@.contains(id)));
            assert(crate::ports::raftrs::quorum::majority::granted_set(self.conf.voters.outgoing_view(), f)
                =~= self.conf.voters.outgoing_view().filter(|id: u64| potential_quorum@.contains(id)));
        }
        self.conf
            .voters
            // [port, T3] `.get(&id).map(|_| true)` (Option::map closure) as a conditional
            .vote_result(
                |id: u64| -> (o: Option<bool>)
                    ensures o == (if potential_quorum@.contains(id) { Some(true) } else { None::<bool> })
                { if potential_quorum.contains(&id) { Some(true) } else { None } },
                Ghost(|id: u64| if potential_quorum@.contains(id) { Some(true) } else { None::<bool> }),
            )
            == VoteResult::Won
    }

    #[inline]
    pub(crate) fn progress(&self) -> (out: &ProgressMap)
        ensures *out == self.progress, // [A13] the Changer's change log reads it
    {
        &self.progress
    }

}

/// [A9] What a node newly added to the configuration starts with
/// (`Progress::new`, marked recently active): matched 0, so the leader's
/// match view (V2) does not record it.
pub open spec fn fresh_progress_ok(pr: Progress, next_idx: u64) -> bool {
    &&& pr.wf()
    &&& pr.matched == 0 && pr.next_idx == next_idx && pr.state == ProgressState::Probe && !pr.paused
    &&& pr.pending_snapshot == 0 && pr.pending_request_snapshot == 0 && pr.recent_active
}

/// [A9] One change of the log applied to the progress map.
pub open spec fn one_change(m0: Map<u64, Progress>, m1: Map<u64, Progress>, c: (u64, MapChangeType), next_idx: u64) -> bool {
    match c.1 {
        MapChangeType::Add => exists|pr: Progress| #[trigger] fresh_progress_ok(pr, next_idx) && m1 == m0.insert(c.0, pr),
        MapChangeType::Remove => m1 == m0.remove(c.0),
    }
}

/// [A9] The change log applied in order.
pub open spec fn applied_changes(m0: Map<u64, Progress>, m1: Map<u64, Progress>, changes: Seq<(u64, MapChangeType)>, next_idx: u64) -> bool
    decreases changes.len(),
{
    if changes.len() == 0 {
        m1 == m0
    } else {
        exists|mx: Map<u64, Progress>| #[trigger] one_change(m0, mx, changes[0], next_idx) && applied_changes(mx, m1, changes.skip(1), next_idx)
    }
}

pub proof fn lemma_applied_changes_push(m0: Map<u64, Progress>, m1: Map<u64, Progress>, m2: Map<u64, Progress>, cs: Seq<(u64, MapChangeType)>, c: (u64, MapChangeType), next_idx: u64)
    requires applied_changes(m0, m1, cs, next_idx), one_change(m1, m2, c, next_idx),
    ensures applied_changes(m0, m2, cs.push(c), next_idx),
    decreases cs.len(),
{
    let cs1 = cs.push(c);
    if cs.len() == 0 {
        assert(m1 == m0);
        assert(cs1[0] == c);
        assert(cs1.skip(1) =~= Seq::<(u64, MapChangeType)>::empty());
        assert(applied_changes(m2, m2, cs1.skip(1), next_idx));
        assert(one_change(m0, m2, cs1[0], next_idx) && applied_changes(m2, m2, cs1.skip(1), next_idx));
    } else {
        let mx = choose|mx: Map<u64, Progress>| #[trigger] one_change(m0, mx, cs[0], next_idx) && applied_changes(mx, m1, cs.skip(1), next_idx);
        lemma_applied_changes_push(mx, m1, m2, cs.skip(1), c, next_idx);
        assert(cs1.skip(1) =~= cs.skip(1).push(c));
        assert(cs1[0] == cs[0]);
        assert(one_change(m0, mx, cs1[0], next_idx) && applied_changes(mx, m2, cs1.skip(1), next_idx));
    }
}

/// [A9-2] The last change of the log that names `id`, if any (the change log is
/// applied in order, so it decides the node's entry).
pub open spec fn last_map_change(cs: Seq<(u64, MapChangeType)>, id: u64) -> Option<MapChangeType>
    decreases cs.len(),
{
    if cs.len() == 0 {
        None
    } else {
        match last_map_change(cs.skip(1), id) {
            Some(t) => Some(t),
            None => if cs[0].0 == id { Some(cs[0].1) } else { None },
        }
    }
}

/// [A9-2] A node's last change is one of the log's changes.
pub proof fn lemma_last_map_change_in(cs: Seq<(u64, MapChangeType)>)
    ensures forall|id: u64| #[trigger] last_map_change(cs, id) is Some ==>
        exists|k: int| 0 <= k < cs.len() && (#[trigger] cs[k]).0 == id && Some(cs[k].1) == last_map_change(cs, id),
    decreases cs.len(),
{
    if cs.len() > 0 {
        lemma_last_map_change_in(cs.skip(1));
        assert forall|id: u64| #[trigger] last_map_change(cs, id) is Some implies
            exists|k: int| 0 <= k < cs.len() && (#[trigger] cs[k]).0 == id && Some(cs[k].1) == last_map_change(cs, id) by {
            if last_map_change(cs.skip(1), id) is Some {
                let k = choose|k: int| 0 <= k < cs.skip(1).len() && (#[trigger] cs.skip(1)[k]).0 == id && Some(cs.skip(1)[k].1) == last_map_change(cs.skip(1), id);
                assert(cs[k + 1] == cs.skip(1)[k]);
            } else {
                assert(cs[0].0 == id);
            }
        }
    }
}

/// [A9-2] What applying a change log leaves in the progress map: a node's entry
/// is decided by its last change (added afresh, or removed), and untouched otherwise.
pub open spec fn changes_shape(m0: Map<u64, Progress>, m1: Map<u64, Progress>, cs: Seq<(u64, MapChangeType)>, next_idx: u64) -> bool {
    &&& forall|id: u64| #[trigger] m1.contains_key(id) <==> (match last_map_change(cs, id) {
            Some(MapChangeType::Add) => true,
            Some(MapChangeType::Remove) => false,
            None => m0.contains_key(id),
        })
    &&& forall|id: u64| #[trigger] m1.contains_key(id) && last_map_change(cs, id) is None ==> m1[id] == m0[id]
    &&& forall|id: u64| #[trigger] m1.contains_key(id) && last_map_change(cs, id) == Some(MapChangeType::Add) ==> fresh_progress_ok(m1[id], next_idx)
}

pub proof fn lemma_applied_changes_shape(m0: Map<u64, Progress>, m1: Map<u64, Progress>, cs: Seq<(u64, MapChangeType)>, next_idx: u64)
    requires applied_changes(m0, m1, cs, next_idx),
    ensures changes_shape(m0, m1, cs, next_idx),
    decreases cs.len(),
{
    if cs.len() == 0 {
        assert(m1 == m0);
    } else {
        let mx = choose|mx: Map<u64, Progress>| #[trigger] one_change(m0, mx, cs[0], next_idx) && applied_changes(mx, m1, cs.skip(1), next_idx);
        lemma_applied_changes_shape(mx, m1, cs.skip(1), next_idx);
        let rest = cs.skip(1);
        assert forall|id: u64| #[trigger] m1.contains_key(id) <==> (match last_map_change(cs, id) {
                Some(MapChangeType::Add) => true,
                Some(MapChangeType::Remove) => false,
                None => m0.contains_key(id),
            }) by {
            if last_map_change(rest, id) is None {
                match cs[0].1 {
                    MapChangeType::Add => {
                        let pr = choose|pr: Progress| #[trigger] fresh_progress_ok(pr, next_idx) && mx == m0.insert(cs[0].0, pr);
                        assert(mx.contains_key(id) <==> (id == cs[0].0 || m0.contains_key(id)));
                    }
                    MapChangeType::Remove => {
                        assert(mx.contains_key(id) <==> (id != cs[0].0 && m0.contains_key(id)));
                    }
                }
            }
        }
        assert forall|id: u64| #[trigger] m1.contains_key(id) && last_map_change(cs, id) is None implies m1[id] == m0[id] by {
            assert(last_map_change(rest, id) is None);
            assert(cs[0].0 != id);
            assert(m1[id] == mx[id]);
            match cs[0].1 {
                MapChangeType::Add => {
                    let pr = choose|pr: Progress| #[trigger] fresh_progress_ok(pr, next_idx) && mx == m0.insert(cs[0].0, pr);
                    assert(mx[id] == m0[id]);
                }
                MapChangeType::Remove => { assert(mx[id] == m0[id]); }
            }
        }
        assert forall|id: u64| #[trigger] m1.contains_key(id) && last_map_change(cs, id) == Some(MapChangeType::Add) implies fresh_progress_ok(m1[id], next_idx) by {
            if last_map_change(rest, id) is None {
                assert(cs[0].0 == id && cs[0].1 == MapChangeType::Add);
                let pr = choose|pr: Progress| #[trigger] fresh_progress_ok(pr, next_idx) && mx == m0.insert(cs[0].0, pr);
                assert(m1[id] == mx[id]);
                assert(mx[id] == pr);
            }
        }
    }
}

impl ProgressTracker {
    /// Applies configuration and updates progress map to match the configuration.
    // [A9] verified; [port, T3] `for (id, change_type) in changes` as an index loop
    pub fn apply_conf(&mut self, conf: Configuration, changes: MapChange, next_idx: u64)
        requires old(self).wf(), next_idx >= 1,
        ensures
            self.wf(),
            *self == (ProgressTracker { conf: conf, progress: self.progress, ..*old(self) }),
            applied_changes(old(self).progress@, self.progress@, changes@, next_idx),
    {
        self.conf = conf;
        let ghost m0 = self.progress@;
        let mut k: usize = 0;
        proof { assert(changes@.take(0) =~= Seq::<(u64, MapChangeType)>::empty()); }
        while k < changes.len()
            invariant
                self.wf(), k <= changes.len(), next_idx >= 1,
                *self == (ProgressTracker { conf: conf, progress: self.progress, ..*old(self) }),
                applied_changes(m0, self.progress@, changes@.take(k as int), next_idx),
            decreases changes.len() - k,
        {
            let ghost before = self.progress@;
            let (id, is_add) = (changes[k].0, changes[k].1 == MapChangeType::Add); // [port, T3] the pair by index
            if is_add {
                let mut pr = Progress::new(next_idx, self.max_inflight);
                // When a node is first added, we should mark it as recently active.
                // Otherwise, CheckQuorum may cause us to step down if it is invoked
                // before the added node has had a chance to communicate with us.
                pr.recent_active = true;
                self.progress.insert(id, pr);
                proof {
                    assert(fresh_progress_ok(pr, next_idx));
                    assert(self.progress@ == before.insert(id, pr));
                    assert forall|x: u64| #[trigger] self.progress@.contains_key(x) implies self.progress@[x].wf() by {
                        if x != id { assert(before.contains_key(x)); }
                    }
                }
            } else {
                self.progress.remove(&id);
                proof {
                    assert forall|x: u64| #[trigger] self.progress@.contains_key(x) implies self.progress@[x].wf() by {
                        assert(before.contains_key(x));
                    }
                }
            }
            proof {
                assert(one_change(before, self.progress@, changes@[k as int], next_idx));
                lemma_applied_changes_push(m0, before, self.progress@, changes@.take(k as int), changes@[k as int], next_idx);
                assert(changes@.take(k as int).push(changes@[k as int]) =~= changes@.take(k as int + 1));
            }
            k += 1;
        }
        proof { assert(changes@.take(changes@.len() as int) =~= changes@); }
    }
}

} // verus!
