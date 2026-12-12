//! Port of openraft `openraft/src/raft_state/mod.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::type_config_impl::C;
use std::error::Error;
use std::ops::Deref;
use std::sync::Arc;

use crate::ports::openraft::shims::validit::Validate;

use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::ServerState;
use crate::ports::openraft::engine::LogIdList;
use crate::ports::openraft::errors::ForwardToLeader;
use crate::ports::openraft::log_id::raft_log_id::RaftLogId;
use crate::ports::openraft::type_config::alias::CommittedLeaderIdOf;
use crate::ports::openraft::type_config::alias::RefLogIdOf;
use crate::ports::openraft::type_config::alias::SnapshotMetaOf;
use crate::ports::openraft::utime::Leased;

pub(crate) mod io_state;
mod log_state_reader;
mod membership_state;

pub(crate) use io_state::IOState;
#[allow(unused)]
pub(crate) use io_state::io_id::IOId;

#[cfg(test)]
#[verifier::external]
mod tests {
    mod forward_to_leader_test;
    mod is_initialized_test;
    mod log_state_reader_test;
    mod update_committed_test;
    mod validate_test;
}

use crate::ports::openraft::shims::display_more::DisplayOptionExt;
pub(crate) use log_state_reader::LogStateReader;
pub use membership_state::MembershipState;

use crate::ports::openraft::base::shared_id_generator::SharedIdGenerator;
use crate::ports::openraft::entry::RaftEntry;
use crate::ports::openraft::entry::raft_entry_ext::RaftEntryExt;
use crate::ports::openraft::engine::leader_log_ids::LeaderLogIds;
use crate::ports::openraft::progress::inflight_id::InflightId;
use crate::ports::openraft::proposer::Leader;
use crate::ports::openraft::proposer::LeaderQuorumSet;
use crate::ports::openraft::raft_state::io_state::io_progress::IOProgress;
use crate::ports::openraft::raft_state::io_state::log_io_id::LogIOId;
use crate::ports::openraft::type_config::alias::InstantOf;
use crate::ports::openraft::type_config::alias::LogIdOf;
use crate::ports::openraft::type_config::alias::MembershipStateOf;
use crate::ports::openraft::type_config::alias::TermOf;
use crate::ports::openraft::type_config::alias::VoteOf;
use crate::ports::openraft::vote::RaftLeaderId;
use crate::ports::openraft::vote::RaftVote;
use crate::ports::openraft::vote::raft_vote::RaftVoteExt;
use vstd::prelude::*;
use crate::ports::openraft::shims::verus_glue::UnwrapGlue;

verus! {

/// A struct used to represent the raft state which a Raft node needs.
#[derive(Clone, Debug)]
#[derive(PartialEq, Eq)]
pub struct RaftState
{
    /// The vote state of this node.
    pub vote: Leased<VoteOf, InstantOf>,

    /// All log ids this node has.
    pub log_ids: LogIdList<CommittedLeaderIdOf>,

    /// The latest cluster membership configuration found, in log or in state machine.
    pub membership_state: MembershipStateOf,

    /// The metadata of the last snapshot.
    pub snapshot_meta: SnapshotMetaOf,

    // --
    // -- volatile fields: they are not persisted.
    // --
    pub last_inflight_id: u64,

    /// The state of a Raft node, such as Leader or Follower.
    pub server_state: ServerState,

    pub io_state: IOState,

    /// The log id up to which the next time it purges.
    ///
    /// If a log is in use by a replication task, the purge is postponed and is stored in this
    /// field.
    pub purge_upto: Option<LogIdOf>,

    pub progress_id_gen: SharedIdGenerator,

    /// [O4] The ghost state: the ghost log, the shadow log and the spec's records (coupling.md §1).
    pub gs: crate::ports::openraft::coupling::gstate::GhostState,
}

/// This impl is only for testing, require in the test NodeId has default value.
impl Default for RaftState
where
    <C as crate::ports::openraft::RaftTypeConfig>::NodeId: Default,
{
    fn default() -> Self {
        Self::new(<C as crate::ports::openraft::RaftTypeConfig>::NodeId::default())
    }
}

impl LogStateReader<CommittedLeaderIdOf> for RaftState
{
    open spec fn ref_view(&self, index: u64) -> Option<LogIdOf> { self.log_ids.at_view(index as int) }   // [O4-4]
    open spec fn reader_ok(&self) -> bool { self.log_ids.wf() && self.log_ids.last_index_view() < u64::MAX }

    fn ref_log_id(&self, index: u64) -> (r: Option<RefLogIdOf<'_>>)
        ensures self.reader_ok() ==> match r { Some(x) => self.ref_view(index) == Some(crate::ports::openraft::log_id::log_id_of(x)), None => self.ref_view(index) is None },
    {
        self.log_ids.ref_at(index)
    }

    open spec fn last_log_id_spec(&self) -> Option<LogIdOf> { self.log_ids.last_spec() }

    fn last_log_id(&self) -> (r: Option<&LogIdOf>)
        ensures match r { Some(x) => self.last_log_id_spec() == Some(*x), None => self.last_log_id_spec() is None },
    {
        self.log_ids.last()
    }

    open spec fn committed_spec(&self) -> Option<LogIdOf> { self.io_state.apply_progress.accepted }

    fn committed(&self) -> (r: Option<&LogIdOf>)
        ensures match r { Some(x) => self.committed_spec() == Some(*x), None => self.committed_spec() is None },
    {
        self.apply_progress().accepted()
    }

    open spec fn io_applied_spec(&self) -> Option<LogIdOf> { self.io_state.apply_progress.flushed }

    fn io_applied(&self) -> (r: Option<&LogIdOf>)
        ensures match r { Some(x) => self.io_applied_spec() == Some(*x), None => self.io_applied_spec() is None },
    {
        self.io_state.applied()
    }

    open spec fn io_snapshot_last_log_id_spec(&self) -> Option<LogIdOf> { self.io_state.snapshot.flushed }

    fn io_snapshot_last_log_id(&self) -> (r: Option<&LogIdOf>)
        ensures match r { Some(x) => self.io_snapshot_last_log_id_spec() == Some(*x), None => self.io_snapshot_last_log_id_spec() is None },
    {
        self.io_state.snapshot()
    }

    open spec fn io_purged_spec(&self) -> Option<LogIdOf> { self.io_state.purged }

    fn io_purged(&self) -> (r: Option<&LogIdOf>)
        ensures match r { Some(x) => self.io_purged_spec() == Some(*x), None => self.io_purged_spec() is None },
    {
        self.io_state.purged()
    }

    open spec fn snapshot_last_log_id_spec(&self) -> Option<LogIdOf> { self.snapshot_meta.last_log_id }

    fn snapshot_last_log_id(&self) -> (r: Option<&LogIdOf>)
        ensures match r { Some(x) => self.snapshot_last_log_id_spec() == Some(*x), None => self.snapshot_last_log_id_spec() is None },
    {
        self.snapshot_meta.last_log_id.as_ref()
    }

    open spec fn purge_upto_spec(&self) -> Option<LogIdOf> { self.purge_upto }

    fn purge_upto(&self) -> (r: Option<&LogIdOf>)
        ensures match r { Some(x) => self.purge_upto_spec() == Some(*x), None => self.purge_upto_spec() is None },
    {
        self.purge_upto.as_ref()
    }

    open spec fn last_purged_log_id_spec(&self) -> Option<LogIdOf> { self.log_ids.purged }

    fn last_purged_log_id(&self) -> (r: Option<&LogIdOf>)
        ensures match r { Some(x) => self.last_purged_log_id_spec() == Some(*x), None => self.last_purged_log_id_spec() is None },
    {
        self.log_ids.purged.as_ref()   // [O3, T3] the accessor has no contract: the field is named
    }
}

#[verifier::external]
impl Validate for RaftState
{
    fn validate(&self) -> Result<(), Box<dyn Error>> {
        if self.log_ids.purged().is_none() {
            // Nothing purged - first log should exist at index 0 or later
            crate::ports::openraft::shims::validit::less_equal!(self.log_ids.first().map(|r| r.index()), Some(0));
        }

        crate::ports::openraft::shims::validit::less_equal!(self.last_purged_log_id(), self.purge_upto());
        if self.snapshot_last_log_id().is_none() {
            // There is no snapshot, it is possible the application does not store snapshot, and
            // just restarted. it is just ok.
            // In such a case, we assert the monotonic relation without  snapshot-last-log-id
            crate::ports::openraft::shims::validit::less_equal!(self.purge_upto(), self.local_committed());
        } else {
            crate::ports::openraft::shims::validit::less_equal!(self.purge_upto(), self.snapshot_last_log_id());
        }
        crate::ports::openraft::shims::validit::less_equal!(self.snapshot_last_log_id(), self.local_committed());
        crate::ports::openraft::shims::validit::less_equal!(self.local_committed(), self.last_log_id());

        self.membership_state.validate()?;
        self.io_state.validate()?;

        Ok(())
    }
}

impl RaftState
{
    pub(crate) fn new(node_id: <C as crate::ports::openraft::RaftTypeConfig>::NodeId) -> Self {
        let vote = VoteOf::new_with_default_term(node_id);

        Self {
            vote: Leased::without_last_update(vote),
            log_ids: LogIdList::default(),
            membership_state: MembershipState::default(),
            snapshot_meta: SnapshotMetaOf::default(),
            last_inflight_id: 0,
            server_state: ServerState::default(),
            io_state: (IOState::default()),
            purge_upto: None,
            progress_id_gen: Default::default(),
            gs: crate::ports::openraft::coupling::gstate::GhostState::new(),   // [O4]
        }
    }

    /// Get a reference to the current vote.
    pub fn vote_ref(&self) -> (r: &VoteOf)
        ensures *r == self.vote.data,
    {
        return &self.vote.data;   // [O3, T3] the `Deref` impl is external to Verus
        self.vote.deref()
    }

    /// Return the last updated time of the vote.
    pub fn vote_last_modified(&self) -> Option<InstantOf> {
        self.vote.last_update()
    }

    /// Get the local committed log ID: the log id up to which entries are safe to apply to the
    /// local state machine.
    ///
    /// On a node that has not yet received and accepted all committed entries (e.g. a follower
    /// catching up, or just after restart), this may lag [`Self::cluster_committed`].
    pub fn local_committed(&self) -> (r: Option<&LogIdOf>)
        ensures match r { Some(x) => self.io_state.apply_progress.accepted == Some(*x), None => self.io_state.apply_progress.accepted is None },
    {
        self.apply_progress().accepted()
    }

    /// Get the cluster committed log ID: the log id granted by a quorum, as last reported by the
    /// leader.
    ///
    /// This is the cluster-wide commit, visible to all future leaders. It may be ahead of
    /// [`Self::local_committed`] on a node that has not yet received the corresponding entries.
    pub fn cluster_committed(&self) -> (r: Option<&LogIdOf>)
        ensures match r { Some(x) => self.cc_lid() == Some(*x), None => self.cc_lid() is None },   // [O8-3d] the cluster commit's log id
    {
        match self.io_state().cluster_committed.value() {   // [O8-3d, T3] `Option::and_then` with its closure written out as a match
            Some(io_id) => io_id.last_log_id(),
            None => None,
        }
    }

    /// Get the last committed log ID.
    #[deprecated(
        since = "0.10.0",
        note = "use `local_committed()` instead, or `cluster_committed()` for the quorum-granted commit"
    )]
    pub fn committed(&self) -> Option<&LogIdOf> {
        self.local_committed()
    }

    pub(crate) fn is_initialized(&self) -> (r: bool)
        ensures !r ==> self.log_ids.last_spec() is None, !r ==> self.vote.data.leader_id.term == 0,   // [O4-7]
    {
        // initialize() writes a membership config log entry.
        // If there are logs, it is already initialized.
        if self.last_log_id().is_some() {
            return true;
        }

        // If it received a request-vote from other node, it is already initialized.
        if self.vote_ref().leader_id().term() != TermOf::default() {
            return true;
        }

        false
    }

    /// Return the accepted IO request(which are going to be submitted and flushed).
    ///
    /// Such as SaveVote or AppendEntries
    pub(crate) fn accepted_log_io(&self) -> (r: Option<&IOId>)
        ensures match r { Some(x) => self.io_state.log_progress.accepted == Some(*x), None => self.io_state.log_progress.accepted is None },
    {
        self.log_progress().accepted()
    }

    /// Updates the accepted IO, including Vote change or AppendEntries IO.
    ///
    /// Returns the previously accepted value.
    pub(crate) fn accept_log_io(&mut self, accepted: IOId) -> Option<IOId>
        requires crate::ports::openraft::shims::verus_glue::io_vote_le(self.io_state.log_progress.accepted, accepted),
        ensures self.gs == old(self).gs, self.io_state.log_progress.flushed == old(self).io_state.log_progress.flushed /* [OCH-12] */, self.snapshot_meta == old(self).snapshot_meta, self.purge_upto == old(self).purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(self).membership_state, self.membership_state), self.membership_state == old(self).membership_state,
            self.io_state.log_progress.accepted is Some,
            self.io_state.log_progress.flushed == old(self).io_state.log_progress.flushed, self.io_state.log_progress.submitted == old(self).io_state.log_progress.submitted,   // [O10-13] the other cursors stay
            self.io_state.log_progress.accepted == Some(accepted) || self.io_state.log_progress.accepted == old(self).io_state.log_progress.accepted,
            self.log_ids == old(self).log_ids, self.vote == old(self).vote, self.membership_state == old(self).membership_state,
            self.io_state.apply_progress == old(self).io_state.apply_progress, self.io_state.snapshot == old(self).io_state.snapshot,
            self.io_state.log_progress.accepted == (if <Option<IOId> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some(accepted), &old(self).io_state.log_progress.accepted) == Some(core::cmp::Ordering::Greater) { Some(accepted) } else { old(self).io_state.log_progress.accepted }), self.io_state.cluster_committed == old(self).io_state.cluster_committed,   // [O4-4] the greater io
    {
        let curr_accepted = self.log_progress().accepted().cloned();

        crate::ports::openraft::shims::tracing::debug!(
            "{}: accept_log: current: {}, new_accepted: {}",
            func_name!(),
            curr_accepted.display(),
            accepted
        );

        if true {
            let new_vote = accepted.to_app_vote();
            let current_vote = match curr_accepted.clone() { Some(io_id) => Some(io_id.to_app_vote()), None => None };
            proof { if let Some(c) = curr_accepted { crate::ports::openraft::shims::verus_glue::lemma_ref_vote_order(c.io_vote_parts().0, c.io_vote_parts().1, accepted.io_vote_parts().0, accepted.io_vote_parts().1); } }
            crate::ports::openraft::shims::verus_glue::assert!(
                (match current_vote.as_ref() { None => true, Some(x) => new_vote.as_ref_vote() >= x.as_ref_vote() }),
                "new accepted.committed_vote {} must be >= current accepted.committed_vote: {}",
                new_vote,
                current_vote.display(),
            );
        }

        proof { if let Some(c) = curr_accepted { crate::ports::openraft::shims::verus_glue::lemma_io_id_order(c, accepted); } }   // [O3] `>` gives the cursor rule
        if Some(&accepted) > curr_accepted.as_ref() {
            self.io_state.log_progress.accept(accepted);
        }

        curr_accepted
    }

    /// Append a list of `log_id`.
    ///
    /// The log ids in the input has to be continuous.
    pub(crate) fn extend_log_ids_from_same_leader(&mut self, new_log_ids: LeaderLogIds<CommittedLeaderIdOf>)
        requires self.log_ids.wf(), match self.log_ids.last_spec() { None => true, Some(l) => l.index < new_log_ids.first }, new_log_ids.first <= new_log_ids.last, match self.log_ids.last_spec() { None => true, Some(l) => <LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&crate::ports::openraft::log_id::LogId { leader_id: new_log_ids.committed_leader_id, index: new_log_ids.first }, &l) == Some(core::cmp::Ordering::Greater) },
        ensures self.gs == old(self).gs, self.io_state.log_progress.flushed == old(self).io_state.log_progress.flushed /* [OCH-12] */, self.snapshot_meta == old(self).snapshot_meta, self.purge_upto == old(self).purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(self).membership_state, self.membership_state), self.membership_state == old(self).membership_state, self.vote == old(self).vote, self.membership_state == old(self).membership_state, self.io_state == old(self).io_state, self.log_ids.wf(), self.log_ids.last_spec() == Some(crate::ports::openraft::log_id::LogId { leader_id: new_log_ids.committed_leader_id, index: new_log_ids.last }),
            self.log_ids.purged == old(self).log_ids.purged,   // [O4] the leaders at the indices
            self.log_ids.keeps_leaders(old(self).log_ids), self.log_ids.new_range_at(old(self).log_ids.last_index_view(), new_log_ids.last as int, new_log_ids.committed_leader_id),
            old(self).log_ids.last_spec() is Some ==> self.log_ids.at_view(0) == old(self).log_ids.at_view(0),   // [O4-4]
            crate::ports::openraft::coupling::view::appended_view(old(self).log_ids, self.log_ids, crate::ports::openraft::log_id::LogId { leader_id: new_log_ids.committed_leader_id, index: new_log_ids.last }),   // [contract audit, B row 15]
    {
        proof { crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); }
        self.log_ids.extend_from_same_leader(new_log_ids)
    }

    pub(crate) fn extend_log_ids<LID>(&mut self, new_log_id: Vec<LID>)
    where LID: RaftLogId<CommittedLeaderId = CommittedLeaderIdOf>
        requires
            self.log_ids.wf(), new_log_id.len() > 0 ==> match self.log_ids.last_spec() { None => true, Some(l) => l.index < crate::ports::openraft::log_id::log_id_of(new_log_id[0]).index },
            forall|i: int, j: int| #![trigger new_log_id[i], new_log_id[j]] 0 < i < new_log_id.len() && j == i - 1 ==> crate::ports::openraft::log_id::log_id_of(new_log_id[j]).index < crate::ports::openraft::log_id::log_id_of(new_log_id[i]).index,
            new_log_id.len() > 0 ==> match self.log_ids.last_spec() { None => true, Some(l) => <LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&crate::ports::openraft::log_id::log_id_of(new_log_id[0]), &l) == Some(core::cmp::Ordering::Greater) },
            forall|i: int, j: int| #![trigger new_log_id[i], new_log_id[j]] 0 < i < new_log_id.len() && j == i - 1 ==> <LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&crate::ports::openraft::log_id::log_id_of(new_log_id[i]), &crate::ports::openraft::log_id::log_id_of(new_log_id[j])) == Some(core::cmp::Ordering::Greater),
        ensures self.gs == old(self).gs, self.io_state.log_progress.flushed == old(self).io_state.log_progress.flushed /* [OCH-12] */, self.snapshot_meta == old(self).snapshot_meta, self.purge_upto == old(self).purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(self).membership_state, self.membership_state), self.membership_state == old(self).membership_state, self.log_ids.wf(), self.vote == old(self).vote, self.membership_state == old(self).membership_state, self.io_state == old(self).io_state, self.purge_upto == old(self).purge_upto, self.snapshot_meta == old(self).snapshot_meta,
            self.log_ids.purged == old(self).log_ids.purged,   // [O4-4]
            new_log_id.len() > 0 ==> self.log_ids.last_spec() == Some(crate::ports::openraft::log_id::log_id_of(new_log_id[new_log_id.len() - 1])),   // [OCH-2] the last id is the batch's last
            crate::ports::openraft::coupling::view::consecutive_after(old(self).log_ids, new_log_id@.map_values(|x: LID| crate::ports::openraft::log_id::log_id_of(x))) ==> crate::ports::openraft::coupling::view::extended_view(old(self).log_ids, self.log_ids, new_log_id@.map_values(|x: LID| crate::ports::openraft::log_id::log_id_of(x))),
    {
        proof { crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); }
        self.log_ids.extend(new_log_id)
    }

    /// This method first updates the cluster committed log ID, then uses it to calculate and
    /// update the local committed log ID.
    pub(crate) fn update_committed(&mut self, cluster_committed: LogIOId)
        requires   // [contract audit, B row 21] the new local commit obeys the commit rule (the carrier proves it)
            crate::ports::openraft::coupling::quorum::p_gt(crate::ports::openraft::coupling::fcommit::local_commit_spec(crate::ports::openraft::coupling::fcommit::cc_after(old(self).io_state.cluster_committed.value, cluster_committed), old(self).io_state.log_progress.accepted), old(self).io_state.apply_progress.accepted)
                ==> old(self).commit_ok(crate::ports::openraft::coupling::fcommit::local_commit_spec(crate::ports::openraft::coupling::fcommit::cc_after(old(self).io_state.cluster_committed.value, cluster_committed), old(self).io_state.log_progress.accepted)),
        ensures self.gs == old(self).gs, self.io_state.log_progress.flushed == old(self).io_state.log_progress.flushed /* [OCH-12] */, self.snapshot_meta == old(self).snapshot_meta, self.purge_upto == old(self).purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(self).membership_state, self.membership_state), crate::ports::openraft::coupling::member::mem_commit_ok(old(self).membership_state, self.membership_state, self.io_state.apply_progress.accepted), // [O4-4] the cluster commit keeps the greater value; the local commit moves up to the computed one
            self.io_state.cluster_committed.value == crate::ports::openraft::coupling::fcommit::cc_after(old(self).io_state.cluster_committed.value, cluster_committed),
            self.io_state.apply_progress.accepted == (if crate::ports::openraft::coupling::quorum::p_gt(crate::ports::openraft::coupling::fcommit::local_commit_spec(self.io_state.cluster_committed.value, self.io_state.log_progress.accepted), old(self).io_state.apply_progress.accepted) { crate::ports::openraft::coupling::fcommit::local_commit_spec(self.io_state.cluster_committed.value, self.io_state.log_progress.accepted) } else { old(self).io_state.apply_progress.accepted }),
            self.log_ids == old(self).log_ids, self.vote == old(self).vote, self.io_state.log_progress == old(self).io_state.log_progress,
            !crate::ports::openraft::coupling::quorum::p_gt(crate::ports::openraft::coupling::fcommit::local_commit_spec(self.io_state.cluster_committed.value, self.io_state.log_progress.accepted), old(self).io_state.apply_progress.accepted) ==> self.membership_state == old(self).membership_state,   // [O4-4 (d)] nothing moves
    {
        crate::ports::openraft::shims::tracing::debug!(
            "{}: leader_committed: {}, my_accepted: {}, my_committed: {}",
            func_name!(),
            cluster_committed,
            self.accepted_log_io().display(),
            self.local_committed().display()
        );

        self.io_state.cluster_committed.try_update(cluster_committed.clone()).ok();

        let local_committed = self.io_state.calculate_local_committed();

        self.update_local_committed(&local_committed);
    }

    /// Updates the committed log id for local use.
    ///
    /// The local committed log id may be smaller than `cluster_committed` because it requires
    /// all log entries up to this value to be persisted (or guaranteed to be persisted) and
    /// safe from truncation. Only then are these entries safe to apply to the state machine.
    ///
    /// This method updates the committed log id only if the input is greater than the current
    /// value.
    pub(crate) fn update_local_committed(&mut self, committed: &Option<LogIdOf>)
        requires crate::ports::openraft::coupling::quorum::p_gt(*committed, old(self).io_state.apply_progress.accepted) ==> old(self).commit_ok(*committed),   // [contract audit] only a commit that moves
        ensures self.gs == old(self).gs, self.io_state.log_progress.flushed == old(self).io_state.log_progress.flushed /* [OCH-12] */, self.snapshot_meta == old(self).snapshot_meta, self.purge_upto == old(self).purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(self).membership_state, self.membership_state), crate::ports::openraft::coupling::member::mem_commit_ok(old(self).membership_state, self.membership_state, self.io_state.apply_progress.accepted), // [O4-3] the local committed id moves up to `committed`, if greater; the log and the vote stay
            self.io_state.apply_progress.accepted == (if crate::ports::openraft::coupling::quorum::p_gt(*committed, old(self).io_state.apply_progress.accepted) { *committed } else { old(self).io_state.apply_progress.accepted }),
            self.log_ids == old(self).log_ids, self.vote == old(self).vote, self.io_state.log_progress == old(self).io_state.log_progress,
            self.io_state.cluster_committed == old(self).io_state.cluster_committed, self.progress_id_gen == old(self).progress_id_gen,
            !crate::ports::openraft::coupling::quorum::p_gt(*committed, old(self).io_state.apply_progress.accepted) ==> self.membership_state == old(self).membership_state,   // [O4-4 (d)] nothing moves
    {
        proof { crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); }
        proof { if let (Some(a), Some(c)) = (self.io_state.apply_progress.accepted, *committed) { crate::ports::openraft::shims::verus_glue::lemma_log_id_order(a, c); } }   // [O3]
        let ghost ms0 = self.membership_state;   // [S9 §4f]
        if committed.as_ref() > self.local_committed() {
            // Safe unwrap(): committed > self.committed(), implies it cannot be None
            self.io_state.apply_progress.accept(committed.clone().unwrap_glue());
            self.membership_state.commit(committed);
            proof { if self.membership_state.committed != ms0.committed && (*ms0.effective).log_id is Some { crate::ports::openraft::shims::verus_glue::lemma_opt_index_ge(*committed, (*ms0.effective).log_id); } }   // [S9 §4f] the commit reached the effective entry
        }
    }

    pub(crate) fn log_progress(&self) -> (r: &IOProgress<IOId>)
        ensures *r == self.io_state.log_progress,
    {
        &self.io_state().log_progress
    }

    pub(crate) fn log_progress_mut(&mut self) -> &mut IOProgress<IOId> {
        &mut self.io_state_mut().log_progress
    }

    pub(crate) fn apply_progress(&self) -> (r: &IOProgress<LogIdOf>)
        ensures *r == self.io_state.apply_progress,
    {
        &self.io_state().apply_progress
    }

    pub(crate) fn apply_progress_mut(&mut self) -> &mut IOProgress<LogIdOf> {
        &mut self.io_state_mut().apply_progress
    }

    pub(crate) fn snapshot_progress_mut(&mut self) -> &mut IOProgress<LogIdOf> {
        &mut self.io_state_mut().snapshot
    }

    pub(crate) fn io_state_mut(&mut self) -> &mut IOState {
        &mut self.io_state
    }

    // TODO: move these doc to the [`IOState`]
    /// Returns the state of the already happened IO.
    ///
    /// [`RaftState`] stores the expected state when all queued IO are completed,
    /// which may advance the actual IO state.
    ///
    /// [`IOState`] stores the actual state of the storage.
    ///
    /// Usually, when a client request is handled, [`RaftState`] is updated and several IO command
    /// is enqueued. And when the IO commands are completed, [`IOState`] is updated.
    pub(crate) fn io_state(&self) -> (r: &IOState)
        ensures *r == self.io_state,
    {
        &self.io_state
    }

    /// Find the first entry in the input that does not exist on local raft-log,
    /// by comparing the log id.
    #[verifier::loop_isolation(false)]
    pub(crate) fn first_conflicting_index<Ent>(&self, entries: &[Ent]) -> (r: usize)
    where Ent: RaftEntry<CommittedLeaderId = CommittedLeaderIdOf>
        requires forall|i: int| 0 <= i < entries.len() && #[trigger] entries[i].log_id_spec().index < <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&self.io_state.apply_progress.accepted) ==> <Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some(entries[i].log_id_spec()), &self.io_state.apply_progress.accepted) matches Some(core::cmp::Ordering::Less | core::cmp::Ordering::Equal),
        ensures r <= entries.len(),   // [O4-4] the first entry whose id is not present
            self.reader_ok() ==> forall|j: int| 0 <= j < r ==> crate::ports::openraft::coupling::follow::present_at(*self, (#[trigger] entries@[j]).log_id_spec()),
            (self.reader_ok() && r < entries.len()) ==> !crate::ports::openraft::coupling::follow::present_at(*self, entries@[r as int].log_id_spec()),
    {
        proof { crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); }
        let l = entries.len();

        for i in 0..entries.len()
            invariant self.reader_ok() ==> forall|j: int| 0 <= j < i ==> crate::ports::openraft::coupling::follow::present_at(*self, (#[trigger] entries@[j]).log_id_spec()),   // [O4-4]
        {
            let ent = &entries[i];
            let ref_log_id = ent.ref_log_id();

            if !self.has_log_id(ref_log_id.clone()) {
                crate::ports::openraft::shims::tracing::debug!("found conflicting log id at index {}: {}", i, ref_log_id);
                return i;
            }
        }

        crate::ports::openraft::shims::tracing::debug!("no conflicting log id found");
        l
    }

    pub(crate) fn purge_log(&mut self, upto: &LogIdOf)
        ensures self.gs == old(self).gs, self.io_state.log_progress.flushed == old(self).io_state.log_progress.flushed /* [OCH-12] */, self.snapshot_meta == old(self).snapshot_meta, self.purge_upto == old(self).purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(self).membership_state, self.membership_state), self.membership_state == old(self).membership_state, self.vote == old(self).vote, self.membership_state == old(self).membership_state, self.io_state == old(self).io_state, self.snapshot_meta == old(self).snapshot_meta, self.purge_upto == old(self).purge_upto,
            *self == (RaftState { log_ids: self.log_ids, ..*old(self) }),   // [O4-5] only the log ids
            (old(self).log_ids.wf() && old(self).log_ids.last_index_view() < u64::MAX) ==> (
                ((old(self).log_ids.purged matches Some(p) && upto.index <= p.index) ==> self.log_ids == old(self).log_ids)
                && ((old(self).log_ids.at_view(upto.index as int) == Some(*upto) && !(old(self).log_ids.purged matches Some(p) && upto.index <= p.index))
                    ==> crate::ports::openraft::coupling::view::purged_by(old(self).log_ids, self.log_ids, *upto))),   // [O4-5]
            ((upto.index as int) > old(self).log_ids.last_index_view() || old(self).log_ids.last_spec() is None) ==> (self.log_ids.purged == Some(*upto) && self.log_ids.key_log_ids@.len() == 0),   // [O4-5] past the last id
    {
        proof { crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); crate::ports::openraft::coupling::quorum::lemma_clone_clid(); }
        let ghost l0 = self.log_ids;   // [O4-5]
        proof { if l0.wf() && l0.at_view(upto.index as int) == Some(*upto) { reveal(crate::ports::openraft::engine::LogIdList::wf); crate::ports::openraft::coupling::view::lemma_at_view_beyond(l0); } }   // [O4-5]
        self.log_ids.purge(upto);
    }

    /// Determine the current server state by state.
    ///
    /// See [Determine Server State][] for more details about determining the server state.
    ///
    /// [Determine Server State]: crate::ports::openraft::docs::data::vote#vote-and-membership-define-the-server-state
    pub(crate) fn calc_server_state(&self, id: &<C as crate::ports::openraft::RaftTypeConfig>::NodeId) -> ServerState {
        crate::ports::openraft::shims::tracing::debug!(
            "states: contains: {}, is_voter: {}, is_leader: {}, is_leading: {}",
            self.membership_state.contains(id),
            self.is_voter(id),
            self.is_leader(id),
            self.is_leading(id)
        );

        // A Leader/Candidate may be a learner in the effective membership, or a voter in the
        // committed membership whose removal has not yet been committed.
        #[allow(clippy::collapsible_else_if)]
        if self.is_leader(id) {
            ServerState::Leader
        } else if self.is_leading(id) {
            ServerState::Candidate
        } else {
            if self.is_voter(id) {
                ServerState::Follower
            } else {
                ServerState::Learner
            }
        }
    }

    pub(crate) fn is_voter(&self, id: &<C as crate::ports::openraft::RaftTypeConfig>::NodeId) -> bool {
        self.membership_state.is_voter(id)
    }

    /// The node is candidate(leadership is not granted by a quorum) or leader(leadership is granted
    /// by a quorum)
    ///
    /// Note that in Openraft Leader does not have to be a voter. See [Determine Server State][] for
    /// more details about determining the server state.
    ///
    /// [Determine Server State]: crate::ports::openraft::docs::data::vote#vote-and-membership-define-the-server-state
    pub(crate) fn is_leading(&self, id: &<C as crate::ports::openraft::RaftTypeConfig>::NodeId) -> (r: bool)
        ensures r ==> crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&self.vote.data.leader_id) == *id, vstd::laws_cmp::obeys_cmp::<crate::ports::openraft::type_config::alias::NodeIdOf>() ==> r == self.is_leading_spec(*id),
    {
        (self.membership_state.contains(id) || self.membership_state.committed().is_voter(id))
            && self.vote.data.leader_node_id() == id   // [O3, T3] `Deref` is external
    }

    /// The node is leader
    ///
    /// Leadership is granted by a quorum and the vote is committed.
    ///
    /// Note that in Openraft Leader does not have to be a voter. See [Determine Server State][] for
    /// more details about determining the server state.
    ///
    /// [Determine Server State]: crate::ports::openraft::docs::data::vote#vote-and-membership-define-the-server-state
    pub(crate) fn is_leader(&self, id: &<C as crate::ports::openraft::RaftTypeConfig>::NodeId) -> (r: bool)
        ensures r ==> self.vote.data.committed, r ==> crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&self.vote.data.leader_id) == *id, vstd::laws_cmp::obeys_cmp::<crate::ports::openraft::type_config::alias::NodeIdOf>() ==> r == self.is_leader_spec(*id),
    {
        self.is_leading(id) && self.vote.data.is_committed()   // [O3, T3] `Deref` is external
    }

    /// Create a Leader using the state of the local `Acceptor`: `Engine.state`.
    ///
    /// This is used when building a Leader without an election,
    /// for example, node-1 elects node-2 as a Leader, node-2 will become a Leader when receives the
    /// vote.
    /// A Leader established with election using the state in `Engine.candidate`.
    #[verifier::spinoff_prover]
    pub(crate) fn new_leader(&mut self) -> (r: Leader<LeaderQuorumSet>)
        requires self.log_ids.wf(), match self.log_ids.last_spec() { None => true, Some(l) => <CommittedLeaderIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&crate::ports::openraft::vote::RaftLeaderId::to_committed_spec(&self.vote.data.leader_id), &l.leader_id) matches Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal) },
        ensures self.gs == old(self).gs, self.io_state.log_progress.flushed == old(self).io_state.log_progress.flushed /* [OCH-12] */, self.snapshot_meta == old(self).snapshot_meta, self.purge_upto == old(self).purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(self).membership_state, self.membership_state), self.membership_state == old(self).membership_state, *self == *old(self), r.wf(), r.transfer_to is None, r.committed_vote.leader_id == self.vote.data.leader_id, r.last_log_id == self.log_ids.last_spec(),
            forall|j: int| 0 <= j < r.progress.entries@.len() ==> (#[trigger] r.progress.entries@[j]).matching is None,   // [O4-6] a new leader's voters match nothing ([O8-3d] its learners too)
            self.log_ids.last_spec() is Some ==> crate::ports::openraft::coupling::read::noop_new(*self, r.noop_log_id),   // [O4-7] the blank entry
            r.clock_progress.quorum_set == r.progress.quorum_set,   // [O4-7] the read clock counts the same voters
            crate::ports::openraft::coupling::member::mem_same(*r.progress.quorum_set, crate::ports::openraft::coupling::member::eff_mem(*self)),   // [O8-3c] the leader counts the effective membership
            forall|t: int| 0 <= t < r.clock_progress.entries@.len() ==> (#[trigger] r.clock_progress.entries@[t]).val is None || r.clock_progress.entries@[t].id == crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&self.vote.data.leader_id),   // [O4-7] a new clock: only the leader own ([O8-3d] per entry)
            crate::ports::openraft::coupling::member::voters_noded(crate::ports::openraft::coupling::member::eff_mem(*self)) ==> crate::ports::openraft::coupling::member::entries_noded(r.progress.entries@, crate::ports::openraft::coupling::member::eff_mem(*self)),   // [contract audit, B row 13] every entry is one of the effective membership's nodes
    {
        proof { crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); }
        let em = self.membership_state.effective().membership();

        let last_leader_log_ids = self.log_ids.by_last_leader();
        proof { crate::ports::openraft::coupling::quorum::lemma_clone_qs(); }   // [O4-7]
        proof { broadcast use vstd::laws_cmp::group_laws_cmp; assert(<LeaderQuorumSet as crate::ports::openraft::quorum_set::QuorumSet>::ids_cond()); }   // [contract audit, B row 51] `Leader::new` requires it

        let learners = em.learner_ids();   // [contract audit, T3] the argument named for its proof (B row 13)
        let r = Leader::new(   // [contract audit, T3] the result named for its proof (B row 13)
            self.vote_ref().to_committed(),
            Arc::new((*em).clone()),
            learners,
            last_leader_log_ids,
            self.progress_id_gen.clone(),
        );
        proof {   // [contract audit, B row 13] the voters are a copy of the effective membership's, the learners its nodes
            broadcast use vstd::laws_cmp::group_laws_cmp;
            assert(<LeaderQuorumSet as crate::ports::openraft::quorum_set::QuorumSet>::ids_cond());
            if crate::ports::openraft::coupling::member::voters_noded(crate::ports::openraft::coupling::member::eff_mem(*self)) {
                crate::ports::openraft::coupling::member::lemma_ids_from_noded(r.progress.entries@, crate::ports::openraft::coupling::member::qs_mem(r.progress.quorum_set), learners@, crate::ports::openraft::coupling::member::eff_mem(*self));
            }
        }
        r
    }

    /// Build a ForwardToLeader error that contains the leader id and node it knows.
    pub(crate) fn forward_to_leader(&self) -> ForwardToLeader {
        let vote = self.vote_ref();

        if vote.is_committed() {
            let id = vote.to_leader_id().node_id().clone();

            return self.new_forward_to_leader(id);
        }

        ForwardToLeader::empty()
    }

    pub(crate) fn new_forward_to_leader(&self, to: <C as crate::ports::openraft::RaftTypeConfig>::NodeId) -> ForwardToLeader {
        // leader may not step down after being removed from `voters`.
        // It does not have to be a voter, being in membership is just enough
        let node = self.membership_state.effective().get_node(&to);

        if let Some(n) = node {
            ForwardToLeader::new(to, n.clone())
        } else {
            crate::ports::openraft::shims::tracing::debug!("id={} is not in membership, when getting leader id", to);
            ForwardToLeader::empty()
        }
    }

    pub(crate) fn new_inflight_id(&mut self) -> InflightId
        ensures self.gs == old(self).gs, self.io_state.log_progress.flushed == old(self).io_state.log_progress.flushed /* [OCH-12] */, self.snapshot_meta == old(self).snapshot_meta, self.purge_upto == old(self).purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(self).membership_state, self.membership_state), self.membership_state == old(self).membership_state, self.vote == old(self).vote, self.log_ids == old(self).log_ids, self.membership_state == old(self).membership_state, self.io_state == old(self).io_state,
    {
        self.last_inflight_id = crate::ports::openraft::shims::verus_glue::succ(self.last_inflight_id);
        InflightId::new(self.last_inflight_id)
    }
}

// [O3] the state's rules in specifications: the commit rule (the precondition of `MembershipState::commit`),
// the accepted-IO rule, the append rule, and well-formedness (the log ids well formed, the accepted IO's
// vote at most the current vote, the log's last leader id at most the current vote's)
impl RaftState
{
    pub open spec fn accept_ok(&self, io: IOId) -> bool {
        crate::ports::openraft::shims::verus_glue::io_vote_le(self.io_state.log_progress.accepted, io)
    }

    pub open spec fn accept_vote_ok(&self, v: crate::ports::openraft::type_config::alias::CommittedVoteOf) -> bool {
        crate::ports::openraft::shims::verus_glue::io_vote_le(self.io_state.log_progress.accepted, IOId::Log(LogIOId { committed_vote: v, log_id: None }))
    }

    pub open spec fn append_ok(&self, first: LogIdOf) -> bool {
        match self.log_ids.last_spec() { None => true, Some(l) => <LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&first, &l) == Some(core::cmp::Ordering::Greater) }
    }

    pub open spec fn log_below_vote(&self) -> bool {
        match self.log_ids.last_spec() { None => true, Some(l) => <CommittedLeaderIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&crate::ports::openraft::vote::RaftLeaderId::to_committed_spec(&self.vote.data.leader_id), &l.leader_id) matches Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal) }
    }

    /// [fix, F-O2] The vote demoted in memory (`io_demoted`): see `verus_glue::io_demoted`.
    pub open spec fn demoted_io(&self) -> bool {
        crate::ports::openraft::shims::verus_glue::io_demoted(self.io_state.log_progress.accepted, self.vote.data)
    }

    #[verifier::opaque]
    pub open spec fn wf(&self) -> bool {
        &&& self.log_ids.wf()
        &&& crate::ports::openraft::shims::verus_glue::io_vote_le(self.io_state.log_progress.accepted, IOId::of_vote_spec(self.vote.data))
            || crate::ports::openraft::shims::verus_glue::io_demoted(self.io_state.log_progress.accepted, self.vote.data)   // [fix, F-O2] the accepted io above the demoted vote, by its commitment only
        &&& self.log_below_vote()
        &&& self.cc_le()   // [O4-4 (d)] the cluster commit's vote is at most the vote (every write is at the current vote, which only grows)
    }

    /// [O3] `is_leading`/`is_leader` in specifications (the node is in the effective membership or a committed voter, and holds the vote)
    pub open spec fn is_leading_spec(&self, id: crate::ports::openraft::type_config::alias::NodeIdOf) -> bool {
        (self.membership_state.contains_spec(id) || (*self.membership_state.committed).membership.is_voter_spec(id)) && crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&self.vote.data.leader_id) == id
    }

    /// [contract audit, B row 23] `id`, if a voter of the effective membership, is one of its nodes (upstream's
    /// `ensure_voter_nodes`; from the invariant by `Engine::lemma_inv_voter_member`).
    pub open spec fn voter_noded(&self, id: crate::ports::openraft::type_config::alias::NodeIdOf) -> bool {
        (*self.membership_state.effective).membership.is_voter_spec(id) ==> self.membership_state.contains_spec(id)
    }

    pub open spec fn is_leader_spec(&self, id: crate::ports::openraft::type_config::alias::NodeIdOf) -> bool {
        self.is_leading_spec(id) && self.vote.data.committed
    }

    /// [K row] the log index does not saturate: two indices of room before `u64::MAX` (an appended batch is bounded separately)
    pub open spec fn has_room(&self) -> bool {
        match self.log_ids.last_spec() { None => true, Some(l) => l.index as int + 2 <= u64::MAX as int }
    }

    pub open spec fn commit_ok(&self, committed: Option<LogIdOf>) -> bool {
        let effective = (*self.membership_state.effective).log_id;
        let current = (*self.membership_state.committed).log_id;
        <Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&committed, &effective) matches Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal)
            && <Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&current, &effective) == Some(core::cmp::Ordering::Less)
            ==> <Option<u64> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&<Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::index_spec(&committed), &<Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::index_spec(&effective)) matches Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal)
    }
}

} // verus!
