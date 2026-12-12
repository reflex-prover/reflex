//! Port of openraft `openraft/src/proposer/candidate.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::type_config_impl::C;
use std::fmt;

use crate::ports::openraft::shims::display_more::DisplayOptionExt;

use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::base::shared_id_generator::SharedIdGenerator;
use crate::ports::openraft::display_ext::DisplayInstantExt;
use crate::ports::openraft::engine::leader_log_ids::LeaderLogIds;
use crate::ports::openraft::progress::IdVal;
use crate::ports::openraft::progress::VecProgress;
use crate::ports::openraft::proposer::Leader;
use crate::ports::openraft::quorum::QuorumSet;
use crate::ports::openraft::type_config::alias::InstantOf;
use crate::ports::openraft::type_config::alias::LogIdOf;
use crate::ports::openraft::type_config::alias::VoteOf;
use crate::ports::openraft::vote::RaftVote;
use crate::ports::openraft::vote::raft_vote::RaftVoteExt;
use vstd::prelude::*;

verus! {

/// Candidate: voting state.
#[derive(Clone, Debug)]
pub struct Candidate<QS>
where
    QS: QuorumSet<Id = <C as crate::ports::openraft::RaftTypeConfig>::NodeId>,
{
    /// When the voting is started.
    pub starting_time: InstantOf,

    /// The vote.
    pub vote: VoteOf,

    pub last_log_id: Option<LogIdOf>,

    /// Which nodes have granted the vote at certain time point.
    pub progress: VecProgress<IdVal<<C as crate::ports::openraft::RaftTypeConfig>::NodeId, bool>, QS>,

    pub quorum_set: QS,

    pub learner_ids: Vec<<C as crate::ports::openraft::RaftTypeConfig>::NodeId>,

    pub progress_id_gen: SharedIdGenerator,
}

#[verifier::external]
impl<QS> fmt::Display for Candidate<QS>
where
    QS: QuorumSet<Id = <C as crate::ports::openraft::RaftTypeConfig>::NodeId> + fmt::Debug + 'static,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{{{}@{}, last_log_id:{} progress:{}}}",
            self.vote,
            self.starting_time.display(),
            self.last_log_id.display(),
            self.progress
        )
    }
}

impl<QS> Candidate<QS>
where
    QS: QuorumSet<Id = <C as crate::ports::openraft::RaftTypeConfig>::NodeId> + fmt::Debug + Clone + 'static,
{
    /// [O2] The progress vector is well formed (its voters are a prefix).
    pub(crate) open spec fn wf(&self) -> bool {
        self.progress.wf()
            && self.progress.inv()   // [O4-Q] and the tally's quorum invariant
    }

    pub(crate) fn new(
        starting_time: InstantOf,
        vote: VoteOf,
        last_log_id: Option<LogIdOf>,
        quorum_set: QS,
        learner_ids: Vec<<C as crate::ports::openraft::RaftTypeConfig>::NodeId>,
        progress_id_gen: SharedIdGenerator,
    ) -> (r: Self)
        ensures r.vote == vote, r.last_log_id == last_log_id, r.wf(),
            r.progress.at_least(true) == Set::<u64>::empty(),   // [O4-Q] a new tally is empty
            r.quorum_set == quorum_set, crate::ports::openraft::shims::verus_glue::clone_is_identity::<QS>() ==> r.progress.quorum_set == quorum_set,   // [O4-3]
            r.learner_ids == learner_ids,   // [contract audit, B row 13]
    {
        proof { crate::ports::openraft::coupling::quorum::lemma_vp_facts_bool(); }   // [O4-Q]
        let progress = VecProgress::new(quorum_set.clone(), Vec::new(), IdVal::new_default);   // [O4-Q, T3] the tally named for its proof
        proof { broadcast use vstd::laws_cmp::group_laws_cmp; assert(vstd::laws_cmp::obeys_cmp::<u64>()); crate::ports::openraft::coupling::quorum::lemma_fresh_tally_empty(progress); }   // [O4-Q]
        Self {
            starting_time,
            vote,
            last_log_id,
            progress,   // [O4-Q, T3]
            quorum_set,
            learner_ids,
            progress_id_gen,
        }
    }

    pub(crate) fn vote_ref(&self) -> (r: &VoteOf)
        ensures *r == self.vote,
    {
        &self.vote
    }

    pub(crate) fn last_log_id(&self) -> (r: Option<&LogIdOf>)
        ensures match r { Some(x) => self.last_log_id == Some(*x), None => self.last_log_id is None },
    {
        self.last_log_id.as_ref()
    }

    /// The time at which this voting round started.
    ///
    /// Used to rate-limit Pre-Vote retries: a fresh round already in flight should not be restarted
    /// on every tick.
    pub(crate) fn starting_time(&self) -> InstantOf {
        self.starting_time
    }

    pub(crate) fn progress(&self) -> &VecProgress<IdVal<<C as crate::ports::openraft::RaftTypeConfig>::NodeId, bool>, QS> {
        &self.progress
    }

    /// Grant the vote by a node.
    pub(crate) fn grant_by(&mut self, target: &<C as crate::ports::openraft::RaftTypeConfig>::NodeId) -> (r: bool)
        requires self.wf(),
        ensures self.vote == old(self).vote, self.last_log_id == old(self).last_log_id, self.wf(),
            // [O4-Q] the granted voters gain at most `target`; a granted quorum is the tally's value
            self.progress.quorum_set == old(self).progress.quorum_set,
            self.quorum_set == old(self).quorum_set,   // [O4-3]
            self.learner_ids == old(self).learner_ids,   // [contract audit, B row 13]
            self.progress.at_least(true).subset_of(old(self).progress.at_least(true).insert(*target)),
            r ==> self.progress.quorum_accepted == true,
    {
        proof { crate::ports::openraft::shims::verus_glue::lemma_progress_facts_bool(); crate::ports::openraft::shims::verus_glue::lemma_bool_order(); crate::ports::openraft::shims::verus_glue::lemma_eq_structural_u64(); crate::ports::openraft::coupling::quorum::lemma_vp_facts_bool(); }
        let Some(granted) = self.progress.update_progress(target, true) else {
            crate::ports::openraft::shims::tracing::warn_!(
                "{}: ignore vote from target not in quorum set: {}",
                func_name!(),
                target
            );
            return false;
        };
        let granted = *granted;

        crate::ports::openraft::shims::tracing::info!("{}: voting: {}", func_name!(), self);

        granted
    }

    /// Return the node ids that have granted this vote.
    #[allow(dead_code)]
    #[verifier::external_body]
    pub(crate) fn granters(&self) -> impl Iterator<Item = <C as crate::ports::openraft::RaftTypeConfig>::NodeId> + '_ {
        self.progress().iter().filter(move |item| item.val).map(move |item| item.id.clone())
    }

    pub(crate) fn into_leader(self) -> (r: Leader<QS>)
        requires QS::ids_cond(),   // [contract audit, B row 51] as `Leader::new`
            !self.vote.committed_spec(), match self.last_log_id { None => true, Some(l) => <crate::ports::openraft::type_config::alias::CommittedLeaderIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&crate::ports::openraft::vote::RaftLeaderId::to_committed_spec(&self.vote.leader_id), &l.leader_id) matches Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal) },
        ensures r.wf(), r.transfer_to is None, r.committed_vote.leader_id == self.vote.leader_id, r.last_log_id == self.last_log_id,
            crate::ports::openraft::shims::verus_glue::clone_is_identity::<QS>() ==> r.progress.quorum_set == self.quorum_set,   // [O4-3]
            crate::ports::openraft::shims::verus_glue::clone_is_identity::<QS>() ==> r.clock_progress.quorum_set == r.progress.quorum_set,   // [O4-7]
            forall|j: int| 0 <= j < r.progress.entries@.len() ==> (#[trigger] r.progress.entries@[j]).matching is None,   // [O8-3d] its learners too
            QS::ids_cond() ==> crate::ports::openraft::coupling::quorum::ids_from(r.progress.entries@, r.progress.quorum_set.ids_spec(), self.learner_ids@),   // [contract audit, B row 13] every entry is a voter's or one of the candidate's learners
            // [O4-7] the blank entry: the last log id when it is the vote's, else past it
            r.noop_log_id.leader_id == self.vote.leader_id,
            match self.last_log_id { None => r.noop_log_id.index == 0, Some(x) => if x.leader_id == self.vote.leader_id { r.noop_log_id == x } else { r.noop_log_id.index == crate::ports::openraft::shims::verus_glue::succ_spec(x.index) } },
    {
        // Mark the vote as committed, i.e., being granted and saved by a quorum.
        let vote = {
            let vote = self.vote_ref().clone();
            crate::ports::openraft::shims::verus_glue::debug_assert!(!vote.is_committed());
            vote.to_committed()
        };

        // TODO: tricky: the new LeaderId is different from the last log id
        //       Thus only the last().index is used.
        //       Thus the first() is ignored.
        //       But we should not fake the first() there.
        let last = self.last_log_id();
        let last_leader_log_ids = match last.cloned() { Some(l) => Some(LeaderLogIds::new_single(l)), None => None };   // [O3, T3] `Option::map` (no postcondition)

        Leader::new(
            vote,
            self.quorum_set.clone(),
            self.learner_ids,
            last_leader_log_ids, // already Option<LeaderLogIds>
            self.progress_id_gen,
        )
    }
}

} // verus!
