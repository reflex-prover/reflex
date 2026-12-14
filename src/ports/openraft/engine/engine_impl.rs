//! Port of openraft `openraft/src/engine/engine_impl.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::type_config_impl::C;
use std::sync::Arc;
use std::time::Duration;

use crate::ports::openraft::shims::display_more::DisplayOptionExt;

use crate::ports::openraft::LogIdOptionExt;
use crate::ports::openraft::Membership;
use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::core::ServerState;
use crate::ports::openraft::core::raft_msg::AppendEntriesTx;
use crate::ports::openraft::engine::Command;
use crate::ports::openraft::engine::Condition;
use crate::ports::openraft::engine::EngineOutput;
use crate::ports::openraft::engine::Respond;
use crate::ports::openraft::engine::engine_config::EngineConfig;
use crate::ports::openraft::engine::handler::establish_handler::EstablishHandler;
use crate::ports::openraft::engine::handler::following_handler::FollowingHandler;
use crate::ports::openraft::engine::handler::leader_handler::LeaderHandler;
use crate::ports::openraft::engine::handler::log_handler::LogHandler;
use crate::ports::openraft::engine::handler::replication_handler::ReplicationHandler;
use crate::ports::openraft::engine::handler::server_state_handler::ServerStateHandler;
use crate::ports::openraft::engine::handler::snapshot_handler::SnapshotHandler;
use crate::ports::openraft::engine::handler::vote_handler::VoteHandler;
use crate::ports::openraft::entry::RaftEntry;
use crate::ports::openraft::entry::RaftPayload;
use crate::ports::openraft::errors::ForwardToLeader;
use crate::ports::openraft::errors::InitializeError;
use crate::ports::openraft::errors::NotAllowed;
use crate::ports::openraft::errors::NotInMembers;
use crate::ports::openraft::errors::RejectAppendEntries;
use crate::ports::openraft::proposer::Candidate;
use crate::ports::openraft::proposer::Leader;
use crate::ports::openraft::proposer::LeaderQuorumSet;
use crate::ports::openraft::proposer::LeaderState;
use crate::ports::openraft::proposer::leader_state::CandidateState;
use crate::ports::openraft::raft::LogSegment;
use crate::ports::openraft::raft::SnapshotResponse;
use crate::ports::openraft::raft::VoteRequest;
use crate::ports::openraft::raft::VoteResponse;
use crate::ports::openraft::raft::stream_append::StreamAppendResult;
use crate::ports::openraft::raft_state::IOId;
use crate::ports::openraft::raft_state::LogStateReader;
use crate::ports::openraft::raft_state::RaftState;
use crate::ports::openraft::storage::RaftStateMachine;
use crate::ports::openraft::type_config::TypeConfigExt;
use crate::ports::openraft::type_config::alias::LeaderIdOf;
use crate::ports::openraft::type_config::alias::LogIdOf;
use crate::ports::openraft::type_config::alias::OneshotSenderOf;
use crate::ports::openraft::type_config::alias::SmSnapshotOf;
use crate::ports::openraft::type_config::alias::SnapshotMetaOf;
use crate::ports::openraft::type_config::alias::TermOf;
use crate::ports::openraft::type_config::alias::VoteOf;
use crate::ports::openraft::vote::RaftLeaderId;
use crate::ports::openraft::vote::RaftTerm;
use crate::ports::openraft::vote::RaftVote;
use crate::ports::openraft::vote::raft_vote::RaftVoteExt;
use vstd::prelude::*;
use crate::ports::openraft::shims::verus_glue::UnwrapGlue;

verus! {

broadcast use {crate::ports::openraft::coupling::grows::group_log_grows, crate::protocol::ghost_log_exec::group_grows}; // [O11] the step contract's growth, chained; [OCH-5] the storage record's growth through the output frame


/// Raft protocol algorithm.
///
/// It implement the complete raft algorithm except does not actually update any states.
/// But instead, it output commands to let a `RaftRuntime` implementation execute them to actually
/// update the states such as append-log or save-vote by execute .
///
/// This structure only contains necessary information to run raft algorithm,
/// but none of the application specific data.
///
/// Fields are crate-visible because `RaftCore` executes this engine's output and advances its
/// I/O progress. Protocol state transitions should still go through `Engine` or its handlers.
#[derive(Debug)]
pub struct Engine
{
    pub config: EngineConfig,

    /// The state of this raft node.
    pub state: RaftState,

    // TODO: add a Voting state as a container.
    /// The greatest last-log-id reported by a peer that rejected a (pre-)vote.
    ///
    /// Extra election delay applies only while this node's last log is still smaller than this
    /// id. Following a leader long enough to catch up clears the delay without an explicit
    /// reset. `None` means no such log has been seen, or it was cleared when starting an election.
    pub seen_greater_log: Option<LogIdOf>,

    /// Represents the Leader state.
    pub leader: LeaderState,

    /// Represents the Candidate state within Openraft.
    ///
    /// A Candidate can coexist with a Leader in the system.
    /// This scenario is typically used to transition the Leader to a higher term (vote)
    /// without losing leadership status.
    pub candidate: CandidateState,

    /// Represents the Pre-Vote state.
    ///
    /// A pre-candidate runs a Pre-Vote round — probing whether a quorum would grant a vote — before
    /// committing to a real election. Unlike [`candidate`](Self::candidate), entering this state
    /// does not change `vote`: no term bump, no persisted vote. It is only populated when
    /// [`Config::enable_pre_vote`](crate::ports::openraft::Config::enable_pre_vote) is set.
    pub pre_candidate: CandidateState,

    /// Output entry for the runtime.
    pub output: EngineOutput,
}

impl Engine
{
    pub(crate) fn new(init_state: RaftState, config: EngineConfig) -> Self {
        Self {
            config,
            state: (init_state),
            seen_greater_log: None,
            leader: None,
            candidate: None,
            pre_candidate: None,
            output: EngineOutput::new(4096),
        }
    }

    /// Create a new candidate state and return the mutable reference to it.
    ///
    /// The candidate `last_log_id` is initialized with the attributes of Acceptor part:
    /// [`RaftState`]
    pub(crate) fn new_candidate(&mut self, vote: VoteOf)   // [O3, T3] no `&mut` return (it has no contract): callers read `self.candidate`
        ensures self.state.gs == old(self).state.gs, self.state.snapshot_meta == old(self).state.snapshot_meta, self.state.purge_upto == old(self).state.purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(self).state.membership_state, self.state.membership_state), self.state.membership_state == old(self).state.membership_state, crate::ports::openraft::coupling::view::out_frame(old(self).output, self.output), self.state == old(self).state, self.config == old(self).config, self.output == old(self).output, self.leader == old(self).leader, self.pre_candidate == old(self).pre_candidate, self.candidate matches Some(c) && c.vote == vote && c.last_log_id == self.state.log_ids.last_spec() && c.wf() && c.progress.at_least(true) == Set::<u64>::empty(),   // [O4-Q] an empty tally
            self.candidate matches Some(c) && crate::ports::openraft::coupling::member::mem_same(*c.progress.quorum_set, crate::ports::openraft::coupling::member::eff_mem(self.state)) && c.quorum_set == c.progress.quorum_set,   // [O8-3c] the effective membership (was static voters, boundary row 30)
            self.candidate matches Some(c) && (forall|i: int| 0 <= i < c.learner_ids@.len() ==> (*c.quorum_set).nodes@.contains_key(#[trigger] c.learner_ids@[i])),   // [contract audit, B row 13] the learners are the membership's nodes
    {
        let now = crate::ports::openraft::shims::verus_glue::now();
        let last_log_id = self.state.last_log_id().cloned();

        let membership = self.state.membership_state.effective().membership();

        self.candidate = Some(Candidate::new(
            now,
            vote,
            last_log_id,
            Arc::new((*membership).clone()),
            membership.learner_ids(),
            self.state.progress_id_gen.clone(),
        ));
        proof { crate::ports::openraft::coupling::quorum::lemma_clone_qs(); }   // [O8-3c] the candidate counts the effective membership (boundary row 30 retired)
        proof { assert forall|a: &u64, b: u64| #[trigger] call_ensures(<u64 as Clone>::clone, (a,), b) implies b == *a by {} }   // [contract audit, B row 13] the learners are the membership's nodes

    }

    /// Create a new pre-candidate state and return the mutable reference to it.
    ///
    /// Like [`new_candidate`](Self::new_candidate), but for the Pre-Vote round: the resulting
    /// quorum tracker lives in [`pre_candidate`](Self::pre_candidate) and `vote` is only a
    /// hypothetical next-term vote that is never persisted.
    pub(crate) fn new_pre_candidate(&mut self, vote: VoteOf)   // [O3, T3] no `&mut` return (it has no contract): callers read `self.pre_candidate`
        ensures self.state.gs == old(self).state.gs, self.state.snapshot_meta == old(self).state.snapshot_meta, self.state.purge_upto == old(self).state.purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(self).state.membership_state, self.state.membership_state), self.state.membership_state == old(self).state.membership_state, crate::ports::openraft::coupling::view::out_frame(old(self).output, self.output), self.state == old(self).state, self.config == old(self).config, self.output == old(self).output, self.leader == old(self).leader, self.candidate == old(self).candidate, self.pre_candidate matches Some(c) && c.vote == vote && c.last_log_id == self.state.log_ids.last_spec() && c.wf(),
    {
        let now = crate::ports::openraft::shims::verus_glue::now();
        let last_log_id = self.state.last_log_id().cloned();

        let membership = self.state.membership_state.effective().membership();

        self.pre_candidate = Some(Candidate::new(
            now,
            vote,
            last_log_id,
            Arc::new((*membership).clone()),
            membership.learner_ids(),
            self.state.progress_id_gen.clone(),
        ));

    }

    pub(crate) fn startup(&mut self)
        requires self.wf(), self.state.has_room(),
            self.state.vote.data.leader_id.term < u64::MAX,   // [K row] the term does not saturate (as `elect`'s)
            // [fix, F-O2] after `ghost_restart` (or `ghost_init`): a former leader's invariant is the demoted Engine's
            if self.state.is_leader_spec(self.config.id) { self.demoted().inv() } else { self.inv() },
        ensures crate::protocol::ghost_log_io::recvd_same(old(self).output.grecvd@@, self.output.grecvd@@),   // [A24] nothing handed in
            Engine::sent_step(*old(self), *self),   // [A24] IOMatch at the step: what it handed out, if anything
            crate::ports::openraft::raft_state::RaftState::log_grows(&old(self).state, &self.state), self.inv(),
    {
        proof { broadcast use Engine::lemma_sent_step_same; }   // [A24]
        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); broadcast use vstd::laws_cmp::group_laws_cmp; }
        proof { assert(vstd::laws_cmp::obeys_cmp::<crate::ports::openraft::type_config::alias::NodeIdOf>()); }
        crate::ports::openraft::shims::tracing::info!(
            "startup begin: state: {:?}, is_leader: {}, is_voter: {}",
            self.state,
            self.state.is_leader(&self.config.id),
            self.state.membership_state.effective().is_voter(&self.config.id)
        );

        // [fix, F-O2] upstream #2236 (`fix: engine: re-elect former leaders during startup`): a former leader no longer
        // restores leadership without a vote; it demotes its vote and, with leader restore on, campaigns in a higher term.
        let was_leader = self.state.is_leader(&self.config.id);
        if was_leader {
            // Demote the vote in memory only; do not persist it.
            //
            // Saving a non-committed vote would revert the vote value in storage
            // (non-committed < committed for the same leader), breaking the
            // monotonicity invariant of vote storage and of IO progress tracking.
            //
            // Keeping the committed vote in storage is safe: there is no vote `x`
            // such that `(term, node, non-committed) < x < (term, node, committed)`,
            // so any vote accepted later is also greater than the stored one and
            // the next `SaveVote` automatically heals the divergence.
            let ghost pre = *self;   // [fix, F-O2]
            let uncommitted: VoteOf = self.state.vote.data.to_non_committed().into_vote();   // [O3, T3] `Deref` is external
            self.state.vote.update(crate::ports::openraft::shims::verus_glue::now(), Duration::default(), uncommitted);
            proof { Engine::lemma_inv_vote_lease(pre.demoted(), *self); }   // [fix, F-O2] the Engine `ghost_restart` described
            crate::ports::openraft::shims::verus_glue::debug_assert!(!self.state.is_leader(&self.config.id))
        }

        let server_state = if self.state.membership_state.effective().is_voter(&self.config.id) {
            ServerState::Follower
        } else {
            ServerState::Learner
        };

        let ghost pre_ss = *self;   // [O4-6]
        self.state.server_state = server_state;
        proof { Engine::lemma_inv_server_state(pre_ss, *self); }   // [O4-6] the server state is no part of the invariant

        let restore_leader = was_leader && self.config.enable_leader_restore;   // [fix, F-O2] upstream #2236
        let may_campaign = self.state.membership_state.is_voter_in_effective_or_committed(&self.config.id);   // [fix, F-O2] upstream's `is_campaigner_in_effective_or_committed`; at the pin, `is_voter_in_effective_or_committed`
        if restore_leader && may_campaign {
            self.elect();   // [fix, F-O2] a former leader is a member (`is_leader_spec`), and the membership did not change
        }

        crate::ports::openraft::shims::tracing::info!(
            "startup done, id={}, target_state: {:?}",
            self.config.id,
            self.state.server_state
        );
    }

    /// Initialize a node by appending the first log.
    ///
    /// - The first log has to be membership config log.
    /// - The node has to contain no logs at all and the vote is the minimal value. See: [Conditions
    ///   for initialization][precondition].
    ///
    ///
    /// Appending the very first log is slightly different from appending log by a leader or
    /// follower. This step is not confined by the consensus protocol and has to be dealt with
    /// differently.
    ///
    /// [precondition]: crate::ports::openraft::docs::cluster_control::cluster_formation#preconditions-for-initialization
    pub(crate) fn initialize(&mut self, membership: Membership<<C as crate::ports::openraft::RaftTypeConfig>::NodeId, <C as crate::ports::openraft::RaftTypeConfig>::Node>) -> Result<(), InitializeError>
        requires self.inv(), self.state.has_room(), self.leader is None, self.state.io_state.log_progress.accepted is None, (*self.state.membership_state.effective).log_id is None,   // [K2] one node initializes, before any leader, on a fresh store (no accepted io, no membership entry)
            self.state.io_state.cluster_committed.value is None,   // [O4-4 (d), K2] nor a cluster commit
            crate::ports::openraft::coupling::member::mem_wf(self.state.universe(), membership) && crate::ports::openraft::coupling::member::mem_view(self.state.universe(), membership) == (self.state.gc().init_config, Set::<int>::empty()),   // [O8-3, K2] the initial membership is the initial configuration
        ensures crate::protocol::ghost_log_io::recvd_same(old(self).output.grecvd@@, self.output.grecvd@@),   // [A24] nothing handed in
            crate::ports::openraft::raft_state::RaftState::log_grows(&old(self).state, &self.state), self.state.gs == old(self).state.gs, self.state.snapshot_meta == old(self).state.snapshot_meta, self.state.purge_upto == old(self).state.purge_upto, crate::ports::openraft::coupling::view::out_frame(old(self).output, self.output), self.inv(),   // [O4-7] a stutter of the view (coupling.md §1): the term-0 ballot and index 0 are outside it
    {
        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }
        self.check_initialize()?;

        self.check_members_contain_me(&membership)?;
        let ghost pre_i = *self;   // [O4-7]

        // FollowingHandler requires vote to be committed.
        let leader_id = LeaderIdOf::new(TermOf::default(), self.config.id.clone());
        let vote = <VoteOf as RaftVote>::from_leader_id(leader_id.clone(), true);
        self.state.vote.update(crate::ports::openraft::shims::verus_glue::now(), Duration::default(), vote);

        // The very first log id
        let log_id = LogIdOf::new(leader_id.to_committed(), 0);
        let payload = <C as crate::ports::openraft::RaftTypeConfig>::Payload::membership(membership);
        let entry = <C as crate::ports::openraft::RaftTypeConfig>::Entry::new(log_id, payload);
        proof { assert(self.state.wf()) by { reveal(RaftState::wf); } }   // [O3] a fresh node: no accepted io, no log
        let leader_vote = self.following_leader_vote();
        let entries = vec![entry];   // [O4-7, T3] the batch named for the proof
        let ghost es = entries@;   // [O4-7]
        FollowingHandler::do_append_entries(&leader_vote, &mut self.config, &mut self.state, &mut self.output, entries);
        proof {   // [O4-7] a stutter of the view
            assert(es.len() == 1 && es[0] == entry);
            assert(crate::ports::openraft::coupling::member::back_mems(es, 1) =~= Seq::<int>::empty());   // [O8-3] the initialization entry is the effective membership
            assert(crate::ports::openraft::coupling::member::back_mems(es, 0) =~= seq![0int]);
            crate::ports::openraft::coupling::member::lemma_mem_same(self.state.universe(), crate::ports::openraft::coupling::member::eff_mem(self.state), crate::ports::openraft::coupling::member::entry_mem(es[0]));
            assert(es.map_values(|e: <C as crate::ports::openraft::RaftTypeConfig>::Entry| e.log_id)[0] == log_id);
            reveal(crate::ports::openraft::coupling::view::consecutive_after);
            assert(crate::ports::openraft::coupling::view::consecutive_after(pre_i.state.log_ids, es.map_values(|e: <C as crate::ports::openraft::RaftTypeConfig>::Entry| e.log_id)));
            reveal(crate::ports::openraft::coupling::view::extended_view);
            reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf);
            assert(pre_i.candidate is None);   // `roles_ok`: a candidate is above term 0
            assert(self.state.wf()) by { reveal(RaftState::wf); broadcast use vstd::laws_cmp::group_laws_cmp; crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); }
            Engine::lemma_inv_initialize(pre_i, *self);
        }

        Ok(())
    }

    /// Start to elect this node as leader
    pub(crate) fn elect(&mut self)
        requires self.inv(), self.state.has_room(), self.state.vote.data.leader_id.term < u64::MAX,   // [K row] the term does not saturate (`RaftTerm::next` saturates at u64::MAX, where this node would reject its own vote)
            self.leader is None ==> (self.state.membership_state.contains_spec(self.config.id) || (*self.state.membership_state.committed).membership.is_voter_spec(self.config.id)),   // [B row] a campaigner is a member (openraft checks the membership before electing); [B row 24] a leader's call returns at once
        ensures crate::protocol::ghost_log_io::recvd_same(old(self).output.grecvd@@, self.output.grecvd@@),   // [A24] nothing handed in
            crate::ports::openraft::raft_state::RaftState::log_grows(&old(self).state, &self.state), self.inv(), self.state.has_room(),
            Engine::sent_step(*old(self), *self),   // [A24] IOMatch at the step: the vote request handed out, if any
    {
        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); broadcast use vstd::laws_cmp::group_laws_cmp; }
        self.do_elect(false);
    }

    /// Start an election as part of a leadership transfer.
    ///
    /// The emitted vote request is marked so that voters grant it even when the leader lease
    /// has not expired. See: Raft dissertation, section 4.2.3.
    pub(crate) fn elect_by_leadership_transfer(&mut self)
        requires self.inv(), self.state.has_room(), self.state.vote.data.leader_id.term < u64::MAX,   // [K row] the term does not saturate (`RaftTerm::next` saturates at u64::MAX, where this node would reject its own vote)
            self.state.membership_state.contains_spec(self.config.id) || (*self.state.membership_state.committed).membership.is_voter_spec(self.config.id),   // [B row] a campaigner is a member (openraft checks the membership before electing)
        ensures crate::protocol::ghost_log_io::recvd_same(old(self).output.grecvd@@, self.output.grecvd@@),   // [A24] nothing handed in
            crate::ports::openraft::raft_state::RaftState::log_grows(&old(self).state, &self.state), self.inv(), self.state.has_room(),
            Engine::sent_step(*old(self), *self),   // [A24] IOMatch at the step: the vote request handed out, if any
    {
        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); broadcast use vstd::laws_cmp::group_laws_cmp; }
        self.do_elect(true);
    }

    #[verifier::rlimit(60)]
    #[verifier::spinoff_prover]
    fn do_elect(&mut self, leadership_transfer: bool)
        requires self.inv(), self.state.has_room(), self.state.vote.data.leader_id.term < u64::MAX,   // [K row] the term does not saturate (`RaftTerm::next` saturates at u64::MAX, where this node would reject its own vote)
            self.leader is None ==> (self.state.membership_state.contains_spec(self.config.id) || (*self.state.membership_state.committed).membership.is_voter_spec(self.config.id)),   // [B row] a campaigner is a member (openraft checks the membership before electing); [B row 24] a leader's call returns at once
        ensures self.output.grecvd == old(self).output.grecvd,   // [A24] nothing handed in
            crate::ports::openraft::raft_state::RaftState::log_grows(&old(self).state, &self.state), self.inv(), self.state.has_room(),
            Engine::sent_step(*old(self), *self),   // [A24] IOMatch at the step: the vote request handed out, if any
    {
        proof { self.lemma_inv_probe_ok(); self.lemma_inv_voter_member(self.config.id); }   // [contract audit, B row 15] `next_send`'s probe range, on becoming leader; [B row 23] `become_following`'s check
        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); broadcast use vstd::laws_cmp::group_laws_cmp; }
        let ghost pre = *self;   // [O4]
        // An election attempt supersedes any in-flight Pre-Vote round.
        self.pre_candidate = None;

        if self.leader.is_some() {
            crate::ports::openraft::shims::tracing::info!("skip election, already a leader");
            proof { Engine::lemma_sent_step_same(pre, *self); }   // [A24]
            return;
        }

        // A real campaign consumes the timeout selected before it. Sample the
        // timeout that will gate the next campaign before entering this one.
        self.config.resample_election_timeout();

        let new_term = self.state.vote.data.term().next();   // [O3, T3] `Deref` is external
        let leader_id = LeaderIdOf::new(new_term, self.config.id.clone());
        let new_vote = VoteOf::from_leader_id(leader_id, false);

        self.new_candidate(new_vote.clone());
        let candidate = self.candidate.as_ref().unwrap_glue();   // [O3, T3]

        crate::ports::openraft::shims::tracing::info!("{}: new candidate: {}", func_name!(), candidate);

        let last_log_id = candidate.last_log_id().cloned();

        // Simulate sending RequestVote RPC to local node.
        // Safe unwrap(): it won't reject itself ˙–˙
        proof { broadcast use vstd::laws_cmp::group_laws_cmp; crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); }   // [O3] the new term is greater: the vote is granted
        VoteHandler::update_vote(&mut self.config, &mut self.state, &mut self.output, &mut self.leader, &mut self.candidate, &mut self.pre_candidate, &new_vote).unwrap_glue();
        proof { assert(Engine::candidate_wf(self.candidate, self.state, self.config.id)) by { reveal(RaftState::wf); } }   // [O3] the candidate holds the new vote
        let ghost out_mid = self.output;   // [O4]
        let ghost req_g = VoteRequest { vote: new_vote, last_log_id, leadership_transfer };   // [O4]

        // [O4] (ghost) the campaign: LFlush to the whole log first (K row 28: the vote request leaves after the vote's IO,
        // which completes after every earlier log IO, so the log it offers is durable), then LTimeout at the new vote's term.
        // [O14] Recorded, and so certified, before the request is handed out.
        proof { pre.lemma_campaign_guards(new_term); }
        let ghost mid = *self;
        proof { RaftState::lemma_vote_moved(pre.state, self.state); }   // [O12-2] the campaign's vote is strictly greater: the state is raised
        self.state.ghost_flush_all();
        let ghost st_f = self.state;   // [O10-13]
        self.state.ghost_campaign(Ghost(crate::ports::openraft::coupling::rank::enc(self.state.universe(), new_term, self.config.id)));
        proof { RaftState::lemma_moved_same(pre.state, mid.state); RaftState::lemma_moved_trans(pre.state, mid.state, st_f); RaftState::lemma_moved_trans(pre.state, st_f, self.state); }   // [O10-13] the reply binding's transport
        let ghost g1 = *self;   // [O14]
        proof { pre.lemma_campaign_req(new_term, req_g); }   // [O14] the request reads as the recorded `RequestVote`
        proof { assert(mid.wf()); Engine::lemma_wf_ghost_only(&mid, &g1); assert(g1.state.wf()); }   // [O14] the recording changed ghost state only

        self.output.hand_out(&self.state, Command::SendVote {   // [port, O14] `push_command`
            vote_req: VoteRequest {
                vote: new_vote,
                last_log_id,
                leadership_transfer,
            },
        }, Ghost(crate::ports::openraft::coupling::view::vote_req_view(self.state.universe(), req_g)), Ghost(crate::ports::openraft::coupling::view::all_ranks(self.state.universe())));   // [A24] to every node

        proof {   // [A24] the request, to every node, is what the send record gained; it is recorded (a broadcast)
            let m = crate::ports::openraft::coupling::view::vote_req_view(g1.state.universe(), req_g);
            Engine::lemma_bcast_wires(g1.state.glog(), g1.state.universe(), m);
        }
        let ghost e_h = *self;   // [A24]
        ServerStateHandler::update_server_state_if_changed(&self.config, &mut self.state);
        proof { assert(self.wf()); pre.lemma_campaign_coupled(*self, new_term, out_mid, req_g); }
        proof {   // [A24]
            let ws = crate::ports::openraft::coupling::view::to_each(crate::ports::openraft::coupling::view::all_ranks(g1.state.universe()), crate::ports::openraft::coupling::view::vote_req_view(g1.state.universe(), req_g));
            assert(self.state.glog() == g1.state.glog());
            assert(g1.output.gsent@@ == pre.output.gsent@@);
            crate::ports::openraft::coupling::wire::lemma_proj_tg(ws, crate::ports::openraft::coupling::wire::PMsg::VoteReq(req_g));   // [A24, phase 2, step 3] tagged with the request
            assert(g1.state.universe() == pre.state.universe() && g1.state.gc() == pre.state.gc());
            Engine::lemma_sent_step_of(pre, *self, crate::ports::openraft::coupling::wire::tg(ws, crate::ports::openraft::coupling::wire::PMsg::VoteReq(req_g)));
        }
    }

    /// Start a Pre-Vote round.
    ///
    /// Probe whether a quorum *would* grant a vote at `term + 1` without changing any local state:
    /// no term bump, no persisted vote, no server-state change. If a quorum grants (tallied by
    /// [`handle_pre_vote_resp`](Self::handle_pre_vote_resp)), a real [`elect`](Self::elect)
    /// follows.
    ///
    /// While this node's own leader lease is still valid, the round is refused as a complete
    /// no-op: a live Leader is serving this node, and every peer applying the same lease rule
    /// would reject. [`elect`](Self::elect) remains the forced override.
    pub(crate) fn pre_elect(&mut self)
        requires self.inv(), self.state.has_room(), self.state.vote.data.leader_id.term < u64::MAX,   // [K row] the term does not saturate (`RaftTerm::next` saturates at u64::MAX, where this node would reject its own vote)
            self.state.membership_state.contains_spec(self.config.id) || (*self.state.membership_state.committed).membership.is_voter_spec(self.config.id),   // [B row] a campaigner is a member (openraft checks the membership before electing)
        ensures crate::protocol::ghost_log_io::recvd_same(old(self).output.grecvd@@, self.output.grecvd@@),   // [A24] nothing handed in
            Engine::sent_step(*old(self), *self),   // [A24] IOMatch at the step: what it handed out, if anything
            crate::ports::openraft::raft_state::RaftState::log_grows(&old(self).state, &self.state), self.inv(), self.state.has_room(),
    {
        proof { broadcast use Engine::lemma_sent_step_same; }   // [A24]
        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); broadcast use vstd::laws_cmp::group_laws_cmp; }
        let now = crate::ports::openraft::shims::verus_glue::now();
        let leased_vote = &self.state.vote;

        // Refuse to disturb a live Leader: the same lease rule as `handle_pre_vote_req`.
        // Return before resampling the election timeout so a refused round changes nothing.
        if leased_vote.is_committed() && !leased_vote.is_expired(now, Duration::from_millis(0)) {
            crate::ports::openraft::shims::tracing::info!(
                "skip pre-elect: leader lease has not yet expired: {}",
                leased_vote.display_lease_info(now)
            );
            return;
        }

        // Pre-Vote does not advance the persisted vote timestamp. Give every
        // new Pre-Vote round a fresh timeout instead of retaining one sample.
        self.config.resample_election_timeout();

        let new_term = self.state.vote.data.term().next();   // [O3, T3] `Deref` is external
        let leader_id = LeaderIdOf::new(new_term, self.config.id.clone());
        let pre_vote = VoteOf::from_leader_id(leader_id, false);

        self.new_pre_candidate(pre_vote.clone());
        let pre_candidate = self.pre_candidate.as_ref().unwrap_glue();   // [O3, T3]
        crate::ports::openraft::shims::tracing::info!("{}: new pre-candidate: {}", func_name!(), pre_candidate);

        let last_log_id = pre_candidate.last_log_id().cloned();

        // Grant the Pre-Vote to itself. A single-voter cluster reaches a quorum at once and proceeds
        // directly to a real election, without an unnecessary network round-trip.
        let id = self.config.id.clone();
        let quorum_granted = match self.pre_candidate.as_mut() { Some(c) => c.grant_by(&id), None => { crate::ports::openraft::shims::verus_glue::unreachable!("the pre-candidate was just created"); } };   // [O3, T3] the field's `as_mut` keeps the link (a returned `&mut` does not)
        if quorum_granted {
            self.elect();
            return;
        }

        // Unlike `elect`, this neither updates `vote` (no term bump, no SaveVote) nor changes the
        // server state: the node stays a Follower until a quorum would grant the vote.
        let ghost e_pre = *self;   // [O10-13]
        self.output.hand_out(&self.state, Command::SendPreVote {   // [port, O14] `push_command`; a Pre-Vote request is not a message of the specification
            vote_req: VoteRequest::new(pre_vote, last_log_id),
        }, Ghost(arbitrary()), Ghost(Seq::empty()));   // [A24] not a spec message: nothing joins the record
        proof { crate::ports::openraft::coupling::segment::lemma_prefix_refl(e_pre.state.glog()); Engine::lemma_same_tl_grows(e_pre, *self); Engine::lemma_resp_ok_kept_but_last_cmd(e_pre, *self); }   // [O10-13] the replies queued before stay bound
    }

    pub(crate) fn leader_ref(&self) -> (r: Option<&Leader<LeaderQuorumSet>>)
        ensures r is Some == self.leader is Some, r is Some ==> *r.unwrap() == *self.leader.unwrap(),
    {
        match &self.leader {
            Some(leader) => Some(&**leader),
            None => None,
        }
    }

    pub(crate) fn leader_mut(&mut self) -> Option<&mut Leader<LeaderQuorumSet>> {
        match &mut self.leader {
            Some(leader) => Some(&mut **leader),
            None => None,
        }
    }

    pub(crate) fn candidate_ref(&self) -> Option<&Candidate<LeaderQuorumSet>> {
        self.candidate.as_ref()
    }

    pub(crate) fn candidate_mut(&mut self) -> Option<&mut Candidate<LeaderQuorumSet>> {
        self.candidate.as_mut()
    }

    pub(crate) fn pre_candidate_ref(&self) -> Option<&Candidate<LeaderQuorumSet>> {
        self.pre_candidate.as_ref()
    }

    #[cfg(test)]
    #[verifier::external]
    pub(crate) fn pre_candidate_mut(&mut self) -> Option<&mut Candidate<LeaderQuorumSet>> {
        self.pre_candidate.as_mut()
    }

    pub(crate) fn handle_vote_req(&mut self, req: VoteRequest) -> (r: VoteResponse)
        requires self.inv(), self.state.has_room(), self.vote_req_ok(req),   // [K row 29] a well-formed vote request from another node
        ensures crate::protocol::ghost_log_io::recvd_gains(old(self).output.grecvd@@, self.output.grecvd@@, crate::ports::openraft::coupling::recv::vote_req_trx(old(self).state.universe(), req)), Engine::recv_step(*old(self), *self),   // [A24] IOMatch's receive half: the request is what the receive record gained, every receipt one of it
            crate::ports::openraft::raft_state::RaftState::log_grows_in(&old(self).state, &self.state, set![(crate::ports::openraft::coupling::rank::rank(old(self).state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::view::vote_req_view(old(self).state.universe(), req))]),   // [A20-7] the receipts read the request
            self.inv(), self.state.has_room(), crate::ports::openraft::coupling::gstate::recorded(self.state.glog(), crate::ports::openraft::coupling::view::vote_resp_view(self.state.universe(), r, self.state.gc().my_id)),   // E1: the reply is recorded
            Engine::sent_step(*old(self), *self),   // [§8.6] IOMatch at the step against the log, in the library's form
            crate::protocol::ghost_log_io::sent_gains(old(self).output.gsent@@, self.output.gsent@@, crate::ports::openraft::coupling::wire::tg(seq![(crate::ports::openraft::coupling::rank::rank(old(self).state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::view::vote_resp_view(self.state.universe(), r, self.state.gc().my_id))], crate::ports::openraft::coupling::wire::PMsg::VoteResp(r))), crate::ports::openraft::coupling::wire::closed(self.state.universe(), self.state.gc().my_id, crate::ports::openraft::coupling::wire::tg(seq![(crate::ports::openraft::coupling::rank::rank(old(self).state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::view::vote_resp_view(self.state.universe(), r, self.state.gc().my_id))], crate::ports::openraft::coupling::wire::PMsg::VoteResp(r))),   // [A24] IOMatch at the step: the reply returned is what the send record gained
            crate::ports::openraft::coupling::sends::sent_from(self.state.glog(), old(self).state.glog().len() as int, crate::ports::openraft::coupling::rank::rank(old(self).state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::view::vote_resp_view(self.state.universe(), r, self.state.gc().my_id)),   // [A20-7] ... to the candidate
            // [O10-13] honest IOMatch: the host holds the reply until the vote's io flushes (`IOId::new(vote)`); by then it is raw-recorded, or it is owed by a ticket on that io now
            self.state.reply_bound(Some(crate::ports::openraft::raft_state::IOId::of_vote_spec(self.state.vote.data)), crate::ports::openraft::coupling::view::vote_resp_view(self.state.universe(), r, self.state.gc().my_id)),
    {
        proof { self.lemma_inv_probe_ok(); self.lemma_inv_voter_member(self.config.id); }   // [contract audit, B row 15] `next_send`'s probe range, on becoming leader; [B row 23] `become_following`'s check
        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }
        let ghost e_rx = *self; proof { self.output.grecvd.borrow_mut().cross(crate::ports::openraft::coupling::recv::vote_req_trx(self.state.universe(), req)); Engine::lemma_inv_grecvd(e_rx, *self); }   // [port, A24] the receive wrapper: the request joins the receive record
        let ghost pre = *self;   // [O4]
        let now = crate::ports::openraft::shims::verus_glue::now();
        let local_leased_vote = &self.state.vote;

        crate::ports::openraft::shims::tracing::info!("handle vote request: req: {}", req);
        crate::ports::openraft::shims::tracing::info!(
            "handle vote request: my_vote: {}, my_last_log_id: {}, lease: {}",
            **local_leased_vote,
            self.state.last_log_id().display(),
            local_leased_vote.display_lease_info(now)
        );

        // A leadership-transfer election is authorized by the current Leader, thus it proceeds
        // even when the leader lease has not expired.
        // See: Raft dissertation, section 4.2.3.
        if local_leased_vote.is_committed() && !req.leadership_transfer {
            // Current leader lease has not yet expired, reject voting request
            if !local_leased_vote.is_expired(now, Duration::from_millis(0)) {
                crate::ports::openraft::shims::tracing::info!(
                    "reject vote-request: leader lease has not yet expire: {}",
                    local_leased_vote.display_lease_info(now)
                );

                self.ghost_vote_req(Ghost(pre), Ghost(req), false);   // [O4] LRejectVote
                let vr = VoteResponse::new(self.state.vote_ref(), self.state.last_log_id().cloned(), false);   // [port, A24, T3] the reply named, to record it
                let ghost e_io = *self; proof { crate::ports::openraft::coupling::wire::lemma_closed_one(self.state.universe(), self.state.gc().my_id, crate::ports::openraft::coupling::rank::rank(pre.state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::wire::PMsg::VoteResp(vr), crate::ports::openraft::coupling::view::vote_resp_view(self.state.universe(), vr, self.state.gc().my_id)); self.output.gsent.borrow_mut().cross(crate::ports::openraft::coupling::wire::tg(seq![(crate::ports::openraft::coupling::rank::rank(pre.state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::view::vote_resp_view(self.state.universe(), vr, self.state.gc().my_id))], crate::ports::openraft::coupling::wire::PMsg::VoteResp(vr))); Engine::lemma_inv_gsent(e_io, *self); crate::ports::openraft::coupling::recv::lemma_recv_step_tg1(e_rx, *self, (crate::ports::openraft::coupling::rank::rank(e_rx.state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::view::vote_req_view(e_rx.state.universe(), req)), crate::ports::openraft::coupling::wire::PMsg::VoteReq(req)); }   // [port, A24] the send wrapper for a returned reply: it joins the send record
                proof { crate::ports::openraft_exec_bridge::lemma_sent_from_recorded(self.state.glog(), old(self).state.glog().len() as int, crate::ports::openraft::coupling::rank::rank(pre.state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::view::vote_resp_view(self.state.universe(), vr, self.state.gc().my_id)); Engine::lemma_sent_step_one(*old(self), *self, crate::ports::openraft::coupling::rank::rank(pre.state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::view::vote_resp_view(self.state.universe(), vr, self.state.gc().my_id), crate::ports::openraft::coupling::wire::PMsg::VoteResp(vr)); }   // [§8.6] the reply handed out is recorded
                return vr;
            }
        }

        // A Leader never renews the lease on its own `state.vote`: heartbeat replies renew that
        // lease only on followers. The Leader's live lease is the quorum-ack lease, so while a
        // quorum keeps acking this Leader, reject the vote. A leadership-transfer election is
        // authorized by this very Leader, so it proceeds.
        if !req.leadership_transfer {
        if let Some(leader) = self.leader_ref() {
        if leader.is_lease_valid(self.config.timer_config.leader_lease) {
            crate::ports::openraft::shims::tracing::info!("reject vote-request: quorum-ack lease has not yet expired");
            self.ghost_vote_req(Ghost(pre), Ghost(req), false);   // [O4] LRejectVote
            let vr = VoteResponse::new(self.state.vote_ref(), self.state.last_log_id().cloned(), false);   // [port, A24, T3] the reply named, to record it
            let ghost e_io = *self; proof { crate::ports::openraft::coupling::wire::lemma_closed_one(self.state.universe(), self.state.gc().my_id, crate::ports::openraft::coupling::rank::rank(pre.state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::wire::PMsg::VoteResp(vr), crate::ports::openraft::coupling::view::vote_resp_view(self.state.universe(), vr, self.state.gc().my_id)); self.output.gsent.borrow_mut().cross(crate::ports::openraft::coupling::wire::tg(seq![(crate::ports::openraft::coupling::rank::rank(pre.state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::view::vote_resp_view(self.state.universe(), vr, self.state.gc().my_id))], crate::ports::openraft::coupling::wire::PMsg::VoteResp(vr))); Engine::lemma_inv_gsent(e_io, *self); crate::ports::openraft::coupling::recv::lemma_recv_step_tg1(e_rx, *self, (crate::ports::openraft::coupling::rank::rank(e_rx.state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::view::vote_req_view(e_rx.state.universe(), req)), crate::ports::openraft::coupling::wire::PMsg::VoteReq(req)); }   // [port, A24] the send wrapper for a returned reply: it joins the send record
            proof { crate::ports::openraft_exec_bridge::lemma_sent_from_recorded(self.state.glog(), old(self).state.glog().len() as int, crate::ports::openraft::coupling::rank::rank(pre.state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::view::vote_resp_view(self.state.universe(), vr, self.state.gc().my_id)); Engine::lemma_sent_step_one(*old(self), *self, crate::ports::openraft::coupling::rank::rank(pre.state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::view::vote_resp_view(self.state.universe(), vr, self.state.gc().my_id), crate::ports::openraft::coupling::wire::PMsg::VoteResp(vr)); }   // [§8.6] the reply handed out is recorded
            return vr;
        }
        }
        }

        // The first step is to check log. If the candidate has less log, nothing needs to be done.

        if req.last_log_id.as_ref() >= self.state.last_log_id() {
            // Ok
        } else {
            crate::ports::openraft::shims::tracing::info!(
                "reject vote-request: by last_log_id: !(req.last_log_id({}) >= my_last_log_id({})",
                req.last_log_id.display(),
                self.state.last_log_id().display(),
            );
            // The res is not used yet.
            // let _res = Err(RejectVoteRequest::ByLastLogId(self.state.last_log_id().copied()));

            // Return the updated vote, this way the candidate knows which vote is granted, in case
            // the candidate's vote is changed after sending the vote request.
            self.ghost_vote_req(Ghost(pre), Ghost(req), false);   // [O4] LRejectVote
            let vr = VoteResponse::new(self.state.vote_ref(), self.state.last_log_id().cloned(), false);   // [port, A24, T3] the reply named, to record it
            let ghost e_io = *self; proof { crate::ports::openraft::coupling::wire::lemma_closed_one(self.state.universe(), self.state.gc().my_id, crate::ports::openraft::coupling::rank::rank(pre.state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::wire::PMsg::VoteResp(vr), crate::ports::openraft::coupling::view::vote_resp_view(self.state.universe(), vr, self.state.gc().my_id)); self.output.gsent.borrow_mut().cross(crate::ports::openraft::coupling::wire::tg(seq![(crate::ports::openraft::coupling::rank::rank(pre.state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::view::vote_resp_view(self.state.universe(), vr, self.state.gc().my_id))], crate::ports::openraft::coupling::wire::PMsg::VoteResp(vr))); Engine::lemma_inv_gsent(e_io, *self); crate::ports::openraft::coupling::recv::lemma_recv_step_tg1(e_rx, *self, (crate::ports::openraft::coupling::rank::rank(e_rx.state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::view::vote_req_view(e_rx.state.universe(), req)), crate::ports::openraft::coupling::wire::PMsg::VoteReq(req)); }   // [port, A24] the send wrapper for a returned reply: it joins the send record
            proof { crate::ports::openraft_exec_bridge::lemma_sent_from_recorded(self.state.glog(), old(self).state.glog().len() as int, crate::ports::openraft::coupling::rank::rank(pre.state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::view::vote_resp_view(self.state.universe(), vr, self.state.gc().my_id)); Engine::lemma_sent_step_one(*old(self), *self, crate::ports::openraft::coupling::rank::rank(pre.state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::view::vote_resp_view(self.state.universe(), vr, self.state.gc().my_id), crate::ports::openraft::coupling::wire::PMsg::VoteResp(vr)); }   // [§8.6] the reply handed out is recorded
            return vr;
        }

        // Then check vote just as it does for every incoming event.

        let res = VoteHandler::update_vote(&mut self.config, &mut self.state, &mut self.output, &mut self.leader, &mut self.candidate, &mut self.pre_candidate, &req.vote);

        crate::ports::openraft::shims::tracing::info!("handle vote request result: req: {}, result: {:?}", req, res);

        // Return the updated vote, this way the candidate knows which vote is granted, in case
        // the candidate's vote is changed after sending the vote request.
        let ghost mid = *self;   // [A20-7]
        self.ghost_vote_req(Ghost(pre), Ghost(req), res.is_ok());   // [O4] LStepDown + LGrantVote, or LRejectVote
        proof {   // [A20-7] the growth: the vote's update, then the recordings
            let xs = set![(crate::ports::openraft::coupling::rank::rank(pre.state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::view::vote_req_view(pre.state.universe(), req))];
            crate::ports::openraft::coupling::grows::lemma_log_grows_is_in(pre.state, mid.state, xs);
            crate::ports::openraft::coupling::grows::lemma_log_grows_in_trans(pre.state, mid.state, self.state, xs);
        }
        let vr = VoteResponse::new(self.state.vote_ref(), self.state.last_log_id().cloned(), res.is_ok());   // [port, A24, T3] the reply named, to record it
        let ghost e_io = *self; proof { crate::ports::openraft::coupling::wire::lemma_closed_one(self.state.universe(), self.state.gc().my_id, crate::ports::openraft::coupling::rank::rank(pre.state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::wire::PMsg::VoteResp(vr), crate::ports::openraft::coupling::view::vote_resp_view(self.state.universe(), vr, self.state.gc().my_id)); self.output.gsent.borrow_mut().cross(crate::ports::openraft::coupling::wire::tg(seq![(crate::ports::openraft::coupling::rank::rank(pre.state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::view::vote_resp_view(self.state.universe(), vr, self.state.gc().my_id))], crate::ports::openraft::coupling::wire::PMsg::VoteResp(vr))); Engine::lemma_inv_gsent(e_io, *self); crate::ports::openraft::coupling::recv::lemma_recv_step_tg1(e_rx, *self, (crate::ports::openraft::coupling::rank::rank(e_rx.state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::view::vote_req_view(e_rx.state.universe(), req)), crate::ports::openraft::coupling::wire::PMsg::VoteReq(req)); }   // [port, A24] the send wrapper for a returned reply: it joins the send record
        proof { crate::ports::openraft_exec_bridge::lemma_sent_from_recorded(self.state.glog(), old(self).state.glog().len() as int, crate::ports::openraft::coupling::rank::rank(pre.state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::view::vote_resp_view(self.state.universe(), vr, self.state.gc().my_id)); Engine::lemma_sent_step_one(*old(self), *self, crate::ports::openraft::coupling::rank::rank(pre.state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::view::vote_resp_view(self.state.universe(), vr, self.state.gc().my_id), crate::ports::openraft::coupling::wire::PMsg::VoteResp(vr)); }   // [§8.6] the reply handed out is recorded
        vr
    }

    /// Handle a Pre-Vote request.
    ///
    /// Report whether this node *would* grant a vote for `req.vote`, judged by the leader-lease
    /// and last-log-id rules, but **without persisting any vote or changing the term**: the local
    /// state is left untouched and no command is emitted. Unlike
    /// [`handle_vote_req`](Self::handle_vote_req), a Pre-Vote is never a leadership transfer, so
    /// the leader lease is always honored.
    pub(crate) fn handle_pre_vote_req(&mut self, req: VoteRequest) -> (r: VoteResponse)
        requires self.inv(), self.state.has_room(),
        ensures crate::protocol::ghost_log_io::recvd_same(old(self).output.grecvd@@, self.output.grecvd@@),   // [A24] a Pre-Vote request is not a message of the specification: nothing it stands for is handed in
            crate::protocol::ghost_log_io::sent_gains(old(self).output.gsent@@, self.output.gsent@@, crate::ports::openraft::coupling::wire::tg(seq![(crate::ports::openraft::coupling::rank::rank(old(self).state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::view::prevote_resp_view(self.state.universe(), r))], crate::ports::openraft::coupling::wire::PMsg::PreVoteResp(r))), crate::ports::openraft::coupling::wire::closed(self.state.universe(), self.state.gc().my_id, crate::ports::openraft::coupling::wire::tg(seq![(crate::ports::openraft::coupling::rank::rank(old(self).state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::view::prevote_resp_view(self.state.universe(), r))], crate::ports::openraft::coupling::wire::PMsg::PreVoteResp(r))),   // [A24] IOMatch at the step: the reply returned (read as the responder's share at 0/0) is what the send record gained
            crate::ports::openraft::raft_state::RaftState::log_grows(&old(self).state, &self.state), self.inv(), self.state.has_room(), crate::ports::openraft::coupling::gstate::recorded(self.state.glog(), crate::ports::openraft::coupling::view::prevote_resp_view(self.state.universe(), r)),   // E1: the reply is recorded
    {
        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }
        let ghost pre = *self;   // [O4]
        let now = crate::ports::openraft::shims::verus_glue::now();
        let local_leased_vote = &self.state.vote;

        crate::ports::openraft::shims::tracing::info!(
            "handle pre-vote request: req: {}, my_vote: {}, my_last_log_id: {}, lease: {}",
            req,
            **local_leased_vote,
            self.state.last_log_id().display(),
            local_leased_vote.display_lease_info(now)
        );

        // Respect the leader lease: while an established Leader's lease has not expired, this node
        // would not grant a vote, so it would not grant a Pre-Vote either.
        if local_leased_vote.is_committed() && !local_leased_vote.is_expired(now, Duration::from_millis(0)) {
            crate::ports::openraft::shims::tracing::info!("reject pre-vote-request: leader lease has not yet expired");
            self.ghost_share(Ghost(pre));   // [O4] the Pre-Vote reply: LShareCommit at 0/0
            let vr = VoteResponse::new(self.state.vote_ref(), self.state.last_log_id().cloned(), false);   // [port, A24, T3] the reply named, to record it
            let ghost e_io = *self; proof { crate::ports::openraft::coupling::wire::lemma_closed_one(self.state.universe(), self.state.gc().my_id, crate::ports::openraft::coupling::rank::rank(pre.state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::wire::PMsg::PreVoteResp(vr), crate::ports::openraft::coupling::view::prevote_resp_view(self.state.universe(), vr)); self.output.gsent.borrow_mut().cross(crate::ports::openraft::coupling::wire::tg(seq![(crate::ports::openraft::coupling::rank::rank(pre.state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::view::prevote_resp_view(self.state.universe(), vr))], crate::ports::openraft::coupling::wire::PMsg::PreVoteResp(vr))); Engine::lemma_inv_gsent(e_io, *self); }   // [port, A24] the send wrapper for a returned Pre-Vote reply: its share joins the send record
            return vr;
        }

        // A Leader never renews the lease on its own `state.vote`; its live lease is the
        // quorum-ack lease. While a quorum keeps acking this Leader, it would not grant.
        if let Some(leader) = self.leader_ref() {
        if leader.is_lease_valid(self.config.timer_config.leader_lease) {
            crate::ports::openraft::shims::tracing::info!("reject pre-vote-request: quorum-ack lease has not yet expired");
            self.ghost_share(Ghost(pre));   // [O4] the Pre-Vote reply: LShareCommit at 0/0
            let vr = VoteResponse::new(self.state.vote_ref(), self.state.last_log_id().cloned(), false);   // [port, A24, T3] the reply named, to record it
            let ghost e_io = *self; proof { crate::ports::openraft::coupling::wire::lemma_closed_one(self.state.universe(), self.state.gc().my_id, crate::ports::openraft::coupling::rank::rank(pre.state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::wire::PMsg::PreVoteResp(vr), crate::ports::openraft::coupling::view::prevote_resp_view(self.state.universe(), vr)); self.output.gsent.borrow_mut().cross(crate::ports::openraft::coupling::wire::tg(seq![(crate::ports::openraft::coupling::rank::rank(pre.state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::view::prevote_resp_view(self.state.universe(), vr))], crate::ports::openraft::coupling::wire::PMsg::PreVoteResp(vr))); Engine::lemma_inv_gsent(e_io, *self); }   // [port, A24] the send wrapper for a returned Pre-Vote reply: its share joins the send record
            return vr;
        }
        }

        // Reject if the candidate's log is behind.
        if req.last_log_id.as_ref() < self.state.last_log_id() {
            crate::ports::openraft::shims::tracing::info!(
                "reject pre-vote-request: by last_log_id: req.last_log_id({}) < my_last_log_id({})",
                req.last_log_id.display(),
                self.state.last_log_id().display(),
            );
            self.ghost_share(Ghost(pre));   // [O4] the Pre-Vote reply: LShareCommit at 0/0
            let vr = VoteResponse::new(self.state.vote_ref(), self.state.last_log_id().cloned(), false);   // [port, A24, T3] the reply named, to record it
            let ghost e_io = *self; proof { crate::ports::openraft::coupling::wire::lemma_closed_one(self.state.universe(), self.state.gc().my_id, crate::ports::openraft::coupling::rank::rank(pre.state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::wire::PMsg::PreVoteResp(vr), crate::ports::openraft::coupling::view::prevote_resp_view(self.state.universe(), vr)); self.output.gsent.borrow_mut().cross(crate::ports::openraft::coupling::wire::tg(seq![(crate::ports::openraft::coupling::rank::rank(pre.state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::view::prevote_resp_view(self.state.universe(), vr))], crate::ports::openraft::coupling::wire::PMsg::PreVoteResp(vr))); Engine::lemma_inv_gsent(e_io, *self); }   // [port, A24] the send wrapper for a returned Pre-Vote reply: its share joins the send record
            return vr;
        }

        // Whether this node *would* grant the vote, compared the same way as a real vote — but
        // without persisting anything. The local vote and term are left untouched.
        let granted = req.vote.as_ref_vote() >= self.state.vote_ref().as_ref_vote();
        self.ghost_share(Ghost(pre));   // [O4] the Pre-Vote reply: LShareCommit at 0/0
        let vr = VoteResponse::new(self.state.vote_ref(), self.state.last_log_id().cloned(), granted);   // [port, A24, T3] the reply named, to record it
        let ghost e_io = *self; proof { crate::ports::openraft::coupling::wire::lemma_closed_one(self.state.universe(), self.state.gc().my_id, crate::ports::openraft::coupling::rank::rank(pre.state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::wire::PMsg::PreVoteResp(vr), crate::ports::openraft::coupling::view::prevote_resp_view(self.state.universe(), vr)); self.output.gsent.borrow_mut().cross(crate::ports::openraft::coupling::wire::tg(seq![(crate::ports::openraft::coupling::rank::rank(pre.state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::view::prevote_resp_view(self.state.universe(), vr))], crate::ports::openraft::coupling::wire::PMsg::PreVoteResp(vr))); Engine::lemma_inv_gsent(e_io, *self); }   // [port, A24] the send wrapper for a returned Pre-Vote reply: its share joins the send record
        vr
    }

    #[verifier::spinoff_prover]
    pub(crate) fn handle_vote_resp(&mut self, target: <C as crate::ports::openraft::RaftTypeConfig>::NodeId, resp: VoteResponse)
        requires self.inv(), self.state.has_room(), self.vote_resp_ok(target, resp),   // [K row 32] a well-formed vote response from another node
        ensures crate::protocol::ghost_log_io::recvd_gains(old(self).output.grecvd@@, self.output.grecvd@@, crate::ports::openraft::coupling::recv::vote_resp_trx(old(self).state.universe(), target, resp)), Engine::recv_step(*old(self), *self),   // [A24] IOMatch's receive half
            Engine::sent_step(*old(self), *self),   // [A24] IOMatch at the step: what it handed out, if anything
            crate::ports::openraft::raft_state::RaftState::log_grows_in(&old(self).state, &self.state, crate::ports::openraft::coupling::vote::vote_resp_reads(old(self).state.universe(), target, resp)), self.inv(),   // [A20-7] the receipts read the response
    {
        proof { broadcast use Engine::lemma_sent_step_same; }   // [A24]
        let ghost e_rx = *self; proof { self.output.grecvd.borrow_mut().cross(crate::ports::openraft::coupling::recv::vote_resp_trx(self.state.universe(), target, resp)); Engine::lemma_inv_grecvd(e_rx, *self); }   // [port, A24] the receive wrapper: the response joins the receive record
        proof { self.lemma_inv_probe_ok(); self.lemma_inv_voter_member(self.config.id); }   // [contract audit, B row 15] `next_send`'s probe range, on becoming leader; [B row 23] `become_following`'s check
        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }
        let ghost pre = *self;   // [O4]
        crate::ports::openraft::shims::tracing::info!(
            "{}: resp: {}, target: {}, my_vote: {}, my_last_log_id: {}",
            func_name!(),
            resp,
            target,
            self.state.vote_ref(),
            self.state.last_log_id().display()
        );

        proof { let xs = crate::ports::openraft::coupling::vote::vote_resp_reads(pre.state.universe(), target, resp); crate::ports::openraft::coupling::grows::lemma_log_grows_refl(pre.state); crate::ports::openraft::coupling::grows::lemma_log_grows_is_in(pre.state, pre.state, xs); }   // [A20-7] nothing recorded yet
        let Some(candidate) = self.candidate.as_mut() else {   // [O3, T3] the accessor named as its field (a `&mut` accessor has no contract)
            // If the voting process has finished or canceled,
            // just ignore the delayed vote_resp.
            proof { crate::ports::openraft::coupling::recv::lemma_recv_step_tg1(e_rx, *self, (crate::ports::openraft::coupling::rank::rank(e_rx.state.universe(), target), crate::ports::openraft::coupling::view::vote_resp_view(e_rx.state.universe(), resp, crate::ports::openraft::coupling::rank::rank(e_rx.state.universe(), target))), crate::ports::openraft::coupling::wire::PMsg::VoteResp(resp)); }   // [A24]
            return;
        };

        // If resp.vote is different, it may be a delay response to previous voting.
        if resp.vote_granted && &resp.vote == candidate.vote_ref() {
            let quorum_granted = candidate.grant_by(&target);
            self.ghost_vote_granted(Ghost(pre), Ghost(target), Ghost(resp));   // [O4] LReceiveVoteGranted
            let ghost mid = *self;   // [A20-7]
            if quorum_granted {
                crate::ports::openraft::shims::tracing::info!("a quorum granted my vote");
                self.establish_leader();
            }
            proof {   // [A20-7] the growth: the grant's recording, then the leader's establishment
                let xs = crate::ports::openraft::coupling::vote::vote_resp_reads(pre.state.universe(), target, resp);
                let u = pre.state.universe();
                let g = set![(crate::ports::openraft::coupling::rank::rank(u, target), crate::protocol::RaftOR::types::LRaftMessage::VoteResponse { term: crate::ports::openraft::coupling::rank::enc(u, resp.vote.leader_id.term, resp.vote.leader_id.node_id), granted: true, voter: crate::ports::openraft::coupling::rank::rank(u, target) })];
                crate::ports::openraft::coupling::grows::lemma_log_grows_in_widen(pre.state, mid.state, g, xs);
                crate::ports::openraft::coupling::grows::lemma_log_grows_is_in(mid.state, self.state, xs);
                crate::ports::openraft::coupling::grows::lemma_log_grows_in_trans(pre.state, mid.state, self.state, xs);
            }
            proof { crate::ports::openraft::coupling::recv::lemma_recv_step_tg1(e_rx, *self, (crate::ports::openraft::coupling::rank::rank(e_rx.state.universe(), target), crate::ports::openraft::coupling::view::vote_resp_view(e_rx.state.universe(), resp, crate::ports::openraft::coupling::rank::rank(e_rx.state.universe(), target))), crate::ports::openraft::coupling::wire::PMsg::VoteResp(resp)); }   // [A24]
            return;
        }

        // If not equal, vote is rejected:

        // Note that it is still possible seeing a smaller vote:
        // - The target has more logs than this node;
        // - Or leader lease on remote node is not expired;
        // - It is a delayed response of previous voting(resp.vote_granted could be true)
        // In any case, no need to proceed.

        // Seen a higher log. Record it so that the next election will be delayed for a while.
        if resp.last_log_id.as_ref() > self.state.last_log_id() {
            crate::ports::openraft::shims::tracing::info!(
                "{}: seen a greater log id: {}",
                func_name!(),
                resp.last_log_id.display()
            );
            self.set_greater_log(resp.last_log_id.clone());
        }

        // When vote request is rejected, only update to the non-committed version of the vote.
        //
        // This prevents a dangerous scenario when state reversion is allowed:
        // 1. A node was a leader but its state reverted to a previous version
        // 2. The node restarts and begins election
        // 3. It receives a vote response containing its own previous leader vote
        // 4. Without this protection, it would update to that committed vote and become leader again
        // 5. However, it lacks the necessary logs, causing committed entries to be lost or inconsistent
        //
        // By using the non-committed version, we prevent this reverted node from becoming leader
        // while still allowing proper vote updates for legitimate cases.
        let vote = resp.vote.to_non_committed().into_vote();

        // Update if resp.vote is greater.
        VoteHandler::update_vote(&mut self.config, &mut self.state, &mut self.output, &mut self.leader, &mut self.candidate, &mut self.pre_candidate, &vote).ok();
        let ghost mid = *self;   // [A20-7]
        self.ghost_vote_resp_reject(Ghost(pre), Ghost(target), Ghost(resp));   // [O4] LStepDown on a higher vote, else nothing
        proof {   // [A20-7] the growth: the vote's update, then the recording
            let xs = crate::ports::openraft::coupling::vote::vote_resp_reads(pre.state.universe(), target, resp);
            let u = pre.state.universe();
            let r = set![(crate::ports::openraft::coupling::rank::rank(u, target), crate::ports::openraft::coupling::view::vote_resp_view(u, resp, crate::ports::openraft::coupling::rank::rank(u, target)))];
            crate::ports::openraft::coupling::grows::lemma_log_grows_is_in(pre.state, mid.state, xs);
            crate::ports::openraft::coupling::grows::lemma_log_grows_in_widen(mid.state, self.state, r, xs);
            crate::ports::openraft::coupling::grows::lemma_log_grows_in_trans(pre.state, mid.state, self.state, xs);
        }
        proof { crate::ports::openraft::coupling::recv::lemma_recv_step_tg1(e_rx, *self, (crate::ports::openraft::coupling::rank::rank(e_rx.state.universe(), target), crate::ports::openraft::coupling::view::vote_resp_view(e_rx.state.universe(), resp, crate::ports::openraft::coupling::rank::rank(e_rx.state.universe(), target))), crate::ports::openraft::coupling::wire::PMsg::VoteResp(resp)); }   // [A24]
    }

    /// Handle a Pre-Vote response.
    ///
    /// Advance the Pre-Vote tally. When a quorum would grant, start the real election via
    /// [`elect`](Self::elect).
    ///
    /// On rejection, if the responder reports a strictly higher vote, the local vote is
    /// updated and persisted to catch up to a term that already exists in the cluster.
    /// This does not grant a vote to anyone — it only propagates term information
    /// (mirroring `handle_vote_resp` and etcd's term-propagation on message receipt).
    /// Without it, a lower-term cohort can never discover a higher term via Pre-Vote,
    /// causing a permanent election deadlock during membership changes (issue #1796).
    #[verifier::spinoff_prover]
    pub(crate) fn handle_pre_vote_resp(&mut self, target: <C as crate::ports::openraft::RaftTypeConfig>::NodeId, resp: VoteResponse)
        requires self.inv(), self.state.has_room(), self.state.vote.data.leader_id.term < u64::MAX,   // [K row] the term does not saturate
            self.vote_resp_ok(target, resp),   // [K row 32] a well-formed reply from another node
        ensures crate::protocol::ghost_log_io::recvd_gains(old(self).output.grecvd@@, self.output.grecvd@@, crate::ports::openraft::coupling::recv::prevote_resp_trx(old(self).state.universe(), target, resp)), Engine::recv_step(*old(self), *self),   // [A24] IOMatch's receive half
            Engine::sent_step(*old(self), *self),   // [A24] IOMatch at the step: what it handed out, if anything
            crate::ports::openraft::raft_state::RaftState::log_grows_in(&old(self).state, &self.state, set![(crate::ports::openraft::coupling::rank::rank(old(self).state.universe(), target), crate::ports::openraft::coupling::view::prevote_resp_view(old(self).state.universe(), resp))]), self.inv(),   // [A20-7] the receipt reads the reply
    {
        proof { broadcast use Engine::lemma_sent_step_same; }   // [A24]
        let ghost e_rx = *self; proof { self.output.grecvd.borrow_mut().cross(crate::ports::openraft::coupling::recv::prevote_resp_trx(self.state.universe(), target, resp)); Engine::lemma_inv_grecvd(e_rx, *self); }   // [port, A24] the receive wrapper: the reply joins the receive record
        proof { self.lemma_inv_probe_ok(); self.lemma_inv_voter_member(self.config.id); }   // [contract audit, B row 15] `next_send`'s probe range, on becoming leader; [B row 23] `become_following`'s check
        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }
        let ghost pre = *self;   // [O4]
        crate::ports::openraft::shims::tracing::info!(
            "{}: target: {}, resp: {}, my_vote: {}, my_last_log_id: {}",
            func_name!(),
            target,
            resp,
            self.state.vote_ref(),
            self.state.last_log_id().display()
        );

        proof { let xs = set![(crate::ports::openraft::coupling::rank::rank(pre.state.universe(), target), crate::ports::openraft::coupling::view::prevote_resp_view(pre.state.universe(), resp))]; crate::ports::openraft::coupling::grows::lemma_log_grows_refl(pre.state); crate::ports::openraft::coupling::grows::lemma_log_grows_is_in(pre.state, pre.state, xs); }   // [A20-7] nothing recorded yet
        if self.pre_candidate.is_none() {
            // The Pre-Vote round has finished or been canceled; ignore the delayed response.
            proof { crate::ports::openraft::coupling::recv::lemma_recv_step_tg1(e_rx, *self, (crate::ports::openraft::coupling::rank::rank(e_rx.state.universe(), target), crate::ports::openraft::coupling::view::prevote_resp_view(e_rx.state.universe(), resp)), crate::ports::openraft::coupling::wire::PMsg::PreVoteResp(resp)); }   // [A24]
            return;
        }

        // A Pre-Vote response reports whether the target *would* grant the vote. Unlike a real vote
        // response, the responder does not adopt the candidate's vote, so the grant is read from
        // `vote_granted` rather than by comparing votes.
        if resp.vote_granted {
            let quorum_granted = match self.pre_candidate.as_mut() { Some(c) => c.grant_by(&target), None => { crate::ports::openraft::shims::verus_glue::unreachable!("checked above"); } };   // [O3, T3] the field's `as_mut` keeps the link (a returned `&mut` does not)
            if quorum_granted {
                proof { reveal(Engine::wf); assert(pre.round_member()); }   // [contract audit, B row 24, proved] an open round of a node that is not a leader is a member's (`round_member`)
                crate::ports::openraft::shims::tracing::info!("a quorum would grant the vote; starting a real election");
                self.elect();
            }
            proof { let xs = set![(crate::ports::openraft::coupling::rank::rank(pre.state.universe(), target), crate::ports::openraft::coupling::view::prevote_resp_view(pre.state.universe(), resp))]; crate::ports::openraft::coupling::grows::lemma_log_grows_is_in(pre.state, self.state, xs); }   // [A20-7] a campaign records no receipt
            proof { crate::ports::openraft::coupling::recv::lemma_recv_step_tg1(e_rx, *self, (crate::ports::openraft::coupling::rank::rank(e_rx.state.universe(), target), crate::ports::openraft::coupling::view::prevote_resp_view(e_rx.state.universe(), resp)), crate::ports::openraft::coupling::wire::PMsg::PreVoteResp(resp)); }   // [A24]
            return;
        }

        // Rejected. If the responder has a longer log, delay the next election attempt.
        if resp.last_log_id.as_ref() > self.state.last_log_id() {
            crate::ports::openraft::shims::tracing::info!(
                "{}: seen a greater log id during pre-vote: {}",
                func_name!(),
                resp.last_log_id.display()
            );
            self.set_greater_log(resp.last_log_id.clone());
        }

        // Adopt the responder's higher term, same as handle_vote_resp does on reject.
        // Only adopt a strictly higher vote; an equal vote must not disturb the ongoing
        // Pre-Vote round (update_vote would clear pre_candidate via become_following).
        // Without this term propagation, a lower-term cohort can never discover a higher
        // term via Pre-Vote and stays permanently deadlocked (issue #1796).
        let ghost mid0 = *self;   // [A20-7]
        proof { let xs = set![(crate::ports::openraft::coupling::rank::rank(pre.state.universe(), target), crate::ports::openraft::coupling::view::prevote_resp_view(pre.state.universe(), resp))]; crate::ports::openraft::coupling::grows::lemma_log_grows_is_in(pre.state, mid0.state, xs); }
        if resp.vote.as_ref_vote() > self.state.vote_ref().as_ref_vote() {
            let vote = resp.vote.to_non_committed().into_vote();
            VoteHandler::update_vote(&mut self.config, &mut self.state, &mut self.output, &mut self.leader, &mut self.candidate, &mut self.pre_candidate, &vote).ok();
            proof { crate::ports::openraft::shims::verus_glue::lemma_ref_vote_order(resp.vote.leader_id, resp.vote.committed, pre.state.vote.data.leader_id, pre.state.vote.data.committed); }   // [O4] a greater reply names another node (K row 32)
            let ghost mid = *self;   // [A20-7]
            self.ghost_adopt_vote(Ghost(pre), Ghost(target), Ghost(resp), Ghost(crate::ports::openraft::coupling::view::prevote_resp_view(pre.state.universe(), resp)));   // [O4] LStepDown on a higher vote, else nothing
            proof {   // [A20-7] the growth: the vote's update, then the recording
                let xs = set![(crate::ports::openraft::coupling::rank::rank(pre.state.universe(), target), crate::ports::openraft::coupling::view::prevote_resp_view(pre.state.universe(), resp))];
                crate::ports::openraft::coupling::grows::lemma_log_grows_is_in(pre.state, mid.state, xs);
                crate::ports::openraft::coupling::grows::lemma_log_grows_in_trans(pre.state, mid.state, self.state, xs);
            }
        }
        proof { crate::ports::openraft::coupling::recv::lemma_recv_step_tg1(e_rx, *self, (crate::ports::openraft::coupling::rank::rank(e_rx.state.universe(), target), crate::ports::openraft::coupling::view::prevote_resp_view(e_rx.state.universe(), resp)), crate::ports::openraft::coupling::wire::PMsg::PreVoteResp(resp)); }   // [A24]
    }

    /// Append entries to follower/learner.
    ///
    /// Also clean conflicting entries and update membership state.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(40)]   // [A20-7]
    pub(crate) fn handle_append_entries(&mut self, vote: &VoteOf, segment: LogSegment, tx: AppendEntriesTx)
        requires self.inv(), self.state.has_room(), Self::append_request_ok(self.state, segment), vote.committed, crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&vote.leader_id) != self.config.id,   // [K row] an AppendEntries request carries the leader's committed vote, never this node's own
            self.ae_req_ok(*vote, segment),   // [O4-4, K row 36] a well-formed request (coupling.md §10)
        ensures self.state.io_state.apply_progress == old(self).state.io_state.apply_progress,   // [A24, phase 2] the commit moves at the carrier's step, not here
            crate::protocol::ghost_log_io::recvd_gains(old(self).output.grecvd@@, self.output.grecvd@@, crate::ports::openraft::coupling::recv::ae_trx(old(self).state.universe(), *vote, segment)), Engine::recv_step(*old(self), *self),   // [A24] IOMatch's receive half: the request's components, every receipt one of them
            Engine::sent_step(*old(self), *self),   // [A24] IOMatch at the step: what it handed out, if anything
            crate::ports::openraft::raft_state::RaftState::log_grows_in(&old(self).state, &self.state, crate::ports::openraft::coupling::follow::ae_reads(crate::ports::openraft::coupling::rank::rank(old(self).state.universe(), vote.leader_id.node_id), old(self).state.universe(), *vote, segment)),   // [A20-7] the receipts read the request's components
            self.inv_owed(*vote), crate::ports::openraft::coupling::view::out_frame_but_last(old(self).output, self.output),   // [O4-4] the commit step owed (coupling.md §2.9); [O10-13] the reply is the one new command
            // [O10-10] IOMatch: the reply queued (sent by the host once the io flushed) is the recorded `AppendResponse`
            exists|i: int| #![trigger self.output.commands@[i]] 0 <= i < self.output.commands@.len()
                && (self.output.commands@[i] matches Command::Respond { resp: Respond::AppendEntries(vs), when }
                    && crate::ports::openraft::coupling::gstate::recorded(self.state.glog(), crate::ports::openraft::coupling::view::ae_reply_view(self.state.universe(), self.state.gc().my_id, *vote, vs.value))
                    && crate::ports::openraft::coupling::sends::sent_from(self.state.glog(), old(self).state.glog().len() as int, crate::ports::openraft::coupling::rank::rank(old(self).state.universe(), vote.leader_id.node_id), crate::ports::openraft::coupling::view::ae_reply_view(self.state.universe(), self.state.gc().my_id, *vote, vs.value))   // [A20-7] ... to the request's leader
                    && self.reply_bound_when(when, crate::ports::openraft::coupling::view::ae_reply_view(self.state.universe(), self.state.gc().my_id, *vote, vs.value))   // [O10-13] honest: raw-recorded now, or owed by a ticket on the condition's io
                    && crate::ports::openraft::coupling::follow::recvs_of(self.state.glog()) == crate::ports::openraft::coupling::follow::recvs_of(old(self).state.glog()) + crate::ports::openraft::coupling::follow::ae_recvs(old(self).state.universe(), *vote, segment, crate::protocol::RaftOR::ghost_log::replay(old(self).state.glog()), vs.value)),   // [O10-13, T7b] the batch message map by the reply's outcome
            self.config == old(self).config, self.state.gs.universe == old(self).state.gs.universe, crate::ports::openraft::shims::verus_glue::is_le(crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(vote.leader_id, true, self.state.vote.data.leader_id, self.state.vote.data.committed)),   // [O4-4 (d)]
    {
        proof { broadcast use Engine::lemma_sent_step_same; }   // [A24]
        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }
        crate::ports::openraft::shims::tracing::debug!(
            "{}: vote: {}, segment: {}, my_vote: {}, my_last_log_id: {}",
            func_name!(),
            vote,
            segment,
            self.state.vote_ref(),
            self.state.last_log_id().display()
        );

        let ghost pre = *self;   // [O4-4]
        let r0 = self.append_entries(vote, segment);
        let ghost r = r0;   // [O10-10]
        proof {   // [A24] the receipts the request wrote are among its components (the batch map, from its leader)
            Engine::lemma_request_numbered(pre.state, segment);
            crate::ports::openraft::coupling::recv::lemma_ae_receipts(pre.state.glog(), self.state.glog(), pre.state.universe(), *vote, segment, crate::protocol::RaftOR::ghost_log::replay(pre.state.glog()), crate::ports::openraft::coupling::view::stream_of(r0));
            crate::ports::openraft::coupling::wire::lemma_proj_tg(crate::ports::openraft::coupling::recv::ae_rx(pre.state.universe(), *vote, segment), crate::ports::openraft::coupling::recv::ae_pmsg(*vote, segment));   // [A24, phase 2, step 3] the readings are the request's payload readings
            crate::ports::openraft::coupling::recv::lemma_ae_trx_ok(pre.state.universe(), *vote, segment);
            crate::ports::openraft::coupling::recv::lemma_recv_step_of(pre, *self, crate::ports::openraft::coupling::recv::ae_trx(pre.state.universe(), *vote, segment));
        }
        let ghost e_ae = *self;   // [A24]
        let stream_result: StreamAppendResult = match r0 {   // [O10-10, T3] `.map_err(Into::into)` written out: the error's `From` has no spec
            Ok(x) => Ok(x),
            Err(RejectAppendEntries::RejectVote(rv)) => Err(crate::ports::openraft::raft::StreamAppendError::HigherVote(rv.higher)),
            Err(RejectAppendEntries::ConflictingLogId(cl)) => Err(crate::ports::openraft::raft::StreamAppendError::Conflict(cl.expect)),
        };
        let ghost sr = stream_result;   // [O10-10]
        proof { assert(sr == crate::ports::openraft::coupling::view::stream_of(r)); }
        let ghost e1 = *self;   // [O4-4]

        let condition = if stream_result.is_ok() {
            Some(Condition::IOFlushed {
                io_id: self.state.accepted_log_io().unwrap_glue().clone(),
            })
        } else {
            None
        };

        let vs = crate::ports::openraft::engine::ValueSender::new(stream_result, tx);   // [O10-10, T3] `Respond::new` written out: its `From` has no spec
        // [O14] the reply is certified before it is handed out: `append_entries` recorded its segment
        let ghost am = crate::ports::openraft::coupling::view::ae_reply_view(self.state.universe(), self.state.gc().my_id, *vote, sr);
        let ghost ds = seq![crate::ports::openraft::coupling::rank::rank(self.state.universe(), vote.leader_id.node_id)];   // [A24] to the leader
        self.output.hand_out(&self.state, Command::Respond {   // [port, O14] `push_command`
            when: condition,
            resp: Respond::AppendEntries(vs),
        }, Ghost(am), Ghost(ds));
        proof {
            Engine::lemma_out_frame_push_last(e1.output, self.output);   // [O10-13]
            Engine::lemma_out_frame_but_last_trans(pre.output, e1.output, self.output);
            crate::ports::openraft::coupling::segment::lemma_prefix_refl(e1.state.glog());
            Engine::lemma_wire_ok_out(e1, *self);   // [O4-4] the reply is no message command
        }
        let ghost n = self.output.commands@.len() - 1;   // [O10-10] the reply's position
        let ghost me = self.state.gc().my_id;
        let ghost u = self.state.universe();
        proof { assert(self.output.commands@[n] matches Command::Respond { resp: Respond::AppendEntries(vs2), .. } && vs2.value == sr); }
        proof {
            assert(crate::ports::openraft::coupling::gstate::recorded(self.state.glog(), crate::ports::openraft::coupling::view::ae_reply_view(u, me, *vote, sr)));
            assert(self.reply_bound_when(condition, crate::ports::openraft::coupling::view::ae_reply_view(u, me, *vote, sr)));   // [O10-13]
            assert(self.output.commands@[n] matches Command::Respond { resp: Respond::AppendEntries(vs2), when }
                && crate::ports::openraft::coupling::gstate::recorded(self.state.glog(), crate::ports::openraft::coupling::view::ae_reply_view(self.state.universe(), self.state.gc().my_id, *vote, vs2.value))
                && crate::ports::openraft::coupling::sends::sent_from(self.state.glog(), pre.state.glog().len() as int, crate::ports::openraft::coupling::rank::rank(pre.state.universe(), vote.leader_id.node_id), crate::ports::openraft::coupling::view::ae_reply_view(self.state.universe(), self.state.gc().my_id, *vote, vs2.value))
                && self.reply_bound_when(when, crate::ports::openraft::coupling::view::ae_reply_view(self.state.universe(), self.state.gc().my_id, *vote, vs2.value))
                && crate::ports::openraft::coupling::follow::recvs_of(self.state.glog()) == crate::ports::openraft::coupling::follow::recvs_of(pre.state.glog()) + crate::ports::openraft::coupling::follow::ae_recvs(pre.state.universe(), *vote, segment, crate::protocol::RaftOR::ghost_log::replay(pre.state.glog()), vs2.value));   // [O10-13, T7b]
            // [O10-13] the reply's binding joins the invariant
            assert(self.resp_bound(condition, Respond::AppendEntries(vs)));
            assert(self.last_resp_bound());
            Engine::lemma_same_tl_grows(e1, *self);
            Engine::lemma_resp_ok_push(e1, *self);
        }
        proof { crate::ports::openraft::coupling::recv::lemma_recv_step_same(e_ae, *self); crate::ports::openraft::coupling::recv::lemma_recv_step_trans(pre, e_ae, *self); }   // [A24] nothing received after the request's step
    }

    #[verifier::spinoff_prover]
    #[verifier::rlimit(160)]   // [A20-7]; [A24, phase 2] the receive record's crossing and the commit's frame
    pub(crate) fn append_entries(
        &mut self,
        vote: &VoteOf,
        segment: LogSegment,
    ) -> (r: Result<Option<LogIdOf>, RejectAppendEntries>)
        requires self.inv(), self.state.has_room(), Self::append_request_ok(self.state, segment), vote.committed, crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&vote.leader_id) != self.config.id,   // [K row] an AppendEntries request carries the leader's committed vote, never this node's own
            self.ae_req_ok(*vote, segment),   // [O4-4, K row 36] a well-formed request (coupling.md §10)
        ensures self.state.io_state.apply_progress == old(self).state.io_state.apply_progress,   // [A24, phase 2] the commit moves at the carrier's step, not here
            crate::ports::openraft::raft_state::RaftState::log_grows_in(&old(self).state, &self.state, crate::ports::openraft::coupling::follow::ae_reads(crate::ports::openraft::coupling::rank::rank(old(self).state.universe(), vote.leader_id.node_id), old(self).state.universe(), *vote, segment)),   // [A20-7] the receipts read the request's components
            r is Ok ==> self.state.io_state.log_progress.accepted is Some,
            // [OCH-5] IOMatch of the storage channel at the step: the entries an accepted request had appended are, entry by entry, what the log now holds
            r is Ok ==> crate::ports::openraft::coupling::stream::follower_append_held(self.state, old(self).output.gstore@@, self.output.gstore@@),
            self.inv_owed(*vote), crate::ports::openraft::coupling::view::out_frame0(old(self).output, self.output), self.output.gsent == old(self).output.gsent, crate::protocol::ghost_log_io::sent_same(old(self).output.gsent@@, self.output.gsent@@),   // [O4-4] the commit step at the request's vote is owed (coupling.md §2.9)
            crate::protocol::ghost_log_io::recvd_gains(old(self).output.grecvd@@, self.output.grecvd@@, crate::ports::openraft::coupling::recv::ae_trx(old(self).state.universe(), *vote, segment)),   // [A24] the receive wrapper for an AppendEntries request: its components join the receive record
            Engine::recv_step(*old(self), *self),   // [§8.6] IOMatch at the step against the log, in the library's form
            // [O10-13, T7b] the batch message map: the step's receives are the request's spec components by outcome
            crate::ports::openraft::coupling::follow::recvs_of(self.state.glog()) == crate::ports::openraft::coupling::follow::recvs_of(old(self).state.glog()) + crate::ports::openraft::coupling::follow::ae_recvs(old(self).state.universe(), *vote, segment, crate::protocol::RaftOR::ghost_log::replay(old(self).state.glog()), crate::ports::openraft::coupling::view::stream_of(r)),
            crate::ports::openraft::coupling::gstate::recorded(self.state.glog(), crate::ports::openraft::coupling::view::ae_reply_view(self.state.universe(), self.state.gc().my_id, *vote, crate::ports::openraft::coupling::view::stream_of(r))),   // [O10-10] IOMatch: the reply is the recorded one
            crate::ports::openraft::coupling::sends::sent_from(self.state.glog(), old(self).state.glog().len() as int, crate::ports::openraft::coupling::rank::rank(old(self).state.universe(), vote.leader_id.node_id), crate::ports::openraft::coupling::view::ae_reply_view(self.state.universe(), self.state.gc().my_id, *vote, crate::ports::openraft::coupling::view::stream_of(r))),   // [A20-7] ... to the request's leader
            // [O10-13] honest IOMatch: a refusal's reply leaves at the step and is in the raw history; an accept's waits for the
            // accepted io's flush and is raw-recorded or owed by a ticket on that io
            r is Err ==> crate::ports::openraft::coupling::tickets::raw_recorded(self.state.gs.tl@@, crate::ports::openraft::coupling::view::ae_reply_view(self.state.universe(), self.state.gc().my_id, *vote, crate::ports::openraft::coupling::view::stream_of(r))),
            r is Ok ==> self.state.reply_bound(self.state.io_state.log_progress.accepted, crate::ports::openraft::coupling::view::ae_reply_view(self.state.universe(), self.state.gc().my_id, *vote, crate::ports::openraft::coupling::view::stream_of(r))),
            self.config == old(self).config, self.state.gs.universe == old(self).state.gs.universe, crate::ports::openraft::shims::verus_glue::is_le(crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(vote.leader_id, true, self.state.vote.data.leader_id, self.state.vote.data.committed)),   // [O4-4 (d)] the request's vote is at most the vote now
    {
        hide(crate::protocol::ghost_log_core::replay);   // [StateMatch 1b] the step lemmas carry what the body needs of it
        let ghost e_rx = *self; proof { self.output.grecvd.borrow_mut().cross(crate::ports::openraft::coupling::recv::ae_trx(self.state.universe(), *vote, segment)); Engine::lemma_inv_grecvd(e_rx, *self); }   // [port, A24] the receive wrapper: the request's components join the receive record
        proof { self.lemma_inv_probe_ok(); self.lemma_inv_voter_member(self.config.id); }   // [contract audit, B row 15] `next_send`'s probe range, on becoming leader; [B row 23] `become_following`'s check
        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }
        let ghost pre = *self;   // [O4-4]
        let ghost seg = segment;   // [O4-4]
        proof { crate::ports::openraft::shims::verus_glue::lemma_ref_vote_refl(vote.leader_id, true); crate::ports::openraft::shims::verus_glue::lemma_ref_vote_order(vote.leader_id, true, pre.state.vote.data.leader_id, pre.state.vote.data.committed); }   // [O4-4 (d)]
        match VoteHandler::update_vote(&mut self.config, &mut self.state, &mut self.output, &mut self.leader, &mut self.candidate, &mut self.pre_candidate, vote) {   // [O4-4, T3] `?` written out: the early return carries the refusal's record
            Ok(()) => {}   // [O4-4, T3]
            Err(e) => {
                let ghost m0 = *self;   // [A20-7]
                self.ghost_ae_low_vote(Ghost(pre), Ghost(*vote), Ghost(seg));
                proof { let u = pre.state.universe(); let src = crate::ports::openraft::coupling::rank::rank(u, vote.leader_id.node_id); let xs = crate::ports::openraft::coupling::follow::ae_reads(src, u, *vote, seg); crate::ports::openraft::coupling::follow::lemma_ae_reads_has(src, u, *vote, seg, 0); crate::ports::openraft::coupling::grows::lemma_log_grows_is_in(pre.state, m0.state, xs); crate::ports::openraft::coupling::grows::lemma_log_grows_in_widen(m0.state, self.state, set![(src, crate::ports::openraft::coupling::follow::first_comp(u, *vote, seg))], xs); crate::ports::openraft::coupling::grows::lemma_log_grows_in_trans(pre.state, m0.state, self.state, xs); }   // [A20-7]
                proof { let fc = crate::ports::openraft::coupling::follow::first_comp(pre.state.universe(), *vote, seg); assert(crate::ports::openraft::coupling::follow::recvs_of(pre.state.glog()).push(fc) =~= crate::ports::openraft::coupling::follow::recvs_of(pre.state.glog()) + seq![fc]); }   // [O10-13, T7b]
                proof { self.lemma_inv_owed(*vote); reveal(Engine::wf); assert(crate::ports::openraft::coupling::follow::reject_resp(pre.alpha(), pre.state.gc()) == crate::ports::openraft::coupling::view::ae_reply_view(self.state.universe(), self.state.gc().my_id, *vote, Err(crate::ports::openraft::raft::StreamAppendError::HigherVote(e.higher)))); }   // [O10-10]
                proof { Engine::lemma_ae_recv_step(*old(self), *self, *vote, seg, crate::ports::openraft::coupling::view::stream_of(Err(RejectAppendEntries::RejectVote(e)))); }   // [§8.6]
                return Err(RejectAppendEntries::RejectVote(e));   // [O4-4, T3] LRejectAppendEntries: a lower term; [O10-10, T3] `From::from(e)` written out (no spec)
            }
        }
        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }
        let ghost m1 = *self;   // [A20-7]
        self.ghost_ae_vote(Ghost(pre), Ghost(*vote), Ghost(crate::ports::openraft::coupling::follow::first_comp(pre.state.universe(), *vote, seg)));   // [O4-4] LStepDown when the term rises
        let ghost mid = *self;   // [O4-4]
        proof { let u = pre.state.universe(); let src = crate::ports::openraft::coupling::rank::rank(u, vote.leader_id.node_id); let xs = crate::ports::openraft::coupling::follow::ae_reads(src, u, *vote, seg); crate::ports::openraft::coupling::follow::lemma_ae_reads_has(src, u, *vote, seg, 0); crate::ports::openraft::coupling::grows::lemma_log_grows_is_in(pre.state, m1.state, xs); crate::ports::openraft::coupling::grows::lemma_log_grows_in_widen(m1.state, mid.state, set![(src, crate::ports::openraft::coupling::follow::first_comp(u, *vote, seg))], xs); crate::ports::openraft::coupling::grows::lemma_log_grows_in_trans(pre.state, m1.state, mid.state, xs); assert(mid.state.universe() == u); }   // [A20-7] so far: the vote's update, the step down
        proof { reveal(RaftState::wf); reveal(RaftState::cc_agree_at); reveal(RaftState::cc_prev_at); assert(Self::append_request_ok(mid.state, seg) && mid.ae_req_ok(*vote, seg) && mid.state.reader_ok()); assert(mid.state.io_state.apply_progress.accepted matches Some(c) ==> (c.index as int) < u64::MAX); }   // [O4-4] the request against the state that follows its vote

        // Vote is legal.

        let last = segment.last();

        let leader_vote = self.following_leader_vote();
        match FollowingHandler::ensure_log_consecutive(&leader_vote, &mut self.config, &mut self.state, &mut self.output, segment.prev_log_id.as_ref()) {   // [O4-4, T3] `?` written out: the early return carries the refusal's record
            Ok(()) => {}   // [O4-4, T3]
            Err(e) => {
                let ghost c0 = *self;   // [A20-7]
                self.ghost_ae_conflict(Ghost(mid), Ghost(*vote), Ghost(seg));
                proof { let u = pre.state.universe(); let src = crate::ports::openraft::coupling::rank::rank(u, vote.leader_id.node_id); let xs = crate::ports::openraft::coupling::follow::ae_reads(src, u, *vote, seg); crate::ports::openraft::coupling::follow::lemma_ae_reads_has(src, u, *vote, seg, 0); crate::ports::openraft::coupling::grows::lemma_log_grows_is_in(mid.state, c0.state, xs); crate::ports::openraft::coupling::grows::lemma_log_grows_in_trans(pre.state, mid.state, c0.state, xs); crate::ports::openraft::coupling::grows::lemma_log_grows_in_widen(c0.state, self.state, set![(src, crate::ports::openraft::coupling::follow::first_comp(u, *vote, seg))], xs); crate::ports::openraft::coupling::grows::lemma_log_grows_in_trans(pre.state, c0.state, self.state, xs); }   // [A20-7]
                proof { let fc = crate::ports::openraft::coupling::follow::first_comp(pre.state.universe(), *vote, seg); let sdr = crate::ports::openraft::coupling::follow::step_down_recv(pre.state.universe(), *vote, fc, crate::protocol::RaftOR::ghost_log::replay(pre.state.glog())); assert((crate::ports::openraft::coupling::follow::recvs_of(pre.state.glog()) + sdr).push(fc) =~= crate::ports::openraft::coupling::follow::recvs_of(pre.state.glog()) + (sdr + seq![fc])); }   // [O10-13, T7b]
                proof { Engine::lemma_out_frame_trans(pre.output, mid.output, self.output); self.lemma_inv_owed(*vote); reveal(Engine::wf); assert(crate::ports::openraft::coupling::follow::reject_resp(mid.alpha(), mid.state.gc()) == crate::ports::openraft::coupling::view::ae_reply_view(self.state.universe(), self.state.gc().my_id, *vote, crate::ports::openraft::coupling::view::stream_of(Err(e)))); }   // [O10-10]
                proof { Engine::lemma_ae_recv_step(*old(self), *self, *vote, seg, crate::ports::openraft::coupling::view::stream_of(Err(e))); }   // [§8.6]
                return Err(e);   // [O4-4, T3] LRejectAppendEntries: the prev conflicts
            }
        }
        let ghost o1 = self.output;   // [O4-4]
        proof { assert(self.state.accept_vote_ok(leader_vote)) by { reveal(RaftState::wf); reveal(crate::ports::openraft::shims::verus_glue::io_demoted); } }   // [O3] the accepted io is at most the (committed) vote ([fix, F-O2] a committed vote is not demoted)
        let ghost st_h = self.state;   // [OCH-5] the state the handler starts from
        proof {   // [contract audit, B row 26] the request's premises the batch's continuation needs (K row 36, B row 37), against the state that follows its vote; the invariant's commit and membership clauses
            let u = mid.state.universe();
            assert(self.state == mid.state);
            assert(mid.state.commit_in() && mid.state.mem_ids_in());
            if let Some(p) = seg.prev_log_id { if seg.entries.len() > 0 {
                crate::ports::openraft::coupling::follow::lemma_enc_le_leader(u, p, seg.entries@[0].log_id);
            } }
            assert forall|i: int| 0 <= i < seg.entries.len() implies ((#[trigger] seg.entries[i]).log_id_spec().index > 0 ==> seg.entries[i].log_id_spec().leader_id.term > 0)
                && mid.state.ids_agree_at(seg.entries[i].log_id_spec()) by {
                assert(crate::ports::openraft::coupling::view::log_id_wf(u, Some(seg.entries@[i].log_id)));
            }
        }
        FollowingHandler::append_entries(&leader_vote, &mut self.config, &mut self.state, &mut self.output, segment.prev_log_id, segment.entries);
        proof { Engine::lemma_out_frame_trans(mid.output, o1, self.output); }   // [O4-4]
        let ghost a0 = *self;   // [A20-7]
        self.ghost_ae_accept(Ghost(mid), Ghost(*vote), Ghost(seg));   // [O4-4] LFollowerAppendEntries, one per entry in the view
        proof { let u = pre.state.universe(); let src = crate::ports::openraft::coupling::rank::rank(u, vote.leader_id.node_id); let xs = crate::ports::openraft::coupling::follow::ae_reads(src, u, *vote, seg); crate::ports::openraft::coupling::follow::lemma_ae_reads_has(src, u, *vote, seg, 0); crate::ports::openraft::coupling::grows::lemma_log_grows_is_in(mid.state, a0.state, xs); crate::ports::openraft::coupling::grows::lemma_log_grows_in_trans(pre.state, mid.state, a0.state, xs); crate::ports::openraft::coupling::grows::lemma_log_grows_in_trans(pre.state, a0.state, self.state, xs); }   // [A20-7]
        proof { Engine::lemma_out_frame_trans(pre.output, mid.output, self.output); }   // [O4-4]
        proof { let fc = crate::ports::openraft::coupling::follow::first_comp(pre.state.universe(), *vote, seg); let sdr = crate::ports::openraft::coupling::follow::step_down_recv(pre.state.universe(), *vote, fc, crate::protocol::RaftOR::ghost_log::replay(pre.state.glog())); let bm = crate::ports::openraft::coupling::follow::batch_map(pre.state.universe(), *vote, seg, crate::ports::openraft::coupling::follow::acc_t0(seg)); assert((crate::ports::openraft::coupling::follow::recvs_of(pre.state.glog()) + sdr) + bm =~= crate::ports::openraft::coupling::follow::recvs_of(pre.state.glog()) + (sdr + bm)); }   // [O10-13, T7b]

        proof { Engine::lemma_ae_recv_step(*old(self), *self, *vote, seg, crate::ports::openraft::coupling::view::stream_of(Ok(last))); }   // [§8.6]
        proof {   // [OCH-5] the handler's append, if any, is the record's last command, and the accept recorded its entries
            let es = seg.entries@;
            let fc = crate::ports::openraft::coupling::follow::first_conflict(mid.state, es, 0);
            let g = self.output.gstore@@;
            let h = o1.gstore@@.len() as int;
            crate::ports::openraft::coupling::follow::lemma_first_conflict(mid.state, es, 0);
            assert(st_h == mid.state);
            assert(st_h.reader_ok() && st_h.log_ids.last_index_view() < u64::MAX);
            assert(old(self).output.gstore@@.len() <= h);
            assert(a0.output == self.output);
            if fc < es.len() {
                assert(h <= g.len());
                crate::ports::openraft::coupling::stream::lemma_follower_held(self.state, g, es, fc);
            } else {
                assert(g == o1.gstore@@);
            }
            assert(crate::ports::openraft::coupling::stream::tail_held(self.state, g, h));
        }
        Ok(last)
    }

    /// Install a completely received snapshot on a follower.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(60)]   // [O14] the refusal and the install are each recorded before their reply; [A24, step 3] tagged
    pub(crate) fn handle_install_full_snapshot(
        &mut self,
        vote: VoteOf,
        snapshot: SmSnapshotOf,
        tx: OneshotSenderOf<SnapshotResponse>,
    )
        requires self.inv(), self.state.has_room(), Self::snapshot_request_ok(self.state, vote, snapshot), crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&vote.leader_id) != self.config.id,   // [K row] not this node's own vote
            self.snap_req_ok(vote, snapshot),   // [O4-5, K row 47] a well-formed request; its content is the sender's log prefix
        ensures crate::protocol::ghost_log_io::recvd_gains(old(self).output.grecvd@@, self.output.grecvd@@, crate::ports::openraft::coupling::recv::snap_trx(old(self).state.universe(), vote, snapshot)), Engine::recv_step(*old(self), *self),   // [A24] IOMatch's receive half
            Engine::sent_step(*old(self), *self),   // [A24] IOMatch at the step: what it handed out, if anything
            crate::ports::openraft::raft_state::RaftState::log_grows_in(&old(self).state, &self.state, set![(crate::ports::openraft::coupling::rank::rank(old(self).state.universe(), vote.leader_id.node_id), crate::ports::openraft::coupling::snap::snap_msg(old(self).state.universe(), vote, snapshot))]),   // [A20-7] the receipts read the request
            self.inv(),
            exists|m: crate::protocol::RaftOR::types::LRaftMessage| #[trigger] crate::ports::openraft::coupling::sends::sent_from(self.state.glog(), old(self).state.glog().len() as int, crate::ports::openraft::coupling::rank::rank(old(self).state.universe(), vote.leader_id.node_id), m) && m is AppendResponse && m->AppendResponse_follower == self.state.gc().my_id,   // [A20-7] the reply (the refusal or the response) is recorded, to the request's leader
            crate::ports::openraft::coupling::view::out_frame_but_last(old(self).output, self.output),   // [O10-13] the reply (refusal or response) is the one new command
    {
        hide(Engine::sent_step);   // [§8.6] the step lemmas carry what the body needs of it
        proof { broadcast use Engine::lemma_sent_step_same; }   // [A24]
        let ghost e_rx = *self; proof { self.output.grecvd.borrow_mut().cross(crate::ports::openraft::coupling::recv::snap_trx(self.state.universe(), vote, snapshot)); Engine::lemma_inv_grecvd(e_rx, *self); }   // [port, A24] the receive wrapper: the request joins the receive record
        proof { self.lemma_inv_probe_ok(); }   // [contract audit, B row 15] `next_send`'s probe range, on becoming leader
        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }
        crate::ports::openraft::shims::tracing::info!("{}: vote: {}, snapshot: {}", func_name!(), vote, snapshot);

        let ghost pre = *self;   // [O4-5]
        let ghost sn = snapshot;   // [O4-5]
        proof { crate::ports::openraft::shims::verus_glue::lemma_ref_vote_refl(vote.leader_id, true); crate::ports::openraft::shims::verus_glue::lemma_ref_vote_order(vote.leader_id, true, pre.state.vote.data.leader_id, pre.state.vote.data.committed); }   // [O4-5]
        // [O4-5, S11] The stale refusal, if the vote is refused (read off the state before the call). [O14] Recorded, and
        // so certified, before `accept_vote` hands the refusal out.
        let ghost refuse = !crate::ports::openraft::shims::verus_glue::is_ge(crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(vote.leader_id, vote.committed, pre.state.vote.data.leader_id, pre.state.vote.data.committed));
        let ghost rm0 = crate::ports::openraft::coupling::snap::snap_stale_resp(crate::protocol::RaftOR::ghost_log::replay(pre.state.glog()), pre.state.gc());
        proof { Engine::lemma_out_frame_refl(pre.output); }
        self.ghost_snap_stale(Ghost(pre), Ghost(vote), Ghost(sn), Ghost(refuse));
        let ghost s0 = *self;   // [A20-7]
        proof {
            self.lemma_inv_probe_ok();
            self.lemma_inv_voter_member(self.config.id);   // [contract audit, B row 23]
            reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf);
            if refuse {
                let l = self.state.glog();
                let d = crate::ports::openraft::coupling::rank::rank(pre.state.universe(), vote.leader_id.node_id);
                let k = choose|k: int| #![trigger l[k]] pre.state.glog().len() <= k < l.len() && l[k] == crate::protocol::RaftOR::ghost_log::Entry::Send(d, rm0);
                assert(l[k] is Send && l[k]->Send_1 == rm0);
                assert(crate::ports::openraft::coupling::gstate::recorded(l, rm0));
            }
        }
        let ghost rd0 = crate::ports::openraft::coupling::rank::rank(self.state.universe(), vote.leader_id.node_id);   // [A24] the refusal goes to the snapshot's leader
        let vote_res = VoteHandler::accept_vote(&mut self.config, &mut self.state, &mut self.output, &mut self.leader, &mut self.candidate, &mut self.pre_candidate, &vote, tx, |state, _rejected| {
            SnapshotResponse::new(state.vote_ref().clone())
        }, Ghost(rm0), Ghost(rd0));

        let Some(tx) = vote_res else {
            proof {
                assert(self.last_resp_bound());   // [O10-13] a snapshot reply is outside the binding
                Engine::lemma_inv_out_resp(s0, *self);   // [O14] the refusal handed out after its record
                assert(rm0 is AppendResponse && rm0->AppendResponse_follower == self.state.gc().my_id);
            }
            proof {   // [A24, phase 2, step 3] the refusal, tagged with its command's message
                assert(self.state.universe() == old(self).state.universe() && self.state.gc() == old(self).state.gc());
                Engine::lemma_sent_step_one(*old(self), *self, rd0, rm0, crate::ports::openraft::coupling::wire::cmd_pmsg(self.output.commands@.last()));
            }
            proof { crate::ports::openraft::coupling::recv::lemma_recv_step_tg1(e_rx, *self, (crate::ports::openraft::coupling::rank::rank(e_rx.state.universe(), vote.leader_id.node_id), crate::ports::openraft::coupling::snap::snap_msg(e_rx.state.universe(), vote, snapshot)), crate::ports::openraft::coupling::wire::PMsg::Ann(47)); }   // [A24]
            return;
        };
        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }
        let ghost m1 = *self;   // [A20-7]
        self.ghost_ae_vote(Ghost(pre), Ghost(vote), Ghost(crate::ports::openraft::coupling::snap::snap_msg(pre.state.universe(), vote, sn)));   // [O4-5] LStepDown when the term rises
        let ghost mid = *self;   // [O4-5]
        proof { let u = pre.state.universe(); let xs = set![(crate::ports::openraft::coupling::rank::rank(u, vote.leader_id.node_id), crate::ports::openraft::coupling::snap::snap_msg(u, vote, sn))]; crate::ports::openraft::coupling::grows::lemma_log_grows_is_in(pre.state, m1.state, xs); crate::ports::openraft::coupling::grows::lemma_log_grows_in_trans(pre.state, m1.state, mid.state, xs); assert(mid.state.universe() == u); }   // [A20-7] so far: the vote's update, the step down
        proof { crate::ports::openraft::shims::verus_glue::boundary_row(47, mid.snap_agree_ok(vote, sn, mid.state.gview())); }   // [O4-5, B row 47] the snapshot lies in one log with this node's ids
        proof { assert(mid.state.reader_ok()) by { reveal(RaftState::wf); } }   // [O8-3d] the membership contract of `install_full_snapshot` reads the log ids
        let leader_vote = self.following_leader_vote();
        proof { assert(self.state.accept_vote_ok(leader_vote)) by { reveal(RaftState::wf); reveal(crate::ports::openraft::shims::verus_glue::io_demoted); } }   // [O3] the accepted io is at most the (committed) vote ([fix, F-O2] a committed vote is not demoted)

        // The condition to satisfy before running other command that depends on the snapshot.
        // In this case, the response can only be sent when the snapshot is installed.
        let cond = FollowingHandler::install_full_snapshot(&leader_vote, &mut self.config, &mut self.state, &mut self.output, snapshot);
        let res = SnapshotResponse {
            vote: self.state.vote_ref().clone(),
        };

        let ghost installed = cond is Some;   // [O4-5]
        let ghost e1 = *self;   // [O4-5]
        // [O4-5] LInstallSnapshot. [O14] Recorded, and so certified, before the reply is handed out.
        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }
        self.ghost_snap_install(Ghost(mid), Ghost(vote), Ghost(sn), Ghost(installed));
        proof { let u = pre.state.universe(); let xs = set![(crate::ports::openraft::coupling::rank::rank(u, vote.leader_id.node_id), crate::ports::openraft::coupling::snap::snap_msg(u, vote, sn))]; crate::ports::openraft::coupling::grows::lemma_log_grows_is_in(mid.state, e1.state, xs); crate::ports::openraft::coupling::grows::lemma_log_grows_in_trans(pre.state, mid.state, e1.state, xs); crate::ports::openraft::coupling::grows::lemma_log_grows_in_trans(pre.state, e1.state, self.state, xs); }   // [A20-7]   // [A20-7]
        let ghost i1 = *self;   // [O14] the recording done
        let ghost rm = crate::ports::openraft::coupling::snap::snap_resp(crate::protocol::RaftOR::ghost_log::replay(mid.state.glog()), mid.state.gc(), crate::ports::openraft::coupling::snap::snap_last(sn).index as int);
        proof {   // [A20-7] the reply's record lies in this step's suffix
            let u = pre.state.universe();
            crate::ports::openraft::coupling::segment::lemma_prefix_refl(self.state.glog());
            crate::ports::openraft::coupling::sends::lemma_sent_from_grows(self.state.glog(), e1.state.glog().len() as int, self.state.glog(), pre.state.glog().len() as int, crate::ports::openraft::coupling::rank::rank(u, vote.leader_id.node_id), rm);
            assert(rm is AppendResponse && rm->AppendResponse_follower == self.state.gc().my_id);
            crate::ports::openraft::coupling::sends::lemma_sent_from_to(self.state.glog(), e1.state.glog().len() as int, crate::ports::openraft::coupling::rank::rank(u, vote.leader_id.node_id), rm);   // [O14] recorded: what `hand_out` requires
        }
        let resp = Respond::new(res, tx);
        let ghost ds = seq![crate::ports::openraft::coupling::rank::rank(self.state.universe(), vote.leader_id.node_id)];   // [A24] to the leader
        self.output.hand_out(&self.state, Command::Respond {   // [port, O14] `push_command`
            when: cond,
            resp,
        }, Ghost(rm), Ghost(ds));
        proof {
            Engine::lemma_out_frame_push_last(i1.output, self.output);   // [O10-13]
            assert(self.last_resp_bound());   // a snapshot reply is outside the binding
            Engine::lemma_inv_out_resp(i1, *self);
        }
        proof {   // [A24, phase 2, step 3] the response, tagged with its command's message
            let d = crate::ports::openraft::coupling::rank::rank(i1.state.universe(), vote.leader_id.node_id);
            assert(crate::ports::openraft::coupling::view::to_each(ds, rm) =~= seq![(d, rm)]);
            assert(self.state.universe() == old(self).state.universe() && self.state.gc() == old(self).state.gc());
            assert(i1.output.gsent == old(self).output.gsent);
            Engine::lemma_sent_step_one(*old(self), *self, d, rm, crate::ports::openraft::coupling::wire::cmd_pmsg(self.output.commands@.last()));
        }
        proof { crate::ports::openraft::coupling::recv::lemma_recv_step_tg1(e_rx, *self, (crate::ports::openraft::coupling::rank::rank(e_rx.state.universe(), vote.leader_id.node_id), crate::ports::openraft::coupling::snap::snap_msg(e_rx.state.universe(), vote, snapshot)), crate::ports::openraft::coupling::wire::PMsg::Ann(47)); }   // [A24]
    }

    /// Re-derive the internal server state(Leader/Following) from the vote and the membership
    /// config.
    ///
    /// The internal server state is maintained automatically, with one exception: a Leader that
    /// is removed from the membership config keeps leading until the membership config that
    /// removes it is committed, and it is this method that then reverts it to a learner.
    ///
    /// A Leader that is still a voter in the committed membership keeps leading even if the
    /// effective membership excludes it. This lets it finish replicating the membership entry
    /// that removes it. Once that entry is locally known to be committed, this allowance ends.
    ///
    /// A Leader demoted to a learner that is still in the membership config is not affected:
    /// openraft allows a learner to act as Leader. See: [Determine Server
    /// State](crate::ports::openraft::docs::data::vote#vote-and-membership-define-the-server-state).
    pub(crate) fn refresh_server_state(&mut self)
        requires self.inv(), self.state.has_room(),
            // [O4-7, K row 45] static voters: this node is a member (as K row 42); and not `initialize`'s term-0 committed
            // vote before the first election (coupling.md §7)
            self.state.membership_state.contains_spec(self.config.id) || (*self.state.membership_state.committed).membership.is_voter_spec(self.config.id),
            !(self.state.vote.data.committed && self.state.vote.data.leader_id.node_id == self.config.id && self.state.vote.data.leader_id.term == 0),
        ensures crate::protocol::ghost_log_io::recvd_same(old(self).output.grecvd@@, self.output.grecvd@@),   // [A24] nothing handed in
            crate::ports::openraft::raft_state::RaftState::log_grows(&old(self).state, &self.state), self.state.gs == old(self).state.gs, self.state.snapshot_meta == old(self).state.snapshot_meta, self.state.purge_upto == old(self).state.purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(self).state.membership_state, self.state.membership_state), self.state.membership_state == old(self).state.membership_state, crate::ports::openraft::coupling::view::out_frame(old(self).output, self.output), self.inv(),
    {
        proof { self.lemma_inv_probe_ok(); self.lemma_inv_voter_member(self.config.id); }   // [contract audit, B row 15] `next_send`'s probe range, on becoming leader; [B row 23] `become_following`'s check
        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }
        crate::ports::openraft::shims::tracing::debug!("{}: node_id: {}", func_name!(), self.config.id);

        let em = &self.state.membership_state.effective();

        crate::ports::openraft::shims::tracing::debug!(
            "membership: {}, committed: {}, is_leading: {}",
            em,
            self.state.local_committed().display(),
            self.state.is_leading(&self.config.id),
        );

        let ghost pre = *self;   // [O4-7]
        VoteHandler::update_internal_server_state(&mut self.config, &mut self.state, &mut self.output, &mut self.leader, &mut self.candidate, &mut self.pre_candidate);
        proof {   // [O4-7] the same leader, the same candidate, or a follower already: a stutter
            reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf);
            if pre.leader is Some { crate::ports::openraft::coupling::quorum::lemma_same_values_refl((*pre.leader.unwrap()).progress); }
            reveal(crate::ports::openraft::raft_state::RaftState::wf);
            if pre.state.is_leader_spec(pre.config.id) { assert(pre.leader is Some); }   // the same leader (`roles_ok`, K row 45)
            else if pre.state.is_leading_spec(pre.config.id) { assert(*self == (Engine { output: self.output, ..pre })); }   // the candidate, kept
            else { assert(self.leader is None); }   // a follower: the roles were dropped already
            Engine::lemma_inv_frame_misc(pre, *self);
        }
    }

    /// Update Engine state when snapshot building completes or is deferred.
    ///
    /// # Arguments
    ///
    /// - `meta`: The snapshot metadata if building succeeded, or `None` if the state machine
    ///   deferred snapshot creation via `try_create_snapshot_builder()`.
    ///
    /// # Implementation Notes
    ///
    /// Snapshot building runs asynchronously in the background. This creates race conditions:
    /// - While building, a newer snapshot may be installed from the leader
    /// - The installed snapshot may have advanced the snapshot progress beyond this build
    ///
    /// To handle this, we use `try_update_all()` which only updates progress if still behind,
    /// preventing regression of the snapshot cursor.
    pub(crate) fn on_building_snapshot_done(&mut self, meta: Option<SnapshotMetaOf>)
        requires self.inv(), self.state.has_room(),
            // [O4-5, K row 46] a built snapshot holds applied entries: its last log id is a committed id of this log
            crate::ports::openraft::coupling::purge::built_snap_ok(self.state, meta),
        ensures crate::protocol::ghost_log_io::recvd_same(old(self).output.grecvd@@, self.output.grecvd@@),   // [A24] nothing handed in
            crate::ports::openraft::raft_state::RaftState::log_grows(&old(self).state, &self.state), self.state.gs == old(self).state.gs, crate::ports::openraft::coupling::member::mem_frame(old(self).state.membership_state, self.state.membership_state), self.state.membership_state == old(self).state.membership_state, crate::ports::openraft::coupling::view::out_frame(old(self).output, self.output), self.inv(),
    {
        let ghost pre = *self;   // [O4-5]
        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }
        crate::ports::openraft::shims::tracing::info!("{}: snapshot_meta: {}", func_name!(), meta.display());

        self.state.io_state.set_building_snapshot(false);   // [O3, T3] a `&mut` accessor has no contract: the field is named

        let Some(meta) = meta else {
            crate::ports::openraft::shims::tracing::info!("snapshot building deferred by state machine, no meta update");
            proof { Engine::lemma_inv_snap_change(pre, *self); }   // [O4-5] only the io's flag
            return;
        };

        // Snapshot building runs asynchronously. While it was building,
        // a newer snapshot may have been installed from the leader,
        // advancing the snapshot progress. Only update if still behind.
        if let Some(last_log_id) = meta.last_log_id.clone() {
            self.state.io_state.snapshot.try_update_all(last_log_id);   // [O3, T3] a `&mut` accessor has no contract: the field is named
        }

        proof { assert(self.state.wf()) by { reveal(RaftState::wf); } }   // [O3] the snapshot flags leave the invariant's fields
        let updated = SnapshotHandler::update_snapshot(&mut self.state, &mut self.output, meta);
        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); reveal(RaftState::wf); Engine::lemma_inv_snap_change(pre, *self); }   // [O4-5] the new snapshot (K row 46)
        if !updated {
            return;
        }

        let ghost mid = *self;   // [O4-5]
        LogHandler::schedule_policy_based_purge(&mut self.config, &mut self.state, &mut self.output);
        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); reveal(RaftState::wf); Engine::lemma_inv_snap_change(mid, *self); }   // [O4-5] the purge target within the snapshot
        self.try_purge_log();
    }

    /// Try to purge logs up to the expected position.
    ///
    /// If the node is a leader, it will only purge logs when no replication tasks are using them.
    /// Otherwise, it will retry purging the logs the next time replication has made progress.
    ///
    /// If the node is a follower or learner, it will always purge the logs immediately since no
    /// other tasks are using the logs.
    pub(crate) fn try_purge_log(&mut self)
        requires self.inv(), self.state.has_room(),
        ensures crate::protocol::ghost_log_io::recvd_same(old(self).output.grecvd@@, self.output.grecvd@@),   // [A24] nothing handed in
            crate::ports::openraft::raft_state::RaftState::log_grows(&old(self).state, &self.state), self.state.gs == old(self).state.gs, self.state.snapshot_meta == old(self).state.snapshot_meta, self.state.purge_upto == old(self).state.purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(self).state.membership_state, self.state.membership_state), self.state.membership_state == old(self).state.membership_state, crate::ports::openraft::coupling::view::out_frame(old(self).output, self.output), self.inv(),   // [O4-5] the purge is a view
    {
        let ghost pre = *self;   // [O4-5]
        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }
        crate::ports::openraft::shims::tracing::debug!("{}: purge_upto: {}", func_name!(), self.state.purge_upto().display());

        if self.leader.is_some() {
            // If it is leading, it must not delete a log that is in use by a replication task.
            let leader = match self.leader.as_mut() {
                Some(x) => &mut **x,
                None => {
                    crate::ports::openraft::shims::verus_glue::unreachable!("There is no leader, cannot handle replication");
                }
            };
            ReplicationHandler::try_purge_log(&mut self.config, leader, &mut self.state, &mut self.output);
        } else {
            // For follower/learner, no other tasks are using logs, just purge.
            LogHandler::purge_log(&mut self.config, &mut self.state, &mut self.output);
        }
        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); reveal(RaftState::wf); Engine::lemma_inv_purge(pre, *self); }   // [O4-5]
    }

    /// This is a to user API that triggers log purging up to `index`, inclusive.
    pub(crate) fn trigger_purge_log(&mut self, mut index: u64)
        requires self.inv(), self.state.has_room(),
        ensures crate::protocol::ghost_log_io::recvd_same(old(self).output.grecvd@@, self.output.grecvd@@),   // [A24] nothing handed in
            crate::ports::openraft::raft_state::RaftState::log_grows(&old(self).state, &self.state), self.state.gs == old(self).state.gs, crate::ports::openraft::coupling::member::mem_frame(old(self).state.membership_state, self.state.membership_state), self.state.membership_state == old(self).state.membership_state, crate::ports::openraft::coupling::view::out_frame(old(self).output, self.output), self.inv(),
    {
        let ghost pre = *self;   // [O4-5]
        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }
        crate::ports::openraft::shims::tracing::info!("{}: index: {}", func_name!(), index);

        let snapshot_last_log_id = self.state.snapshot_last_log_id();
        let snapshot_last_log_id = if let Some(log_id) = snapshot_last_log_id {
            log_id.clone()
        } else {
            crate::ports::openraft::shims::tracing::info!("no snapshot, cannot purge");
            return;
        };

        let scheduled = self.state.purge_upto();

        if index < scheduled.next_index() {
            crate::ports::openraft::shims::tracing::info!(
                "no update, already scheduled: {}; index: {}",
                scheduled.display(),
                index,
            );
            return;
        }

        if index > snapshot_last_log_id.index() {
            crate::ports::openraft::shims::tracing::info!(
                "cannot purge logs not in a snapshot; index: {}, last in snapshot log id: {}",
                index,
                snapshot_last_log_id
            );
            index = snapshot_last_log_id.index();
        }

        // Safe unwrap: `index` is ensured to be present in the above code.
        let log_id_opt = self.state.get_log_id(index);   // [O3, T3] the result named for the boundary row
        proof {   // [contract audit, B rows 19 and 20, proved] the scheduled target is held and at most the snapshot (`snap_in`)
            reveal(RaftState::wf);
            crate::ports::openraft::coupling::purge::lemma_purge_index(self.state, index as int);
        }
        let log_id = log_id_opt.unwrap_glue();

        crate::ports::openraft::shims::tracing::info!("{}: purge_upto: {}", func_name!(), log_id);

        proof { crate::ports::openraft::coupling::quorum::lemma_clone_clid(); reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); reveal(RaftState::wf); }
        LogHandler::update_purge_upto(&mut self.config, &mut self.state, &mut self.output, log_id);
        proof { Engine::lemma_inv_snap_change(pre, *self); }   // [O4-5] the target is this log's id within the snapshot
        self.try_purge_log();
    }

    pub(crate) fn trigger_transfer_leader(&mut self, to: <C as crate::ports::openraft::RaftTypeConfig>::NodeId)
        requires self.inv(), self.state.has_room(),
        ensures crate::protocol::ghost_log_io::recvd_same(old(self).output.grecvd@@, self.output.grecvd@@),   // [A24] nothing handed in
            crate::ports::openraft::raft_state::RaftState::log_grows(&old(self).state, &self.state), self.state.gs == old(self).state.gs, self.state.snapshot_meta == old(self).state.snapshot_meta, self.state.purge_upto == old(self).state.purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(self).state.membership_state, self.state.membership_state), self.state.membership_state == old(self).state.membership_state, crate::ports::openraft::coupling::view::out_frame(old(self).output, self.output), self.inv(),
    {
        let ghost pre = *self;   // [O4-7]
        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }
        crate::ports::openraft::shims::tracing::info!("{}: to: {}", func_name!(), to);

        let leader = match self.leader.as_mut() {
            Some(x) => x,
            None => {
                crate::ports::openraft::shims::tracing::info!(
                    "{}: this node is not a Leader, ignore transfer Leader: to: {}",
                    func_name!(),
                    to
                );
                return;
            }
        };

        proof { reveal(Engine::wf); reveal(Engine::leader_wf); }
        LeaderHandler::transfer_leader(&mut self.config, leader, &mut self.state, &mut self.output, to);
        proof {   // [O4-7] the transfer target, the lease and a zero-component broadcast (S1): a stutter
            reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf);
            crate::ports::openraft::coupling::quorum::lemma_same_values_refl((*pre.leader.unwrap()).progress);
            reveal(crate::ports::openraft::raft_state::RaftState::wf);
            Engine::lemma_inv_frame_misc(pre, *self);
        }
    }

    /// Poll for commands automatically generated from I/O progress state.
    ///
    /// Returns commands built by examining I/O progress (submitted vs accepted positions),
    /// without explicit Engine state changes. These commands have no preconditions and can be
    /// executed immediately without queuing.
    ///
    /// Currently, generates [`Command::SaveCommittedAndApply`] when committed log entries
    /// haven't been applied: `(apply_progress.submitted()..apply_progress.accepted()]`.
    ///
    /// Requirements:
    /// - Commands must update their corresponding progress when executed to prevent duplicates
    pub(crate) fn next_progress_driven_command(&self) -> (r: Option<Command>)
        // [OCH-4] a query of the I/O progress: the one command it yields is the apply command, from the submitted apply
        // point. (Its end, the lesser of the accepted apply point and the submitted log I/O's last id, is not stated:
        // `Option::and_then` over a closure and `Ord::min` have no specification here.)
        ensures
            r matches Some(c) ==> c is SaveCommittedAndApply,
            r matches Some(Command::SaveCommittedAndApply { already_applied, .. }) ==> already_applied == self.state.io_state.apply_progress.submitted,
    {
        proof { crate::ports::openraft::coupling::quorum::lemma_clone_clid(); }   // [OCH-4]
        let apply_progress = &self.state.io_state.apply_progress;
        let log_progress = &self.state.io_state.log_progress;

        // Generate Apply command

        if log_progress.submitted().map(|x| x.as_ref_vote()) == log_progress.accepted().map(|x| x.as_ref_vote()) {
            // Only apply committed entries when submitted and accepted logs are from the same leader.
            //
            // This ensures submitted logs won't be overridden by pending commands in the queue.
            //
            // If leaders differ, queued commands may override submitted logs. Example:
            // - submitted: append-entries(leader=L1, entry=E2)
            // - queued: truncate(E2), save-vote(L2), append-entries(leader=L2, entry=E2')
            // Here E2 will be overridden by E2' when the queue executes.
            //
            // When both have the same leader:
            // - A leader never truncates its own written entries
            // - Committed entries are visible to all future leaders
            // - The submitted logs are guaranteed to be the actual committed entries

            let apply_submitted = apply_progress.submitted();
            let apply_accepted = apply_progress.accepted();

            let log_submitted = log_progress.submitted().and_then(|io_id| io_id.last_log_id());

            let applicable_upto = log_submitted.min(apply_accepted);

            if apply_submitted.next_index() < applicable_upto.next_index() {
                let apply_upto = applicable_upto.cloned().unwrap_glue();

                return Some(Command::SaveCommittedAndApply {
                    already_applied: apply_submitted.cloned(),
                    upto: apply_upto,
                });
            }
        }

        None
    }
}

/// Supporting util
impl Engine
{
    /// Vote is granted by a quorum, leader established.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(300)]   // [fix, F-O2] the wider `wf` (the demoted vote's disjunct); [O12-2] the coverage invariant at the committed vote (30 is not enough); [A20-7] 100 before the growth stated the receipts
    fn establish_leader(&mut self)
        requires self.inv(), self.state.has_room(), self.candidate is Some,
            self.candidate.unwrap().progress.quorum_accepted == true,   // [O4-Q] called only once the tally's quorum value is `true`
        ensures crate::ports::openraft::raft_state::RaftState::log_grows(&old(self).state, &self.state), self.inv(),
            self.output.gsent == old(self).output.gsent, self.output.grecvd == old(self).output.grecvd,   // [A24] establishing a leader hands nothing out (its appends go by the stream)
    {
        hide(crate::protocol::RaftOR::raft::LRestart); // [B45, M1b/M1c] the widened restart is not read here and tipped this over its limit
        proof { self.lemma_inv_probe_ok(); self.lemma_inv_voter_member(self.config.id); }   // [contract audit, B row 15] `next_send`'s probe range, on becoming leader; [B row 23] `become_following`'s check
        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }
        let ghost pre = *self;   // [O4]
        crate::ports::openraft::shims::tracing::info!("{}", func_name!());

        let candidate = self.candidate.take().unwrap_glue();
        let established = EstablishHandler::establish(&mut self.config, &mut self.leader, candidate);

        // There may already be a Leader with higher vote
        if !established {
            proof { assert(self.state.snap_in() == pre.state.snap_in()); }   // [contract audit] the state is untouched
            return
        }

        proof {   // [contract audit, B row 13] the new leader's entries are the effective membership's voters (a copy of it counts the votes) or the candidate's learners (its nodes)
            let c = pre.candidate.unwrap();
            let l = self.leader.unwrap();
            assert(crate::ports::openraft::coupling::member::mem_same(crate::ports::openraft::coupling::member::qs_mem(c.quorum_set), crate::ports::openraft::coupling::member::eff_mem(pre.state)));
            assert forall|i: int| 0 <= i < c.learner_ids@.len() implies crate::ports::openraft::coupling::member::eff_mem(pre.state).nodes@.contains_key(#[trigger] c.learner_ids@[i]) by {
                assert(crate::ports::openraft::coupling::member::qs_mem(c.quorum_set).nodes@.contains_key(c.learner_ids@[i]));
            }
            crate::ports::openraft::coupling::member::lemma_ids_from_noded(l.progress.entries@, crate::ports::openraft::coupling::member::qs_mem(l.progress.quorum_set), c.learner_ids@, crate::ports::openraft::coupling::member::eff_mem(pre.state));
        }
        // [O4] (ghost) the election is won: LBecomeLeader
        proof { pre.lemma_tally_quorum(); }   // [O4-Q] the tally's quorum is the spec's majority
        proof { pre.lemma_inv_member_holds_log(pre.config.id); assert(pre.state.log_ids.last_spec() is Some); }   // [O4, B row 31; contract audit, proved 2026-12-14] the winner holds a log: a campaigner is a member (`candidate_wf`), a member's membership has a log id, and that id is the log's
        proof { pre.lemma_noop_of_candidate(self.leader.unwrap().noop_log_id); }   // [O4-7] the blank entry
        self.ghost_become_leader(Ghost(pre));
        proof { RaftState::lemma_wf_gs(&pre.state, &self.state); }   // [O4] a ghost-only change keeps the state's invariant
        let ghost mid = *self;   // [O4]
        proof { assert(crate::ports::openraft::raft_state::RaftState::log_grows(&pre.state, &mid.state)); }   // [A20-7] the growth so far, stated

        // [O3, T3] the leader is read from the field (a returned `&mut` handle carries no contract in Verus)
        let (vote, last_log_id) = match self.leader.as_ref() {
            Some(l) => (l.committed_vote_ref().clone(), l.last_log_id().cloned()),
            None => { crate::ports::openraft::shims::verus_glue::unreachable!("There is no leader, cannot handle replication"); }
        };

        // The winning campaign may overlap a later Pre-Vote round. Cancel it so delayed responses
        // cannot trigger another election after becoming Leader.
        self.pre_candidate = None;

        let leader = match self.leader.as_mut() {
            Some(x) => &mut **x,
            None => {
                crate::ports::openraft::shims::verus_glue::unreachable!("There is no leader, cannot handle replication");
            }
        };
        ReplicationHandler::rebuild_replication_streams(&mut self.config, leader, &mut self.state, &mut self.output, true);
        let ghost o1 = self.output;   // [O4]

        // Before sending any log, update the vote.
        // This could not fail because `internal_server_state` will be cleared
        // once `state.vote` is changed to a value of other node.
        proof { broadcast use vstd::laws_cmp::group_laws_cmp; crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); }   // [O3] committing its own vote is granted
        let _res = VoteHandler::update_vote(&mut self.config, &mut self.state, &mut self.output, &mut self.leader, &mut self.candidate, &mut self.pre_candidate, &vote.clone().into_vote());
        crate::ports::openraft::shims::verus_glue::debug_assert!(_res.is_ok(), "commit vote cannot fail but: {:?}", _res);
        let ghost o2 = self.output;   // [O4]

        proof { assert(crate::ports::openraft::shims::verus_glue::io_vote_le(self.state.io_state.log_progress.accepted, IOId::Log(crate::ports::openraft::raft_state::io_state::log_io_id::LogIOId { committed_vote: vote, log_id: last_log_id }))) by { reveal(RaftState::wf); } }   // [O3] from the state's invariant after the committed vote
        self.state.accept_log_io(IOId::new_log_io(vote, last_log_id));
        let ghost st_a = self.state;   // [O4-4 (d)]
        proof {   // [O4-4 (d)] the leader's io: the committed vote's, at its last log id
            reveal(RaftState::wf); reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); broadcast use vstd::laws_cmp::group_laws_cmp;
            crate::ports::openraft::shims::verus_glue::lemma_ref_vote_refl(vote.leader_id, true); crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv();
            crate::ports::openraft::shims::verus_glue::lemma_ref_vote_order(vote.leader_id, true, mid.state.vote.data.leader_id, mid.state.vote.data.committed);
            assert(st_a.lead_io_ok());
        }

        // No need to submit UpdateIOProgress command,
        // IO progress is updated by the new blank log
        proof {   // [O3] the invariant after accepting the leader's io, and the append preconditions
            assert(self.state.wf()) by { reveal(RaftState::wf); crate::ports::openraft::shims::verus_glue::lemma_ref_vote_refl(self.state.vote.data.leader_id, true); }
            if self.leader is Some { Engine::lemma_leader_append_ok(*self.leader.unwrap(), self.state); }
        }

        let leader = match self.leader.as_mut() {
            Some(x) => &mut **x,
            None => {
                crate::ports::openraft::shims::verus_glue::unreachable!("There is no leader, cannot handle replication");
            }
        };
        LeaderHandler::leader_append_entries(&mut self.config, leader, &mut self.state, &mut self.output, vec![<C as crate::ports::openraft::RaftTypeConfig>::Payload::blank()]);
        // [O4] (ghost) the leader's blank entry: LClientRequest
        let ghost es = seq![crate::protocol::RaftOR::types::LLogEntry { term: crate::protocol::RaftOR::ghost_log::replay(self.state.glog()).current_term, value: crate::ports::openraft::coupling::leader::payload_value(<crate::ports::openraft::type_config::alias::PayloadOf as crate::ports::openraft::entry::RaftPayload>::blank_spec()), change: crate::protocol::RaftOR::types::LConfChange::NoChange }];
        let ghost pre_rec = *self;
        proof {   // [O12-2] the vote was committed since `mid` (strictly greater), the accepted io is the leader's: the log invariant at the committed vote
            assert(self.state.wf());
            assert(self.state.gs == mid.state.gs);
            assert(self.state.io_state.log_progress.accepted is Some);
            crate::ports::openraft::shims::verus_glue::lemma_ref_vote_order(self.state.vote.data.leader_id, self.state.vote.data.committed, mid.state.vote.data.leader_id, mid.state.vote.data.committed);
            assert(crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(self.state.vote.data.leader_id, self.state.vote.data.committed, mid.state.vote.data.leader_id, mid.state.vote.data.committed) == Some(core::cmp::Ordering::Greater));
            self.state.lemma_wf_dvl();
            RaftState::lemma_vote_raised(mid.state, self.state);
        }
        self.state.record_batch(Ghost(es), Ghost(None));
        let ghost st_b = self.state;   // [O10-13]
        proof { crate::ports::openraft::coupling::rank::lemma_rank_bounds(self.state.universe(), self.config.id); }
        self.state.ghost_send_all();   // [O4-3] the eager sends (coupling.md §2.7)
        proof {   // [A20-7] the growth, link by link: the election's record, the code's steps (ghost state kept), the blank entry, the eager sends
            assert(pre_rec.state.gs.tl == mid.state.gs.tl);
            assert(crate::ports::openraft::raft_state::RaftState::log_grows(&mid.state, &pre_rec.state));
            crate::ports::openraft::coupling::grows::lemma_log_grows_trans(pre.state, mid.state, pre_rec.state);
            crate::ports::openraft::coupling::grows::lemma_log_grows_trans(pre.state, pre_rec.state, st_b);
            crate::ports::openraft::coupling::grows::lemma_log_grows_trans(pre.state, st_b, self.state);
        }
        proof { RaftState::lemma_moved_same(mid.state, pre_rec.state); RaftState::lemma_moved_trans(mid.state, pre_rec.state, st_b); RaftState::lemma_moved_trans(mid.state, st_b, self.state); }   // [O10-13] the reply binding's transport
        proof { Engine::lemma_wf_ghost_only(&pre_rec, self); Engine::lemma_out_frame_trans(mid.output, o1, o2); Engine::lemma_out_frame_trans(mid.output, o2, self.output); crate::ports::openraft::coupling::leader::lemma_leader_io_append(st_a, self.state, st_a.vote.data.leader_id); mid.lemma_append_coupled(*self, es, None); }   // [O4-4 (d)] the leader's io after the append
    }

    /// Check if a raft node is in a state that allows to initialize.
    ///
    /// It is allowed to initialize only when `last_log_id.is_none()` and `vote==(term=0,
    /// node_id=0)`. See: [Conditions for initialization](https://databendlabs.github.io/openraft/cluster-formation.html#conditions-for-initialization)
    fn check_initialize(&self) -> (r: Result<(), NotAllowed>)
        ensures r is Ok ==> self.state.log_ids.last_spec() is None, r is Ok ==> self.state.vote.data.leader_id.term == 0,   // [O4-7] a fresh node: no log, the vote at term 0
    {
        if !self.state.is_initialized() {
            return Ok(());
        }

        crate::ports::openraft::shims::tracing::info!(
            "Engine::check_initialize(): cannot initialize: last_log_id: {}, vote: {}",
            self.state.last_log_id().display(),
            self.state.vote_ref()
        );

        Err(NotAllowed {
            last_log_id: self.state.last_log_id().cloned(),
            vote: self.state.vote_ref().clone(),
        })
    }

    /// When initialized, the node that accept initialize request has to be a member of the initial
    /// config.
    fn check_members_contain_me(&self, m: &Membership<<C as crate::ports::openraft::RaftTypeConfig>::NodeId, <C as crate::ports::openraft::RaftTypeConfig>::Node>) -> Result<(), NotInMembers> {
        if !m.is_voter(&self.config.id) {
            let e = NotInMembers {
                node_id: self.config.id.clone(),
                membership: m.clone(),
            };
            Err(e)
        } else {
            Ok(())
        }
    }

    /// Whether a previously observed peer last-log-id is still greater than the local last log.
    ///
    /// Used to extend the next election timeout so a shorter-log node does not campaign
    /// aggressively. Becomes false once the local log catches up, even if the stored id is not
    /// cleared.
    pub(crate) fn is_there_greater_log(&self) -> bool {
        self.seen_greater_log.as_ref() > self.state.last_log_id()
    }

    /// Record a peer last-log-id that is greater than this node's.
    ///
    /// Keeps the maximum id seen so far. This node should not try to elect aggressively until
    /// its last log is no longer smaller than that id.
    pub(crate) fn set_greater_log(&mut self, log_id: Option<LogIdOf>)
        ensures self.state.gs == old(self).state.gs, self.state.snapshot_meta == old(self).state.snapshot_meta, self.state.purge_upto == old(self).state.purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(self).state.membership_state, self.state.membership_state), self.state.membership_state == old(self).state.membership_state, crate::ports::openraft::coupling::view::out_frame(old(self).output, self.output), self.state == old(self).state, self.leader == old(self).leader, self.candidate == old(self).candidate, self.pre_candidate == old(self).pre_candidate, self.config == old(self).config, self.output == old(self).output,
    {
        if log_id.as_ref() > self.seen_greater_log.as_ref() {
            self.seen_greater_log = log_id;
        }
    }

    /// Clear the recorded greater last-log-id.
    pub(crate) fn reset_greater_log(&mut self)
        ensures self.state.gs == old(self).state.gs, self.state.snapshot_meta == old(self).state.snapshot_meta, self.state.purge_upto == old(self).state.purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(self).state.membership_state, self.state.membership_state), self.state.membership_state == old(self).state.membership_state, crate::ports::openraft::coupling::view::out_frame(old(self).output, self.output), self.state == old(self).state, self.leader == old(self).leader, self.candidate == old(self).candidate, self.pre_candidate == old(self).pre_candidate, self.config == old(self).config, self.output == old(self).output,
    {
        self.seen_greater_log = None;
    }

    // Only used by tests
    #[allow(dead_code)]
    pub(crate) fn calc_server_state(&self) -> ServerState {
        self.state.calc_server_state(&self.config.id)
    }

    // --- handlers ---

    pub(crate) fn vote_handler(&mut self) -> VoteHandler<'_> {
        VoteHandler {
            config: &mut self.config,
            state: &mut self.state,
            output: &mut self.output,
            leader: &mut self.leader,
            candidate: &mut self.candidate,
            pre_candidate: &mut self.pre_candidate,
        }
    }

    pub(crate) fn log_handler(&mut self) -> LogHandler<'_> {
        LogHandler::new(&mut self.config, &mut self.state, &mut self.output)
    }

    pub(crate) fn snapshot_handler(&mut self) -> SnapshotHandler<'_, '_> {
        SnapshotHandler::new(&mut self.state, &mut self.output)
    }

    pub(crate) fn try_leader_handler(&mut self) -> (r: Result<(), ForwardToLeader>)   // [TO4] the check, not the handle
        requires Self::leader_wf(self.leader, self.state),
        ensures self.state.gs == old(self).state.gs, self.state.snapshot_meta == old(self).state.snapshot_meta, self.state.purge_upto == old(self).state.purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(self).state.membership_state, self.state.membership_state), self.state.membership_state == old(self).state.membership_state, crate::ports::openraft::coupling::view::out_frame(old(self).output, self.output), *self == *old(self), r is Ok <==> self.leader is Some,
    {
        let leader = match self.leader.as_ref() {   // [TO4]
            None => {
                crate::ports::openraft::shims::tracing::debug!("not a leader, server_state: {:?}", self.state.server_state);
                return Err(self.state.forward_to_leader());
            }
            Some(x) => x,
        };

        proof { reveal(Engine::leader_wf); crate::ports::openraft::shims::verus_glue::lemma_ref_vote_refl(self.state.vote.data.leader_id, true); }   // [O3] the leader holds the state's committed vote
        crate::ports::openraft::shims::verus_glue::debug_assert!(
            leader.committed_vote_ref().as_ref_vote() >= self.state.vote_ref().as_ref_vote(),
            "leader.vote({}) >= state.vote({})",
            leader.committed_vote_ref(),
            self.state.vote_ref()
        );

        Ok(())
    }

    /// Return ReplicationHandler if it is Leader.
    pub(crate) fn try_replication_handler(&mut self) -> Option<ReplicationHandler<'_>> {
        let leader = self.leader.as_mut()?;

        let rh = ReplicationHandler::new(&mut self.config, leader, &mut self.state, &mut self.output);

        Some(rh)
    }

    pub(crate) fn replication_handler(&mut self) -> ReplicationHandler<'_>
        requires self.leader is Some,
    {
        let leader = match self.leader.as_mut() {
            None => {
                crate::ports::openraft::shims::verus_glue::unreachable!("There is no leader, cannot handle replication");
            }
            Some(x) => x,
        };

        ReplicationHandler::new(&mut self.config, leader, &mut self.state, &mut self.output)
    }

    pub(crate) fn following_leader_vote(&mut self) -> (r: crate::ports::openraft::type_config::alias::CommittedVoteOf)
        requires self.leader is None, self.state.vote.data.committed,   // [O3] the following state's leader vote is the committed current vote
        ensures self.state.gs == old(self).state.gs, self.state.snapshot_meta == old(self).state.snapshot_meta, self.state.purge_upto == old(self).state.purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(self).state.membership_state, self.state.membership_state), self.state.membership_state == old(self).state.membership_state, crate::ports::openraft::coupling::view::out_frame(old(self).output, self.output), r.leader_id == self.state.vote.data.leader_id, *self == *old(self),
    {
        crate::ports::openraft::shims::verus_glue::debug_assert!(self.leader.is_none());

        let leader_vote = self.state.vote_ref().clone();
        crate::ports::openraft::shims::verus_glue::debug_assert!(
            leader_vote.is_committed(),
            "Expect the Leader vote to be committed: {}",
            leader_vote
        );

        leader_vote.to_committed()
    }

    pub(crate) fn server_state_handler(&mut self) -> ServerStateHandler<'_> {
        ServerStateHandler::new(&self.config, &mut self.state)
    }
    pub(crate) fn establish_handler(&mut self) -> EstablishHandler<'_> {
        EstablishHandler {
            config: &mut self.config,
            leader: &mut self.leader,
        }
    }
}

/// Supporting utilities for unit test
#[cfg(any(test, feature = "bench"))]
#[verifier::external]
mod engine_testing {
    use crate::ports::openraft::type_config_impl::C;
    use crate::ports::openraft::RaftTypeConfig;
    use crate::ports::openraft::engine::Engine;
    use crate::ports::openraft::engine::EngineConfig;
    use crate::ports::openraft::proposer::LeaderQuorumSet;
    use crate::ports::openraft::raft_state::RaftState;

    impl Engine
    where
        (): crate::ports::openraft::storage::RaftStateMachine,
    {
        /// Create a Leader state just for testing purpose only,
        /// without initializing related resource,
        /// such as setting up replication, propose blank log.
        pub(crate) fn testing_new_leader(&mut self) -> &mut crate::ports::openraft::proposer::Leader<LeaderQuorumSet> {
            let leader = self.state.new_leader();
            self.leader = Some(Box::new(leader));
            self.leader.as_mut().unwrap()
        }
    }

    impl Engine
    {
        /// Create a default Engine for testing, with SM pinned to ().
        pub(crate) fn testing_default(id: <C as crate::ports::openraft::RaftTypeConfig>::NodeId) -> Self {
            let config = EngineConfig::new_default(id.clone());
            let state = RaftState::new(id);
            Self::new(state, config)
        }
    }
}

// [O3] The Engine's well-formedness: the state is well formed; a leader, when there is one, is well formed,
// its last log id is the log's, its vote is the state's (committed), and a committed id above its noop id
// is one of its own entries; a candidate (pre-candidate), when there is one, is well formed, its vote is
// uncommitted and the state's, and its last log id is the log's, whose last leader id it dominates.
impl Engine
{
    /// [O3] The leader's shape (the vote-independent part of `leader_wf`): well formed, its last id the log's last.
    pub(crate) open spec fn leader_shape(leader: Option<Box<Leader<LeaderQuorumSet>>>, state: RaftState) -> bool {
        match leader { None => true, Some(l) => (*l).wf() && (*l).last_log_id == state.log_ids.last_spec() }
    }

    #[verifier::opaque]
    pub(crate) open spec fn leader_wf(leader: Option<Box<Leader<LeaderQuorumSet>>>, state: RaftState) -> bool {
        match leader {
            None => true,
            Some(l) => {
                &&& (*l).wf()
                &&& (*l).transfer_to is None || true
                &&& (*l).last_log_id == state.log_ids.last_spec()
                &&& (*l).committed_vote.leader_id == state.vote.data.leader_id
                &&& state.vote.data.committed
            }
        }
    }

    /// [O3] Under the state's invariant, a leader whose last id is the log's last and whose vote is the state's
    /// committed vote may append: its next id continues the log and its vote is at least the accepted io's.
    pub proof fn lemma_leader_append_ok(leader: Leader<LeaderQuorumSet>, state: RaftState)
        requires state.wf(), state.has_room(), leader.last_log_id == state.log_ids.last_spec(), leader.committed_vote.leader_id == state.vote.data.leader_id, state.vote.data.committed,
        ensures
            state.append_ok(crate::ports::openraft::log_id::LogId { leader_id: crate::ports::openraft::vote::RaftLeaderId::to_committed_spec(&leader.committed_vote.leader_id), index: <Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&leader.last_log_id) }),
            state.accept_vote_ok(leader.committed_vote),
    {
        reveal(crate::ports::openraft::shims::verus_glue::io_demoted);   // [fix, F-O2] a committed vote is not demoted
        reveal(RaftState::wf);
        crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv();
        broadcast use vstd::laws_cmp::group_laws_cmp;
    }

    #[verifier::opaque]
    pub(crate) open spec fn pre_candidate_wf(c: Option<Candidate<LeaderQuorumSet>>) -> bool {
        match c { None => true, Some(c) => c.wf() }
    }

    #[verifier::opaque]
    pub(crate) open spec fn candidate_wf(c: Option<Candidate<LeaderQuorumSet>>, state: RaftState, id: crate::ports::openraft::type_config::alias::NodeIdOf) -> bool {
        match c {
            None => true,
            Some(c) => {
                &&& c.wf()
                &&& !c.vote.committed
                &&& c.vote == state.vote.data
                &&& c.last_log_id == state.log_ids.last_spec()
                &&& crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&c.vote.leader_id) == id
                &&& (state.membership_state.contains_spec(id) || (*state.membership_state.committed).membership.is_voter_spec(id))   // the campaigner is a member (openraft elects only a voter of the effective or committed membership)
                &&& forall|i: int| 0 <= i < c.learner_ids@.len() ==> (*c.quorum_set).nodes@.contains_key(#[trigger] c.learner_ids@[i])   // [contract audit, B row 13] the learners are nodes of the membership counted
                &&& match state.log_ids.last_spec() { None => true, Some(l) => crate::ports::openraft::shims::verus_glue::is_ge(<crate::ports::openraft::type_config::alias::CommittedLeaderIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&crate::ports::openraft::vote::RaftLeaderId::to_committed_spec(&c.vote.leader_id), &l.leader_id)) }
            }
        }
    }

    #[verifier::opaque]
    pub(crate) open spec fn wf(&self) -> bool {
        &&& self.state.wf()
        &&& Self::leader_wf(self.leader, self.state)
        &&& Self::candidate_wf(self.candidate, self.state, self.config.id)
        &&& Self::pre_candidate_wf(self.pre_candidate)
        &&& self.round_member()   // [contract audit, B row 24]
    }

    /// [contract audit, B row 24] An open Pre-Vote round of a node that is not a leader belongs to a member (a node of
    /// the effective membership, or a voter of the committed one): `pre_elect` opens it at a member, every accepted
    /// request of another node closes it, and a refused one's commit step keeps the node one (`lemma_learn_round`).
    /// A leader is excluded: its membership changes under an open round, and `do_elect` returns at once on a leader.
    pub(crate) open spec fn round_member(&self) -> bool {
        (self.pre_candidate is Some && self.leader is None) ==> (self.state.membership_state.contains_spec(self.config.id) || (*self.state.membership_state.committed).membership.is_voter_spec(self.config.id))
    }

    /// [B rows] what an AppendEntries request's segment is assumed to satisfy against this state (S4 and the
    /// shape of the batch): the entries follow `prev` consecutively and ascend; an id below the local commit is
    /// at most the committed id; a conflicting prev lies above the purged prefix and the committed membership.
    /// [A24] A well-formed request's entries past the first are numbered from 1 up (they are consecutive).
    /// [contract-framework §8.6] An AppendEntries request's step in the library's form: every receipt it wrote reads
    /// one of the request's components, which the receive record gained.
    pub(crate) proof fn lemma_ae_recv_step(pre: Engine, post: Engine, vote: VoteOf, segment: LogSegment, r: crate::ports::openraft::raft::stream_append::StreamAppendResult)
        requires
            Self::append_request_ok(pre.state, segment),
            pre.state.glog().is_prefix_of(post.state.glog()),
            crate::ports::openraft::coupling::follow::recvs_of(post.state.glog()) == crate::ports::openraft::coupling::follow::recvs_of(pre.state.glog()) + crate::ports::openraft::coupling::follow::ae_recvs(pre.state.universe(), vote, segment, crate::protocol::RaftOR::ghost_log::replay(pre.state.glog()), r),
            crate::ports::openraft::coupling::segment::recvs_in(post.state.glog(), pre.state.glog().len() as int, crate::ports::openraft::coupling::follow::ae_reads(crate::ports::openraft::coupling::rank::rank(pre.state.universe(), vote.leader_id.node_id), pre.state.universe(), vote, segment)),
            crate::protocol::ghost_log_io::recvd_gains(pre.output.grecvd@@, post.output.grecvd@@, crate::ports::openraft::coupling::recv::ae_trx(pre.state.universe(), vote, segment)),
        ensures Engine::recv_step(pre, post),
    {
        Engine::lemma_request_numbered(pre.state, segment);
        crate::ports::openraft::coupling::recv::lemma_ae_receipts(pre.state.glog(), post.state.glog(), pre.state.universe(), vote, segment, crate::protocol::RaftOR::ghost_log::replay(pre.state.glog()), r);
        crate::ports::openraft::coupling::wire::lemma_proj_tg(crate::ports::openraft::coupling::recv::ae_rx(pre.state.universe(), vote, segment), crate::ports::openraft::coupling::recv::ae_pmsg(vote, segment));
        crate::ports::openraft::coupling::recv::lemma_ae_trx_ok(pre.state.universe(), vote, segment);
        crate::ports::openraft::coupling::recv::lemma_recv_step_of(pre, post, crate::ports::openraft::coupling::recv::ae_trx(pre.state.universe(), vote, segment));
    }

    pub(crate) proof fn lemma_request_numbered(state: RaftState, segment: LogSegment)
        requires Self::append_request_ok(state, segment),
        ensures crate::ports::openraft::coupling::recv::seg_numbered(segment),
    {
        assert forall|t: int| #![trigger segment.entries@[t]] 1 <= t < segment.entries@.len() implies segment.entries@[t].log_id.index >= 1 by {
            assert(segment.entries[t].log_id_spec().index == segment.entries[t - 1].log_id_spec().index + 1);
        }
    }

    pub(crate) open spec fn append_request_ok(state: RaftState, segment: LogSegment) -> bool {
        let committed = state.io_state.apply_progress.accepted;
        &&& forall|i: int, j: int| #![trigger segment.entries[i], segment.entries[j]] 0 < i < segment.entries.len() && j == i - 1 ==> (segment.entries[i]).log_id_spec().index == segment.entries[j].log_id_spec().index + 1
        &&& forall|i: int| 0 <= i < segment.entries.len() ==> (#[trigger] segment.entries[i]).log_id_spec().index < u64::MAX   // [K row] the log index does not saturate
        &&& segment.entries.len() > 0 ==> segment.entries[0].log_id_spec().index == <Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&segment.prev_log_id)
        &&& forall|i: int, j: int| #![trigger segment.entries[i], segment.entries[j]] 0 < i < segment.entries.len() && j == i - 1 ==> <crate::ports::openraft::type_config::alias::LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&(segment.entries[i]).log_id_spec(), &segment.entries[j].log_id_spec()) == Some(core::cmp::Ordering::Greater)
        &&& forall|i: int| 0 <= i < segment.entries.len() && (#[trigger] segment.entries[i]).log_id_spec().index < <Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&committed) ==> crate::ports::openraft::shims::verus_glue::is_le(<Option<crate::ports::openraft::type_config::alias::LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some(segment.entries[i].log_id_spec()), &committed))
        &&& match segment.prev_log_id {
            None => true,
            Some(p) => (p.index < <Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&committed) ==> crate::ports::openraft::shims::verus_glue::is_le(<Option<crate::ports::openraft::type_config::alias::LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some(p), &committed)))
                && p.index >= <Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&state.log_ids.purged)
                && p.index >= <Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&(*state.membership_state.committed).log_id),
        }
    }

    /// [B rows] what a snapshot request is assumed to satisfy: its last id is not beyond the sender's vote and lies
    /// above the local commit's index when above the committed id; the apply and snapshot cursors do not go
    /// backwards; the same membership log id carries the same membership.
    pub(crate) open spec fn snapshot_request_ok(state: RaftState, vote: VoteOf, snapshot: SmSnapshotOf) -> bool {
        // [K row] an InstallSnapshot request carries the leader's committed vote, never this node's own (as AppendEntries)
        &&& vote.committed
        &&& match snapshot.meta.last_log_id { None => true, Some(s) =>
                crate::ports::openraft::shims::verus_glue::is_le(<crate::ports::openraft::type_config::alias::CommittedLeaderIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&s.leader_id, &crate::ports::openraft::vote::RaftLeaderId::to_committed_spec(&vote.leader_id)))
                && (match state.io_state.apply_progress.accepted { None => true, Some(c) => <crate::ports::openraft::type_config::alias::LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&s, &c) == Some(core::cmp::Ordering::Greater) ==> s.index > c.index })
                && (crate::ports::openraft::coupling::quorum::p_gt(snapshot.meta.last_log_id, state.io_state.apply_progress.accepted) ==> crate::ports::openraft::shims::verus_glue::cursor_le::<crate::ports::openraft::type_config::alias::LogIdOf>(state.io_state.snapshot.accepted, s)) }   // [O4-5] the snapshot cursor binds only a snapshot above the commit (a stale one is declined)
        &&& snapshot.meta.last_membership.log_id == (*state.membership_state.committed).log_id ==> snapshot.meta.last_membership.membership == (*state.membership_state.committed).membership
    }
}

} // verus!
