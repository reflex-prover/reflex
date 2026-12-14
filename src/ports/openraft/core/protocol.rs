//! [O1b] The protocol decisions of openraft `core/raft_core.rs` (pinned:
//! third_party/openraft.lock), lifted into a port-own carrier (TO1). `RaftCore`
//! is the async runtime: the event loop, the command executor, replication and
//! storage I/O. Among its methods, the ones below take protocol decisions
//! (follower commit adoption, election timing, read admission, membership-change
//! admission, vote matching, local I/O progress, the state-machine results) and
//! must be inside the verified region. They are extracted verbatim by
//! scripts/port_seed_openraft.py (item names and the preamble in
//! scripts/port_openraft_expansions.py `LIFTS`; each item's original line range
//! is printed by the seed run and recorded in docs/ghost-log/openraft/port-audit.md).
//! The carrier `CoreProtocol` holds exactly the `RaftCore` fields the lifted
//! methods touch; the runtime's remaining fields (channels, replication handles,
//! the network factory, storage) are the host's (boundary rows K3-K5).

use crate::ports::openraft::type_config_impl::C;
use std::fmt;
use std::fmt::Debug;
use std::sync::Arc;
use std::time::Duration;

use crate::ports::openraft::ChangeMembers;
use crate::ports::openraft::RaftState;
use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::async_runtime::OneshotSender;
use crate::ports::openraft::batch::Batch;
use crate::ports::openraft::config::Config;
use crate::ports::openraft::config::RuntimeConfig;
use crate::ports::openraft::core::ClientResponderQueue;
use crate::ports::openraft::core::PendingRead;
use crate::ports::openraft::core::PendingReadDeadlineNotifier;
use crate::ports::openraft::core::PendingReadQueue;
use crate::ports::openraft::core::ServerState;
use crate::ports::openraft::core::notification::Notification;
use crate::ports::openraft::core::raft_msg::AppendEntriesTx;
use crate::ports::openraft::core::raft_msg::ClientReadTx;
use crate::ports::openraft::core::raft_msg::membership_payloads::MembershipPayloads;
use crate::ports::openraft::core::sm;
use crate::ports::openraft::core::stage::Stage;
use crate::ports::openraft::display_ext::DisplayInstantExt;
use crate::ports::openraft::engine::Engine;
use crate::ports::openraft::engine::handler::leader_handler::LeaderHandler;
use crate::ports::openraft::engine::handler::replication_handler::ReplicationHandler;
use crate::ports::openraft::engine::handler::vote_handler::VoteHandler;
use crate::ports::openraft::engine::leader_log_ids::LeaderLogIds;
use crate::ports::openraft::entry::RaftPayload;
use crate::ports::openraft::errors::ClientWriteError;
use crate::ports::openraft::errors::Fatal;
use crate::ports::openraft::errors::ForwardReason;
use crate::ports::openraft::errors::ForwardToLeader;
use crate::ports::openraft::errors::LinearizableReadError;
use crate::ports::openraft::errors::PreconditionFailed;
use crate::ports::openraft::errors::UncommittedLeaderLog;
use crate::ports::openraft::impls::ProgressResponder;
use crate::ports::openraft::proposer::Leader;
use crate::ports::openraft::proposer::LeaderQuorumSet;
use crate::ports::openraft::raft::AppendEntriesRequest;
use crate::ports::openraft::raft::ClientWriteResult;
use crate::ports::openraft::raft::LogSegment;
use crate::ports::openraft::raft::Precondition;
use crate::ports::openraft::raft::linearizable_read::Linearizer;
use crate::ports::openraft::raft::linearizable_read::LinearizerOption;
use crate::ports::openraft::raft::responder::Responder;
use crate::ports::openraft::raft::responder::core_responder::CoreResponder;
use crate::ports::openraft::raft_state::LogStateReader;
use crate::ports::openraft::raft_state::io_state::io_id::IOId;
use crate::ports::openraft::raft_state::io_state::log_io_id::LogIOId;
use crate::ports::openraft::shims::display_more::DisplayOptionExt;
use crate::ports::openraft::shims::metrics::HostMetricsRecorder;
use crate::ports::openraft::shims::metrics::RuntimeStats;
use crate::ports::openraft::storage::RaftStateMachine;
use crate::ports::openraft::type_config::TypeConfigExt;
use crate::ports::openraft::type_config::alias::BatchOf;
use crate::ports::openraft::type_config::alias::ChangeMembershipErrorOf;
use crate::ports::openraft::type_config::alias::CommittedLeaderIdOf;
use crate::ports::openraft::type_config::alias::InstantOf;
use crate::ports::openraft::type_config::alias::LogIdOf;
use crate::ports::openraft::type_config::alias::MembershipStateOf;
use crate::ports::openraft::type_config::alias::PayloadOf;
use crate::ports::openraft::vote::RaftVote;
use crate::ports::openraft::vote::raft_vote::RaftVoteExt;
use vstd::prelude::*;
use crate::ports::openraft::shims::verus_glue::UnwrapGlue;

verus! {

broadcast use crate::ports::openraft::coupling::grows::group_log_grows; // [O11] the step contract's growth, chained


/// The `RaftCore` fields the lifted methods touch (`core/raft_core.rs:189-285`, same names and types).
pub struct CoreProtocol
{
    pub id: <C as crate::ports::openraft::RaftTypeConfig>::NodeId,
    pub config: Arc<Config>,
    pub runtime_config: Arc<RuntimeConfig>,
    pub engine: Engine,
    pub client_responders: ClientResponderQueue<CoreResponder>,
    pub pending_reads: PendingReadQueue,
    pub pending_read_deadline_notifier: PendingReadDeadlineNotifier,
    pub runtime_stats: RuntimeStats,
    pub metrics_recorder: Option<HostMetricsRecorder>,
    pub heartbeat_handle: crate::ports::openraft::core::heartbeat::HeartbeatWorkersHandle,   // [O10-15] the lifted `broadcast_heartbeat`'s
}

// The free items below and the methods of the `impl` are verbatim from `core/raft_core.rs`.

pub struct ApplyResult {
    pub since: u64,
    pub end: u64,
    pub last_applied: LogIdOf,
}

#[verifier::external]
impl Debug for ApplyResult {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ApplyResult")
            .field("since", &self.since)
            .field("end", &self.end)
            .field("last_applied", &self.last_applied)
            .finish()
    }
}

#[verifier::external]
impl fmt::Display for ApplyResult {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "ApplyResult([{}, {}), last_applied={})",
            self.since, self.end, self.last_applied,
        )
    }
}

fn apply_membership_to_payload(
    membership_state: &MembershipStateOf,
    changes: ChangeMembers<<C as crate::ports::openraft::RaftTypeConfig>::NodeId, <C as crate::ports::openraft::RaftTypeConfig>::Node>,
    retain: bool,
    payloads: MembershipPayloads,
) -> (r: Result<<C as crate::ports::openraft::RaftTypeConfig>::Payload, ChangeMembershipErrorOf>)
    requires (*membership_state.effective).membership.configs.len() > 0,   // [K row] a membership has a configuration
    ensures r is Ok ==> (*membership_state.effective).log_id == (*membership_state.committed).log_id,   // [O8-3d] `ensure_committed` passed
{
    let membership = membership_state.next_membership(changes, retain)?;
    let payload = payloads.select(membership);
    Ok(payload)
}

impl CoreProtocol
{
    #[verifier::loop_isolation(false)]
    fn ensure_preconditions_satisfied(
        &self,
        preconditions: BatchOf<Precondition>,
    ) -> Result<(), PreconditionFailed> {
        for c in preconditions.iter() {
            c.ensure_satisfied(&self.engine.state)?;
        }

        Ok(())
    }

    /// Handle `is_leader` requests.
    ///
    /// Send heartbeat to all voters. We respond once we have
    /// a quorum of agreement.
    ///
    /// Why:
    /// To ensure linearizability, a read request proposed at time `T1` confirms this node's
    /// leadership to guarantee that all the committed entries proposed before `T1` are present in
    /// this node.
    ///
    /// Both the fast path and the queue require `now < acked + age`; an acknowledgement at the
    /// exact threshold is not fresh enough.
    ///
    /// Broadcasting a heartbeat per read does not amplify RPCs: heartbeat events reach each target
    /// through a watch channel, so a burst coalesces to the latest event, and a heartbeat sent
    /// later also satisfies the thresholds of the reads queued before it.
    pub(super) fn handle_get_linearizer(&mut self, linearizer_option: LinearizerOption, tx: ClientReadTx)
        requires self.engine.inv(), self.engine.state.has_room(),
        ensures crate::ports::openraft::raft_state::RaftState::log_grows(&old(self).engine.state, &self.engine.state), self.engine.inv(),   // [O4-7] the carrier keeps the invariant
    {
        let ghost e_in = self.engine;   // [O10-13]
        proof { reveal(Engine::wf); reveal(Engine::leader_wf); }
        // Setup sentinel values to track when we've received majority confirmation of leadership.

        let now = crate::ports::openraft::shims::verus_glue::now();
        let leader_lease = self.engine.config.timer_config.leader_lease;
        let max_quorum_ack_age = linearizer_option.effective_max_quorum_ack_age(leader_lease);
        let applied = self.engine.state.io_applied().cloned();
        let id = self.id.clone();

        if let Err(forward) = self.ensure_leader_handler() {
                tx.send(Err(forward.into())).ok();
                return;
        }
        proof { self.engine.lemma_committed_above_noop(); }   // [O4-7] the read log id is this leadership's (proved; a boundary row before)
        let mut lh = LeaderHandler {
            config: &mut self.engine.config,
            leader: match self.engine.leader.as_mut() { Some(x) => &mut **x, None => { crate::ports::openraft::shims::verus_glue::unreachable!("There is no leader"); } },
            state: &mut self.engine.state,
            output: &mut self.engine.output,
        };

        let read_log_id = LeaderHandler::get_read_log_id(&mut *lh.config, &mut *lh.leader, &mut *lh.state, &mut *lh.output);
        let ghost rl = read_log_id.log_id;   // [O4-7]
        let ghost o_b = *lh.output;   // [O10-13]
        proof { let e1 = Engine { output: o_b, ..e_in }; crate::ports::openraft::coupling::segment::lemma_prefix_refl(e_in.state.glog()); Engine::lemma_same_tl_grows(e_in, e1); Engine::lemma_resp_ok_kept(e_in, e1); }   // [O10-13] the replies queued before stay bound

        let linearizer = Linearizer::new(id, read_log_id, applied);

        if lh.leader.is_self_quorum() {
            tx.send(Ok(linearizer)).ok();
            proof { self.engine.lemma_read_index(); crate::ports::openraft::shims::verus_glue::boundary_row(48, self.engine.k48(now, self.engine.state.gview())); }   // [O4-7, K row 48] no clock entry is past now
            self.engine.ghost_read_request(Ghost(rl.index as int), Ghost(now));   // [O4-7] LReadRequest
            proof { self.engine.lemma_self_conf(); self.engine.lemma_self_quorum(crate::protocol::RaftOR::ghost_log::replay(self.engine.state.glog()).pending_reads.len() - 1); }   // [O4-7, B row 51, proved 2026-12-05] a single voter, this leader: the active configuration is this node (`lemma_self_conf`, from `voters_ok`)
            self.engine.ghost_read_answer(Ghost(crate::protocol::RaftOR::ghost_log::replay(self.engine.state.glog()).pending_reads.len() - 1));   // [O4-7] LReadAnswer at once
            return;
        }

        let last_quorum_acked_at = lh.leader.last_quorum_acked_time();

        // This comparison must remain strict. A zero `max_quorum_ack_age` selects ReadIndex,
        // which requires a fresh heartbeat round to be acknowledged by a quorum. It must not reuse
        // a recorded acknowledgement, even when its timestamp equals `now`; using `<=` would take
        // this fast path and skip the new quorum confirmation.
        if last_quorum_acked_at.is_some_and(|last_quorum_acked_at: InstantOf| now < crate::ports::openraft::shims::verus_glue::instant_add(last_quorum_acked_at, max_quorum_ack_age)) {
            proof { crate::ports::openraft::shims::verus_glue::boundary_row(48, false); }   // [O4-7, K row 48] ReadIndex (age 0) and a monotone clock: no acknowledgement the leader recorded lies after `now`, so this lease path is not taken (outside the gate)
            tx.send(Ok(linearizer)).ok();
            return;
        }

        let min_quorum_acked_at = crate::ports::openraft::shims::verus_glue::instant_sub(now, max_quorum_ack_age);
        let wait_timeout = linearizer_option.effective_wait_timeout(leader_lease);

        // A read that will not wait cannot benefit from a newer quorum acknowledgement.
        if wait_timeout.is_zero() {
            let quorum_not_enough = lh.leader.clock_quorum_not_enough(min_quorum_acked_at);
            let err = LinearizableReadError::QuorumNotEnough(quorum_not_enough);
            tx.send(Err(err)).ok();
            return;
        }

        if linearizer_option.heartbeat_if_quorum_ack_stale {
            LeaderHandler::send_heartbeat(&mut *lh.config, &mut *lh.leader, &mut *lh.state, &mut *lh.output, true);
            proof { let e2 = Engine { output: *lh.output, ..e_in }; Engine::lemma_out_frame_trans(e_in.output, o_b, *lh.output); Engine::lemma_same_tl_grows(e_in, e2); Engine::lemma_resp_ok_kept(e_in, e2); }   // [O10-13]
        }

        let deadline = crate::ports::openraft::shims::verus_glue::instant_add(now, wait_timeout);
        let pending_read = PendingRead::new(deadline, linearizer, tx);
        self.pending_reads.push(min_quorum_acked_at, pending_read);
        proof { self.engine.lemma_read_index(); crate::ports::openraft::shims::verus_glue::boundary_row(48, self.engine.k48(min_quorum_acked_at, self.engine.state.gview())); }   // [O4-7, K row 48] no clock entry is past the key (`now - 0`)
        self.engine.ghost_read_request(Ghost(rl.index as int), Ghost(min_quorum_acked_at));   // [O4-7] LReadRequest
        self.reschedule_pending_read_check();
    }

    pub(super) fn change_membership(
        &mut self,
        changes: ChangeMembers<<C as crate::ports::openraft::RaftTypeConfig>::NodeId, <C as crate::ports::openraft::RaftTypeConfig>::Node>,
        retain: bool,
        preconditions: BatchOf<Precondition>,
        payloads: MembershipPayloads,
        tx: ProgressResponder<ClientWriteResult>,
    )
        requires self.engine.inv(), self.engine.state.has_room(), (*self.engine.state.membership_state.effective).membership.configs.len() > 0,   // [K row] a membership has a configuration
        ensures self.engine.inv(),
    {
        proof { reveal(Engine::wf); reveal(Engine::leader_wf); }
        if let Err(e) = self.ensure_writable_leader_handler() {   // [fix, F-O4] upstream #2194: a writable leader, as `append_membership()`
            crate::ports::openraft::shims::verus_glue::progress_respond(tx, Err(ClientWriteError::ForwardToLeader(e)));
            return;
        }

        // Report the barrier after the preconditions, in the same order as `append_membership()`.
        let leader_log_committed = Self::ensure_leader_log_committed(&self.engine.state, match self.engine.leader.as_ref() { Some(l) => &**l, None => { crate::ports::openraft::shims::verus_glue::unreachable!("There is no leader"); } });   // [fix, F-O4] upstream #2194; [TO4]

        if let Err(e) = self.ensure_preconditions_satisfied(preconditions) {
            crate::ports::openraft::shims::verus_glue::progress_respond(tx, Err(e.into()));
            return;
        }

        if let Err(e) = leader_log_committed {   // [fix, F-O4] upstream #2194
            crate::ports::openraft::shims::verus_glue::progress_respond(tx, Err(ClientWriteError::ChangeMembershipError(e.into())));
            return;
        }
        proof { self.engine.lemma_barrier(); }   // [fix, F-O4] the barrier passed: an entry of this leader's term is committed, so F-O4's clause holds (finding row 4 is gone)

        let res = apply_membership_to_payload(&self.engine.state.membership_state, changes, retain, payloads);
        let payload = match res {
            Ok(x) => x,
            Err(e) => {
                crate::ports::openraft::shims::verus_glue::progress_respond(tx, Err(ClientWriteError::ChangeMembershipError(e)));
                return;
            }
        };

        self.write_entries(
            vec![payload],
            vec![Some(crate::ports::openraft::shims::verus_glue::core_responder_progress(tx))],
        );
    }

    /// Append a caller-built membership as one log entry, with no intermediate joint membership.
    ///
    /// `payload` already carries the proposed membership, bound by
    /// [`RaftPayload::with_membership()`]. That payload is the only source of truth here: the
    /// membership this method validates is read back out of it, and the entry written to the log
    /// is that same payload.
    ///
    /// [`RaftPayload::with_membership()`]: crate::ports::openraft::entry::RaftPayload::with_membership
    pub(super) fn append_membership(
        &mut self,
        payload: <C as crate::ports::openraft::RaftTypeConfig>::Payload,
        preconditions: BatchOf<Precondition>,
        tx: ProgressResponder<ClientWriteResult>,
    )
        requires self.engine.inv(), self.engine.state.has_room(), payload is Membership,   // [K row] the caller bound a membership into the payload (`RaftPayload::with_membership`)
        ensures crate::protocol::ghost_log_io::recvd_same(old(self).engine.output.grecvd@@, self.engine.output.grecvd@@),   // [A24] nothing handed in
            crate::protocol::ghost_log_io::sent_same(old(self).engine.output.gsent@@, self.engine.output.gsent@@),   // [A24] IOMatch at the step: nothing handed out
            crate::ports::openraft::raft_state::RaftState::log_grows(&old(self).engine.state, &self.engine.state), self.engine.inv(),
    {
        proof { reveal(Engine::wf); reveal(Engine::leader_wf); }
        if let Err(forward) = self.ensure_writable_leader_handler() {
                crate::ports::openraft::shims::verus_glue::progress_respond(tx, Err(ClientWriteError::ForwardToLeader(forward)));
                return;
        }

        // Read the barrier while the leader handler is still borrowed, but report it only after
        // the preconditions: every `Precondition` is checked before anything else is validated,
        // so a caller holding a stale membership log id learns that instead of being told to
        // retry.
        let leader_log_committed = Self::ensure_leader_log_committed(&self.engine.state, match self.engine.leader.as_ref() { Some(l) => &**l, None => { crate::ports::openraft::shims::verus_glue::unreachable!("There is no leader"); } });   // [TO4]

        if let Err(e) = self.ensure_preconditions_satisfied(preconditions) {
            crate::ports::openraft::shims::verus_glue::progress_respond(tx, Err(e.into()));
            return;
        }

        if let Err(e) = leader_log_committed {
            crate::ports::openraft::shims::verus_glue::progress_respond(tx, Err(ClientWriteError::ChangeMembershipError(e.into())));
            return;
        }
        proof { self.engine.lemma_barrier(); }   // [O8-3d] the barrier passed: an entry of this leader's term is committed (F-O4's clause, proved on this path)

        // Safe unwrap(): the caller bound `membership` into this payload with
        // `RaftPayload::with_membership()`, whose contract is that `get_membership()` returns it.
        let membership = payload.get_membership().unwrap_glue();

        let membership_state = &self.engine.state.membership_state;
        if let Err(e) = membership_state.validate_append_membership(&membership) {
            crate::ports::openraft::shims::verus_glue::progress_respond(tx, Err(ClientWriteError::ChangeMembershipError(e)));
            return;
        }

        self.write_entries(
            vec![payload],
            vec![Some(crate::ports::openraft::shims::verus_glue::core_responder_progress(tx))],
        );
    }

    /// Ensure the leader has committed a log entry proposed in its own term.
    ///
    // [fix, F-O4] upstream #2194 rewrites the two paragraphs below: the barrier is for every membership change.
    /// Every membership change needs this barrier. Without it, two configurations proposed in
    /// different terms from the same committed parent can both become committed, even when their
    /// quorums do not intersect. See [`UncommittedLeaderLog`] for a run that loses a committed
    /// membership this way.
    ///
    /// A valid lease does not imply the barrier. The lease reads the quorum acknowledgement clock,
    /// which the heartbeat worker advances even when a follower reports a log conflict, so the
    /// lease proves a quorum still sees this leader but not that a quorum stored the blank log.
    ///
    /// [`Raft::change_membership()`] needs the barrier too. Each of its proposals shares a voter
    /// set with the parent, but two proposals from one parent may share none: from the committed
    /// joint `[c0, c1]`, one leader may propose `[c0]` and a later leader `[c1]`.
    ///
    /// [`Raft::change_membership()`]: crate::ports::openraft::raft::Raft::change_membership
    fn ensure_leader_log_committed(
        state: &RaftState,
        leader: &Leader<LeaderQuorumSet>,
    ) -> (r: Result<(), UncommittedLeaderLog<CommittedLeaderIdOf>>)
        ensures r is Ok ==> (state.cc_lid() matches Some(y) && crate::ports::openraft::coupling::quorum::p_ge(Some(y), Some(leader.noop_log_id))),   // [O8-3d] the barrier passed: the cluster commit is at or above the leader's blank entry
    {
        proof { crate::ports::openraft::shims::verus_glue::lemma_total_order_log_id(); }   // [O8-3d] the comparison's specification
        let noop_log_id = leader.noop_log_id();
        let cluster_committed = state.cluster_committed();

        if match cluster_committed { Some(c) => *c >= *noop_log_id, None => false } {
            return Ok(());
        }

        Err(UncommittedLeaderLog {
            committed: cluster_committed.cloned(),
            leader_log_id: noop_log_id.clone(),
        })
    }

    /// Ensure this node is the leader and is not transferring leadership.
    ///
    /// Returns `Err(ForwardToLeader)` if:
    /// - This node is not the leader
    /// - The leader is transferring leadership to another node
    fn ensure_leader_handler(&mut self) -> (r: Result<(), ForwardToLeader>)   // [TO4] the check, not the handle
        requires self.engine.wf(), self.engine.state.has_room(),
        ensures self.engine == old(self).engine, r is Ok ==> (self.engine.leader matches Some(l) && (*l).transfer_to is None),
    {
        proof { reveal(Engine::wf); reveal(Engine::leader_wf); }
        self.engine.try_leader_handler()?;
        let leader = match self.engine.leader.as_ref() { Some(x) => x, None => { crate::ports::openraft::shims::verus_glue::unreachable!("There is no leader"); } };

        // If the leader is transferring leadership, forward requests to the new leader.
        if let Some(to) = leader.get_transfer_to() {
            let forward = self.engine.state.new_forward_to_leader(to.clone());
            return Err(forward.with_reason(ForwardReason::LeadershipTransfer));
        }

        Ok(())
    }

    /// Ensure this node has a valid leader lease and may accept new writes.
    fn ensure_writable_leader_handler(&mut self) -> (r: Result<(), ForwardToLeader>)   // [TO4] the check, not the handle
        requires self.engine.wf(), self.engine.state.has_room(),
        ensures self.engine == old(self).engine, r is Ok ==> (self.engine.leader matches Some(l) && (*l).transfer_to is None),
    {
        proof { reveal(Engine::wf); reveal(Engine::leader_wf); }
        self.ensure_leader_handler()?;
        let mut lh = LeaderHandler {
            config: &mut self.engine.config,
            leader: match self.engine.leader.as_mut() { Some(x) => &mut **x, None => { crate::ports::openraft::shims::verus_glue::unreachable!("There is no leader"); } },
            state: &mut self.engine.state,
            output: &mut self.engine.output,
        };

        if !LeaderHandler::is_lease_valid(&mut *lh.config, &mut *lh.leader, &mut *lh.state, &mut *lh.output) {
            return Err(ForwardToLeader::empty().with_reason(ForwardReason::LeaseExpired));
        }

        Ok(())
    }

    /// Write log entries to the cluster through raft protocol.
    ///
    /// I.e.: append the log entries to local store, forward them to a quorum(including the
    /// leader), waiting for them to be committed and applied.
    ///
    /// Returns the log IDs assigned to the entries, or `None` if the entries could not be
    /// written (e.g., this node is not the leader).
    ///
    /// The result of applying each entry to state machine is sent to its corresponding responder,
    /// if provided. The calling side may not receive a result if raft is shut down.
    ///
    /// The responder is either Responder type of [`RaftTypeConfig::Responder`]
    /// (application-defined) or [`ProgressResponder`] (general-purpose); the former is for
    /// application-defined entries like user data, the latter is for membership configuration
    /// changes.
    #[verifier::loop_isolation(false)]
    #[verifier::rlimit(60)]
    #[verifier::spinoff_prover]
    pub(crate) fn write_entries(   // [T13] `pub` on a `pub(crate)` type is `pub(crate)`; Verus rejects a `pub` fn whose contract names a `pub(crate)` spec
        &mut self,
        payloads: BatchOf<PayloadOf>,
        responders: BatchOf<Option<CoreResponder>>,
    ) -> (r: Option<LeaderLogIds<CommittedLeaderIdOf>>)
        requires self.engine.inv(), self.engine.state.has_room(), payloads.len() == responders.len(), match self.engine.leader { None => true, Some(l) => <Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&(*l).last_log_id) as int + payloads.len() as int <= u64::MAX as int },   // [K row] the batch fits below u64::MAX   // [K row] one responder per payload (the original's `debug_assert_eq`)
            crate::ports::openraft::coupling::member::batch_mem(payloads@) is Some ==> (*self.engine.state.membership_state.effective).log_id == (*self.engine.state.membership_state.committed).log_id,   // [O8-3d] a membership payload comes after `ensure_committed` (`change_membership`, `append_membership`)
            crate::ports::openraft::coupling::member::batch_mem(payloads@) matches Some(j) ==> crate::ports::openraft::coupling::member::refines_or_barrier(self.engine.state, <PayloadOf as crate::ports::openraft::entry::RaftPayload>::membership_spec(&payloads@[j])),   // [O8-3d] S9's proposal guard, F-O4's clause
            // [K row 17, 2026-12-05] a client batch holds at most one membership payload (the host builds client writes as
            // normal payloads; the two membership paths below pass one payload)
            forall|k1: int, k2: int| #![trigger payloads@[k1], payloads@[k2]] 0 <= k1 < k2 < payloads@.len() && payloads@[k1] is Membership ==> !(payloads@[k2] is Membership),
        ensures crate::protocol::ghost_log_io::recvd_same(old(self).engine.output.grecvd@@, self.engine.output.grecvd@@),   // [A24] nothing handed in
            crate::protocol::ghost_log_io::sent_same(old(self).engine.output.gsent@@, self.engine.output.gsent@@),   // [A24] IOMatch at the step: nothing handed out
            crate::ports::openraft::raft_state::RaftState::log_grows(&old(self).engine.state, &self.engine.state), self.engine.inv(),
            // [OCH-6] IOMatch of the application's requests at the step: the payloads handed in are on the request record, and an
            // accepted write grew the log by exactly their spec entries, in order, at the leader's term
            crate::protocol::ghost_log_io::crossed(old(self).engine.output.greq@@, self.engine.output.greq@@, payloads@),
            r is Some ==> crate::protocol::RaftOR::ghost_log::replay(self.engine.state.glog()).log == crate::protocol::RaftOR::ghost_log::replay(old(self).engine.state.glog()).log
                + crate::ports::openraft::coupling::leader::batch_entries(crate::protocol::RaftOR::ghost_log::replay(old(self).engine.state.glog()).current_term, old(self).engine.state.universe(), payloads@),
            // [OCH-5] IOMatch of the storage channel at the step: the append queued here holds, entry by entry, what the log now has
            r is Some ==> crate::ports::openraft::coupling::stream::stored_held(self.engine.state, self.engine.output.gstore@@, old(self).engine.output.gstore@@.len() as int),
    {
        let ghost e_rq = self.engine;   // [OCH-6]
        self.engine.output.take_requests(Ghost(payloads@));   // [port, OCH-6] the request wrapper: the write's payloads join the request record
        proof { Engine::lemma_inv_greq(e_rq, self.engine); }
        proof { reveal(Engine::wf); reveal(Engine::leader_wf); if self.engine.leader is Some { Engine::lemma_leader_append_ok(*self.engine.leader.unwrap(), self.engine.state); } }
        crate::ports::openraft::shims::verus_glue::debug_assert_eq!(
            payloads.len(),
            responders.len(),
            "payloads and responders must have same length"
        );

        crate::ports::openraft::shims::tracing::debug!("write {} entries", payloads.len());

        if let Err(forward_err) = self.ensure_writable_leader_handler() {
                let err = ClientWriteError::ForwardToLeader(forward_err);
                for resp_tx in responders.into_iter() {
                    if let Some(tx) = resp_tx {
                        crate::ports::openraft::shims::verus_glue::respond(tx, Err(err.clone()));
                    }
                }
                return None;
        }
        let ghost pre = self.engine;   // [O4]
        let ghost ps = payloads@;   // [O4]
        let mut lh = LeaderHandler {
            config: &mut self.engine.config,
            leader: match self.engine.leader.as_mut() { Some(x) => &mut **x, None => { crate::ports::openraft::shims::verus_glue::unreachable!("There is no leader"); } },
            state: &mut self.engine.state,
            output: &mut self.engine.output,
        };

        let entry_count = payloads.len() as u64;
        proof {   // [contract audit, B row 10] a membership payload: the effective membership lies below this leader's next id
            pre.lemma_inv_probe_ok();   // [contract audit, B row 15] `next_send`'s probe range
            if crate::ports::openraft::coupling::member::batch_mem(ps) is Some {
                reveal(Engine::wf); reveal(Engine::leader_wf); reveal(crate::ports::openraft::raft_state::RaftState::wf);
                crate::ports::openraft::coupling::member::lemma_eff_below_vote(pre.state);
            }
        }
        let log_ids = match LeaderHandler::leader_append_entries(&mut *lh.config, &mut *lh.leader, &mut *lh.state, &mut *lh.output, payloads) {   // [O4, T3] `?` written out: the early return carries a proof
            Some(x) => x,
            None => {
                proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); Engine::lemma_wire_ok_frame(pre, self.engine); crate::ports::openraft::coupling::segment::lemma_prefix_refl(pre.state.glog()); Engine::lemma_same_tl_grows(pre, self.engine); Engine::lemma_resp_ok_kept(pre, self.engine); }   // [O4] nothing appended: the view is unchanged
                return None;
            }
        };
        // [O4] (ghost) the batch: one LClientRequest per entry ([O8-3d] `LProposeConfChange` for its membership entry, if any)
        let ghost u = pre.state.universe();
        let ghost jm = crate::ports::openraft::coupling::member::batch_mem(ps);
        let ghost es = crate::ports::openraft::coupling::leader::batch_entries(crate::protocol::RaftOR::ghost_log::replay(pre.state.glog()).current_term, u, ps);
        let ghost em = crate::ports::openraft::coupling::member::eff_mem(self.engine.state);
        proof {
            reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf);
            assert(pre.alpha().role is Leader);
            pre.lemma_batch_ok(ps, em);
        }
        let ghost mid = self.engine;
        proof { Engine::lemma_log_ok_moved(pre, self.engine); }   // [O12-2]
        self.engine.state.record_batch(Ghost(es), Ghost(jm));
        let ghost st_b = self.engine.state;   // [O10-13]
        proof { crate::ports::openraft::coupling::rank::lemma_rank_bounds(self.engine.state.universe(), self.engine.config.id); }
        self.engine.state.ghost_send_all();   // [O4-3] the eager sends (coupling.md §2.7)
        proof { RaftState::lemma_moved_same(pre.state, mid.state); RaftState::lemma_moved_trans(pre.state, mid.state, st_b); RaftState::lemma_moved_trans(pre.state, st_b, self.engine.state); }   // [O10-13] the reply binding's transport
        proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(crate::ports::openraft::raft_state::RaftState::wf); crate::ports::openraft::coupling::leader::lemma_leader_io_append(pre.state, self.engine.state, pre.state.vote.data.leader_id); }   // [O4-4 (d)] the leader's io after the append
        proof {
            Engine::lemma_wf_ghost_only(&mid, &self.engine);
            if let Some(j) = jm {   // [O8-3d] the membership entry's index: the batch starts past the last log id (`log_ids_agree`)
                reveal(Engine::wf); reveal(Engine::leader_wf); reveal(crate::ports::openraft::raft_state::RaftState::wf);
                let x = pre.state.log_ids.last_spec().unwrap();
                assert(log_ids.first == x.index + 1);
                assert(log_ids.first == crate::protocol::RaftOR::ghost_log::replay(pre.state.glog()).log.len() + 1);
                assert(self.engine.state.eff_index() == crate::protocol::RaftOR::ghost_log::replay(pre.state.glog()).log.len() + j + 1);
                assert((*self.engine.state.membership_state.effective).log_id.unwrap().leader_id == pre.state.vote.data.leader_id);   // [contract audit] the leader's own id
            }
            pre.lemma_append_coupled(self.engine, es, jm);
        }
        proof {   // [OCH-5] the batch queued for the log store is the batch recorded
            reveal(Engine::wf); reveal(Engine::leader_wf); reveal(crate::ports::openraft::raft_state::RaftState::wf);
            let log0 = crate::protocol::RaftOR::ghost_log::replay(pre.state.glog()).log;
            let t = crate::protocol::RaftOR::ghost_log::replay(pre.state.glog()).current_term;
            assert(log_ids.first as int == log0.len() + 1);
            assert(crate::protocol::RaftOR::ghost_log::replay(self.engine.state.glog()).log == log0 + es);
            assert(crate::ports::openraft::coupling::rank::enc(u, log_ids.committed_leader_id.term, log_ids.committed_leader_id.node_id) == t);
            crate::ports::openraft::coupling::stream::lemma_stored_held(self.engine.state, log0, t, self.engine.output.gstore@@, pre.output.gstore@@.len() as int,
                log_ids.committed_leader_id, log_ids.first, ps);
        }

        // Record write batch size to external metrics recorder
        if let Some(r) = &self.metrics_recorder {
            r.record_write_batch(entry_count);
        }

        let mut log_id_it = log_ids.clone().into_iter();
        for resp_tx in responders.into_iter() {
            let log_id = match log_id_it.next() {
                Some(log_id) => log_id,
                None => break,
            };
            if let Some(tx) = resp_tx {
                let index = log_id.index();
                crate::ports::openraft::shims::tracing::debug!("write entries: push tx to responders, log_id: {}", log_id);
                self.client_responders.push(index, tx);
            }
        }

        Some(log_ids)
    }

    /// [O10-15] Lifted from `core/raft_core.rs` (`RaftCore::broadcast_heartbeat`, which the host runs for
    /// `Command::BroadcastHeartbeat`): the events it hands the host are the heartbeat workers' queue, and every one is
    /// IOMatch's (coupling.md §2.14). [T] `pub(crate)` (private upstream) so the host can call it.
    pub(crate) fn broadcast_heartbeat(&mut self, session_id: crate::ports::openraft::replication::replication_session_id::ReplicationSessionId, bypass_min_interval: bool)
        requires old(self).engine.inv(), old(self).id == old(self).engine.config.id,   // [O10-15] the core's id is its Engine's (the host builds them so)
        ensures crate::protocol::ghost_log_io::recvd_same(old(self).engine.output.grecvd@@, self.engine.output.grecvd@@),   // [A24] nothing handed in
            crate::ports::openraft::raft_state::RaftState::log_grows(&old(self).engine.state, &self.engine.state), self.engine.inv(),
            Engine::sent_step(old(self).engine, self.engine),   // [§8.6] IOMatch at the step against the log, in the library's form
            // [A24] the Engine is as it was but for its send record, which gained the heartbeats handed to the workers:
            // the components the events stand for, each a send the log holds (IOMatch at the step)
            self.engine == (Engine { output: crate::ports::openraft::engine::EngineOutput { gsent: self.engine.output.gsent, ..old(self).engine.output }, ..old(self).engine }),
            exists|evs: Seq<(u64, crate::ports::openraft::core::heartbeat::HeartbeatEvent)>| #![trigger crate::ports::openraft::coupling::heartbeat::hb_twires(old(self).engine, evs)]
                crate::protocol::ghost_log_io::sent_gains(old(self).engine.output.gsent@@, self.engine.output.gsent@@, crate::ports::openraft::coupling::heartbeat::hb_twires(old(self).engine, evs))
                && crate::ports::openraft::coupling::heartbeat::wires_sent(self.engine.state.glog(), crate::ports::openraft::coupling::heartbeat::hb_wires(old(self).engine, evs))
                && crate::ports::openraft::coupling::wire::closed(old(self).engine.state.universe(), old(self).engine.state.gc().my_id, crate::ports::openraft::coupling::heartbeat::hb_twires(old(self).engine, evs)),   // [A24, phase 2, step 3] with every payload reading of each request
    {
        proof { reveal(Engine::wf); reveal(Engine::leader_wf); }
        proof {   // [A24] nothing handed out is the empty batch (the early returns)
            let none = Seq::<(u64, crate::ports::openraft::core::heartbeat::HeartbeatEvent)>::empty();
            assert(crate::ports::openraft::coupling::heartbeat::hb_wires(self.engine, none) =~= Seq::<(int, crate::protocol::RaftOR::types::LRaftMessage)>::empty());
            assert(crate::ports::openraft::coupling::heartbeat::hb_twires(self.engine, none) =~= Seq::<crate::ports::openraft::coupling::wire::TIo>::empty());
            crate::ports::openraft::coupling::wire::lemma_closed_empty(self.engine.state.universe(), self.engine.state.gc().my_id);
            crate::protocol::ghost_log_io::lemma_crossed_none(self.engine.output.gsent@@, self.engine.output.gsent@@);
            Engine::lemma_sent_step_same(self.engine, self.engine);   // [§8.6]
        }
        // Lazy get the progress data for heartbeat. If the leader changes or replication
        // config changes, no need to send heartbeat.
        let Ok(()) = self.engine.try_leader_handler() else {   // [O10-15, TO4] the check, not the handle
            // No longer a leader
            return;
        };
        // [O10-15, T3] the leader is only read: a shared borrow, not the handler
        let leader = match self.engine.leader.as_ref() { Some(x) => &**x, None => { crate::ports::openraft::shims::verus_glue::unreachable!("checked above"); } };

        let committed_vote = leader.committed_vote.clone();
        let membership_log_id = self.engine.state.membership_state.effective().log_id();
        let current_session_id = crate::ports::openraft::replication::replication_session_id::ReplicationSessionId::new(committed_vote, membership_log_id.clone());

        if current_session_id != session_id {
            // Session changed, skip heartbeat
            return;
        }

        let cluster_committed = self.engine.state.cluster_committed().cloned();
        let now = crate::ports::openraft::shims::verus_glue::now();
        let min_interval = Duration::from_millis(self.config.heartbeat_min_interval());
        // [O10-15, T3] `leader.progress.iter().filter(..).filter(..).map(..)` written out as a loop collecting the events
        let ghost e = self.engine;
        let mut events: Vec<(u64, crate::ports::openraft::core::heartbeat::HeartbeatEvent)> = Vec::new();
        let n = leader.progress.entries.len();
        for idx in 0..n
            invariant
                self.engine == e, e.inv(), e.leader is Some, *leader == *e.leader.unwrap(),
                n == leader.progress.entries.len(),
                self.id == e.config.id,
                cluster_committed == e.state.cc_lid(),
                forall|k: int| #![trigger events@[k]] 0 <= k < events@.len() ==> crate::ports::openraft::coupling::heartbeat::hb_event_ok(e, events@[k].0, events@[k].1),
        {
            let progress_entry = &leader.progress.entries[idx];
            if progress_entry.id != self.id {   // [T3] the first filter
                if bypass_min_interval || leader.need_heartbeat(&progress_entry.id, now, min_interval) {   // [T3] the second
                    let ev = crate::ports::openraft::core::heartbeat::HeartbeatEvent {
                        time: now,
                        matching: progress_entry.matching.clone(),
                        cluster_committed: cluster_committed.clone(),
                    };
                    let ghost k = events@.len() as int;
                    events.push((progress_entry.id.clone(), ev));
                    proof {
                        assert(events@[k].0 == leader.progress.entries@[idx as int].id);
                        assert(crate::ports::openraft::coupling::heartbeat::hb_event_ok(e, events@[k].0, events@[k].1));
                    }
                }
            }
        }
        proof {
            // the commit: at the leader's own vote, `lead_cc_e`; else [O10-15, boundary row 59] a leader's cluster commit
            // lies within its local commit (it holds every committed entry, Raft's election restriction, and the carrier
            // recomputed the local commit after every append it accepted as a follower; a leader commits entries of its
            // own term only)
            if crate::ports::openraft::coupling::heartbeat::hb_commit_own(e) {
                crate::ports::openraft::coupling::heartbeat::lemma_hb_commit_own(e);
            } else {
                crate::ports::openraft::shims::verus_glue::boundary_row(59, crate::ports::openraft::coupling::heartbeat::hb_commit_le(e));
            }
            assert forall|i: int| #![trigger events@[i]] 0 <= i < events@.len() && e.state.universe().contains(events@[i].0)
                implies crate::ports::openraft::coupling::heartbeat::hb_sent(e, events@[i].0, events@[i].1) by {
                crate::ports::openraft::coupling::heartbeat::lemma_hb_sent(e, events@[i].0, events@[i].1);
            }
        }
        proof { crate::ports::openraft::coupling::heartbeat::lemma_hb_wires_sent(e, events@); crate::ports::openraft::coupling::heartbeat::lemma_hb_twires(e, events@); }
        let ghost evs = events@;   // [A24] the batch handed to the workers: the witness of the step's statement
        self.hand_heartbeats(events, Ghost(e));
        proof { Engine::lemma_inv_gsent(e, self.engine); crate::ports::openraft::coupling::heartbeat::lemma_hb_sent_step(e, self.engine, evs); }   // [§8.6]
    }

    /// [A24] The send wrapper for the heartbeats: `events` go to the workers, and what they stand for joins the send
    /// record. The equation names the batch handed over (a step-level "some batch" would admit the empty one).
    fn hand_heartbeats(&mut self, events: Vec<(u64, crate::ports::openraft::core::heartbeat::HeartbeatEvent)>, Ghost(e): Ghost<Engine>)
        requires crate::ports::openraft::coupling::heartbeat::hb_events_sent(e, events@),
        ensures self.engine == (Engine { output: crate::ports::openraft::engine::EngineOutput { gsent: self.engine.output.gsent, ..old(self).engine.output }, ..old(self).engine }),
            crate::protocol::ghost_log_io::sent_gains(old(self).engine.output.gsent@@, self.engine.output.gsent@@, crate::ports::openraft::coupling::heartbeat::hb_twires(e, events@)),   // [A24] the wrapper's contract
    {
        proof { self.engine.output.gsent.borrow_mut().cross(crate::ports::openraft::coupling::heartbeat::hb_twires(e, events@)); }   // [A24]
        self.heartbeat_handle.broadcast(events, Ghost(e));
    }

    /// Send a heartbeat message to every follower/learners.
    pub(crate) fn send_heartbeat(&mut self, emitter: &str) -> bool
        requires self.engine.inv(), self.engine.state.has_room(),   // [O3 contract]
        ensures crate::protocol::ghost_log_io::recvd_same(old(self).engine.output.grecvd@@, self.engine.output.grecvd@@),   // [A24] nothing handed in
            crate::protocol::ghost_log_io::sent_same(old(self).engine.output.gsent@@, self.engine.output.gsent@@),   // [A24] IOMatch at the step: nothing handed out
            crate::ports::openraft::raft_state::RaftState::log_grows(&old(self).engine.state, &self.engine.state), self.engine.inv(),   // [O4-7] the carrier keeps the invariant
    {
        proof { reveal(Engine::wf); reveal(Engine::leader_wf); }
        crate::ports::openraft::shims::tracing::debug!("send heartbeat, now: {}", crate::ports::openraft::shims::verus_glue::now().display());

        let ghost pre = self.engine;   // [O4-7]
        if self.engine.try_leader_handler().is_err() {
            crate::ports::openraft::shims::tracing::debug!(
                "{} failed to send heartbeat, not a Leader: now: {}",
                emitter,
                crate::ports::openraft::shims::verus_glue::now().display()
            );
            return false;
        }
        // [O4-7, T3] the transfer check reads the leader before the handler borrow (Verus loses the Engine's fields
        // when a struct of `&mut` borrows ends without a call)
        if (match self.engine.leader.as_ref() { Some(l) => l.get_transfer_to().is_some(), None => false }) {
            crate::ports::openraft::shims::tracing::debug!(
                "{} is transferring leadership, skip sending heartbeat: now: {}",
                emitter,
                crate::ports::openraft::shims::verus_glue::now().display()
            );
            return false;
        }
        let mut lh = LeaderHandler {
            config: &mut self.engine.config,
            leader: match self.engine.leader.as_mut() { Some(x) => &mut **x, None => { crate::ports::openraft::shims::verus_glue::unreachable!("There is no leader"); } },
            state: &mut self.engine.state,
            output: &mut self.engine.output,
        };

        if !LeaderHandler::send_heartbeat(&mut *lh.config, &mut *lh.leader, &mut *lh.state, &mut *lh.output, false) {
            proof { Engine::lemma_inv_out(pre, self.engine); }   // [O4-7] heartbeats are recorded eagerly (§2.7)
            return false;
        }
        proof { Engine::lemma_inv_out(pre, self.engine); }   // [O4-7]

        // Record heartbeat to external metrics recorder
        if let Some(r) = &self.metrics_recorder {
            r.increment_heartbeat();
        }

        crate::ports::openraft::shims::tracing::debug!("{} triggered sending heartbeat", emitter);
        true
    }

    fn process_pending_reads(&mut self)
        requires self.engine.inv(), self.engine.state.has_room(),
        ensures crate::protocol::ghost_log_io::recvd_same(old(self).engine.output.grecvd@@, self.engine.output.grecvd@@),   // [A24] nothing handed in
            crate::protocol::ghost_log_io::sent_same(old(self).engine.output.gsent@@, self.engine.output.gsent@@),   // [A24] IOMatch at the step: nothing handed out
            crate::ports::openraft::raft_state::RaftState::log_grows(&old(self).engine.state, &self.engine.state), self.engine.inv(),   // [O4-7] the carrier keeps the invariant
    {
        proof { reveal(Engine::wf); reveal(Engine::leader_wf); }
        let now = crate::ports::openraft::shims::verus_glue::now();
        let applied = self.engine.state.io_applied().cloned();

        let lh_res = self.engine.try_leader_handler();
        match lh_res {
            Ok(()) => {
                // [O4-7, T3] the leader is only read: a shared borrow, not the handler (Verus loses the Engine's fields when a
                // struct of `&mut` borrows ends without a call)
                let lh_leader = match self.engine.leader.as_ref() { Some(x) => &**x, None => { crate::ports::openraft::shims::verus_glue::unreachable!("There is no leader"); } };
                // Quorum satisfaction takes precedence over a delayed timeout wake-up.
                let quorum_acked_at = lh_leader.last_quorum_acked_time();
                let ghost qa = quorum_acked_at;   // [O4-7]
                if let Some(quorum_acked_at) = quorum_acked_at {
                    self.pending_reads.drain_satisfied(quorum_acked_at, applied);
                }

                let leader = lh_leader;   // [O4-7, T3]
                let make_error = |min_quorum_acked_at: InstantOf| {
                    let quorum_not_enough = leader.clock_quorum_not_enough(min_quorum_acked_at);
                    LinearizableReadError::QuorumNotEnough(quorum_not_enough)
                };

                self.pending_reads.drain_expired(now, make_error);
                // [O4-7, K row 50] `drain_satisfied` answered exactly the queued reads keyed before the clock's quorum value: LReadAnswer up to the last of them
                let ghost rs = crate::protocol::RaftOR::ghost_log::replay(self.engine.state.glog()).pending_reads;
                let ghost k = match qa { Some(qv) => crate::ports::openraft::coupling::read::last_below(rs, self.engine.state.gs.rkeys_g@, qv, rs.len() as int), None => -1int };
                proof { if let Some(qv) = qa { crate::ports::openraft::coupling::read::lemma_last_below(rs, self.engine.state.gs.rkeys_g@, qv, rs.len() as int); if k >= 0 { self.engine.lemma_clock_quorum(qv, k); } } }
                self.engine.ghost_read_answer(Ghost(k));
            }
            Err(forward) => {
                let err = LinearizableReadError::ForwardToLeader(forward);
                self.pending_reads.drain_all_with_error(err);
            }
        }

        self.reschedule_pending_read_check();
    }

    pub(super) fn fail_pending_reads(&mut self)   // [OCH-8] visibility only: `Node` forwards to it
        requires self.engine.inv(), self.engine.state.has_room(),
        ensures crate::protocol::ghost_log_io::recvd_same(old(self).engine.output.grecvd@@, self.engine.output.grecvd@@),   // [A24] nothing handed in
            crate::protocol::ghost_log_io::sent_same(old(self).engine.output.gsent@@, self.engine.output.gsent@@),   // [A24] IOMatch at the step: nothing handed out
            crate::ports::openraft::raft_state::RaftState::log_grows(&old(self).engine.state, &self.engine.state), self.engine.inv(),   // [O4-7] the carrier keeps the invariant
    {
        proof { reveal(Engine::wf); reveal(Engine::leader_wf); }
        let forward = self.engine.state.forward_to_leader();
        let err = LinearizableReadError::ForwardToLeader(forward);
        self.pending_reads.drain_all_with_error(err);
        self.reschedule_pending_read_check();
    }

    fn reschedule_pending_read_check(&self) {
        let deadline = self.pending_reads.earliest_deadline();
        self.pending_read_deadline_notifier.set_deadline(deadline);
    }

    /// [A20-7] The growth of the request's steps from its links: the Engine's step (the components), the commit's
    /// update (no ghost change), the learned commit, the echo.
    pub(crate) proof fn lemma_ae_request_grows(p0: Engine, e_a: Engine, e_b: Engine, e_c: Engine, e_d: Engine, pre_c: Engine, rq: AppendEntriesRequest, x: int)
        requires
            crate::ports::openraft::raft_state::RaftState::log_grows_in(&p0.state, &e_a.state, crate::ports::openraft::coupling::follow::ae_reads(crate::ports::openraft::coupling::rank::rank(p0.state.universe(), rq.vote.leader_id.node_id), p0.state.universe(), rq.vote, LogSegment { prev_log_id: rq.prev_log_id, entries: rq.entries })),
            e_b.state.gs == e_a.state.gs,
            crate::ports::openraft::raft_state::RaftState::log_grows_in(&e_b.state, &e_c.state, set![crate::ports::openraft::coupling::fcommit::learn_recv(pre_c, e_b)]),
            crate::ports::openraft::coupling::fcommit::learn_recv(pre_c, e_b) == crate::ports::openraft::coupling::fcommit::learn_recv(p0, e_d),
            crate::ports::openraft::raft_state::RaftState::log_grows_in(&e_c.state, &e_d.state, set![(crate::ports::openraft::coupling::rank::rank(p0.state.universe(), rq.vote.leader_id.node_id), crate::ports::openraft::coupling::read::echo_msg(p0.state.universe(), rq.vote, x))]),
        ensures
            crate::ports::openraft::raft_state::RaftState::log_grows_in(&p0.state, &e_d.state, Self::ae_request_reads(p0, e_d, rq, x)),
    {
        let u = p0.state.universe();
        let src = crate::ports::openraft::coupling::rank::rank(u, rq.vote.leader_id.node_id);
        let a = crate::ports::openraft::coupling::follow::ae_reads(src, u, rq.vote, LogSegment { prev_log_id: rq.prev_log_id, entries: rq.entries });
        let xs = Self::ae_request_reads(p0, e_d, rq, x);
        crate::ports::openraft::coupling::grows::lemma_log_grows_refl(e_a.state);
        assert(crate::ports::openraft::raft_state::RaftState::log_grows(&e_a.state, &e_b.state));
        crate::ports::openraft::coupling::grows::lemma_log_grows_in_widen(p0.state, e_a.state, a, xs);
        crate::ports::openraft::coupling::grows::lemma_log_grows_is_in(e_a.state, e_b.state, xs);
        crate::ports::openraft::coupling::grows::lemma_log_grows_in_trans(p0.state, e_a.state, e_b.state, xs);
        crate::ports::openraft::coupling::grows::lemma_log_grows_in_widen(e_b.state, e_c.state, set![crate::ports::openraft::coupling::fcommit::learn_recv(pre_c, e_b)], xs);
        crate::ports::openraft::coupling::grows::lemma_log_grows_in_trans(p0.state, e_b.state, e_c.state, xs);
        crate::ports::openraft::coupling::grows::lemma_log_grows_in_widen(e_c.state, e_d.state, set![(src, crate::ports::openraft::coupling::read::echo_msg(u, rq.vote, x))], xs);
        crate::ports::openraft::coupling::grows::lemma_log_grows_in_trans(p0.state, e_c.state, e_d.state, xs);
    }

    /// [A20-7] What the steps of an AppendEntries request read: its components, the commit share of its leader at
    /// this node's new commit (`learn_recv`: the request carries the leader's commit, the node adopts what its log
    /// holds of it), and the echo of its read context `x`.
    pub(crate) open spec fn ae_request_reads(e0: Engine, e2: Engine, req: AppendEntriesRequest, x: int) -> Set<(int, crate::protocol::RaftOR::types::LRaftMessage)> {
        let u = e0.state.universe();
        let src = crate::ports::openraft::coupling::rank::rank(u, req.vote.leader_id.node_id);
        crate::ports::openraft::coupling::follow::ae_reads(src, u, req.vote, LogSegment { prev_log_id: req.prev_log_id, entries: req.entries })
            .insert(crate::ports::openraft::coupling::fcommit::learn_recv(e0, e2))
            .insert((src, crate::ports::openraft::coupling::read::echo_msg(u, req.vote, x)))
    }

    /// [A24, phase 2] The receive half of an AppendEntries request at the carrier: the Engine's step recorded the
    /// request's components, the commit step the share it learned (when the commit moved), the echo the probe it
    /// carried (when it echoes); the update between them was handed nothing.
    #[verifier::spinoff_prover]
    pub(crate) proof fn lemma_ae_request_recv(p0: Engine, e_a: Engine, pre_c: Engine, e_b: Engine, e_c: Engine, e_f: Engine, rq: AppendEntriesRequest, x: int)
        requires
            Engine::recv_step(p0, e_a),
            crate::protocol::ghost_log_io::recvd_gains(p0.output.grecvd@@, e_a.output.grecvd@@, crate::ports::openraft::coupling::recv::ae_trx(p0.state.universe(), rq.vote, crate::ports::openraft::raft::message::LogSegment { prev_log_id: rq.prev_log_id, entries: rq.entries })),
            e_a.state.universe() == p0.state.universe(), e_b.state.universe() == p0.state.universe(), e_c.state.universe() == p0.state.universe(),
            p0.state.glog().is_prefix_of(e_a.state.glog()),
            crate::ports::openraft::raft_state::RaftState::log_grows(&e_a.state, &e_b.state),
            e_b.output.grecvd == e_a.output.grecvd,
            Engine::recv_step(e_b, e_c),
            crate::protocol::ghost_log_io::recvd_gains(e_b.output.grecvd@@, e_c.output.grecvd@@, crate::ports::openraft::coupling::recv::learn_trx(pre_c, e_b)),
            e_b.state.glog().is_prefix_of(e_c.state.glog()),
            Engine::recv_step(e_c, e_f),
            crate::protocol::ghost_log_io::recvd_gains(e_c.output.grecvd@@, e_f.output.grecvd@@, crate::ports::openraft::coupling::recv::echo_trx(e_c, rq.vote, x)),
            e_c.state.glog().is_prefix_of(e_f.state.glog()),
            pre_c.state.commit_view() == p0.state.commit_view(),
            e_f.state.commit_view() == e_b.state.commit_view(),
            crate::ports::openraft::coupling::fcommit::learn_recv(p0, e_f) == crate::ports::openraft::coupling::fcommit::learn_recv(pre_c, e_b),
            crate::ports::openraft::coupling::recv::echoes(e_f, rq.vote, x) == crate::ports::openraft::coupling::recv::echoes(e_c, rq.vote, x),
            e_f.state.universe() == e_c.state.universe(),
        ensures
            Engine::recv_step(p0, e_f),
            crate::protocol::ghost_log_io::recvd_gains(p0.output.grecvd@@, e_f.output.grecvd@@, crate::ports::openraft::coupling::recv::ae_request_trx(p0, e_f, rq, x)),
    {
        let seg = crate::ports::openraft::raft::message::LogSegment { prev_log_id: rq.prev_log_id, entries: rq.entries };
        let ae = crate::ports::openraft::coupling::recv::ae_trx(p0.state.universe(), rq.vote, seg);
        let l1 = crate::ports::openraft::coupling::recv::learn_trx(pre_c, e_b);
        let l2 = crate::ports::openraft::coupling::recv::echo_trx(e_c, rq.vote, x);
        crate::ports::openraft::coupling::recv::lemma_recv_step_same(e_a, e_b);
        crate::ports::openraft::coupling::recv::lemma_recv_step_trans(p0, e_a, e_b);
        crate::ports::openraft::coupling::recv::lemma_recv_step_trans(p0, e_b, e_c);
        crate::ports::openraft::coupling::recv::lemma_recv_step_trans(p0, e_c, e_f);
        crate::protocol::ghost_log_io::lemma_crossed_then(p0.output.grecvd@@, e_b.output.grecvd@@, e_c.output.grecvd@@, ae, l1);
        crate::protocol::ghost_log_io::lemma_crossed_then(p0.output.grecvd@@, e_c.output.grecvd@@, e_f.output.grecvd@@, ae + l1, l2);
        assert(crate::ports::openraft::coupling::recv::learn_rx(p0, e_f) == crate::ports::openraft::coupling::recv::learn_rx(pre_c, e_b));
        assert(crate::ports::openraft::coupling::recv::echo_rx(e_f, rq.vote, x) == crate::ports::openraft::coupling::recv::echo_rx(e_c, rq.vote, x));
        assert(crate::ports::openraft::coupling::recv::ae_request_trx(p0, e_f, rq, x) =~= (ae + l1) + l2);
    }

    #[verifier::rlimit(200)]   // [A20-7] the growth now states the view too
    pub(super) fn handle_append_entries_request(&mut self, req: AppendEntriesRequest, tx: AppendEntriesTx, Ghost(x): Ghost<int>)   // [O4-7] the request's read context (ghost, from the host: K row 36)
        requires self.engine.inv(), self.engine.state.has_room(), Engine::append_request_ok(self.engine.state, LogSegment { prev_log_id: req.prev_log_id, entries: req.entries }), req.vote.committed, crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&req.vote.leader_id) != self.engine.config.id,   // [K row] an AppendEntries request carries the leader's committed vote, never this node's own
            self.engine.ae_req_ok(req.vote, LogSegment { prev_log_id: req.prev_log_id, entries: req.entries }),   // [O4-4, K row 36] a well-formed request (coupling.md §10)
        ensures crate::protocol::ghost_log_io::recvd_gains(old(self).engine.output.grecvd@@, self.engine.output.grecvd@@, crate::ports::openraft::coupling::recv::ae_request_trx(old(self).engine, self.engine, req, x)), Engine::recv_step(old(self).engine, self.engine),   // [A24, phase 2] IOMatch's receive half: the request's components, the share it taught, the probe it carried
            Engine::sent_step(old(self).engine, self.engine),   // [A24] IOMatch at the step: the Engine's reply, then the read acknowledgement
            crate::ports::openraft::raft_state::RaftState::log_grows_in(&old(self).engine.state, &self.engine.state, Self::ae_request_reads(old(self).engine, self.engine, req, x)), self.engine.inv(),   // [O4-7] the carrier keeps the invariant; [A20-7] the receipts read the request
            exists|sr: crate::ports::openraft::raft::stream_append::StreamAppendResult| #[trigger] crate::ports::openraft::coupling::sends::sent_from(self.engine.state.glog(), old(self).engine.state.glog().len() as int, crate::ports::openraft::coupling::rank::rank(old(self).engine.state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::view::ae_reply_view(old(self).engine.state.universe(), old(self).engine.state.gc().my_id, req.vote, sr)),   // [A20-7] the queued reply is recorded, to the request's leader
    {
        proof { reveal(Engine::wf); reveal(Engine::leader_wf); }
        crate::ports::openraft::shims::tracing::debug!("{}: req: {}", func_name!(), req);

        let ghost p0 = self.engine;   // [A20-7]
        let ghost rq = req;   // [A20-7]
        let segment = LogSegment::new(req.prev_log_id, req.entries);
        self.engine.handle_append_entries(&req.vote, segment, tx);
        let ghost e_a = self.engine;   // [A20-7]

        // Record append entries to external metrics recorder
        if let Some(r) = &self.metrics_recorder {
            r.increment_append();
        }

        let ghost pre_c = self.engine;   // [O4-4 (d)]
        proof { crate::ports::openraft::shims::verus_glue::boundary_row(39, self.engine.commit_row_ok(req.vote, req.leader_commit)); }   // [O4-4 (d), B row 39] the request's commit lies in one log with the accepted id; so does a leader's cluster commit
        let committed = LogIOId::new(req.vote.to_committed(), req.leader_commit);
        proof {   // [contract audit, B row 21, proved] a new local commit is this log's, at or above the commit: it obeys the commit rule
            assert(Engine::learn_pre(pre_c, req.vote, req.leader_commit));
            Engine::lemma_learn_lc(pre_c, req.vote, req.leader_commit);
            let lc = crate::ports::openraft::coupling::fcommit::local_commit_spec(crate::ports::openraft::coupling::fcommit::cc_after(pre_c.state.io_state.cluster_committed.value, committed), pre_c.state.io_state.log_progress.accepted);
            if crate::ports::openraft::coupling::quorum::p_gt(lc, pre_c.state.io_state.apply_progress.accepted) {
                assert(pre_c.state.log_ids.wf()) by { reveal(Engine::wf); reveal(crate::ports::openraft::raft_state::RaftState::wf); }
                crate::ports::openraft::coupling::fcommit::lemma_commit_ok_here(pre_c.state, lc.unwrap());
            }
        }
        self.engine.state.update_committed(committed);
        let ghost e_b = self.engine;   // [A20-7]
        self.engine.ghost_learn_commit(Ghost(pre_c), Ghost(req.vote), Ghost(req.leader_commit));   // [O4-4 (d)] LLearnCommit when the commit moves (coupling.md §2.9)
        let ghost e_c = self.engine;   // [A20-7]
        self.engine.ghost_ae_echo(Ghost(req.vote), Ghost(x));   // [O4-7] the echo of the request's read context (coupling.md §2.11)
        proof {   // [A20-7] the growth, link by link (`lemma_ae_request_grows`)
            let u = p0.state.universe();
            assert(e_b.state.gs == e_a.state.gs);
            assert(e_a.state.universe() == u);
            assert(pre_c.state.gs.universe == e_a.state.gs.universe);
            assert(e_b.state.gs.universe == e_a.state.gs.universe);
            assert(e_c.state.gs.universe == e_b.state.gs.universe);
            assert(pre_c.state.universe() == u && e_c.state.universe() == u);
            assert(e_b.state.io_state == self.engine.state.io_state);
            assert(crate::ports::openraft::coupling::fcommit::learn_recv(pre_c, e_b) == crate::ports::openraft::coupling::fcommit::learn_recv(p0, self.engine));
            Self::lemma_ae_request_grows(p0, e_a, e_b, e_c, self.engine, pre_c, rq, x);
            // [A20-7] the reply's record, carried through the later links
            let n = choose|n: int| #![trigger e_a.output.commands@[n]] 0 <= n < e_a.output.commands@.len()
                && (e_a.output.commands@[n] matches crate::ports::openraft::engine::Command::Respond { resp: crate::ports::openraft::engine::Respond::AppendEntries(vs), when }
                    && crate::ports::openraft::coupling::sends::sent_from(e_a.state.glog(), p0.state.glog().len() as int, crate::ports::openraft::coupling::rank::rank(u, rq.vote.leader_id.node_id), crate::ports::openraft::coupling::view::ae_reply_view(e_a.state.universe(), e_a.state.gc().my_id, rq.vote, vs.value)));
            let sr = e_a.output.commands@[n]->Respond_resp->AppendEntries_0.value;
            let m = crate::ports::openraft::coupling::view::ae_reply_view(u, p0.state.gc().my_id, rq.vote, sr);
            assert(crate::ports::openraft::raft_state::RaftState::log_grows_in(&e_a.state, &self.engine.state, Self::ae_request_reads(p0, self.engine, rq, x))) by {
                crate::ports::openraft::coupling::grows::lemma_log_grows_refl(e_a.state);
                let xs = Self::ae_request_reads(p0, self.engine, rq, x);
                crate::ports::openraft::coupling::grows::lemma_log_grows_is_in(e_a.state, e_b.state, xs);
                crate::ports::openraft::coupling::grows::lemma_log_grows_in_widen(e_b.state, e_c.state, set![crate::ports::openraft::coupling::fcommit::learn_recv(pre_c, e_b)], xs);
                crate::ports::openraft::coupling::grows::lemma_log_grows_in_trans(e_a.state, e_b.state, e_c.state, xs);
                crate::ports::openraft::coupling::grows::lemma_log_grows_in_widen(e_c.state, self.engine.state, set![(crate::ports::openraft::coupling::rank::rank(u, rq.vote.leader_id.node_id), crate::ports::openraft::coupling::read::echo_msg(u, rq.vote, x))], xs);
                crate::ports::openraft::coupling::grows::lemma_log_grows_in_trans(e_a.state, e_c.state, self.engine.state, xs);
            }
            crate::ports::openraft::coupling::sends::lemma_sent_from_grows(e_a.state.glog(), p0.state.glog().len() as int, self.engine.state.glog(), p0.state.glog().len() as int, crate::ports::openraft::coupling::rank::rank(u, rq.vote.leader_id.node_id), m);
        }
        proof {   // [A24] what the request's steps handed out: the Engine's reply, nothing at the commit, the acknowledgement
            assert(e_c.output.gsent == e_a.output.gsent);
            Engine::lemma_sent_step_same(e_a, e_c);
            assert(e_a.state.glog().is_prefix_of(e_c.state.glog()));
            Engine::lemma_sent_step_trans(p0, e_a, e_c);
            crate::ports::openraft::coupling::wire::lemma_proj_tg(crate::ports::openraft::coupling::read::echo_out(e_c, rq.vote, x), crate::ports::openraft::coupling::wire::PMsg::Other);
            Engine::lemma_sent_step_of(e_c, self.engine, crate::ports::openraft::coupling::wire::tg(crate::ports::openraft::coupling::read::echo_out(e_c, rq.vote, x), crate::ports::openraft::coupling::wire::PMsg::Other));
            Engine::lemma_sent_step_trans(p0, e_c, self.engine);
        }
        proof { Self::lemma_ae_request_recv(p0, e_a, pre_c, e_b, e_c, self.engine, rq, x); }   // [A24, phase 2] the receipts: the Engine's step, then the share when the commit moved (`ghost_learn_commit`), then the probe when echoed (`ghost_ae_echo`)
    }

    /// [A20-7] What a notification is read as: a vote or pre-vote response as its view, a stream's refusal as the
    /// failed `AppendResponse` at the higher vote, a stream's match as the follower's acknowledgement, a heartbeat's
    /// progress as the acknowledgement of the newest read it covers; the others (the tick, the local io, the state
    /// machine, the read deadline, a storage error) carry no message.
    /// [A24, phase 2] What a notification stands for, as the receive record holds it: a vote response or a Pre-Vote
    /// reply, its view (recorded by the Engine's handler it is passed to, or here when it is dropped); a stream's
    /// refusal, the failed `AppendResponse` at the higher vote; a stream's progress or a heartbeat's, the
    /// acknowledgement the leader read (these two are produced by host code, the stream's response handling and the
    /// heartbeat worker: what the follower's reply was is the host's row, K rows 34 and 49); the others, nothing.
    pub(crate) open spec fn notify_rx(e0: Engine, e2: Engine, notify: Notification) -> Seq<crate::ports::openraft::coupling::wire::TIo> {
        let u = e0.state.universe();
        match notify {
            Notification::VoteResponse { target, resp, .. } => crate::ports::openraft::coupling::recv::vote_resp_trx(u, target, resp),
            Notification::PreVoteResponse { target, resp, .. } => crate::ports::openraft::coupling::recv::prevote_resp_trx(u, target, resp),
            Notification::HigherVote { target, higher, .. } => crate::ports::openraft::coupling::wire::tg(seq![(crate::ports::openraft::coupling::rank::rank(u, target), crate::ports::openraft::coupling::vote::higher_msg(u, target, higher))], crate::ports::openraft::coupling::wire::PMsg::Ann(44)),   // [step 3] the host's refusal (K row 44)
            Notification::ReplicationProgress { .. } => crate::ports::openraft::coupling::wire::tg(crate::ports::openraft_exec_bridge::new_recvs(e2.state.glog(), e0.state.glog().len() as int), crate::ports::openraft::coupling::wire::PMsg::Ann(34)),   // [step 3] K row 34
            Notification::HeartbeatProgress { .. } => crate::ports::openraft::coupling::wire::tg(crate::ports::openraft_exec_bridge::new_recvs(e2.state.glog(), e0.state.glog().len() as int), crate::ports::openraft::coupling::wire::PMsg::Ann(49)),   // [step 3] K row 49
            _ => Seq::empty(),
        }
    }

    pub(crate) open spec fn notify_reads(e0: Engine, notify: Notification) -> Set<(int, crate::protocol::RaftOR::types::LRaftMessage)> {
        let u = e0.state.universe();
        match notify {
            Notification::VoteResponse { target, resp, .. } => crate::ports::openraft::coupling::vote::vote_resp_reads(u, target, resp),
            Notification::PreVoteResponse { target, resp, .. } => set![(crate::ports::openraft::coupling::rank::rank(u, target), crate::ports::openraft::coupling::view::prevote_resp_view(u, resp))],
            Notification::HigherVote { target, higher, .. } => set![(crate::ports::openraft::coupling::rank::rank(u, target), crate::ports::openraft::coupling::vote::higher_msg(u, target, higher))],
            Notification::ReplicationProgress { progress, .. } => crate::ports::openraft::coupling::commit::progress_reads(e0.state, progress.target, progress.result),
            Notification::HeartbeatProgress { target, sending_time, .. } => set![crate::ports::openraft::coupling::read::ack_recv(e0, target, sending_time)],
            _ => Set::empty(),
        }
    }

    pub(crate) fn handle_notification(&mut self, notify: Notification) -> Result<(), Fatal>
        requires self.engine.inv(), self.engine.state.has_room(), self.engine.state.vote.data.leader_id.term < u64::MAX,   // [K row] the term does not saturate
            self.id == self.engine.config.id,   // [contract audit, B row 23] the core's id is its Engine's (`Node::new` builds them so)
            self.engine.config.no_reversion(),   // [contract audit, K8] the host's configuration keeps log reversion off (`EngineConfig::no_reversion`)
        ensures crate::protocol::ghost_log_io::recvd_gains(old(self).engine.output.grecvd@@, self.engine.output.grecvd@@, Self::notify_rx(old(self).engine, self.engine, notify)), Engine::recv_step(old(self).engine, self.engine),   // [A24, phase 2] IOMatch's receive half
            Engine::sent_step(old(self).engine, self.engine),   // [A24] IOMatch at the step: what it handed out, if anything
            crate::ports::openraft::raft_state::RaftState::log_grows_in(&old(self).engine.state, &self.engine.state, Self::notify_reads(old(self).engine, notify)), self.engine.inv(),   // [O4-7] the carrier keeps the invariant; [A20-7] the receipts read the notification
    {
        proof { broadcast use Engine::lemma_sent_step_same, crate::ports::openraft::coupling::recv::lemma_recv_step_same, crate::ports::openraft::coupling::recv::lemma_gains_none; }   // [A24]
        proof { reveal(Engine::wf); reveal(Engine::leader_wf); }
        let ghost e0 = self.engine;   // [A20-7]
        proof { crate::ports::openraft::coupling::grows::lemma_log_grows_refl(e0.state); }   // [A20-7] nothing recorded yet
        crate::ports::openraft::shims::tracing::debug!("RAFT_event id={:<2} notify: {}", self.id, notify);

        self.runtime_stats.record_notification(notify.name());

        match notify {
            Notification::VoteResponse {
                target,
                resp,
                candidate_vote,
            } => {
                let now = crate::ports::openraft::shims::verus_glue::now();

                crate::ports::openraft::shims::tracing::info!(
                    "received Notification::VoteResponse: {}, now: {}, resp: {}",
                    func_name!(),
                    now.display(),
                    resp
                );

                #[allow(clippy::collapsible_if)]
                if self.engine.candidate.is_some() {
                    let my_vote = match self.engine.candidate_ref() { Some(x) => Some(x.vote_ref()), None => None };
                    if Self::does_vote_match("Candidate", &candidate_vote, my_vote, "VoteResponse") {
                        proof { crate::ports::openraft::shims::verus_glue::boundary_row(32, self.engine.vote_resp_ok(target, resp)); }   // [O4, K row 32] the host hands in a well-formed vote response
                        self.engine.handle_vote_resp(target, resp);
                    } else { proof { let ghost e_x = self.engine; self.engine.output.grecvd.borrow_mut().cross(crate::ports::openraft::coupling::recv::vote_resp_trx(self.engine.state.universe(), target, resp)); Engine::lemma_inv_grecvd(e_x, self.engine); crate::ports::openraft::coupling::recv::lemma_vote_resp_trx_ok(e_x.state.universe(), target, resp); crate::ports::openraft::coupling::recv::lemma_recv_step_of(e_x, self.engine, crate::ports::openraft::coupling::recv::vote_resp_trx(e_x.state.universe(), target, resp)); } }   // [port, A24] the receive wrapper: a response the Engine is not handed is recorded here
                } else { proof { let ghost e_x = self.engine; self.engine.output.grecvd.borrow_mut().cross(crate::ports::openraft::coupling::recv::vote_resp_trx(self.engine.state.universe(), target, resp)); Engine::lemma_inv_grecvd(e_x, self.engine); crate::ports::openraft::coupling::recv::lemma_vote_resp_trx_ok(e_x.state.universe(), target, resp); crate::ports::openraft::coupling::recv::lemma_recv_step_of(e_x, self.engine, crate::ports::openraft::coupling::recv::vote_resp_trx(e_x.state.universe(), target, resp)); } }   // [port, A24] the receive wrapper: a response the Engine is not handed is recorded here
            }

            Notification::PreVoteResponse {
                target,
                resp,
                candidate_vote,
            } => {
                crate::ports::openraft::shims::tracing::info!(
                    "received Notification::PreVoteResponse: target: {}, resp: {}",
                    target,
                    resp
                );

                #[allow(clippy::collapsible_if)]
                if self.engine.pre_candidate.is_some() {
                    let my_vote = match self.engine.pre_candidate_ref() { Some(x) => Some(x.vote_ref()), None => None };
                    if Self::does_vote_match("Pre-Candidate", &candidate_vote, my_vote, "PreVoteResponse") {
                        proof { crate::ports::openraft::shims::verus_glue::boundary_row(32, self.engine.vote_resp_ok(target, resp)); }   // [O4, K row 32] the host hands in a well-formed reply
                        self.engine.handle_pre_vote_resp(target, resp);
                    } else { proof { let ghost e_x = self.engine; self.engine.output.grecvd.borrow_mut().cross(crate::ports::openraft::coupling::recv::prevote_resp_trx(self.engine.state.universe(), target, resp)); Engine::lemma_inv_grecvd(e_x, self.engine); crate::ports::openraft::coupling::recv::lemma_prevote_resp_trx_ok(e_x.state.universe(), target, resp); crate::ports::openraft::coupling::recv::lemma_recv_step_of(e_x, self.engine, crate::ports::openraft::coupling::recv::prevote_resp_trx(e_x.state.universe(), target, resp)); } }   // [port, A24] the receive wrapper: a reply the Engine is not handed is recorded here
                } else { proof { let ghost e_x = self.engine; self.engine.output.grecvd.borrow_mut().cross(crate::ports::openraft::coupling::recv::prevote_resp_trx(self.engine.state.universe(), target, resp)); Engine::lemma_inv_grecvd(e_x, self.engine); crate::ports::openraft::coupling::recv::lemma_prevote_resp_trx_ok(e_x.state.universe(), target, resp); crate::ports::openraft::coupling::recv::lemma_recv_step_of(e_x, self.engine, crate::ports::openraft::coupling::recv::prevote_resp_trx(e_x.state.universe(), target, resp)); } }   // [port, A24] the receive wrapper: a reply the Engine is not handed is recorded here
            }

            Notification::HigherVote {
                target,
                higher,
                leader_vote,
            } => {
                crate::ports::openraft::shims::tracing::info!(
                    "{}: received Notification::HigherVote, target: {}, higher_vote: {}, sending_vote: {}",
                    func_name!(),
                    target,
                    higher,
                    leader_vote
                );

                let ghost e_h = self.engine;   // [A24, phase 2]
                proof { let ghost e_x = self.engine; self.engine.output.grecvd.borrow_mut().cross(crate::ports::openraft::coupling::wire::tg(seq![(crate::ports::openraft::coupling::rank::rank(self.engine.state.universe(), target), crate::ports::openraft::coupling::vote::higher_msg(self.engine.state.universe(), target, higher))], crate::ports::openraft::coupling::wire::PMsg::Ann(44))); Engine::lemma_inv_grecvd(e_x, self.engine); }   // [port, A24] the receive wrapper: the refusal's higher vote joins the receive record
                let my_vote = match self.engine.leader.as_ref() { Some(x) => Some(&x.committed_vote), None => None };
                if Self::does_vote_match("Leader", &leader_vote, my_vote, "HigherVote") {
                    // Rejected vote change is ok.
                    proof { crate::ports::openraft::shims::verus_glue::boundary_row(44, self.engine.higher_vote_ok(target, higher)); }   // [O4-7, K row 44] a refusal's higher vote: greater than this leader's, naming another node
                    let ghost pre = self.engine;   // [O4-7]
                    proof { pre.lemma_inv_probe_ok(); pre.lemma_inv_voter_member(pre.config.id); }   // [contract audit, B rows 15, 23]
                    VoteHandler::update_vote(&mut self.engine.config, &mut self.engine.state, &mut self.engine.output, &mut self.engine.leader, &mut self.engine.candidate, &mut self.engine.pre_candidate, &higher).ok();
                    proof { reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf); }
                    let ghost mid = self.engine;   // [A20-7]
                    self.engine.ghost_higher_vote(Ghost(pre), Ghost(target), Ghost(higher));   // [O4-7] LStepDown on the refusal
                    proof { let xs = set![(crate::ports::openraft::coupling::rank::rank(pre.state.universe(), target), crate::ports::openraft::coupling::vote::higher_msg(pre.state.universe(), target, higher))]; crate::ports::openraft::coupling::grows::lemma_log_grows_is_in(pre.state, mid.state, xs); crate::ports::openraft::coupling::grows::lemma_log_grows_in_trans(pre.state, mid.state, self.engine.state, xs); }   // [A20-7] the vote's update, then the recording
                }
                proof { crate::ports::openraft::coupling::recv::lemma_recv_step_tg1(e_h, self.engine, (crate::ports::openraft::coupling::rank::rank(e_h.state.universe(), target), crate::ports::openraft::coupling::vote::higher_msg(e_h.state.universe(), target, higher)), crate::ports::openraft::coupling::wire::PMsg::Ann(44)); }   // [A24, phase 2]
            }

            Notification::Tick { i } => self.handle_tick(i),
            Notification::StorageError { error } => {
                crate::ports::openraft::shims::tracing::error!("RaftCore received Notification::StorageError: {}", error);
                return Err(Fatal::StorageError(error));
            }

            Notification::LocalIO { io_id } => self.handle_local_io(io_id),
            Notification::ReplicationProgress {
                stream_id,
                progress,
                inflight_id,
            } => {
                crate::ports::openraft::shims::tracing::debug!("recv Notification::ReplicationProgress: progress: {}", progress);

                if self.engine.leader.is_some() {
                    proof { self.engine.lemma_inv_of_leader(); }   // [O4-7] the entry point's invariant
                    proof { crate::ports::openraft::shims::verus_glue::boundary_row(34, self.engine.state.ack_ok(self.engine.config.id, progress.target, progress.result)); }   // [O4-3, K row 34] a progress from another node of the universe; a success names a log id this leader sent
                    let mut rh = ReplicationHandler {
                        config: &mut self.engine.config,
                        leader: match self.engine.leader.as_mut() { Some(x) => &mut **x, None => { crate::ports::openraft::shims::verus_glue::unreachable!("There is no leader"); } },
                        state: &mut self.engine.state,
                        output: &mut self.engine.output,
                    };
                    ReplicationHandler::update_progress(&mut *rh.config, &mut *rh.leader, &mut *rh.state, &mut *rh.output, progress.target, stream_id, progress.result, inflight_id);
                    proof { self.engine.lemma_inv_from_leader(self.engine.config, *self.engine.leader.unwrap(), self.engine.state, self.engine.output); }   // [O4-7]
                    let ghost e_p = self.engine;   // [A24, phase 2]
                    proof { let ghost e_x = self.engine; self.engine.output.grecvd.borrow_mut().cross(crate::ports::openraft::coupling::wire::tg(crate::ports::openraft_exec_bridge::new_recvs(e_p.state.glog(), e0.state.glog().len() as int), crate::ports::openraft::coupling::wire::PMsg::Ann(34))); Engine::lemma_inv_grecvd(e_x, self.engine); }   // [port, A24] the receive wrapper: the acknowledgement as the leader read it (host-produced: K row 34)
                    proof {
                        crate::ports::openraft_exec_bridge::lemma_new_recvs(self.engine.state.glog(), e0.state.glog().len() as int, crate::ports::openraft::coupling::commit::progress_reads(e0.state, progress.target, progress.result));
                        crate::protocol::ghost_log_io::lemma_crossed_grows(e0.output.grecvd@@, self.engine.output.grecvd@@, crate::ports::openraft::coupling::wire::tg(crate::ports::openraft_exec_bridge::new_recvs(self.engine.state.glog(), e0.state.glog().len() as int), crate::ports::openraft::coupling::wire::PMsg::Ann(34)));
                        assert(Engine::rx_of(e0, self.engine) =~= crate::ports::openraft::coupling::wire::tg(crate::ports::openraft_exec_bridge::new_recvs(self.engine.state.glog(), e0.state.glog().len() as int), crate::ports::openraft::coupling::wire::PMsg::Ann(34)));
                        crate::ports::openraft::coupling::wire::lemma_proj_tg(crate::ports::openraft_exec_bridge::new_recvs(self.engine.state.glog(), e0.state.glog().len() as int), crate::ports::openraft::coupling::wire::PMsg::Ann(34));
                        crate::ports::openraft::coupling::wire::lemma_read_ok_ann(e0.state.universe(), crate::ports::openraft_exec_bridge::new_recvs(self.engine.state.glog(), e0.state.glog().len() as int), 34);
                        crate::ports::openraft::coupling::recv::lemma_recv_step_all();
                    }
                }
            }

            Notification::HeartbeatProgress {
                stream_id,
                sending_time,
                target,
            } => {
                if self.engine.leader.is_some() {
                    let ghost pre = self.engine;   // [O4-7]
                    proof { reveal(Engine::wf); reveal(Engine::leader_wf); }
                    let mut rh = ReplicationHandler {
                        config: &mut self.engine.config,
                        leader: match self.engine.leader.as_mut() { Some(x) => &mut **x, None => { crate::ports::openraft::shims::verus_glue::unreachable!("There is no leader"); } },
                        state: &mut self.engine.state,
                        output: &mut self.engine.output,
                    };
                    ReplicationHandler::try_update_leader_clock(&mut *rh.config, &mut *rh.leader, &mut *rh.state, &mut *rh.output, stream_id, target, sending_time);
                    proof { crate::ports::openraft::shims::verus_glue::boundary_row(49, pre.state.universe().contains(target) && target != pre.config.id); }   // [O4-7, K row 49] the acknowledgement: target answered, at the vote of this leader, the RPC sent at `sending_time`. [fix, F-O3] `drain_acked_queue` is verified to credit the answered request under the transport's in-order answers (`queue_ok`), but the lock-taking wrapper has no contract yet, so the row is still assumed here; upstream's crediting broke the row
                    let ghost mid = self.engine;   // [A20-7]
                    self.engine.ghost_read_ack(Ghost(pre), Ghost(target), Ghost(sending_time));   // [O4-7] LReadRecvAck when the clock moved
                    proof { let xs = set![crate::ports::openraft::coupling::read::ack_recv(pre, target, sending_time)]; assert(mid.state.gs == pre.state.gs); crate::ports::openraft::coupling::grows::lemma_log_grows_refl(pre.state); assert(crate::ports::openraft::raft_state::RaftState::log_grows(&pre.state, &mid.state)); crate::ports::openraft::coupling::grows::lemma_log_grows_is_in(pre.state, mid.state, xs); crate::ports::openraft::coupling::grows::lemma_log_grows_in_trans(pre.state, mid.state, self.engine.state, xs); }   // [A20-7] the clock's update, then the recording
                    let ghost e_t = self.engine;   // [A24, phase 2]
                    proof { let ghost e_x = self.engine; self.engine.output.grecvd.borrow_mut().cross(crate::ports::openraft::coupling::wire::tg(crate::ports::openraft_exec_bridge::new_recvs(e_t.state.glog(), e0.state.glog().len() as int), crate::ports::openraft::coupling::wire::PMsg::Ann(49))); Engine::lemma_inv_grecvd(e_x, self.engine); }   // [port, A24] the receive wrapper: the acknowledgement as the leader read it (host-produced: K row 49)
                    proof {
                        crate::ports::openraft_exec_bridge::lemma_new_recvs(self.engine.state.glog(), e0.state.glog().len() as int, set![crate::ports::openraft::coupling::read::ack_recv(pre, target, sending_time)]);
                        crate::protocol::ghost_log_io::lemma_crossed_grows(e0.output.grecvd@@, self.engine.output.grecvd@@, crate::ports::openraft::coupling::wire::tg(crate::ports::openraft_exec_bridge::new_recvs(self.engine.state.glog(), e0.state.glog().len() as int), crate::ports::openraft::coupling::wire::PMsg::Ann(49)));
                        assert(Engine::rx_of(e0, self.engine) =~= crate::ports::openraft::coupling::wire::tg(crate::ports::openraft_exec_bridge::new_recvs(self.engine.state.glog(), e0.state.glog().len() as int), crate::ports::openraft::coupling::wire::PMsg::Ann(49)));
                        crate::ports::openraft::coupling::wire::lemma_proj_tg(crate::ports::openraft_exec_bridge::new_recvs(self.engine.state.glog(), e0.state.glog().len() as int), crate::ports::openraft::coupling::wire::PMsg::Ann(49));
                        crate::ports::openraft::coupling::wire::lemma_read_ok_ann(e0.state.universe(), crate::ports::openraft_exec_bridge::new_recvs(self.engine.state.glog(), e0.state.glog().len() as int), 49);
                        crate::ports::openraft::coupling::recv::lemma_recv_step_all();
                    }
                }
            }

            Notification::StateMachine { command_result } => self.handle_state_machine_result(command_result)?,
            Notification::PendingReadDeadlineReached => self.process_pending_reads(),
        };
        Ok(())
    }

    /// Handle [`Notification::LocalIO`]: a local log or vote write reached the disk.
    fn handle_local_io(&mut self, io_id: IOId)
        requires self.engine.inv(), self.engine.state.has_room(),
        ensures crate::protocol::ghost_log_io::recvd_same(old(self).engine.output.grecvd@@, self.engine.output.grecvd@@),   // [A24] nothing handed in
            Engine::sent_step(old(self).engine, self.engine),   // [A24] IOMatch at the step: what it handed out, if anything
            crate::ports::openraft::raft_state::RaftState::log_grows(&old(self).engine.state, &self.engine.state), self.engine.inv(),   // [O4-7] the carrier keeps the invariant
            // [O10-13] IOMatch at the flush report: the owed sends of every ticket whose release io the flushed io
            // covers are in the raw history now (the host releases the replies waiting on it), and no closable
            // ticket stays open (a follower's or candidate's; a leader's own flush runs its progress step after)
            RaftState::released(&old(self).engine.state, &self.engine.state),
            old(self).engine.leader is None ==> self.engine.state.quiet(),
    {
        proof { broadcast use Engine::lemma_sent_step_same; }   // [A24]
        proof { reveal(Engine::wf); reveal(Engine::leader_wf); }
        let ghost pre = self.engine;   // [O4-7]
        self.engine.state.io_state.log_progress.try_flush(io_id.clone());   // [O3, T3] a `&mut` accessor has no contract: the field is named
        let ghost flushed = self.engine;   // [O10-13]
        proof { assert(flushed.state.log_ok0()); }   // [OCH-12] all of the log's invariant but quietness, which the cursor's move may have broken
        self.engine.state.ghost_settle();   // [O10-13] the flush report: the replies io `io_id` releases are recorded (the host sends them now), the tickets it covers certified
        proof { Engine::lemma_inv_flush_settled(pre, flushed, self.engine); }   // [OCH-12] quiet again: the invariant
        let ghost settled = self.engine;   // [O10-13]

        match io_id {
            IOId::Log(log_io_id) => {
                if let Some(log_id) = &log_io_id.log_id {
                    self.runtime_stats.record_log_stage_now(Stage::Persisted, crate::ports::openraft::shims::verus_glue::succ(log_id.index()));
                }

                // No need to check against membership change,
                // because not like removing-then-adding a remote node,
                // local log wont revert when membership changes.
                #[allow(clippy::collapsible_if)]
                if self.engine.leader.is_some() {
                    let my_vote = match self.engine.leader.as_ref() { Some(x) => Some(&x.committed_vote), None => None };
                    if Self::does_vote_match("Leader", &log_io_id.committed_vote, my_vote, "LocalIO Notification") {
                        proof { self.engine.lemma_inv_of_leader(); }   // [O4-7] the entry point's invariant
                        proof { crate::ports::openraft::shims::verus_glue::boundary_row(35, match log_io_id.log_id { Some(m) => self.engine.state.lid_in(m), None => true }); }   // [O4-3, K row 35] a flushed log io of this leader names a log id of its log
                        { let mut rh = ReplicationHandler { config: &mut self.engine.config, leader: match self.engine.leader.as_mut() { Some(x) => &mut **x, None => { crate::ports::openraft::shims::verus_glue::unreachable!("There is no leader"); } }, state: &mut self.engine.state, output: &mut self.engine.output }; ReplicationHandler::update_local_progress(&mut *rh.config, &mut *rh.leader, &mut *rh.state, &mut *rh.output, log_io_id.log_id); }
                        proof { self.engine.lemma_inv_from_leader(self.engine.config, *self.engine.leader.unwrap(), self.engine.state, self.engine.output); }   // [O4-7]
                    }
                }
            }
            IOId::Vote(_vote) => {
                // nothing to do
            }
        }
    }

    /// Handle [`Notification::StateMachine`]: the state machine worker finished a command.
    fn handle_state_machine_result(&mut self, command_result: sm::CommandResult) -> Result<(), Fatal>
        requires self.engine.inv(), self.engine.state.has_room(),
        ensures crate::protocol::ghost_log_io::recvd_same(old(self).engine.output.grecvd@@, self.engine.output.grecvd@@),   // [A24] nothing handed in
            crate::protocol::ghost_log_io::sent_same(old(self).engine.output.gsent@@, self.engine.output.gsent@@),   // [A24] IOMatch at the step: nothing handed out
            crate::ports::openraft::raft_state::RaftState::log_grows(&old(self).engine.state, &self.engine.state), self.engine.inv(),   // [O4-7] the carrier keeps the invariant
    {
        proof { reveal(Engine::wf); reveal(Engine::leader_wf); }
        crate::ports::openraft::shims::tracing::debug!("sm::StateMachine command result: {:?}", command_result);

        let res = command_result.result?;

        match res {
            sm::Response::BuildSnapshotDone(meta) => {
                crate::ports::openraft::shims::tracing::info!(
                    "sm::StateMachine command done: BuildSnapshotDone: {}: {}",
                    meta.display(),
                    func_name!()
                );

                proof { crate::ports::openraft::shims::verus_glue::boundary_row(46, crate::ports::openraft::coupling::purge::built_snap_ok(self.engine.state, meta)); }   // [O4-5, K row 46] a built snapshot holds applied entries
                self.engine.on_building_snapshot_done(meta);
            }
            sm::Response::InstallSnapshot((log_io_id, meta)) => {
                crate::ports::openraft::shims::tracing::info!(
                    "sm::StateMachine command done: InstallSnapshot: {}, log_io_id: {}: {}",
                    meta.display(),
                    log_io_id,
                    func_name!()
                );

                let ghost pre = self.engine;   // [O4-7]
                self.engine.state.io_state.log_progress.try_flush(IOId::Log(log_io_id));   // [O3, T3] a `&mut` accessor has no contract: the field is named

                if let Some(meta) = meta {
                    let st = &mut self.engine.state.io_state;   // [O3, T3] a `&mut` accessor has no contract: the field is named
                    if let Some(last) = &meta.last_log_id {
                        st.apply_progress.try_flush(last.clone());
                        st.snapshot.try_flush(last.clone());
                    }
                }
                // [OCH-12] the install's completion moves the log's flushed cursor too (the snapshot's log io): the second
                // place it moves. Settle here as the flush report does, or what this io releases stays owed
                let ghost flushed = self.engine;
                proof { reveal(Engine::wf); assert(flushed.state.log_ok0()); }
                self.engine.state.ghost_settle();
                proof { Engine::lemma_inv_flush_settled(pre, flushed, self.engine); }   // [O4-7]
            }
            sm::Response::Apply(res) => {
                self.runtime_stats.record_log_stage_now(Stage::Applied, crate::ports::openraft::shims::verus_glue::succ(res.last_applied.index()));
                let ghost pre = self.engine;   // [O4-7]
                self.engine.state.io_state.apply_progress.try_flush(res.last_applied);   // [O3, T3] a `&mut` accessor has no contract: the field is named
                proof { Engine::lemma_inv_io_flush(pre, self.engine); }   // [O4-7] the applied io is no part of the invariant
            }
        }

        Ok(())
    }

    /// Handle [`Notification::Tick`]: check the election timer and, if leading, the heartbeat
    /// timer.
    fn handle_tick(&mut self, i: u64)
        requires self.engine.inv(), self.engine.state.has_room(), self.engine.state.vote.data.leader_id.term < u64::MAX,   // [K row] the term does not saturate
            self.id == self.engine.config.id,   // [contract audit, B row 23] the core's id is its Engine's (`Node::new` builds them so)
        ensures crate::protocol::ghost_log_io::recvd_same(old(self).engine.output.grecvd@@, self.engine.output.grecvd@@),   // [A24] nothing handed in
            Engine::sent_step(old(self).engine, self.engine),   // [A24] IOMatch at the step: what it handed out, if anything
            crate::ports::openraft::raft_state::RaftState::log_grows(&old(self).engine.state, &self.engine.state), self.engine.inv(),   // [O4-7] the carrier keeps the invariant
    {
        proof { broadcast use Engine::lemma_sent_step_same; }   // [A24]
        proof { reveal(Engine::wf); reveal(Engine::leader_wf); }
        // check every timer

        let now = crate::ports::openraft::shims::verus_glue::now();
        crate::ports::openraft::shims::tracing::debug!("received tick: {}, now: {}", i, now.display());

        let ghost e0 = self.engine;   // [A24]
        self.handle_tick_election();
        let ghost e1 = self.engine;   // [A24] the rest hands nothing out

        // Leader send heartbeat
        let heartbeat_at = match self.engine.leader_ref() { Some(l) => Some(l.next_heartbeat), None => None };
        if let Some(t) = heartbeat_at {
        if now >= t {
            if crate::ports::openraft::shims::verus_glue::enable_heartbeat(self.runtime_config.as_ref()) {
                self.send_heartbeat("tick");
            }

            // Install next heartbeat
            let ghost pre = self.engine;   // [O4-7]
            if let Some(l) = self.engine.leader.as_mut() {   // [O4-7, T3] a `&mut` accessor has no contract: the field is named
                l.next_heartbeat = crate::ports::openraft::shims::verus_glue::instant_add(crate::ports::openraft::shims::verus_glue::now(), Duration::from_millis(crate::ports::openraft::shims::verus_glue::heartbeat_interval(self.config.as_ref())));
                proof { reveal(Engine::wf); reveal(Engine::leader_wf); crate::ports::openraft::coupling::quorum::lemma_same_values_refl((*pre.leader.unwrap()).progress); Engine::lemma_inv_leader_same(pre, self.engine); }   // [O4-7] a timer is no part of the invariant
            }
        }
        }
    }

    fn handle_tick_election(&mut self)
        requires self.engine.inv(), self.engine.state.has_room(), self.engine.state.vote.data.leader_id.term < u64::MAX,   // [K row] the term does not saturate
            self.id == self.engine.config.id,   // [contract audit, B row 23] the core's id is its Engine's (`Node::new` builds them so)
        ensures crate::protocol::ghost_log_io::recvd_same(old(self).engine.output.grecvd@@, self.engine.output.grecvd@@),   // [A24] nothing handed in
            Engine::sent_step(old(self).engine, self.engine),   // [A24] IOMatch at the step: what it handed out, if anything
            crate::ports::openraft::raft_state::RaftState::log_grows(&old(self).engine.state, &self.engine.state), self.engine.inv(), self.engine.state.has_room(),
    {
        proof { broadcast use Engine::lemma_sent_step_same; }   // [A24]
        proof { reveal(Engine::wf); reveal(Engine::leader_wf); }
        let now = crate::ports::openraft::shims::verus_glue::now();

        crate::ports::openraft::shims::tracing::debug!("try to trigger election, now: {}", now.display());

        if self.engine.state.server_state == ServerState::Leader {
            crate::ports::openraft::shims::tracing::debug!("skip election, already a leader");
            return;
        }

        if !self.engine.state.membership_state.is_voter_in_effective_or_committed(&self.id) {
            crate::ports::openraft::shims::tracing::debug!("skip election, not a voter in effective or committed membership");
            return;
        }
        let ghost e_m = self.engine;   // [contract audit, B row 23] the membership the check read; nothing below changes it
        proof {   // [contract audit, B row 23] the check passed: a voter of the effective membership is one of its nodes
            broadcast use vstd::laws_cmp::group_laws_cmp;
            e_m.lemma_inv_voter_member(e_m.config.id);
            assert(e_m.state.membership_state.contains_spec(e_m.config.id) || (*e_m.state.membership_state.committed).membership.is_voter_spec(e_m.config.id));
        }

        if !crate::ports::openraft::shims::verus_glue::enable_elect(self.runtime_config.as_ref()) {
            crate::ports::openraft::shims::tracing::debug!("skip election, election disabled");
            return;
        }

        let mut election_timeout = self.engine.config.timer_config.election_timeout;
        if self.engine.is_there_greater_log() {
            election_timeout = crate::ports::openraft::shims::verus_glue::duration_add(election_timeout, self.engine.config.timer_config.smaller_log_timeout);
        }

        let effective = self.engine.state.membership_state.effective();
        // Whether this node is the only one that will start an election.
        // There is no need to check `committed` membership.
        // Because there won't be a leader established without contacting this node, if effective membership
        // contains only this node.
        let is_single_campaigner = effective.is_voter(&self.id) && effective.voter_ids().len() == 1;

        if is_single_campaigner {
            // When a node restart, it may stay in any state but the in progress election(engine.candidate) is
            // empty.
            if self.engine.candidate_ref().is_some() {
                crate::ports::openraft::shims::tracing::debug!("skip election, single voter already has an active election in progress");
                return;
            }
            crate::ports::openraft::shims::tracing::debug!("single voter, elect immediately");
        } else {
            crate::ports::openraft::shims::tracing::debug!("remote votes required, check election timeout");

            let local_vote = &self.engine.state.vote;
            crate::ports::openraft::shims::tracing::debug!("local vote: {}, election_timeout: {:?}", local_vote, election_timeout,);

            if local_vote.is_expired(now, election_timeout) {
                crate::ports::openraft::shims::tracing::info!("election timeout expired, triggering election");
            } else {
                crate::ports::openraft::shims::tracing::debug!("election timeout not yet expired");
                return;
            }
        }

        // Only a node that is itself the sole effective voter can skip Pre-Vote. A removed
        // committed voter still needs a remote quorum, even if there is only one effective voter.
        let pre_vote = crate::ports::openraft::shims::verus_glue::enable_pre_vote(self.runtime_config.as_ref()) && !is_single_campaigner;

        if pre_vote {
            // A Pre-Vote does not advance `vote.last_update_time`, so without this guard a node
            // would re-issue a Pre-Vote on every tick. Skip while a fresh round is still in flight;
            // restart once it has been pending longer than `election_timeout`.
            if let Some(started) = (match self.engine.pre_candidate_ref() { Some(pc) => Some(pc.starting_time()), None => None }) {
            if now < crate::ports::openraft::shims::verus_glue::instant_add(started, election_timeout) {
                crate::ports::openraft::shims::tracing::debug!("skip pre-vote, a pre-vote round is already in flight");
                return;
            }
            }
        }

        // Every time elect, reset this flag.
        self.engine.reset_greater_log();

        if pre_vote {
            crate::ports::openraft::shims::tracing::info!("trigger pre-vote");
            proof { assert(self.engine.state.membership_state == e_m.state.membership_state && self.engine.config == e_m.config); }   // [contract audit, B row 23] proved: the campaigner passed the check above
            self.engine.pre_elect();
        } else {
            crate::ports::openraft::shims::tracing::info!("trigger election");
            proof { assert(self.engine.state.membership_state == e_m.state.membership_state && self.engine.config == e_m.config); }   // [contract audit, B row 23] proved: the campaigner passed the check above
            self.engine.elect();
        }
    }

    /// If a message is sent under a vote that this node no longer holds, it is a stale message
    /// and should be just ignored.
    ///
    /// `role` names the role the vote belongs to, for the log message, e.g. `"Candidate"`.
    /// `my_vote` is the vote this node currently holds in that role, `None` if it left the role
    /// (a Candidate that finished voting has no vote).
    ///
    /// The two votes may have different types: the vote a message was sent under is an
    /// `UncommittedVote`/`CommittedVote`, while the vote this node holds may be the
    /// application's `C::Vote`. They are therefore compared by leader id.
    fn does_vote_match<V, W>(role: &str, sent_vote: &V, my_vote: Option<&W>, msg: &str) -> (r: bool)
    where
        V: RaftVote,
        W: RaftVote<LeaderId = V::LeaderId>,
        ensures r ==> my_vote is Some,   // [O4-7] a match needs a vote in the role
    {
        let Some(my_vote) = my_vote else {
            crate::ports::openraft::shims::tracing::warn_!(
                "A message will be ignored because this node is no longer {}: \
                 msg sent by vote: {}; when ({})",
                role,
                sent_vote,
                msg
            );
            return false;
        };

        if sent_vote.leader_id() != my_vote.leader_id() {
            crate::ports::openraft::shims::tracing::warn_!(
                "A message will be ignored because {} vote changed: \
                msg sent by vote: {}; current my vote: {}; when ({})",
                role,
                sent_vote,
                my_vote,
                msg
            );
            return false;
        }

        true
    }

}

} // verus!
