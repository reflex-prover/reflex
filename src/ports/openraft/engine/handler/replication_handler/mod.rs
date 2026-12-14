//! Port of openraft `openraft/src/engine/handler/replication_handler/mod.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::type_config_impl::C;
use std::sync::Arc;

use crate::ports::openraft::shims::display_more::DisplayOptionExt;
use crate::ports::openraft::shims::display_more::DisplayResultExt;
use progress::entry::update::Updater;

use crate::ports::openraft::LogIdOptionExt;
use crate::ports::openraft::Membership;
use crate::ports::openraft::RaftState;
use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::display_ext::DisplayInstantExt;
use crate::ports::openraft::engine::Command;
use crate::ports::openraft::engine::EngineConfig;
use crate::ports::openraft::engine::EngineOutput;
use crate::ports::openraft::engine::TargetProgress;
use crate::ports::openraft::engine::handler::log_handler::LogHandler;
use crate::ports::openraft::errors::NodeNotFound;
use crate::ports::openraft::errors::Operation;
use crate::ports::openraft::progress;
use crate::ports::openraft::progress::IdVal;
use crate::ports::openraft::progress::Inflight;
use crate::ports::openraft::progress::entry::ProgressEntry;
use crate::ports::openraft::progress::inflight_id::InflightId;
use crate::ports::openraft::progress::stream_id::StreamId;
use crate::ports::openraft::proposer::Leader;
use crate::ports::openraft::proposer::LeaderQuorumSet;
use crate::ports::openraft::raft_state::LogStateReader;
use crate::ports::openraft::raft_state::io_state::log_io_id::LogIOId;
use crate::ports::openraft::replication::replicate::Replicate;
use crate::ports::openraft::replication::response::ReplicationResult;
use crate::ports::openraft::storage::RaftStateMachine;
use crate::ports::openraft::type_config::alias::CommittedVoteOf;
use crate::ports::openraft::type_config::alias::InstantOf;
use crate::ports::openraft::type_config::alias::LogIdOf;
use crate::ports::openraft::type_config::alias::StoredMembershipOf;
use crate::ports::openraft::vote::raft_vote::RaftVoteExt;
use vstd::prelude::*;
use crate::ports::openraft::shims::verus_glue::UnwrapGlue;

verus! {

broadcast use {crate::ports::openraft::coupling::grows::group_log_grows, crate::protocol::ghost_log_exec::group_grows}; // [O11] the step contract's growth, chained; [OCH-5] the storage record's growth through the output frame


#[cfg(test)]
mod append_membership_test;
#[cfg(test)]
mod try_purge_log_test;
#[cfg(test)]
mod update_conflicting_test;
#[cfg(test)]
mod update_matching_test;

/// Bounds replication attached to each matching-point probe, avoiding large fragmented ranges
/// while retaining batching for small follower gaps.
const MAX_ENTRIES_PER_PROBE: u64 = 8;

/// Handle replication operations.
///
/// - Writing local log store;
/// - Replicating log to a remote node;
/// - Tracking membership changes and update related state;
/// - Tracking replication progress and commit;
/// - Purging in-snapshot logs;
/// - etc.
pub struct ReplicationHandler<'x>
{
    pub config: &'x mut EngineConfig,
    pub leader: &'x mut Leader<LeaderQuorumSet>,
    pub state: &'x mut RaftState,
    pub output: &'x mut EngineOutput,
}

impl<'x> ReplicationHandler<'x>
{
    pub(crate) fn new(
        config: &'x mut EngineConfig,
        leader: &'x mut Leader<LeaderQuorumSet>,
        state: &'x mut RaftState,
        output: &'x mut EngineOutput,
    ) -> Self {
        Self {
            config,
            leader,
            state,
            output,
        }
    }

    /// Append a new membership and update related state such as replication streams.
    ///
    /// It is called by the leader when a new membership log is appended to the log store.
    pub(crate) fn append_membership(config: &mut EngineConfig, leader: &mut Leader<LeaderQuorumSet>, state: &mut RaftState, output: &mut EngineOutput, log_id: &LogIdOf, m: &Membership<<C as crate::ports::openraft::RaftTypeConfig>::NodeId, <C as crate::ports::openraft::RaftTypeConfig>::Node>)
        requires leader.wf(),
            leader.last_log_id == state.log_ids.last_spec(),   // [contract audit, B row 14]
            state.log_ids.wf(), state.log_ids.last_index_view() < u64::MAX, state.probe_ok(),   // [contract audit, B row 15] (`initiate_replication`)
            // [contract audit, B row 10] the new entry lies above the effective membership: at a greater index, of a
            // leader at least its (the caller states it from `mem_ids_in`)
            (*state.membership_state.effective).log_id matches Some(e) ==> e.index < log_id.index
                && crate::ports::openraft::shims::verus_glue::is_ge(<crate::ports::openraft::type_config::alias::LeaderIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&log_id.leader_id, &e.leader_id)),
            crate::ports::openraft::coupling::member::voters_noded(*m),   // [contract audit, B row 13] the new membership's voters are its nodes (the caller has it from B row 55's `mem_wf`)
        ensures state.gs == old(state).gs, state.io_state.log_progress.flushed == old(state).io_state.log_progress.flushed /* [OCH-12] */, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), state.io_state == old(state).io_state, state.log_ids == old(state).log_ids, leader.wf(), leader.committed_vote == old(leader).committed_vote, leader.last_log_id == old(leader).last_log_id, leader.transfer_to == old(leader).transfer_to, leader.noop_log_id == old(leader).noop_log_id, state.vote == old(state).vote, *config == *old(config), old(state).wf() ==> state.wf(),
            // [O8-3d] the membership appended: the previous effective one becomes the committed one, the new entry the effective one; the progress rebuilt on it
            state.membership_state.committed == old(state).membership_state.effective,
            (*state.membership_state.effective).log_id == Some(*log_id),
            crate::ports::openraft::coupling::member::mem_same((*state.membership_state.effective).membership, *m),
            // [O8-3d] the quorum sets are copies of the effective membership; the entries that stay keep their progress, new voters match nothing, new clocks are at the bottom
            crate::ports::openraft::coupling::member::mem_same(*leader.progress.quorum_set, crate::ports::openraft::coupling::member::eff_mem(*state)),
            crate::ports::openraft::coupling::member::mem_same(*leader.clock_progress.quorum_set, *leader.progress.quorum_set),
            forall|t: int| #![trigger leader.progress.entries@[t]] 0 <= t < leader.progress.entries@.len() ==> crate::ports::openraft::coupling::member::kept_matching(old(leader).progress.entries@, leader.progress.entries@[t]) || leader.progress.entries@[t].matching is None,
            (forall|p: Option<LogIdOf>| #[trigger] crate::ports::openraft::coupling::quorum::p_ge(p, leader.progress.quorum_accepted)) || leader.progress.qa_of_voter(),   // [O8-3d] the accepted value after the rebuild: the bottom, or a voter's
            forall|t: int| #![trigger leader.clock_progress.entries@[t]] 0 <= t < leader.clock_progress.entries@.len() ==> old(leader).clock_progress.entries@.contains(leader.clock_progress.entries@[t]) || (forall|p: Option<InstantOf>| #[trigger] crate::ports::openraft::coupling::quorum::p_ge(p, leader.clock_progress.entries@[t].val)),
    {
        proof { reveal(RaftState::wf); }
        crate::ports::openraft::shims::tracing::debug!("update effective membership: log_id:{} {}", log_id, m);

        proof { assert(vstd::laws_cmp::obeys_cmp::<crate::ports::openraft::type_config::alias::NodeIdOf>()) by { broadcast use vstd::laws_cmp::group_laws_cmp; } }
        // [fix, #2169] upstream #2196: the two assertions that only a leader appends a membership entry are removed (a leader
        // the membership in force no longer contains still appends one); finding row 5 is gone with them

        let new_membership = StoredMembershipOf::new_arc(Some(log_id.clone()), m.clone());   // [O3, T3] the argument named for the boundary row
        proof {   // [contract audit, B row 10, proved] the new entry lies above the effective one, by index and in the log-id order
            broadcast use vstd::laws_cmp::group_laws_cmp;
            crate::ports::openraft::shims::verus_glue::lemma_cmp_agrees_log_id();
            crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv();
            if let Some(e) = (*state.membership_state.effective).log_id { crate::ports::openraft::shims::verus_glue::lemma_log_id_order(*log_id, e); }
            assert((*new_membership).log_id == Some(*log_id));
        }
        state
            .membership_state
            .append(new_membership);

        // TODO(9): currently only a leader has replication setup.
        //       It's better to setup replication for both leader and candidate.
        //       e.g.: if self.internal_server_state.is_leading() {

        // Leader does not quit at once:
        // A leader should always keep replicating logs.
        // A leader that is removed will shut down replications when this membership log is
        // committed.

        Self::rebuild_progresses(config, leader, state, output);
        proof {   // [contract audit, B row 13] the effective membership is a copy of `m`: its voters are its nodes
            assert(crate::ports::openraft::coupling::member::mem_same((*state.membership_state.effective).membership, *m));
            crate::ports::openraft::coupling::member::lemma_mem_same(state.universe(), crate::ports::openraft::coupling::member::eff_mem(*state), *m);
        }
        let ghost p1 = leader.progress;   // [O8-3d]
        Self::rebuild_replication_streams(config, leader, state, output, false);
        Self::initiate_replication(config, leader, state, output);
        proof {   // [O8-3d] the streams keep the progress values: the accepted value stays a voter's (or the bottom)
            if p1.qa_of_voter() {
                let t = choose|t: int| 0 <= t < p1.voter_count && t < p1.entries.len() && #[trigger] crate::ports::openraft::quorum_set::VecProgressEntry::progress_spec(&p1.entries@[t]) == p1.quorum_accepted;
                assert(crate::ports::openraft::quorum_set::VecProgressEntry::progress_spec(&leader.progress.entries@[t]) == crate::ports::openraft::quorum_set::VecProgressEntry::progress_spec(&p1.entries@[t]));
            }
        }
    }

    /// Rebuild leader's replication progress to reflect replication changes.
    ///
    /// E.g., when adding/removing a follower/learner.
    pub(crate) fn rebuild_progresses(config: &mut EngineConfig, leader: &mut Leader<LeaderQuorumSet>, state: &mut RaftState, output: &mut EngineOutput)
        requires old(leader).wf(), old(leader).last_log_id == old(state).log_ids.last_spec(),   // [contract audit, B row 14] a fresh entry starts at the log's end, which is the leader's
        ensures state.gs == old(state).gs, state.io_state.log_progress.flushed == old(state).io_state.log_progress.flushed /* [OCH-12] */, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(state).membership_state, state.membership_state), state.membership_state == old(state).membership_state, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), leader.wf(), leader.committed_vote == old(leader).committed_vote, leader.last_log_id == old(leader).last_log_id, leader.transfer_to == old(leader).transfer_to, leader.noop_log_id == old(leader).noop_log_id, *state == *old(state), *config == *old(config),
            // [O8-3d] the quorum sets are copies of the effective membership; the entries that stay keep their progress, new voters match nothing, new clocks are at the bottom
            crate::ports::openraft::coupling::member::mem_same(*leader.progress.quorum_set, crate::ports::openraft::coupling::member::eff_mem(*state)),
            crate::ports::openraft::coupling::member::mem_same(*leader.clock_progress.quorum_set, *leader.progress.quorum_set),
            forall|t: int| #![trigger leader.progress.entries@[t]] 0 <= t < leader.progress.entries@.len() ==> crate::ports::openraft::coupling::member::kept_matching(old(leader).progress.entries@, leader.progress.entries@[t]) || leader.progress.entries@[t].matching is None,
            (forall|p: Option<LogIdOf>| #[trigger] crate::ports::openraft::coupling::quorum::p_ge(p, leader.progress.quorum_accepted)) || leader.progress.qa_of_voter(),   // [O8-3d] the accepted value after the rebuild: the bottom, or a voter's
            forall|t: int| #![trigger leader.clock_progress.entries@[t]] 0 <= t < leader.clock_progress.entries@.len() ==> old(leader).clock_progress.entries@.contains(leader.clock_progress.entries@[t]) || (forall|p: Option<InstantOf>| #[trigger] crate::ports::openraft::coupling::quorum::p_ge(p, leader.clock_progress.entries@[t].val)),
            crate::ports::openraft::coupling::member::voters_noded(crate::ports::openraft::coupling::member::eff_mem(*state)) ==> crate::ports::openraft::coupling::member::entries_noded(leader.progress.entries@, crate::ports::openraft::coupling::member::eff_mem(*state)),   // [contract audit, B row 13] every entry is one of the effective membership's nodes
    {
        proof { reveal(RaftState::wf); }
        proof { crate::ports::openraft::coupling::quorum::lemma_vp_facts_log_id(); }   // [O4-3]
        proof { crate::ports::openraft::shims::verus_glue::lemma_clone_vec_progress::<ProgressEntry, LeaderQuorumSet>(); crate::ports::openraft::shims::verus_glue::lemma_clone_vec_progress::<IdVal<<C as crate::ports::openraft::RaftTypeConfig>::NodeId, Option<InstantOf>>, LeaderQuorumSet>(); broadcast use vstd::laws_cmp::group_laws_cmp; }   // [O8-3d]
        let em = state.membership_state.effective();

        let learner_ids = em.learner_ids();

        {
            let end = state.last_log_id().next_index();

            let ghost p0 = leader.progress;   // [O8-3d]
            let old_progress = leader.progress.clone();

            let id_gen = state.progress_id_gen.clone();
            let default_entry = |id: <C as crate::ports::openraft::RaftTypeConfig>::NodeId| -> (e: ProgressEntry) ensures e.id == id, e.matching is None, e.data.searching_end == end, !e.data.allow_log_reversion {   // [O8-3d] a fresh entry matches nothing ([contract audit, B row 14] its window ends one past the last log id)
                let progress_id = StreamId::new(id_gen.next_id());
                ProgressEntry::empty(id, progress_id, end)
            };

            let learner_ids_c = learner_ids.clone();   // [contract audit, T3] the copy named for its proof (B row 13)
            leader.progress = (old_progress.upgrade_quorum_set(
                Arc::new((*em.membership()).clone()),
                learner_ids_c,
                default_entry,
            ));
            proof {   // [contract audit, B row 13] the entries are the new voters' (a copy of the effective membership) or its learners' (its nodes)
                broadcast use vstd::laws_cmp::group_laws_cmp;
                assert forall|a: &u64, b: u64| #[trigger] call_ensures(<u64 as Clone>::clone, (a,), b) implies b == *a by {}
                assert(learner_ids_c@ =~= learner_ids@);
                assert(<crate::ports::openraft::proposer::LeaderQuorumSet as crate::ports::openraft::quorum_set::QuorumSet>::ids_cond());
                assert forall|i: <C as crate::ports::openraft::RaftTypeConfig>::NodeId, e: ProgressEntry| #[trigger] call_ensures(default_entry, (i,), e)
                    implies crate::ports::openraft::quorum_set::VecProgressEntry::id_spec(&e) == i by {}
                if crate::ports::openraft::coupling::member::voters_noded(crate::ports::openraft::coupling::member::eff_mem(*state)) {
                    crate::ports::openraft::coupling::member::lemma_ids_from_noded(leader.progress.entries@, crate::ports::openraft::coupling::member::qs_mem(leader.progress.quorum_set), learner_ids_c@, crate::ports::openraft::coupling::member::eff_mem(*state));
                }
            }
            proof {   // [O8-3d] kept, or fresh (matching nothing)
                assert(old_progress == p0);
                assert forall|t: int| #![trigger leader.progress.entries@[t]] 0 <= t < leader.progress.entries@.len() implies crate::ports::openraft::coupling::member::kept_matching(p0.entries@, leader.progress.entries@[t]) || leader.progress.entries@[t].matching is None by {
                    if p0.entries@.contains(leader.progress.entries@[t]) { let i = choose|i: int| 0 <= i < p0.entries@.len() && p0.entries@[i] == leader.progress.entries@[t]; assert(p0.entries@[i].id == leader.progress.entries@[t].id); }
                    else { let x = choose|x: <C as crate::ports::openraft::RaftTypeConfig>::NodeId| #[trigger] call_ensures(default_entry, (x,), leader.progress.entries@[t]); }
                }
                // [contract audit, B row 14] a kept entry's window is the old one; a fresh one ends one past the last log id
                reveal(crate::ports::openraft::proposer::leader::ends_le);
                assert forall|t: int| #![trigger leader.progress.entries@[t]] 0 <= t < leader.progress.entries@.len() implies leader.progress.entries@[t].data.searching_end <= <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&leader.last_log_id) by {
                    if p0.entries@.contains(leader.progress.entries@[t]) { let i = choose|i: int| 0 <= i < p0.entries@.len() && p0.entries@[i] == leader.progress.entries@[t]; assert(p0.entries@[i].data.searching_end <= <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&leader.last_log_id)); }
                    else { let x = choose|x: <C as crate::ports::openraft::RaftTypeConfig>::NodeId| #[trigger] call_ensures(default_entry, (x,), leader.progress.entries@[t]); }
                }
                // [contract audit, S row 43] a kept entry's flag is the old one (off); a fresh one starts off
                reveal(crate::ports::openraft::proposer::leader::no_revert);
                assert forall|t: int| #![trigger leader.progress.entries@[t]] 0 <= t < leader.progress.entries@.len() implies !leader.progress.entries@[t].data.allow_log_reversion by {
                    if p0.entries@.contains(leader.progress.entries@[t]) { let i = choose|i: int| 0 <= i < p0.entries@.len() && p0.entries@[i] == leader.progress.entries@[t]; assert(!p0.entries@[i].data.allow_log_reversion); }
                    else { let x = choose|x: <C as crate::ports::openraft::RaftTypeConfig>::NodeId| #[trigger] call_ensures(default_entry, (x,), leader.progress.entries@[t]); }
                }
            }
        }

        {
            proof { crate::ports::openraft::coupling::quorum::lemma_vp_facts_instant(); }   // [O4-7] the read clock stays sound
            let ghost c0 = leader.clock_progress;   // [O8-3d]
            let old_progress = leader.clock_progress.clone();

            leader.clock_progress = (old_progress.upgrade_quorum_set(
                Arc::new((*em.membership()).clone()),
                learner_ids,
                IdVal::new_default,
            ));
            proof {   // [O8-3d] kept, or fresh (at the bottom)
                assert(old_progress == c0);
                // [contract audit, B row 51] a fresh clock carries the id it is made for, so the voters are the quorum set's
                broadcast use vstd::laws_cmp::group_laws_cmp;
                assert forall|i: <C as crate::ports::openraft::RaftTypeConfig>::NodeId, e: IdVal<<C as crate::ports::openraft::RaftTypeConfig>::NodeId, Option<InstantOf>>|
                    #[trigger] call_ensures(IdVal::<<C as crate::ports::openraft::RaftTypeConfig>::NodeId, Option<InstantOf>>::new_default, (i,), e)
                    implies crate::ports::openraft::quorum_set::VecProgressEntry::id_spec(&e) == i by {}
                assert(<crate::ports::openraft::proposer::LeaderQuorumSet as crate::ports::openraft::quorum_set::QuorumSet>::ids_cond());
                assert forall|t: int| #![trigger leader.clock_progress.entries@[t]] 0 <= t < leader.clock_progress.entries@.len() implies c0.entries@.contains(leader.clock_progress.entries@[t]) || (forall|p: Option<InstantOf>| #[trigger] crate::ports::openraft::coupling::quorum::p_ge(p, leader.clock_progress.entries@[t].val)) by {
                    if !c0.entries@.contains(leader.clock_progress.entries@[t]) { let x = choose|x: <C as crate::ports::openraft::RaftTypeConfig>::NodeId| #[trigger] call_ensures(IdVal::<<C as crate::ports::openraft::RaftTypeConfig>::NodeId, Option<InstantOf>>::new_default, (x,), leader.clock_progress.entries@[t]); }
                }
            }
        }
    }

    /// Update progress when replicated data(logs or snapshot) matches on follower/learner and is
    /// accepted.
    #[verifier::external_body]
    pub(crate) fn try_update_leader_clock(
        config: &mut EngineConfig,
        leader: &mut Leader<LeaderQuorumSet>,
        state: &mut RaftState,
        output: &mut EngineOutput,
        stream_id: StreamId,
        target: <C as crate::ports::openraft::RaftTypeConfig>::NodeId,
        sending_time: InstantOf,
    )
        requires old(leader).wf(),
        ensures state.gs == old(state).gs, state.io_state.log_progress.flushed == old(state).io_state.log_progress.flushed /* [OCH-12] */, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(state).membership_state, state.membership_state), state.membership_state == old(state).membership_state, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), leader.progress == old(leader).progress, leader.wf(), leader.committed_vote == old(leader).committed_vote, leader.last_log_id == old(leader).last_log_id, leader.noop_log_id == old(leader).noop_log_id, *state == *old(state), *config == *old(config), *output == *old(output),   // [O4-7] only the clocks move
            leader.transfer_to == old(leader).transfer_to, leader.clock_progress.quorum_set == old(leader).clock_progress.quorum_set, forall|t: int| 0 <= t < leader.clock_progress.entries.len() ==> old(leader).clock_progress.entries@.contains(#[trigger] leader.clock_progress.entries@[t])
                || ((leader.clock_progress.entries@[t].id == crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&leader.committed_vote.leader_id) || leader.clock_progress.entries@[t].id == target) && leader.clock_progress.entries@[t].val == Some(sending_time)),   // [O4-7] `update_clock`'s per-entry clause ([O8-3d])
    {
        // clock_progress and progress has the same structure but clock_progress does not store stream_id.
        // Thus we need to check stream_id in progress to ensure the stream is correct.

        crate::ports::openraft::shims::tracing::debug!("{}: target: {}, t: {}", func_name!(), &target, sending_time.display());

        if !leader.is_replication_stream_valid(&target, stream_id) {
            return;
        }

        let granted = leader.update_clock(&target, sending_time);

        crate::ports::openraft::shims::tracing::debug!(
            "granted leader vote clock after updating: granted: {}; clock_progress: {}",
            granted.as_ref().map(|x| x.display()).display(),
            leader.clock_progress.display_with(|f, item| {
                write!(f, "{}: {}", item.id, item.val.as_ref().map(|x| x.display()).display())
            })
        );

        // When membership changes, the granted value may revert to a previous value.
        // E.g.: when membership changes from 12345 to {12345,123}:
        // ```
        // Voters: 1 2 3 4 5
        // Value:  1 1 2 2 2 // 2 is granted by a quorum
        //
        // Voters: 1 2 3 4 5
        //         1 2 3
        // Value:  1 1 2 2 2 // 1 is granted by a quorum
        // ```
    }

    /// Update progress when replicated data(logs or snapshot) matches on follower/learner and is
    /// accepted.
    pub(crate) fn update_matching(
        config: &mut EngineConfig,
        leader: &mut Leader<LeaderQuorumSet>,
        state: &mut RaftState,
        output: &mut EngineOutput,
        node_id: <C as crate::ports::openraft::RaftTypeConfig>::NodeId,
        log_id: Option<LogIdOf>,
        inflight_id: Option<InflightId>,
    )
        requires
            crate::ports::openraft::engine::Engine::of_leader(*old(config), *old(leader), *old(state), *old(output)).inv(), old(state).has_room(),   // [O4-3]
            log_id matches Some(m) ==> old(state).lid_in(m),   // [K row 34] the acknowledged id is one this leader sent
            (node_id != old(config).id && log_id is Some) ==> crate::ports::openraft::coupling::stream::held_prev(*old(state), log_id, old(state).gview()),   // [O10-15, K row 34] in its shadow log, at its term
            (node_id == old(config).id && log_id is Some) ==> log_id.unwrap().index as int <= crate::protocol::RaftOR::ghost_log::replay(old(state).glog()).durable_len,   // this node's own: flushed (LFlush)
            node_id != old(config).id ==> old(state).universe().contains(node_id),   // [K row 34]
        ensures crate::ports::openraft::raft_state::RaftState::log_grows_in(old(state), state, crate::ports::openraft::coupling::commit::ack_reads(*old(state), node_id, log_id)), node_id == old(config).id ==> crate::ports::openraft::raft_state::RaftState::log_grows(old(state), state),   // [A20-7] a follower's report is read as its acknowledgement
            crate::ports::openraft::engine::Engine::of_leader(*config, *leader, *state, *output).inv(), state.log_ids == old(state).log_ids,   // [O4-5] the log ids stay
            RaftState::raw_grows(old(state), state), state.io_state.log_progress == old(state).io_state.log_progress,   // [O10-13] the raw history grows; the io cursor is the host's
            output.gsent == old(output).gsent, output.grecvd == old(output).grecvd,   // [A24] nothing handed out or in
    {
        crate::ports::openraft::shims::tracing::debug!("{}: node_id: {}, log_id: {}", func_name!(), node_id, log_id.display());
        let ghost e0 = crate::ports::openraft::engine::Engine::of_leader(*old(config), *old(leader), *old(state), *old(output));   // [O4-3]
        proof { crate::ports::openraft::coupling::quorum::lemma_vp_facts_log_id(); crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); }

        // The value granted by a quorum may not yet be a committed.
        // A committed is **granted** and also is in the current term.
        // [O2, T3] `update_entry_with(&node_id, |entry| ..)` written out (no contract for a `&mut` closure)
        leader.progress.count_update();
        let index = match leader.progress.index(&node_id) {
            Some(index) => index,
            None => {
                // the node does not exist anymore
                proof { crate::ports::openraft::coupling::segment::lemma_prefix_refl(state.glog()); RaftState::lemma_moved_same(*old(state), *state); crate::ports::openraft::engine::Engine::lemma_after_flush(e0, crate::ports::openraft::engine::Engine::of_leader(*config, *leader, *state, *output), 0); }   // [O4-3] only the statistics moved
                return;
            }
        };
        let prev_progress = leader.progress.entries[index].matching.clone();
        leader.progress.entries[index].new_updater(&*config).update_matching(log_id, inflight_id);
        proof { assert(leader.progress.entries@[index as int].id == node_id && (leader.progress.entries@[index as int].matching == prev_progress || (leader.progress.entries@[index as int].matching == log_id && crate::ports::openraft::coupling::quorum::p_gt(log_id, prev_progress)))); }   // [O4-3, S row 34; contract audit, proved] the updater (a returned `&mut` handle, specified with `final`) keeps the id and moves matching up to `log_id`, or leaves it
        let ghost mid_l = *leader;   // [O4-3]
        // [O4-3] (ghost) the acknowledgement: LHandleAppendResponse, where the spec's match index is below it
        let ghost u = state.universe();
        let ghost rec = leader.progress.entries@[index as int].matching != prev_progress && node_id != config.id && (!crate::protocol::RaftOR::ghost_log::replay(state.glog()).match_index.contains_key(crate::ports::openraft::coupling::rank::rank(u, node_id) as u64) || (crate::protocol::RaftOR::ghost_log::replay(state.glog()).match_index[crate::ports::openraft::coupling::rank::rank(u, node_id) as u64] as int) < (log_id.unwrap().index as int));
        proof { if rec { crate::ports::openraft::coupling::rank::lemma_rank_bounds(u, node_id); assert(e0.alpha() == crate::protocol::RaftOR::ghost_log::replay(state.glog())); } }
        let ghost st_r = *state;   // [A20-7]
        state.ghost_append_resp(Ghost(rec), Ghost(crate::ports::openraft::coupling::rank::rank(u, node_id)), Ghost(if log_id is Some { log_id.unwrap().index as int } else { 0 }));
        let ghost st_r2 = *state;   // [A20-7]
        crate::ports::openraft::shims::verus_glue::debug_assert!(leader.progress.entries[index].id == node_id);
        proof { reveal(crate::ports::openraft::engine::Engine::wf); reveal(crate::ports::openraft::engine::Engine::leader_wf); crate::ports::openraft::coupling::quorum::lemma_inv_with_update(e0.leader.unwrap().progress, leader.progress, index as int); }   // [O4-3] B row 16 follows from S row 34
        let quorum_accepted = leader.progress.update_at(index, prev_progress);

        let quorum_accepted = quorum_accepted.clone();
        proof {   // [contract audit, B row 14] the acknowledged id is a log id of the leader's (non-empty) log: the entry's window ends at most one past its last
            reveal(crate::ports::openraft::proposer::leader::ends_le);
            let nl = <Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&leader.last_log_id);
            if let Some(m) = log_id { if m.index == 0 { assert(e0.noop_in(e0.state.gview()) && e0.noop_e(e0.state.gview()) && e0.state.log_ids_agree(e0.state.gview())); } }
            assert(mid_l.progress.entries@[index as int].data.searching_end <= nl);
            assert forall|t: int| #![trigger leader.progress.entries@[t]] 0 <= t < leader.progress.entries@.len() implies leader.progress.entries@[t].data.searching_end <= nl by {
                let k = choose|k: int| 0 <= k < mid_l.progress.entries@.len() && mid_l.progress.entries@[k] == leader.progress.entries@[t];
                if k != index as int { assert(mid_l.progress.entries@[k] == e0.leader.unwrap().progress.entries@[k]); }
            }
        }
        proof {   // [contract audit, S row 43] the updater keeps the entry's reversion flag (off); the update only reorders
            let p0 = e0.leader.unwrap().progress;
            assert forall|j: int| #![trigger mid_l.progress.entries@[j]] 0 <= j < mid_l.progress.entries@.len() implies (mid_l.progress.entries@[j].data.allow_log_reversion ==> p0.entries@[j].data.allow_log_reversion) by {
                if j != index as int { assert(mid_l.progress.entries@[j] == p0.entries@[j]); }
            }
            crate::ports::openraft::proposer::leader::lemma_no_revert_same(mid_l.progress.entries@, p0.entries@);
            crate::ports::openraft::proposer::leader::lemma_no_revert_members(leader.progress.entries@, mid_l.progress.entries@);
        }
        proof { crate::ports::openraft::engine::Engine::lemma_after_ack(e0, mid_l, crate::ports::openraft::engine::Engine::of_leader(*config, *leader, *state, *output), index as int, node_id, log_id, rec); }   // [O4-3]

        crate::ports::openraft::shims::tracing::debug!(
            "after updating progress: quorum_accepted: {}",
            quorum_accepted.display()
        );

        Self::try_commit_quorum_accepted(config, leader, state, output, quorum_accepted);
        proof {   // [A20-7] the growth: nothing before the acknowledgement's recording, the commit after it
            let xs = crate::ports::openraft::coupling::commit::ack_reads(*old(state), node_id, log_id);
            assert(st_r.gs.tl == old(state).gs.tl && st_r.universe() == old(state).universe());
            crate::ports::openraft::coupling::grows::lemma_log_grows_refl(*old(state));
            assert(crate::ports::openraft::raft_state::RaftState::log_grows(old(state), &st_r));
            assert(crate::ports::openraft::raft_state::RaftState::log_grows_in(&st_r, &st_r2, xs));
            crate::ports::openraft::coupling::grows::lemma_log_grows_mid(*old(state), st_r, st_r2, *state, xs);
            if node_id == old(config).id {
                crate::ports::openraft::coupling::grows::lemma_log_grows_trans(*old(state), st_r, st_r2);
                crate::ports::openraft::coupling::grows::lemma_log_grows_trans(*old(state), st_r2, *state);
            }
        }
    }

    /// Commit the log id that is granted(accepted) by a quorum of voters.
    ///
    /// In raft a log that is granted and in the leader term is committed.
    #[verifier::rlimit(60)]
    #[verifier::spinoff_prover]
    pub(crate) fn try_commit_quorum_accepted(config: &mut EngineConfig, leader: &mut Leader<LeaderQuorumSet>, state: &mut RaftState, output: &mut EngineOutput, granted: Option<LogIdOf>)
        requires crate::ports::openraft::engine::Engine::of_leader(*old(config), *old(leader), *old(state), *old(output)).inv(), old(state).has_room(), granted == old(leader).progress.quorum_accepted,   // [O4-3]
        ensures crate::ports::openraft::raft_state::RaftState::log_grows(old(state), state), crate::ports::openraft::engine::Engine::of_leader(*config, *leader, *state, *output).inv(), state.log_ids == old(state).log_ids,   // [O4-5] the log ids stay
            RaftState::raw_grows(old(state), state), state.io_state.log_progress == old(state).io_state.log_progress,   // [O10-13] the raw history grows; the io cursor is the host's
            // [O4-8] a new cluster commit (what `ReplicateCommitted` publishes) is a share recorded at the leader's term
            state.io_state.cluster_committed != old(state).io_state.cluster_committed ==> (state.io_state.cluster_committed.value matches Some(cc)
                && (cc.log_id matches Some(c) ==> crate::ports::openraft::coupling::sends::sent_to(state.glog(), 0, crate::ports::openraft::coupling::sends::ci_msg(crate::protocol::RaftOR::ghost_log::replay(state.glog()), c.index as int)))),
            output.gsent == old(output).gsent, output.grecvd == old(output).grecvd,   // [A24] nothing handed out or in
    {
        let ghost e0 = crate::ports::openraft::engine::Engine::of_leader(*old(config), *old(leader), *old(state), *old(output));   // [O4-3]
        proof { crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); }
        // Only when the log id is proposed by the current leader, it is committed.
        if let Some(ref c) = granted {
        if !state.vote_ref().is_same_leader(c.committed_leader_id()) {
            return;
        }
        }

        let prev_cluster_committed = state.cluster_committed().cloned();

        let committed = LogIOId::new(state.vote_ref().to_committed(), granted.clone());
        state.io_state.cluster_committed.try_update(committed).ok();   // [O3, T3] a `&mut` accessor has no contract: the field is named
        proof {   // [O4-4 (d)] the leader's cluster commit is at its vote
            reveal(crate::ports::openraft::engine::Engine::wf); reveal(crate::ports::openraft::engine::Engine::leader_wf);
            assert(state.vote.data.committed && committed.committed_vote.leader_id == state.vote.data.leader_id);
            crate::ports::openraft::shims::verus_glue::lemma_ref_vote_refl(state.vote.data.leader_id, true);
            assert(<Option<crate::ports::openraft::raft_state::io_state::log_io_id::LogIOId> as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec());
            assert(old(state).cc_le()) by { reveal(crate::ports::openraft::raft_state::RaftState::wf); }
            assert(state.cc_le());
        }

        // Advance the local apply ceiling regardless; it is a no-op when nothing changed.
        proof {   // [contract audit, B row 12, proved] a granted id that moves the commit is this log's, above the commit: it obeys the commit rule
            if crate::ports::openraft::coupling::quorum::p_gt(granted, state.io_state.apply_progress.accepted) {
                reveal(crate::ports::openraft::engine::Engine::wf); reveal(crate::ports::openraft::engine::Engine::leader_wf);
                broadcast use vstd::laws_cmp::group_laws_cmp;
                crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv();
                let g = granted.unwrap();
                if let Some(a0) = e0.state.io_state.apply_progress.accepted { crate::ports::openraft::shims::verus_glue::lemma_log_id_order(g, a0); }
                e0.lemma_commit_guard(g, e0.state.com_index());
                assert(e0.state.log_ids.wf()) by { reveal(crate::ports::openraft::raft_state::RaftState::wf); }
                crate::ports::openraft::coupling::fcommit::lemma_commit_ok_here(e0.state, g);
            }
        }
        state.update_local_committed(&granted);
        // [O4-3] (ghost) the commit: LAdvanceCommitIndex, then the streams' messages again (§2.7)
        let ghost adv = crate::ports::openraft::coupling::quorum::p_gt(granted, e0.state.io_state.apply_progress.accepted);
        proof {
            if adv {   // [S9 §4f] the known-committed entry after the commit: kept, or the active one the commit reached
                assert(state.com_index() == e0.state.com_index() || (granted.unwrap().index as int >= e0.state.eff_index() && state.com_index() == e0.state.eff_index())) by {
                    if state.membership_state.committed != e0.state.membership_state.committed {
                        assert(state.membership_state.committed == e0.state.membership_state.effective);
                        if let Some(e) = crate::ports::openraft::coupling::member::eff_of(e0.state.membership_state).log_id { assert(granted.unwrap().index >= e.index); }
                    }
                }
                e0.lemma_commit_guard(granted.unwrap(), state.com_index()); assert(e0.alpha() == crate::protocol::RaftOR::ghost_log::replay(e0.state.glog()));
            }
            crate::ports::openraft::coupling::rank::lemma_rank_bounds(state.universe(), config.id);
            assert(state.wf()) by { reveal(crate::ports::openraft::engine::Engine::wf); reveal(crate::ports::openraft::raft_state::RaftState::wf); }
        }
        let ghost st_mid = *state;
        state.ghost_advance_commit(Ghost(adv), Ghost(if adv { granted.unwrap().index as int } else { 0 }), Ghost(state.com_index()));
        let ghost st_a = *state;   // [O10-13]
        state.ghost_send_all();
        proof { RaftState::lemma_moved_same(*old(state), st_mid); RaftState::lemma_moved_trans(*old(state), st_mid, st_a); RaftState::lemma_moved_trans(*old(state), st_a, *state); }   // [O10-13] the reply binding's transport
        let ghost o1 = *output;

        // Notify replication only when the cluster-committed log id advanced. The vote component of
        // `cluster_committed` can bump on its own at leadership start with no new committed log id,
        // which must not trigger a broadcast.
        if state.cluster_committed() > prev_cluster_committed.as_ref() {
            output.push_command(Command::ReplicateCommitted {
                committed: state.cluster_committed().cloned(),
            });
        }
        proof { RaftState::lemma_wf_gs(&st_mid, &*state); crate::ports::openraft::engine::Engine::lemma_after_commit(e0, crate::ports::openraft::engine::Engine::of_leader(*config, *leader, *state, *output), if adv { granted.unwrap() } else { arbitrary() }, adv); }   // [O4-3]
        proof {   // [O4-8] the new cluster commit is the granted id, of this leader, at or below the local commit: its share is recorded
            if state.io_state.cluster_committed != old(state).io_state.cluster_committed {
                reveal(crate::ports::openraft::engine::Engine::wf); reveal(crate::ports::openraft::engine::Engine::leader_wf);
                crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv();
                broadcast use vstd::laws_cmp::group_laws_cmp;
                let e1 = crate::ports::openraft::engine::Engine::of_leader(*config, *leader, *state, *output);
                assert(e1.alpha() == crate::protocol::RaftOR::ghost_log::replay(state.glog()));
                if let Some(c) = granted {
                    crate::ports::openraft::shims::verus_glue::lemma_log_id_order(c, c);
                    if let Some(a0) = e0.state.io_state.apply_progress.accepted { crate::ports::openraft::shims::verus_glue::lemma_log_id_order(c, a0); }
                    crate::ports::openraft::coupling::stream::lemma_own_commit_index(*state, c);
                }
            }
        }
    }

    /// Update progress when replicated data(logs or snapshot) does not match the follower/learner
    /// state and is rejected.
    ///
    /// If `inflight_id` is `Some`, the inflight state is reset because the response corresponds
    /// to a replication request with log payload; a stale inflight ID leaves the progress entry
    /// unchanged. If `None`, the response is from an RPC without payload (e.g., heartbeat), and
    /// inflight state is not modified.
    ///
    /// This method intentionally bypasses `VecProgress::update_entry_with()`: when log
    /// reversion is explicitly allowed, [`Updater::update_conflicting()`] may reset
    /// `matching` to `None`. `VecProgress::reset_entry_with()` moves the entry down to
    /// keep the progress ordering, but deliberately does not lower the recorded
    /// quorum-accepted value: a value accepted by a quorum must never be withdrawn.
    pub(crate) fn update_conflicting(
        config: &mut EngineConfig,
        leader: &mut Leader<LeaderQuorumSet>,
        state: &mut RaftState,
        output: &mut EngineOutput,
        target: <C as crate::ports::openraft::RaftTypeConfig>::NodeId,
        conflict: LogIdOf,
        inflight_id: Option<InflightId>,
    )
        requires old(leader).wf(),
            old(config).no_reversion(),   // [contract audit, K8] log reversion is off in the configuration (the entries' half is `Leader::wf`'s)
        ensures state.gs == old(state).gs, state.io_state.log_progress.flushed == old(state).io_state.log_progress.flushed /* [OCH-12] */, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(state).membership_state, state.membership_state), state.membership_state == old(state).membership_state, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), leader.progress.same_values(old(leader).progress), leader.wf(), leader.committed_vote == old(leader).committed_vote, leader.last_log_id == old(leader).last_log_id, leader.noop_log_id == old(leader).noop_log_id, leader.clock_progress == old(leader).clock_progress, *state == *old(state), *config == *old(config), *output == *old(output),   // [O4-7] under K8 only the search bounds move
    {
        // [O2, T3] `reset_entry_with(&target, |entry| ..)` written out
        let index = match leader.progress.index(&target) {
            Some(index) => index,
            None => {
                return;
            }
        };
        let prev_progress = leader.progress.entries[index].matching.clone();
        {
            let mut updater = Updater::new(&*config, &mut leader.progress.entries[index]);
            updater.update_conflicting(conflict.index(), inflight_id);
        }
        proof { assert(leader.progress.entries[index as int].id == target); }   // [O3, B row 11; contract audit, proved] the updater keeps the id (`final`)
        crate::ports::openraft::shims::verus_glue::debug_assert!(leader.progress.entries[index].id == target);
        proof {   // [O3, B row 16; contract audit, proved] the updater keeps the matching or resets it to the bottom
            crate::ports::openraft::coupling::quorum::lemma_vp_facts_log_id();
            assert(<Option<crate::ports::openraft::type_config::alias::LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&crate::ports::openraft::quorum_set::VecProgressEntry::progress_spec(&leader.progress.entries[index as int]), &prev_progress) matches Some(core::cmp::Ordering::Less | core::cmp::Ordering::Equal));
        }
        proof {   // [O4-7, S row 43; contract audit, proved 2026-12-14] with log reversion off (the configuration's flag: K8, required; the entry's: `Leader::wf`) the updater keeps the entry's matching
            reveal(crate::ports::openraft::proposer::leader::no_revert);
            assert(!old(leader).progress.entries@[index as int].data.allow_log_reversion);
            assert(leader.progress.entries@[index as int].id == target && leader.progress.entries@[index as int].matching == prev_progress);
        }
        let ghost mid_p = leader.progress;   // [O4-7]
        leader.progress.reset_at(index, prev_progress);
        proof {   // [contract audit, B row 14] a conflict only lowers the entry's window; the reset only reorders
            reveal(crate::ports::openraft::proposer::leader::ends_le);
            let nl = <Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&leader.last_log_id);
            assert forall|t: int| #![trigger leader.progress.entries@[t]] 0 <= t < leader.progress.entries@.len() implies leader.progress.entries@[t].data.searching_end <= nl by {
                let k = choose|k: int| 0 <= k < mid_p.entries@.len() && mid_p.entries@[k] == leader.progress.entries@[t];
                assert(mid_p.entries@[k].data.searching_end <= old(leader).progress.entries@[k].data.searching_end);
            }
        }
        proof {   // [contract audit, S row 43] the updater only clears the entry's reversion flag; the reset only reorders
            assert forall|j: int| #![trigger mid_p.entries@[j]] 0 <= j < mid_p.entries@.len() implies (mid_p.entries@[j].data.allow_log_reversion ==> old(leader).progress.entries@[j].data.allow_log_reversion) by {
                if j != index as int { assert(mid_p.entries@[j] == old(leader).progress.entries@[j]); }
            }
            crate::ports::openraft::proposer::leader::lemma_no_revert_same(mid_p.entries@, old(leader).progress.entries@);
            crate::ports::openraft::proposer::leader::lemma_no_revert_members(leader.progress.entries@, mid_p.entries@);
        }
        proof {   // [O4-7] the values kept
            assert(leader.progress.same_values(old(leader).progress)) by { broadcast use vstd::laws_cmp::group_laws_cmp; assert(crate::ports::openraft::quorum_set::VecProgressEntry::progress_spec(&mid_p.entries@[index as int]) == prev_progress); }
            crate::ports::openraft::coupling::quorum::lemma_inv_values(old(leader).progress, leader.progress);
        }
    }

    /// Enable one-time replication reset for a specific node upon log reversion detection.
    ///
    /// This method sets a flag to allow the replication process to be reset once for the specified
    /// target node when a log reversion is detected. This is typically used to handle scenarios
    /// where a follower node's log has unexpectedly reverted to a previous state.
    ///
    /// # Behavior
    ///
    /// - Sets the `reset_on_reversion` flag to `true` for the specified node in the leader's
    ///   progress tracker.
    /// - This flag will be consumed upon the next log reversion detection, allowing for a one-time
    ///   reset.
    /// - If the node is not found in the progress tracker, this method ignore it.
    pub(crate) fn allow_next_revert(config: &mut EngineConfig, leader: &mut Leader<LeaderQuorumSet>, state: &mut RaftState, output: &mut EngineOutput, target: <C as crate::ports::openraft::RaftTypeConfig>::NodeId, allow: bool) -> Result<(), NodeNotFound<<C as crate::ports::openraft::RaftTypeConfig>::NodeId>>
        requires !allow,   // [contract audit, K8] the entry's half of "no log reversion": allowing a revert is outside the gate (`Leader::no_reversion`; no verified step calls this)
        ensures state.gs == old(state).gs, state.io_state.log_progress.flushed == old(state).io_state.log_progress.flushed /* [OCH-12] */, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(state).membership_state, state.membership_state), state.membership_state == old(state).membership_state, crate::ports::openraft::coupling::view::out_frame(*old(output), *output),
    {
        // [O2, T3] `update_data_with(&target, |data| ..)` written out
        let index = leader.progress.index(&target);

        if let Some(index) = index {
            leader.progress.entries[index].data.allow_log_reversion = allow;
        }

        if index.is_none() {
            crate::ports::openraft::shims::tracing::warn_!(
                "target node {} not found in progress tracker, when {}",
                target,
                func_name!()
            );
            return Err(NodeNotFound::new(target, Operation::AllowNextRevert));
        }

        Ok(())
    }

    /// Update replication progress when a response is received.
    pub(crate) fn update_progress(
        config: &mut EngineConfig,
        leader: &mut Leader<LeaderQuorumSet>,
        state: &mut RaftState,
        output: &mut EngineOutput,
        target: <C as crate::ports::openraft::RaftTypeConfig>::NodeId,
        stream_id: StreamId,
        repl_res: Result<ReplicationResult, String>,
        inflight_id: Option<InflightId>,
    )
        requires crate::ports::openraft::engine::Engine::of_leader(*old(config), *old(leader), *old(state), *old(output)).inv(), old(state).has_room(), old(state).ack_ok(old(config).id, target, repl_res),   // [O4-3; K row 34]
            old(config).no_reversion(),   // [contract audit, K8] log reversion is off in the configuration
        ensures crate::ports::openraft::raft_state::RaftState::log_grows_in(old(state), state, crate::ports::openraft::coupling::commit::progress_reads(*old(state), target, repl_res)), crate::ports::openraft::engine::Engine::of_leader(*config, *leader, *state, *output).inv(),   // [O4-7]; [A20-7] a match is read as the follower's acknowledgement
            output.gsent == old(output).gsent, output.grecvd == old(output).grecvd,   // [A24] nothing handed out or in
    {
        let ghost e0 = crate::ports::openraft::engine::Engine::of_leader(*config, *leader, *state, *output);   // [O4-7]
        let ghost rr = repl_res;   // [A20-7]
        crate::ports::openraft::shims::tracing::debug!(
            "{}: target: {}, stream_id: {}, result: {}, inflight_id: {}, current progresses: {}",
            func_name!(),
            target,
            stream_id,
            repl_res.display(),
            inflight_id.display(),
            leader.progress
        );

        if !leader.is_replication_stream_valid(&target, stream_id) {
            return;
        }

        match repl_res {
            Ok(p) => match p.0 {
                Ok(matching) => {
                    Self::update_matching(config, leader, state, output, target, matching, inflight_id);
                }
                Err(conflict) => {
                    proof { reveal(crate::ports::openraft::engine::Engine::wf); reveal(crate::ports::openraft::engine::Engine::leader_wf); }
                    Self::update_conflicting(config, leader, state, output, target, conflict, inflight_id);
                    proof { crate::ports::openraft::engine::Engine::lemma_inv_leader_same(e0, crate::ports::openraft::engine::Engine::of_leader(*config, *leader, *state, *output)); }   // [O4-7]
                }
            },
            Err(err_str) => {
                crate::ports::openraft::shims::tracing::warn_!("update progress error: {}", err_str);

                // Reset inflight state and it will retry.
                if let Some(index) = leader.progress.index(&target) {
                    leader.progress.entries[index].data.inflight = Inflight::None;
                    proof {   // [O4-7] the inflight data is no part of the invariant
                        reveal(crate::ports::openraft::engine::Engine::wf); reveal(crate::ports::openraft::engine::Engine::leader_wf);
                        assert(leader.progress.same_values(e0.leader.unwrap().progress)) by { assert(leader.progress.entries@[index as int].matching == e0.leader.unwrap().progress.entries@[index as int].matching); }
                        crate::ports::openraft::proposer::leader::lemma_no_revert_same(leader.progress.entries@, e0.leader.unwrap().progress.entries@);   // [contract audit, S row 43] the flags stay
                        crate::ports::openraft::coupling::quorum::lemma_inv_values(e0.leader.unwrap().progress, leader.progress);
                        crate::ports::openraft::engine::Engine::lemma_inv_leader_same(e0, crate::ports::openraft::engine::Engine::of_leader(*config, *leader, *state, *output));
                    }
                }
            }
        };

        // The purge job may be postponed because a replication task is using them.
        // Thus, we just try again to purge when progress is updated.
        let ghost st1 = *state;   // [A20-7]
        let ghost e_p = crate::ports::openraft::engine::Engine::of_leader(*config, *leader, *state, *output);   // [O4-5]
        proof { reveal(crate::ports::openraft::engine::Engine::wf); reveal(crate::ports::openraft::engine::Engine::leader_wf); reveal(RaftState::wf); }
        Self::try_purge_log(config, leader, state, output);
        proof { crate::ports::openraft::engine::Engine::lemma_inv_purge(e_p, crate::ports::openraft::engine::Engine::of_leader(*config, *leader, *state, *output)); }   // [O4-5] the purge is a view
        proof {   // [A20-7] the growth: the match's acknowledgement (or nothing), then the purge
            let xs = crate::ports::openraft::coupling::commit::progress_reads(*old(state), target, rr);
            if !(rr matches Ok(p) && p.0 is Ok) { crate::ports::openraft::coupling::grows::lemma_log_grows_is_in(*old(state), st1, xs); }
            assert(crate::ports::openraft::raft_state::RaftState::log_grows_in(old(state), &st1, xs));
            crate::ports::openraft::coupling::grows::lemma_log_grows_is_in(st1, *state, xs);
            crate::ports::openraft::coupling::grows::lemma_log_grows_in_trans(*old(state), st1, *state, xs);
        }
    }

    /// Update replication streams to reflect replication progress change.
    #[verifier::loop_isolation(false)]
    pub(crate) fn rebuild_replication_streams(config: &mut EngineConfig, leader: &mut Leader<LeaderQuorumSet>, state: &mut RaftState, output: &mut EngineOutput, close_old: bool)
        requires leader.wf(),
            crate::ports::openraft::coupling::member::entries_noded(old(leader).progress.entries@, crate::ports::openraft::coupling::member::eff_mem(*old(state))),   // [contract audit, B row 13] every target is one of the effective membership's nodes
        ensures state.gs == old(state).gs, state.io_state.log_progress.flushed == old(state).io_state.log_progress.flushed /* [OCH-12] */, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(state).membership_state, state.membership_state), state.membership_state == old(state).membership_state, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), leader.progress.same_values(old(leader).progress),   // [O4-3]
            *state == *old(state), *config == *old(config), leader.wf(), leader.committed_vote == old(leader).committed_vote, leader.last_log_id == old(leader).last_log_id, leader.transfer_to == old(leader).transfer_to, leader.noop_log_id == old(leader).noop_log_id, leader.clock_progress == old(leader).clock_progress,
    {
        let mut targets = vec![];

        let membership = state.membership_state.effective();

        let n = leader.progress.entries.len();
        for idx in 0..n
            invariant state.gs == old(state).gs, state.io_state.log_progress.flushed == old(state).io_state.log_progress.flushed /* [OCH-12] */, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(state).membership_state, state.membership_state), state.membership_state == old(state).membership_state, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), leader.progress.entries.len() == n, leader.progress.voter_count == old(leader).progress.voter_count, leader.clock_progress == old(leader).clock_progress, leader.progress.quorum_accepted == old(leader).progress.quorum_accepted, leader.progress.quorum_set == old(leader).progress.quorum_set, forall|j: int| 0 <= j < n ==> (#[trigger] leader.progress.entries@[j]).id == old(leader).progress.entries@[j].id && leader.progress.entries@[j].matching == old(leader).progress.entries@[j].matching && leader.progress.entries@[j].data.searching_end == old(leader).progress.entries@[j].data.searching_end && leader.progress.entries@[j].data.allow_log_reversion == old(leader).progress.entries@[j].data.allow_log_reversion, leader.committed_vote == old(leader).committed_vote, leader.last_log_id == old(leader).last_log_id, leader.transfer_to == old(leader).transfer_to, leader.noop_log_id == old(leader).noop_log_id, leader.clock_progress == old(leader).clock_progress, state.vote == old(state).vote, state.log_ids == old(state).log_ids, state.membership_state == old(state).membership_state, state.io_state == old(state).io_state, *config == *old(config),
        {
            let ghost id0 = leader.progress.entries@[idx as int].id;   // [contract audit, B row 13]
            proof { assert(crate::ports::openraft::coupling::member::eff_mem(*state).nodes@.contains_key(id0)) by { assert(id0 == old(leader).progress.entries@[idx as int].id); } }
            let item = &mut leader.progress.entries[idx];
            if item.id != config.id {
                if close_old {
                    item.data.inflight = Inflight::None;
                }

                let target_node_ref = membership.get_node(&item.id);   // [O3, T3] the result named for the proof after it
                proof { broadcast use vstd::laws_cmp::group_laws_cmp; assert(item.id == id0); assert(target_node_ref is Some); }   // [O3, B row 13, proved 2026-12-05] every entry is one of the effective membership's nodes (`entries_noded`)
                let target_node = target_node_ref.unwrap_glue().clone();

                targets.push(TargetProgress {
                    target: item.id.clone(),
                    target_node,
                    progress: item.clone(),
                });
            }
        }
        proof {
            crate::ports::openraft::coupling::quorum::lemma_inv_values(old(leader).progress, leader.progress);   // [O4-3] only the entries' inflight state changed
            reveal(crate::ports::openraft::proposer::leader::ends_le);   // [contract audit, B row 14] the windows stay
            assert forall|j: int| #![trigger leader.progress.entries@[j]] 0 <= j < leader.progress.entries@.len() implies leader.progress.entries@[j].data.searching_end <= <Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&leader.last_log_id) by {
                assert(old(leader).progress.entries@[j].data.searching_end <= <Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&old(leader).last_log_id));
            }
            crate::ports::openraft::proposer::leader::lemma_no_revert_same(leader.progress.entries@, old(leader).progress.entries@);   // [contract audit, S row 43] the flags stay
        }
        output.push_command(Command::RebuildReplicationStreams {
            leader_vote: leader.committed_vote.clone(),
            targets,
            close_old_streams: close_old,
        });
    }

    /// Initiate replication for every target that is not sending data in flight.
    ///
    /// `send_none` specifies whether to force to send a message even when there is no data to send.
    #[verifier::loop_isolation(false)]
    pub(crate) fn initiate_replication(config: &mut EngineConfig, leader: &mut Leader<LeaderQuorumSet>, state: &mut RaftState, output: &mut EngineOutput)
        requires leader.wf(),
            leader.last_log_id == state.log_ids.last_spec(),   // [contract audit, B row 14] the leader's last log id is the log's
            state.log_ids.wf(), state.log_ids.last_index_view() < u64::MAX, state.probe_ok(),   // [contract audit, B row 15] (`next_send`)
        ensures state.gs == old(state).gs, state.io_state.log_progress.flushed == old(state).io_state.log_progress.flushed /* [OCH-12] */, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(state).membership_state, state.membership_state), state.membership_state == old(state).membership_state, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), leader.progress.same_values(old(leader).progress),   // [O4-3]
            leader.wf(), leader.committed_vote == old(leader).committed_vote, leader.last_log_id == old(leader).last_log_id, leader.transfer_to == old(leader).transfer_to, leader.noop_log_id == old(leader).noop_log_id, leader.clock_progress == old(leader).clock_progress, state.vote == old(state).vote, state.log_ids == old(state).log_ids, state.membership_state == old(state).membership_state, state.io_state == old(state).io_state, *config == *old(config),
    {
        crate::ports::openraft::shims::tracing::debug!("{}: progress: {:?}", func_name!(), leader.progress);

        let n = leader.progress.entries.len();
        for idx in 0..n
            invariant state.gs == old(state).gs, state.io_state.log_progress.flushed == old(state).io_state.log_progress.flushed /* [OCH-12] */, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(state).membership_state, state.membership_state), state.membership_state == old(state).membership_state, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), leader.progress.entries.len() == n, leader.progress.voter_count == old(leader).progress.voter_count, leader.clock_progress == old(leader).clock_progress, leader.progress.quorum_accepted == old(leader).progress.quorum_accepted, leader.progress.quorum_set == old(leader).progress.quorum_set, forall|j: int| 0 <= j < n ==> (#[trigger] leader.progress.entries@[j]).id == old(leader).progress.entries@[j].id && leader.progress.entries@[j].matching == old(leader).progress.entries@[j].matching && leader.progress.entries@[j].data.searching_end == old(leader).progress.entries@[j].data.searching_end && leader.progress.entries@[j].data.allow_log_reversion == old(leader).progress.entries@[j].data.allow_log_reversion, leader.committed_vote == old(leader).committed_vote, leader.last_log_id == old(leader).last_log_id, leader.transfer_to == old(leader).transfer_to, leader.noop_log_id == old(leader).noop_log_id, leader.clock_progress == old(leader).clock_progress, state.vote == old(state).vote, state.log_ids == old(state).log_ids, state.membership_state == old(state).membership_state, state.io_state == old(state).io_state, *config == *old(config),
        {
            let item = &mut leader.progress.entries[idx];
            // TODO: update matching should be done here for leader
            //       or updating matching should be queued in commands?
            // [O2, T3] `continue` in a `for` loop (Verus): the rest of the body under the condition
            if item.id != config.id {
                let target = item.id.clone();
                proof {   // [contract audit, B row 14, proved] the entry's window is the one the leader invariant bounds (`ends_ok`)
                    reveal(crate::ports::openraft::proposer::leader::ends_le);
                    assert(old(leader).progress.entries@[idx as int].data.searching_end <= <Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&old(leader).last_log_id));
                }
                let t = item.next_send(state, MAX_ENTRIES_PER_PROBE);
                crate::ports::openraft::shims::tracing::debug!("next send: target: {}, send: {:?}", target, t);

                match t {
                    Ok(inflight) => {
                        let leader_vote = leader.committed_vote.clone();
                        proof { assert(!(*inflight is None)); }   // [contract audit, B row 15, proved] `next_send` hands out a non-empty inflight
                        Self::send_to_target(output, leader_vote, &target, inflight);
                    }
                    Err(e) => {
                        crate::ports::openraft::shims::tracing::debug!("no data to replicate for node-{}: current inflight: {:?}", target, e,);
                    }
                }
            }
        }
        proof {
            crate::ports::openraft::coupling::quorum::lemma_inv_values(old(leader).progress, leader.progress);   // [O4-3] only the entries' inflight state changed
            reveal(crate::ports::openraft::proposer::leader::ends_le);   // [contract audit, B row 14] the windows stay
            assert forall|j: int| #![trigger leader.progress.entries@[j]] 0 <= j < leader.progress.entries@.len() implies leader.progress.entries@[j].data.searching_end <= <Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&leader.last_log_id) by {
                assert(old(leader).progress.entries@[j].data.searching_end <= <Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&old(leader).last_log_id));
            }
            crate::ports::openraft::proposer::leader::lemma_no_revert_same(leader.progress.entries@, old(leader).progress.entries@);   // [contract audit, S row 43] the flags stay
        }
    }

    pub(crate) fn send_to_target(
        output: &mut EngineOutput,
        leader_vote: CommittedVoteOf,
        target: &<C as crate::ports::openraft::RaftTypeConfig>::NodeId,
        inflight: &Inflight,
    )
        requires !(*inflight is None),   // [B row] `next_send` never hands out an empty inflight
        ensures crate::ports::openraft::coupling::view::out_frame(*old(output), *output),
    {
        match inflight {
            Inflight::None => crate::ports::openraft::shims::verus_glue::unreachable!("no data to send"),
            Inflight::Probe {
                log_id_range,
                inflight_id,
            } => {
                let req = Replicate::new_probe(log_id_range.clone(), *inflight_id);
                output.push_command(Command::Replicate {
                    target: target.clone(),
                    req,
                });
            }
            Inflight::Snapshot { inflight_id } => {
                output.push_command(Command::ReplicateSnapshot {
                    leader_vote,
                    target: target.clone(),
                    inflight_id: *inflight_id,
                });
            }
            Inflight::LogsSince { prev, inflight_id } => {
                let req = Replicate::new_logs_since(prev.clone(), *inflight_id);
                output.push_command(Command::Replicate {
                    target: target.clone(),
                    req,
                });
            }
        };
    }

    /// Try to run a pending purge job if no tasks are using the logs to be purged.
    ///
    /// Purging logs involves concurrent log accesses by replication tasks and purging tasks.
    /// Therefore, it is a method of ReplicationHandler.
    #[verifier::loop_isolation(false)]
    pub(crate) fn try_purge_log(config: &mut EngineConfig, leader: &mut Leader<LeaderQuorumSet>, state: &mut RaftState, output: &mut EngineOutput)
        ensures state.gs == old(state).gs, state.io_state.log_progress.flushed == old(state).io_state.log_progress.flushed /* [OCH-12] */, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(state).membership_state, state.membership_state), state.membership_state == old(state).membership_state, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), state.vote == old(state).vote, state.membership_state == old(state).membership_state, state.io_state == old(state).io_state, *config == *old(config),
            *leader == *old(leader),
            (old(state).wf() && old(state).snap_in() && old(state).has_room()) ==> (state.log_ids == old(state).log_ids || (old(state).purge_upto matches Some(u) && crate::ports::openraft::coupling::view::purged_by(old(state).log_ids, state.log_ids, u))),   // [O4-5] a purge to the target, or nothing
            *state == (RaftState { log_ids: state.log_ids, ..*old(state) }),
    {
        crate::ports::openraft::shims::tracing::debug!(
            "try_purge_log: last_purged_log_id: {}, purge_upto: {}",
            state.last_purged_log_id().display(),
            state.purge_upto().display()
        );

        if state.purge_upto() <= state.last_purged_log_id() {
            crate::ports::openraft::shims::tracing::debug!("no need to purge, return");
            return;
        }

        // Safe unwrap(): it greater than an Option thus it must be a Some()
        let purge_upto = state.purge_upto().unwrap_glue().clone();

        // Check if any replication task is going to use the log that is going to purge.
        let mut in_use = false;
        for item in leader.progress.entries.iter() {
            if item.is_log_range_inflight(&purge_upto) {
                crate::ports::openraft::shims::tracing::debug!("log {} is in use by {}", purge_upto, item.id);
                in_use = true;
            }
        }

        if in_use {
            // Logs to purge is in use, postpone purging.
            crate::ports::openraft::shims::tracing::debug!("cannot purge: {} is in use", purge_upto);
            return;
        }

        LogHandler::purge_log(config, state, output);
    }

    // TODO: replication handler should provide the same API for both locally and remotely log
    // writing.       This may simplify upper level accessing.
    /// Update the progress of local log to `upto`(inclusive).
    ///
    /// Writing to local log store does not have to wait for a replication response from remote
    /// nodes. Thus, it can just be done in a fast-path.
    #[verifier::rlimit(30)]   // [A20-7] the growth now states the view too
    pub(crate) fn update_local_progress(config: &mut EngineConfig, leader: &mut Leader<LeaderQuorumSet>, state: &mut RaftState, output: &mut EngineOutput, upto: Option<LogIdOf>)
        requires crate::ports::openraft::engine::Engine::of_leader(*old(config), *old(leader), *old(state), *old(output)).inv(), old(state).has_room(), upto matches Some(m) ==> old(state).lid_in(m),   // [O4-3; K row 35] a flushed io of this leader names a log id of its log
        ensures crate::ports::openraft::raft_state::RaftState::log_grows(old(state), state), crate::ports::openraft::engine::Engine::of_leader(*config, *leader, *state, *output).inv(),
            RaftState::raw_grows(old(state), state), state.io_state.log_progress == old(state).io_state.log_progress,   // [O10-13]
            output.gsent == old(output).gsent, output.grecvd == old(output).grecvd,   // [A24] nothing handed out or in
    {
        crate::ports::openraft::shims::tracing::debug!("{}: upto: {}", func_name!(), upto.display());

        if upto.is_none() {
            return;
        }

        let id = config.id.clone();

        // The leader may not be in membership anymore
        if let Some(entry) = leader.progress.try_get(&id) {
            crate::ports::openraft::shims::tracing::debug!("update progress: self_matching: {}", entry.matching().display());

            if entry.matching() >= upto.as_ref() {
                return;
            }
        }

        let inflight_id = InflightId::new(0);

        // [O2, T3] `update_data_with(&id, |data| ..).is_some()` written out
        if let Some(index) = leader.progress.index(&id) {
            // TODO: It should be state.last_log_id() but None is ok.
            let ghost e0 = crate::ports::openraft::engine::Engine::of_leader(*config, *leader, *state, *output);   // [O4-3]
            proof { assert(e0.alpha() == crate::protocol::RaftOR::ghost_log::replay(state.glog())); assert(state.log_ids_agree(state.gview())); }
            state.ghost_flush_to(Ghost(upto.unwrap().index as int));   // [O4-3] LFlush: this node's log is durable up to `upto`
            let ghost st_f = *state;   // [A20-7]
            leader.progress.entries[index].data.inflight = Inflight::probe(None, upto.clone(), inflight_id);
            proof { crate::ports::openraft::engine::Engine::lemma_after_flush(e0, crate::ports::openraft::engine::Engine::of_leader(*config, *leader, *state, *output), upto.unwrap().index as int); }   // [O4-3]
            Self::update_matching(config, leader, state, output, id, upto, Some(inflight_id));
            proof { crate::ports::openraft::coupling::grows::lemma_log_grows_trans(*old(state), st_f, *state); }   // [A20-7] this node's own progress records no receipt
        }
    }

}

} // verus!
