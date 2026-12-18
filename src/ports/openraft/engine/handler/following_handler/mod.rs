//! Port of openraft `openraft/src/engine/handler/following_handler/mod.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::type_config_impl::C;
use std::sync::Arc;

use crate::ports::openraft::shims::display_more::DisplayOptionExt;
use crate::ports::openraft::shims::display_more::DisplaySliceExt;

use crate::ports::openraft::RaftState;
use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::batch::Batch;
use crate::ports::openraft::core::sm;
use crate::ports::openraft::engine::Command;
use crate::ports::openraft::engine::Condition;
use crate::ports::openraft::engine::EngineConfig;
use crate::ports::openraft::engine::EngineOutput;
use crate::ports::openraft::engine::handler::log_handler::LogHandler;
use crate::ports::openraft::engine::handler::server_state_handler::ServerStateHandler;
use crate::ports::openraft::engine::handler::snapshot_handler::SnapshotHandler;
use crate::ports::openraft::entry::RaftEntry;
use crate::ports::openraft::entry::raft_entry_ext::RaftEntryExt;
use crate::ports::openraft::errors::ConflictingLogId;
use crate::ports::openraft::errors::RejectAppendEntries;
use crate::ports::openraft::log_id::option_raft_log_id_ext::OptionRaftLogIdExt;
use crate::ports::openraft::raft_state::IOId;
use crate::ports::openraft::raft_state::LogStateReader;
use crate::ports::openraft::raft_state::io_state::log_io_id::LogIOId;
use crate::ports::openraft::storage::RaftStateMachine;
use crate::ports::openraft::type_config::alias::CommittedVoteOf;
use crate::ports::openraft::type_config::alias::LogIdOf;
use crate::ports::openraft::type_config::alias::SmSnapshotOf;
use crate::ports::openraft::type_config::alias::StoredMembershipOf;
use crate::ports::openraft::vote::raft_vote::RaftVoteExt;
use vstd::prelude::*;
use crate::ports::openraft::shims::verus_glue::UnwrapGlue;

verus! {

broadcast use {crate::ports::openraft::coupling::grows::group_log_grows, crate::protocol::ghost_log_exec::group_grows}; // [O11] the step contract's growth, chained; [OCH-5] the storage record's growth through the output frame


#[cfg(test)]
mod append_entries_test;
#[cfg(test)]
mod do_append_entries_test;
#[cfg(test)]
mod install_snapshot_test;
#[cfg(test)]
mod truncate_logs_test;
#[cfg(test)]
mod update_committed_membership_test;

/// Receive replication request and deal with them.
///
/// It mainly implements the logic of a follower/learner
pub struct FollowingHandler<'x>
{
    /// The Leader this Acceptor (Follower/Leaner) currently following.
    pub leader_vote: CommittedVoteOf,

    pub config: &'x mut EngineConfig,
    pub state: &'x mut RaftState,
    pub output: &'x mut EngineOutput,
}

impl FollowingHandler<'_>
{
    /// Append entries to follower/learner.
    ///
    /// Also clean conflicting entries and update membership state.
    #[verifier::spinoff_prover]
    pub(crate) fn append_entries(leader_vote: &CommittedVoteOf, config: &mut EngineConfig, state: &mut RaftState, output: &mut EngineOutput, prev_log_id: Option<LogIdOf>, mut entries: Vec<<C as crate::ports::openraft::RaftTypeConfig>::Entry>)
        requires
            state.wf(), leader_vote.leader_id == state.vote.data.leader_id, state.vote.data.committed,
            state.probe_ok(), state.log_ids.last_index_view() < u64::MAX,   // [contract audit, S row 27] (`truncate_logs`) the log's leaders do not decrease; the last index has room
            // [B row] the entries follow `prev` consecutively and ascend; the leader's vote is at least the accepted io's; a prev below the commit is at most the committed id (S4)
            entries.len() > 0 ==> entries[0].log_id_spec().index == <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&prev_log_id),
            forall|i: int, j: int| #![trigger entries[i], entries[j]] 0 < i < entries.len() && j == i - 1 ==> <LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&(entries[i]).log_id_spec(), &entries[j].log_id_spec()) == Some(core::cmp::Ordering::Greater),
            state.accept_vote_ok(*leader_vote),
            forall|i: int| 0 <= i < entries.len() && (#[trigger] entries[i]).log_id_spec().index < <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&state.io_state.apply_progress.accepted) ==> <Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some(entries[i].log_id_spec()), &state.io_state.apply_progress.accepted) matches Some(core::cmp::Ordering::Less | core::cmp::Ordering::Equal),
            // [contract audit, B row 26] what the batch after the conflict point needs: the request's indices consecutive,
            // below `u64::MAX`, above term 0 above index 0 (K row 36, `append_request_ok`), its ids agreeing with this
            // log where it must know them (B row 37), its first entry's leader at least the prev's (K row 36); the prev
            // present (`ensure_log_consecutive`); the state's invariant clauses on the commit and the memberships
            forall|i: int, j: int| #![trigger entries[i], entries[j]] 0 < i < entries.len() && j == i - 1 ==> (entries[i]).log_id_spec().index == entries[j].log_id_spec().index + 1,
            forall|i: int| 0 <= i < entries.len() ==> (#[trigger] entries[i]).log_id_spec().index < u64::MAX,
            forall|i: int| 0 <= i < entries.len() ==> ((#[trigger] entries[i]).log_id_spec().index > 0 ==> entries[i].log_id_spec().leader_id.term > 0),
            forall|i: int| 0 <= i < entries.len() ==> state.ids_agree_at((#[trigger] entries[i]).log_id_spec()),
            prev_log_id matches Some(p) ==> crate::ports::openraft::coupling::follow::present_at(*state, p) && state.ids_agree_at(p),
            prev_log_id matches Some(p) ==> (entries.len() > 0 ==> crate::ports::openraft::coupling::quorum::p_ge(entries[0].log_id_spec().leader_id, p.leader_id)),
            state.commit_in(), state.mem_ids_in(),
        ensures crate::ports::openraft::raft_state::RaftState::log_grows(old(state), state), state.gs == old(state).gs, state.io_state.log_progress.flushed == old(state).io_state.log_progress.flushed /* [OCH-12] */, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), state.io_state.log_progress.accepted is Some,
            (forall|i: int| 0 <= i < entries@.len() ==> !(#[trigger] entries@[i]).has_membership_spec()) ==> crate::ports::openraft::coupling::member::mem_revert(old(state).membership_state, state.membership_state),   // [O8-3]
            (old(state).reader_ok() && old(state).log_ids.last_index_view() < u64::MAX) ==> ({   // [O8-3d] the cut at the first conflict, then the batch's last two membership entries
                let fc = crate::ports::openraft::coupling::follow::first_conflict(*old(state), entries@, 0);
                &&& fc == entries.len() ==> state.membership_state == old(state).membership_state
                &&& fc < entries.len() ==> crate::ports::openraft::coupling::member::mem_appended(crate::ports::openraft::coupling::member::mem_cut_if(old(state).membership_state, entries@[fc].log_id.index as int, old(state).log_ids.at_view(entries@[fc].log_id.index as int) is Some), state.membership_state, entries@.subrange(fc, entries.len() as int))
                // B row 25: a conflicting entry lies above the committed membership
                &&& fc < entries.len() ==> entries@[fc].log_id.index as int >= <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&(*old(state).membership_state.committed).log_id)
            }),
            state.vote == old(state).vote, state.io_state.apply_progress == old(state).io_state.apply_progress,   // [O4-4]
            (old(state).reader_ok() && old(state).log_ids.last_index_view() < u64::MAX) ==> ({   // [OCH-5] what went on the storage record: nothing when every entry was present, else, last, the append of the entries from the first conflict on
                let fc = crate::ports::openraft::coupling::follow::first_conflict(*old(state), entries@, 0);
                &&& fc == entries.len() ==> output.gstore == old(output).gstore
                &&& fc < entries.len() ==> output.gstore@@.len() > 0 && (output.gstore@@.last() matches Command::AppendEntries { entries: e, .. } && e@ == entries@.subrange(fc, entries@.len() as int))
            }),
            state.log_ids.wf(), crate::ports::openraft::shims::verus_glue::io_vote_le(state.io_state.log_progress.accepted, IOId::of_vote_spec(state.vote.data)), *config == *old(config), state.io_state.cluster_committed == old(state).io_state.cluster_committed,   // [O4-4] the log ids' and the io's parts of the state's invariant
            state.io_state.log_progress.accepted == crate::ports::openraft::coupling::follow::acc_io_after(old(state).io_state.log_progress.accepted, *leader_vote, prev_log_id, entries@),   // [O4-4] the greater accepted io
            (old(state).reader_ok() && old(state).log_ids.last_index_view() < u64::MAX) ==> (state.log_ids.purged == old(state).log_ids.purged
                && (crate::ports::openraft::coupling::follow::first_conflict(*old(state), entries@, 0) == entries.len() ==> state.log_ids == old(state).log_ids)
                && (crate::ports::openraft::coupling::follow::first_conflict(*old(state), entries@, 0) < entries.len() ==> crate::ports::openraft::coupling::follow::accepted_ids(old(state).log_ids, state.log_ids, entries@, crate::ports::openraft::coupling::follow::first_conflict(*old(state), entries@, 0)))),
    {
        proof { crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); }
        crate::ports::openraft::shims::tracing::debug!(
            "{}: local last_log_id: {}, request: prev_log_id: {}, entries: {}",
            func_name!(),
            state.last_log_id().display(),
            prev_log_id.display(),
            entries.display(),
        );

        if let Some(first_ent) = entries.first() {
            crate::ports::openraft::shims::verus_glue::debug_assert!(first_ent.index() == prev_log_id.next_index());
        }

        let last_log_id = match entries.as_slice().last() { Some(ent) => Some(ent.log_id()), None => None };   // [O4-4, T3] `Option::map` with a closure written as a match
        proof { assert(last_log_id == (if entries.len() > 0 { Some(entries@[entries.len() - 1].log_id) } else { None })); }   // [O4-4]
        let ghost l0 = last_log_id;   // [O4-4]
        let last_log_id = std::cmp::max(prev_log_id, last_log_id);
        proof { assert(last_log_id == crate::ports::openraft::coupling::follow::acc_last(prev_log_id, entries@)) by { crate::ports::openraft::shims::verus_glue::lemma_cmp_agrees_log_id(); } }   // [O4-4]

        let ghost acc0 = state.io_state.log_progress.accepted;   // [O4-4]
        let prev_accepted = state.accept_log_io(IOId::new_log_io(leader_vote.clone(), last_log_id.clone()));
        proof { assert(state.io_state.log_progress.accepted == crate::ports::openraft::coupling::follow::acc_io_after(acc0, *leader_vote, prev_log_id, entries@)); }   // [O4-4] the greater accepted io
        proof { assert(state.wf()) by { reveal(RaftState::wf); crate::ports::openraft::shims::verus_glue::lemma_ref_vote_refl(state.vote.data.leader_id, true); } }   // [O3] the accepted io is the leader's (the current committed vote)

        let l = entries.len();
        proof { reveal(RaftState::wf); }   // [O4-4] the state's invariant, to the end
        let ghost es = entries@;   // [O4-4]
        let since = state.first_conflicting_index(&entries);
        proof { if old(state).reader_ok() { crate::ports::openraft::coupling::follow::lemma_first_conflict_eq(*old(state), es, since as int, 0); } }   // [O4-4] the state's log ids and commit are as they were
        if since < l {
            // Before appending, if an entry overrides a conflicting one,
            // the entries after it has to be deleted first.
            // Raft requires log ids are in total order by (term,index).
            // Otherwise, the log id with max index makes the committed entry invisible in election.
            proof { crate::ports::openraft::shims::verus_glue::boundary_row(25, entries[since as int].log_id_spec().index >= <Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&state.log_ids.purged) && entries[since as int].log_id_spec().index >= <Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&(*state.membership_state.committed).log_id)); }   // [O3, B row 25] a conflicting entry lies above the purged prefix and the committed membership (S4)
            let ghost st0 = *state;   // [contract audit, B row 26] the state the cut starts from
            Self::truncate_logs(leader_vote, config, state, output, entries[since].index());

            let entries = entries.split_off(since);
            proof {   // [contract audit, B row 26, proved 2026-12-05] the batch after the conflict point continues the truncated log: the id right below the conflict is the cut log's last, the effective membership lies below it
                crate::ports::openraft::coupling::follow::lemma_conflict_continues(st0, *state, es, since as int, prev_log_id);
                assert(entries@ =~= es.subrange(since as int, es.len() as int));
                assert forall|i: int, j: int| #![trigger entries[i], entries[j]] 0 < i < entries.len() && j == i - 1 implies (entries[i]).log_id_spec().index == entries[j].log_id_spec().index + 1
                    && <LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&(entries[i]).log_id_spec(), &entries[j].log_id_spec()) == Some(core::cmp::Ordering::Greater) by {
                    assert(entries[i] == es[since + i] && entries[j] == es[since + j]);
                }
            }
            let ghost mid = state.log_ids;   // [O4-4]
            Self::do_append_entries(leader_vote, config, state, output, entries);
            proof {   // [O4-4]
                if old(state).reader_ok() && old(state).log_ids.last_index_view() < u64::MAX {
                    assert(entries@ =~= es.subrange(since as int, es.len() as int));
                    assert(crate::ports::openraft::coupling::view::consecutive_after(mid, entries@.map_values(|e: <C as crate::ports::openraft::RaftTypeConfig>::Entry| e.log_id))) by { reveal(crate::ports::openraft::coupling::view::consecutive_after); }
                    crate::ports::openraft::coupling::follow::lemma_accepted_ids(old(state).log_ids, mid, state.log_ids, es, since as int);
                }
            }
        } else {
            // No actual IO is needed, but just need to update I/O state,
            // after all preceding IO flushed.

            let to_submit = IOId::new_log_io(leader_vote.clone(), last_log_id);

            if Some(&to_submit) <= prev_accepted.as_ref() {
                // No io state to update.
                return;
            }

            let condition = prev_accepted.map(|x| Condition::IOFlushed { io_id: x });

            output.push_command(Command::UpdateIOProgress {
                when: condition,
                io_id: to_submit,
            });
        }
    }

    /// Ensures the log to replicate is consecutive to the local log.
    ///
    /// If not, truncate the local log and return an error.
    pub(crate) fn ensure_log_consecutive(
        leader_vote: &CommittedVoteOf,
        config: &mut EngineConfig,
        state: &mut RaftState,
        output: &mut EngineOutput,
        prev_log_id: Option<&LogIdOf>,
    ) -> (r: Result<(), RejectAppendEntries>)
        requires state.wf(),
            state.probe_ok(), state.log_ids.last_index_view() < u64::MAX,   // [contract audit, S row 27] (`truncate_logs`) the log's leaders do not decrease; the last index has room
            match prev_log_id {
            None => true,
            // [B row, S4] a prev below the local commit index is at most the committed id; a conflicting prev lies above the purged prefix and the committed membership
            Some(p) => (p.index < <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&state.io_state.apply_progress.accepted) ==> <Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some(*p), &state.io_state.apply_progress.accepted) matches Some(core::cmp::Ordering::Less | core::cmp::Ordering::Equal))
                && p.index >= <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&state.log_ids.purged)
                && p.index >= <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&(*state.membership_state.committed).log_id),
        },
        ensures state.gs == old(state).gs, state.io_state.log_progress.flushed == old(state).io_state.log_progress.flushed /* [OCH-12] */, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), r is Ok ==> (*state == *old(state) && *config == *old(config)), crate::ports::openraft::coupling::member::mem_revert(old(state).membership_state, state.membership_state),   // [O8-3]
           
            r is Err ==> state.wf(),   // [O4-4]
            r matches Err(e) ==> e is ConflictingLogId,   // [O10-10] the refusal is a conflict
            r is Ok ==> match prev_log_id { Some(p) => old(state).reader_ok() ==> (p.index < <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&old(state).io_state.apply_progress.accepted) || old(state).log_ids.at_view(p.index as int) == Some(*p)), None => true },   // [O4-4] the prev matches
            r is Err ==> match prev_log_id {   // [O4-4] the prev conflicts; the log is cut at it
                Some(p) => {
                    &&& (old(state).reader_ok() ==> (p.index >= <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&old(state).io_state.apply_progress.accepted) && old(state).log_ids.at_view(p.index as int) != Some(*p)))
                    &&& state.vote == old(state).vote && state.io_state == old(state).io_state && state.gs == old(state).gs && *config == *old(config)
                    &&& old(state).log_ids.last_index_view() < u64::MAX ==> (state.log_ids.purged == old(state).log_ids.purged
                        && (forall|j: int| #![trigger state.log_ids.at_view(j)] j < p.index ==> state.log_ids.at_view(j) == old(state).log_ids.at_view(j))
                        && (forall|j: int| #![trigger state.log_ids.at_view(j)] j >= p.index ==> state.log_ids.at_view(j) is None)
                        && (p.index as int <= old(state).log_ids.last_index_view() ==> (state.log_ids.last_index_view() == p.index - 1 || (state.log_ids.key_log_ids.len() == 0 && state.log_ids.purged is None)))
                        && ((p.index >= 1 && p.index as int <= old(state).log_ids.last_index_view()) ==> state.log_ids.last_index_view() == p.index - 1)
                        && (old(state).log_ids.at_view(p.index as int) is None ==> state.log_ids == old(state).log_ids))
                    &&& old(state).log_ids.last_index_view() < u64::MAX ==> state.membership_state == (if old(state).log_ids.at_view(p.index as int) is Some { crate::ports::openraft::coupling::member::mem_cut(old(state).membership_state, p.index as int) } else { old(state).membership_state })   // [O8-3d]
                },
                None => false,
            },
    {
        proof { crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); }
        if let Some(prev) = prev_log_id {
        if !state.has_log_id(prev) {
            let local = state.get_log_id(prev.index());
            crate::ports::openraft::shims::tracing::debug!("prev_log_id mismatch, local: {}", local.display());

            Self::truncate_logs(leader_vote, config, state, output, prev.index());
            return Err(RejectAppendEntries::ConflictingLogId(ConflictingLogId {
                local,
                expect: prev.clone(),
            }));
        }
        }

        // else `prev_log_id.is_none()` means replicating logs from the very beginning.

        Ok(())
    }

    /// Follower/Learner appends `entries[since..]`.
    ///
    /// It assumes:
    /// - Previous entries all match the leader's.
    /// - conflicting entries are deleted.
    ///
    /// Membership config changes are also detected and applied here.
    #[verifier::spinoff_prover]
    #[verifier::loop_isolation(false)]
    pub(crate) fn do_append_entries(leader_vote: &CommittedVoteOf, config: &mut EngineConfig, state: &mut RaftState, output: &mut EngineOutput, entries: Vec<<C as crate::ports::openraft::RaftTypeConfig>::Entry>)
        requires
            entries.len() > 0, state.wf(), entries[0].log_id_spec().index < u64::MAX,   // [K row] the log index does not saturate (the request's row)
            // [B row] the batch continues the local log: consecutive after it, ascending, every entry above the effective membership entry
            forall|i: int, j: int| #![trigger entries[i], entries[j]] 0 < i < entries.len() && j == i - 1 ==> (entries[i]).log_id_spec().index == entries[j].log_id_spec().index + 1,
            entries[0].log_id_spec().index == <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&state.log_ids.last_spec()),
            state.append_ok(entries[0].log_id_spec()),
            forall|i: int, j: int| #![trigger entries[i], entries[j]] 0 < i < entries.len() && j == i - 1 ==> <LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&(entries[i]).log_id_spec(), &entries[j].log_id_spec()) == Some(core::cmp::Ordering::Greater),
            forall|i: int| 0 <= i < entries.len() ==> <Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some((#[trigger] entries[i]).log_id_spec()), &(*state.membership_state.effective).log_id) == Some(core::cmp::Ordering::Greater)
                && <Option<u64> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some(entries[i].log_id_spec().index), &<Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::index_spec(&(*state.membership_state.effective).log_id)) == Some(core::cmp::Ordering::Greater),
        ensures crate::ports::openraft::raft_state::RaftState::log_grows(old(state), state), state.gs == old(state).gs, state.io_state.log_progress.flushed == old(state).io_state.log_progress.flushed /* [OCH-12] */, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), state.io_state == old(state).io_state, state.vote == old(state).vote, *config == *old(config),
            state.log_ids.purged == old(state).log_ids.purged, state.log_ids.wf(),   // [O4-4]
            output.gstore@@.len() > 0 && (output.gstore@@.last() matches Command::AppendEntries { entries: e, .. } && e@ == entries@),   // [OCH-5] the last storage command is the append of these entries
            (forall|i: int| 0 <= i < entries@.len() ==> !(#[trigger] entries@[i]).has_membership_spec()) ==> state.membership_state == old(state).membership_state,   // [O8-3]
            ({   // [O8-3] the last two membership entries become the committed and the effective one
                let p = crate::ports::openraft::coupling::member::back_mems(entries@, 0);
                &&& p.len() == 0 ==> state.membership_state == old(state).membership_state
                &&& p.len() == 1 ==> state.membership_state.committed == old(state).membership_state.effective && crate::ports::openraft::coupling::member::stored_at(*state.membership_state.effective, entries@, p[0])
                &&& p.len() == 2 ==> crate::ports::openraft::coupling::member::stored_at(*state.membership_state.committed, entries@, p[0]) && crate::ports::openraft::coupling::member::stored_at(*state.membership_state.effective, entries@, p[1])
            }),
            crate::ports::openraft::coupling::view::consecutive_after(old(state).log_ids, entries@.map_values(|e: <C as crate::ports::openraft::RaftTypeConfig>::Entry| e.log_id)) ==> crate::ports::openraft::coupling::view::extended_view(old(state).log_ids, state.log_ids, entries@.map_values(|e: <C as crate::ports::openraft::RaftTypeConfig>::Entry| e.log_id)),
    {
        proof { crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); }
        crate::ports::openraft::shims::verus_glue::debug_assert!(!entries.is_empty());
        crate::ports::openraft::shims::verus_glue::debug_assert_eq!(entries[0].index(), state.log_ids.last().next_index(),);
        crate::ports::openraft::shims::verus_glue::debug_assert!(Some(entries[0].ref_log_id()) > state.log_ids.last_ref());

        let mut ref_log_ids = Vec::new();
        for i in 0..entries.len()
            invariant state.gs == old(state).gs, state.io_state.log_progress.flushed == old(state).io_state.log_progress.flushed /* [OCH-12] */, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), ref_log_ids.len() == i, forall|j: int| 0 <= j < i ==> crate::ports::openraft::log_id::log_id_of(#[trigger] ref_log_ids[j]) == entries[j].log_id_spec(),
        {
            ref_log_ids.push(entries[i].ref_log_id());
        }
        proof { assert(state.log_ids.wf()) by { reveal(RaftState::wf); } }   // [O3] the list part of the state's invariant
        proof { assert(ref_log_ids@.map_values(|x: crate::ports::openraft::type_config::alias::RefLogIdOf<'_>| crate::ports::openraft::log_id::log_id_of(x)) =~= entries@.map_values(|e: <C as crate::ports::openraft::RaftTypeConfig>::Entry| e.log_id)) by { assert forall|j: int| 0 <= j < ref_log_ids.len() implies #[trigger] crate::ports::openraft::log_id::log_id_of(ref_log_ids@[j]) == entries@[j].log_id by {} } }   // [O4-4]
        let ghost last_ref = if ref_log_ids.len() > 0 { Some(crate::ports::openraft::log_id::log_id_of(ref_log_ids[ref_log_ids.len() - 1])) } else { None };   // [OCH-2]
        state.extend_log_ids(ref_log_ids);
        Self::append_membership(leader_vote, config, state, output, &entries);
        proof { if entries@.len() > 0 { assert(last_ref == Some(entries@[entries@.len() - 1].log_id)); assert(state.log_ids.last_spec() == last_ref); } }   // [OCH-2] the batch ends at the log's last id

        let ghost g0 = output.gstore@@;   // [OCH-5]
        let ghost ents = entries@;   // [OCH-5]
        output.hand_store(&*state, Command::AppendEntries {   // [port, OCH-2]
            // A follower should always use the node's vote.
            committed_vote: leader_vote.clone(),
            entries,
        }, Ghost(*state));
        proof {   // [OCH-5] the command just queued is the record's last
            assert(output.gstore@@ == g0 + seq![output.gstore@@.last()]);
            assert(output.gstore@@.last() matches Command::AppendEntries { entries: e, .. } && e@ == ents);
        }
    }

    /// Delete log entries since log index `since`, inclusive, when the log at `since` is found
    /// conflict with the leader.
    ///
    /// And revert effective membership to the last committed if it is from the conflicting logs.
    fn truncate_logs(leader_vote: &CommittedVoteOf, config: &mut EngineConfig, state: &mut RaftState, output: &mut EngineOutput, since: u64)
        requires
            state.wf(),
            state.probe_ok(), state.log_ids.last_index_view() < u64::MAX,   // [contract audit, S row 27] the log's leaders do not decrease; the last index has room
            // [B row] a truncation point lies above the purged prefix and above the committed membership entry
            since >= <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&state.log_ids.purged),
            since >= <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&(*state.membership_state.committed).log_id),
        ensures state.gs == old(state).gs, state.io_state.log_progress.flushed == old(state).io_state.log_progress.flushed /* [OCH-12] */, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), state.vote == old(state).vote, state.io_state == old(state).io_state, *config == *old(config), state.wf(),
            crate::ports::openraft::coupling::member::mem_revert(old(state).membership_state, state.membership_state),   // [O8-3]
            old(state).log_ids.last_index_view() < u64::MAX ==> state.membership_state == (if old(state).log_ids.at_view(since as int) is Some { crate::ports::openraft::coupling::member::mem_cut(old(state).membership_state, since as int) } else { old(state).membership_state }),   // [O8-3d] a cut at `since` reverts a cut-away effective entry
            old(state).log_ids.last_index_view() < u64::MAX ==> (state.log_ids.purged == old(state).log_ids.purged
                && (forall|j: int| #![trigger state.log_ids.at_view(j)] j < since ==> state.log_ids.at_view(j) == old(state).log_ids.at_view(j))
                && (forall|j: int| #![trigger state.log_ids.at_view(j)] j >= since ==> state.log_ids.at_view(j) is None)
                && (since as int <= old(state).log_ids.last_index_view() ==> (state.log_ids.last_index_view() == since - 1 || (state.log_ids.key_log_ids.len() == 0 && state.log_ids.purged is None)))
                && ((since >= 1 && since as int <= old(state).log_ids.last_index_view()) ==> state.log_ids.last_index_view() == since - 1)
                && (old(state).log_ids.at_view(since as int) is None ==> state.log_ids == old(state).log_ids)),   // [O4-4]
    {
        proof { crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); }
        proof { crate::ports::openraft::coupling::quorum::lemma_clone_clid(); reveal(RaftState::wf); reveal(crate::ports::openraft::engine::LogIdList::wf); }   // [O4-4]
        crate::ports::openraft::shims::tracing::debug!("truncate logs since index {}", since);

        crate::ports::openraft::shims::verus_glue::debug_assert!(since >= state.last_purged_log_id().next_index());

        if state.get_log_id(since).is_none() {
            crate::ports::openraft::shims::tracing::debug!("skip truncating absent log at index {}", since);
            proof { crate::ports::openraft::coupling::view::lemma_at_view_beyond(state.log_ids); }   // [O4-4] nothing at `since`: it lies past the last
            return;
        }

        let after = state.prev_log_id(since);

        state.log_ids.truncate(since);
        proof {   // [O3, S row 27, proved 2026-12-05] truncating the log keeps the state invariant: the new last id is an id held before, at a lower index, so its leader is at most the old last's (`probe_ok`), which is at most the vote
            reveal(RaftState::wf); reveal(crate::ports::openraft::engine::LogIdList::wf); reveal(crate::ports::openraft::coupling::view::probe_ok_of);
            crate::ports::openraft::coupling::view::lemma_at_view_last(old(state).log_ids);
            crate::ports::openraft::coupling::view::lemma_at_view_last(state.log_ids);
            crate::ports::openraft::coupling::view::lemma_at_view_beyond(old(state).log_ids);
            if let Some(x) = state.log_ids.last_spec() {
                let l = old(state).log_ids.last_spec().unwrap();
                assert(state.log_ids.at_view(x.index as int) == Some(x));
                assert(old(state).log_ids.at_view(x.index as int) == Some(x));
                assert(old(state).log_ids.at_view(l.index as int) == Some(l));
                if x.index < l.index { assert(crate::ports::openraft::coupling::quorum::p_ge(old(state).log_ids.at_view(l.index as int).unwrap().leader_id, old(state).log_ids.at_view(x.index as int).unwrap().leader_id)); }
                crate::ports::openraft::shims::verus_glue::lemma_leader_id_ge_trans(crate::ports::openraft::vote::RaftLeaderId::to_committed_spec(&state.vote.data.leader_id), l.leader_id, x.leader_id);
            }
        }
        output.hand_store(&*state, Command::TruncateLog { after }, Ghost(*old(state)));   // [port, OCH-2]

        let changed = state.membership_state.truncate(since);
        proof { assert(state.wf()) by { reveal(RaftState::wf); } }   // [O3] the membership is not part of the state's invariant
        if let Some(_c) = changed {
            ServerStateHandler::update_server_state_if_changed(&*config, state);
        }
    }

    /// Append membership log if membership config entries are found, after appending entries to
    /// log.
    #[verifier::loop_isolation(false)]
    fn append_membership(leader_vote: &CommittedVoteOf, config: &mut EngineConfig, state: &mut RaftState, output: &mut EngineOutput, entries: &[<C as crate::ports::openraft::RaftTypeConfig>::Entry])
        requires
            forall|i: int, j: int| #![trigger entries[i], entries[j]] 0 < i < entries.len() && j == i - 1 ==> (entries[i]).log_id_spec().index == entries[j].log_id_spec().index + 1,   // [contract audit, B row 4] the batch's indices are consecutive (`do_append_entries`)
            forall|i: int, j: int| #![trigger entries[i], entries[j]] 0 < i < entries.len() && j == i - 1 ==> <LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&(entries[i]).log_id_spec(), &entries[j].log_id_spec()) == Some(core::cmp::Ordering::Greater),
            forall|i: int| 0 <= i < entries.len() ==> <Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some((#[trigger] entries[i]).log_id_spec()), &(*state.membership_state.effective).log_id) == Some(core::cmp::Ordering::Greater)
                && <Option<u64> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some(entries[i].log_id_spec().index), &<Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::index_spec(&(*state.membership_state.effective).log_id)) == Some(core::cmp::Ordering::Greater),
        ensures state.gs == old(state).gs, state.io_state.log_progress.flushed == old(state).io_state.log_progress.flushed /* [OCH-12] */, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), state.io_state == old(state).io_state, state.vote == old(state).vote, *config == *old(config),
            state.log_ids == old(state).log_ids,   // [O4-4]
            (forall|i: int| 0 <= i < entries@.len() ==> !(#[trigger] entries@[i]).has_membership_spec()) ==> state.membership_state == old(state).membership_state,   // [O8-3]
            ({   // [O8-3] the last two membership entries become the committed and the effective one
                let p = crate::ports::openraft::coupling::member::back_mems(entries@, 0);
                &&& p.len() == 0 ==> state.membership_state == old(state).membership_state
                &&& p.len() == 1 ==> state.membership_state.committed == old(state).membership_state.effective && crate::ports::openraft::coupling::member::stored_at(*state.membership_state.effective, entries@, p[0])
                &&& p.len() == 2 ==> crate::ports::openraft::coupling::member::stored_at(*state.membership_state.committed, entries@, p[0]) && crate::ports::openraft::coupling::member::stored_at(*state.membership_state.effective, entries@, p[1])
            }),
    {
        proof { crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); }
        let memberships = Self::last_two_memberships(entries);
        let ghost ms0 = state.membership_state;   // [O8-3]
        let ghost mseq = memberships@;
        proof { crate::ports::openraft::coupling::member::lemma_back_mems_facts(entries@, 0); }
        if memberships.is_empty() {
            return;
        }

        // Update membership state with the last 2 membership configs found in new log entries.
        // Other membership log can be just ignored.
        for m in it: memberships.into_iter()
            invariant   // [O8-3] the memberships applied so far
                mseq.len() <= 2,
                it.history@.len() <= mseq.len(),
                forall|k: int| 0 <= k < it.history@.len() ==> #[trigger] it.history@[k] == mseq[k],
                it.history@.len() == 0 ==> state.membership_state == ms0,
                it.history@.len() == 1 ==> state.membership_state.committed == ms0.effective && *state.membership_state.effective == mseq[0],
                it.history@.len() == 2 ==> *state.membership_state.committed == mseq[0] && *state.membership_state.effective == mseq[1],
        {
            crate::ports::openraft::shims::tracing::debug!("apply membership config from leader: {}", m);
            proof {   // [contract audit, B row 4, proved 2026-12-05] a membership entry of the batch lies above the effective membership: the first above the old effective one (the batch's premise, row 26), the second above the first (the batch ascends, its indices consecutive)
                let k = it.history@.len() as int;
                let p = crate::ports::openraft::coupling::member::back_mems(entries@, 0);
                assert(m == mseq[k]);
                assert(crate::ports::openraft::coupling::member::stored_at(mseq[k], entries@, p[k]));
                if k == 1 {
                    assert(crate::ports::openraft::coupling::member::stored_at(mseq[0], entries@, p[0]));
                    assert forall|i: int, j: int| #![trigger entries@[i], entries@[j]] 0 < i < entries@.len() && j == i - 1 implies entries@[i].log_id.index == entries@[j].log_id.index + 1
                        && crate::ports::openraft::coupling::quorum::p_gt(entries@[i].log_id, entries@[j].log_id) by {
                        assert(entries[i] == entries@[i] && entries[j] == entries@[j]);
                    }
                    crate::ports::openraft::coupling::follow::lemma_batch_leaders(entries@, p[0], p[1]);
                    crate::ports::openraft::shims::verus_glue::lemma_log_id_order(entries@[p[1]].log_id, entries@[p[0]].log_id);
                }
            }
            state.membership_state.append(Arc::new(m));
        }

        crate::ports::openraft::shims::tracing::debug!("membership state updated: {}", state.membership_state);

        ServerStateHandler::update_server_state_if_changed(&*config, state);
    }

    /// Install into the membership state the membership config carried by a snapshot.
    fn membership_install_snapshot(leader_vote: &CommittedVoteOf, config: &mut EngineConfig, state: &mut RaftState, output: &mut EngineOutput, membership: StoredMembershipOf, snapshot_last_log_index: u64)
        requires membership.log_id == (*state.membership_state.committed).log_id ==> membership.membership == (*state.membership_state.committed).membership,
        ensures state.gs == old(state).gs, state.io_state.log_progress.flushed == old(state).io_state.log_progress.flushed /* [OCH-12] */, state.snapshot_meta == old(state).snapshot_meta, state.purge_upto == old(state).purge_upto, crate::ports::openraft::coupling::view::out_frame(*old(output), *output), state.vote == old(state).vote, state.log_ids == old(state).log_ids, state.io_state == old(state).io_state, *config == *old(config),   // [O4-5] the membership and the server state only
            crate::ports::openraft::coupling::member::mem_snap(old(state).membership_state, state.membership_state, membership, snapshot_last_log_index as int),   // [O8-3d]
    {
        proof { crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); }
        crate::ports::openraft::shims::tracing::debug!("install membership from snapshot: {}", membership);

        let m = Arc::new(membership);

        state.membership_state.install_membership_snapshot(m, snapshot_last_log_index);

        ServerStateHandler::update_server_state_if_changed(&*config, state);
    }

    /// Installs a full snapshot on a follower or learner node.
    ///
    /// Refer to [`snapshot_replication`](crate::ports::openraft::docs::protocol::replication::snapshot_replication)
    /// for the reason the following workflow is needed.
    ///
    /// The method processes the given `snapshot` and updates the internal state of the node based
    /// on the snapshot's metadata. It checks if the `snapshot` is newer than the currently
    /// committed snapshot. If not, it does nothing.
    ///
    /// It returns the condition about when the snapshot is installed and can proceed with the
    /// commands that depend on the state of the snapshot.
    ///
    /// It returns an `Option<Condition<C>>` indicating the next action:
    /// - `Some(Condition::Snapshot { log_id })` if the snapshot will be installed. Further commands
    ///   that depend on the snapshot state should use this condition so that these commands block
    ///   until the condition is satisfied (`RaftCore` receives a `Notification`).
    /// - Otherwise `None` if the snapshot will not be installed (e.g., if it is not newer than the
    ///   current state).
    pub(crate) fn install_full_snapshot(leader_vote: &CommittedVoteOf, config: &mut EngineConfig, state: &mut RaftState, output: &mut EngineOutput, snapshot: SmSnapshotOf) -> (r: Option<Condition>)
        requires
            state.wf(),
            leader_vote.leader_id == state.vote.data.leader_id, state.vote.data.committed,   // [O4-5] the leader's vote is the (committed) vote
            state.probe_ok(), state.log_ids.last_index_view() < u64::MAX,   // [contract audit, S row 27] (`truncate_logs`) the log's leaders do not decrease; the last index has room
            // [B rows] the snapshot's last id is not beyond the installing leader's vote and lies above the local commit's index; the leader's vote is at least the accepted io's; the cursors do not go backwards; the same log id carries the same membership
            match snapshot.meta.last_log_id { None => true, Some(s) =>
                <crate::ports::openraft::type_config::alias::CommittedLeaderIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&s.leader_id, &crate::ports::openraft::vote::RaftLeaderId::to_committed_spec(&leader_vote.leader_id)) matches Some(core::cmp::Ordering::Less | core::cmp::Ordering::Equal)
                && (match state.io_state.apply_progress.accepted { None => true, Some(c) => <LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&s, &c) == Some(core::cmp::Ordering::Greater) ==> s.index > c.index })
                && (crate::ports::openraft::coupling::quorum::p_gt(snapshot.meta.last_log_id, state.io_state.apply_progress.accepted) ==> crate::ports::openraft::shims::verus_glue::cursor_le::<LogIdOf>(state.io_state.snapshot.accepted, s)) },   // [O4-5] only above the commit
            state.accept_vote_ok(*leader_vote),
            snapshot.meta.last_membership.log_id == (*state.membership_state.committed).log_id ==> snapshot.meta.last_membership.membership == (*state.membership_state.committed).membership,
        ensures state.gs == old(state).gs, state.io_state.log_progress.flushed == old(state).io_state.log_progress.flushed /* [OCH-12] */, crate::ports::openraft::coupling::view::out_frame(*old(output), *output),
            *config == *old(config),
            (r is None || crate::ports::openraft::coupling::purge::install_pre(*old(state), snapshot.meta.last_log_id.unwrap())) ==> state.wf(),   // [O4-5]
            r is None ==> *state == *old(state),   // [O4-5] declined
            (r is Some && old(state).reader_ok()) ==> crate::ports::openraft::coupling::member::snap_mem_rel(*old(state), state.membership_state, snapshot.meta.last_membership, snapshot.meta.last_log_id.unwrap()),   // [O8-3d] a conflict's cut above the commit, then the snapshot's membership
            r is None ==> (snapshot.meta.last_log_id is None || !crate::ports::openraft::coupling::quorum::p_gt(snapshot.meta.last_log_id, old(state).io_state.apply_progress.accepted) || !crate::ports::openraft::coupling::quorum::p_gt(snapshot.meta.last_log_id, old(state).snapshot_meta.last_log_id)),   // why
            r is Some ==> (snapshot.meta.last_log_id is Some   // [O4-5] installed
                && crate::ports::openraft::coupling::quorum::p_gt(snapshot.meta.last_log_id, old(state).io_state.apply_progress.accepted)
                && state.vote == old(state).vote
                && state.snapshot_meta == snapshot.meta && state.purge_upto == snapshot.meta.last_log_id
                && state.io_state.apply_progress.accepted == snapshot.meta.last_log_id
                && state.io_state.cluster_committed == old(state).io_state.cluster_committed
                && (crate::ports::openraft::coupling::purge::install_pre(*old(state), snapshot.meta.last_log_id.unwrap()) ==> crate::ports::openraft::coupling::purge::install_ids(old(state).log_ids, state.log_ids, snapshot.meta.last_log_id.unwrap()))   // [O4-5] the log ids
                && state.io_state.log_progress.accepted == (if <Option<crate::ports::openraft::raft_state::IOId> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some(crate::ports::openraft::raft_state::IOId::Log(crate::ports::openraft::raft_state::io_state::log_io_id::LogIOId { committed_vote: *leader_vote, log_id: Some(snapshot.meta.last_log_id.unwrap()) })), &old(state).io_state.log_progress.accepted) == Some(core::cmp::Ordering::Greater) { Some(crate::ports::openraft::raft_state::IOId::Log(crate::ports::openraft::raft_state::io_state::log_io_id::LogIOId { committed_vote: *leader_vote, log_id: Some(snapshot.meta.last_log_id.unwrap()) })) } else { old(state).io_state.log_progress.accepted })),
    {
        proof { crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); crate::ports::openraft::coupling::quorum::lemma_clone_clid(); crate::ports::openraft::shims::verus_glue::lemma_clone_snap_meta(); }
        let meta = &snapshot.meta;
        crate::ports::openraft::shims::tracing::info!("install full snapshot, meta: {:?}", meta);

        let snap_last_log_id = meta.last_log_id.clone();

        if snap_last_log_id.as_ref() <= state.local_committed() {
            proof { broadcast use vstd::laws_cmp::group_laws_cmp; if let (Some(a), Some(b)) = (snap_last_log_id, state.io_state.apply_progress.accepted) { crate::ports::openraft::shims::verus_glue::lemma_log_id_order(a, b); } }   // [O4-5]
            crate::ports::openraft::shims::tracing::info!(
                "No need to install snapshot; snapshot last_log_id({}) <= committed({})",
                snap_last_log_id.display(),
                state.local_committed().display()
            );
            return None;
        }

        // snapshot_last_log_id cannot be None
        let snap_last_log_id = snap_last_log_id.unwrap_glue();

        // A snapshot never contains a log id beyond its leader's vote: such a pair cannot be
        // produced by a protocol-following cluster and would corrupt the log id order.
        crate::ports::openraft::shims::verus_glue::assert!(
            snap_last_log_id.committed_leader_id() <= &leader_vote.committed_leader_id(),
            "snapshot last log id {} can not be owned by the installing leader with vote {}: \
             a snapshot never contains a log id beyond its leader's vote; \
             the snapshot or the vote is corrupted, e.g., the snapshot was built by a previous incarnation of the cluster",
            snap_last_log_id,
            leader_vote,
        );

        // The snapshot is greater than local committed (checked above), so it must also be at a
        // strictly greater index. An equal index means two different committed entries occupy the
        // same slot; a smaller index contradicts a committed suffix.
        if let Some(committed) = state.local_committed() {
            crate::ports::openraft::shims::verus_glue::assert!(
                snap_last_log_id.index() > committed.index(),
                "snapshot last log id {} is greater than the locally committed log id {} but not at a greater index: \
                 the snapshot contradicts locally committed logs; \
                 the snapshot or the local store is corrupted",
                snap_last_log_id,
                committed,
            );
        }

        let ghost st0 = *state;   // [O4-5]
        proof {   // [O4-5] the snapshot's id is above the commit, so above the purged id
            if crate::ports::openraft::coupling::purge::install_pre(st0, snap_last_log_id) {
                reveal(RaftState::wf); broadcast use vstd::laws_cmp::group_laws_cmp; crate::ports::openraft::shims::verus_glue::lemma_log_id_order_total(snap_last_log_id, snap_last_log_id);
                crate::ports::openraft::coupling::purge::lemma_purged_below_snap(st0, snap_last_log_id);
            }
        }
        // 1. Truncate all logs if conflict.
        // 2. Install snapshot.
        // 3. Purge logs the snapshot covers.
        let updated = SnapshotHandler::update_snapshot(state, output, meta.clone());
        if !updated {
            return None;
        }

        let local = state.get_log_id(snap_last_log_id.index());
        if let Some(local) = local {
        if local != snap_last_log_id {
            // Conflict, delete all non-committed logs.
            let since = state.local_committed().next_index();   // [O3, T3] the argument named for the boundary row
            proof { crate::ports::openraft::shims::verus_glue::boundary_row(5, since >= <Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&state.log_ids.purged) && since >= <Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&(*state.membership_state.committed).log_id)); }   // [O3, B row 5]
            Self::truncate_logs(leader_vote, config, state, output, since);
        }
        }

        let log_io_id = LogIOId::new(leader_vote.to_committed(), Some(snap_last_log_id.clone()));
        let io_id = log_io_id.to_io_id();   // [O3, T3] the argument named for the boundary row
        proof { assert(crate::ports::openraft::shims::verus_glue::io_vote_le(state.io_state.log_progress.accepted, io_id)) by { reveal(RaftState::wf); crate::ports::openraft::shims::verus_glue::lemma_ref_vote_refl(leader_vote.leader_id, true); } }   // [O4-5] B row 6 proved: the leader's vote is the vote, at least the accepted io's
        state.accept_log_io(io_id);

        proof { assert(crate::ports::openraft::shims::verus_glue::cursor_le::<crate::ports::openraft::type_config::alias::LogIdOf>(state.io_state.apply_progress.accepted, snap_last_log_id) && crate::ports::openraft::shims::verus_glue::cursor_le::<crate::ports::openraft::type_config::alias::LogIdOf>(state.io_state.snapshot.accepted, snap_last_log_id)) by { broadcast use vstd::laws_cmp::group_laws_cmp; crate::ports::openraft::shims::verus_glue::lemma_log_id_order_total(snap_last_log_id, snap_last_log_id); } }   // [O4-5] B row 7 proved: the snapshot is above the commit
        state.io_state.apply_progress.accept(snap_last_log_id.clone());   // [O3, T3] a `&mut` accessor has no contract: the field is named
        state.io_state.snapshot.accept(snap_last_log_id.clone());

        let last_membership = meta.last_membership.clone();   // [O3, T3] the argument named for the boundary row
        proof { crate::ports::openraft::shims::verus_glue::boundary_row(8, last_membership.log_id == (&*state.membership_state.committed).log_id ==> &last_membership.membership == &(&*state.membership_state.committed).membership); }   // [O3, B row 8]
        Self::membership_install_snapshot(leader_vote, config, state, output, last_membership, snap_last_log_id.index());

        output.hand_store(&*state, Command::from(sm::Command::install_full_snapshot(snapshot, log_io_id)), Ghost(*state));   // [port, OCH-2]

        state.purge_upto = Some(snap_last_log_id.clone());
        proof {   // [O4-5] the purge's premises: the state's invariant; the target held, or past the last id
            if crate::ports::openraft::coupling::purge::install_pre(st0, snap_last_log_id) {
                reveal(RaftState::wf); reveal(crate::ports::openraft::engine::LogIdList::wf);
                crate::ports::openraft::coupling::view::lemma_at_view_beyond(st0.log_ids);
                crate::ports::openraft::coupling::view::lemma_at_view_beyond(state.log_ids);
                assert(state.log_ids.wf());
                crate::ports::openraft::shims::verus_glue::lemma_ref_vote_refl(state.vote.data.leader_id, true); crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv();
                assert(crate::ports::openraft::shims::verus_glue::io_vote_le(state.io_state.log_progress.accepted, crate::ports::openraft::raft_state::IOId::of_vote_spec(state.vote.data)));
                assert(state.log_below_vote());
                assert(state.cc_le());
                assert(state.wf());
            }
        }
        LogHandler::purge_log(config, state, output);
        proof {   // [O4-5] the state's invariant after the purge: the last id stays, or is the snapshot's (at most the vote's leader)
            if crate::ports::openraft::coupling::purge::install_pre(st0, snap_last_log_id) {
                reveal(RaftState::wf); reveal(crate::ports::openraft::engine::LogIdList::wf);
                crate::ports::openraft::coupling::view::lemma_at_view_last(st0.log_ids);
                crate::ports::openraft::coupling::view::lemma_at_view_last(state.log_ids);
                if st0.log_ids.at_view(snap_last_log_id.index as int) == Some(snap_last_log_id) {
                    let x0 = st0.log_ids.last_spec().unwrap();
                    assert(state.log_ids.at_view(x0.index as int) == Some(x0));
                }
                assert(state.log_below_vote());
                assert(state.wf());
            }
        }

        Some(Condition::Snapshot {
            log_id: snap_last_log_id,
        })
    }

    /// Find the last 2 membership entries in a list of entries.
    ///
    /// A follower/learner reverts the effective membership to the previous one
    /// when conflicting logs are found.
    #[verifier::loop_isolation(false)]
    fn last_two_memberships(entries: &[<C as crate::ports::openraft::RaftTypeConfig>::Entry]) -> (r: Vec<StoredMembershipOf>)
        ensures   // [O8-3] the last two membership entries, in order
            r.len() == crate::ports::openraft::coupling::member::back_mems(entries@, 0).len(),
            forall|k: int| 0 <= k < r.len() ==> crate::ports::openraft::coupling::member::stored_at(#[trigger] r@[k], entries@, crate::ports::openraft::coupling::member::back_mems(entries@, 0)[k]),
            (forall|i: int| 0 <= i < entries@.len() ==> !(#[trigger] entries@[i]).has_membership_spec()) ==> r.len() == 0,
    {
        let mut memberships = vec![];

        // Find the last 2 membership config entries: the committed and the effective.
        let mut i = entries.len();
        while i > 0
            invariant i <= entries.len(),
                memberships.len() < 2,   // [O8-3]
                memberships.len() == crate::ports::openraft::coupling::member::back_mems(entries@, i as int).len(),
                forall|k: int| 0 <= k < memberships.len() ==> crate::ports::openraft::coupling::member::stored_at(#[trigger] memberships@[k], entries@, crate::ports::openraft::coupling::member::back_mems(entries@, i as int)[k]),
            decreases i,
        {
            i -= 1;
            let ent = &entries[i];
            if let Some(m) = ent.get_membership() {
                memberships.insert(0, StoredMembershipOf::new(Some(ent.log_id()), m));
                if memberships.len() == 2 {
                    proof {   // [O8-3] two found: the earlier entries add none
                        crate::ports::openraft::coupling::member::lemma_back_mems_full(entries@, 0, i as int);
                        assert(memberships.len() == crate::ports::openraft::coupling::member::back_mems(entries@, 0).len());
                        assert(forall|k: int| 0 <= k < memberships.len() ==> crate::ports::openraft::coupling::member::stored_at(#[trigger] memberships@[k], entries@, crate::ports::openraft::coupling::member::back_mems(entries@, 0)[k]));
                    }
                    break;
                }
            }
        }
        proof { crate::ports::openraft::coupling::member::lemma_back_mems_facts(entries@, 0); }   // [O8-3]

        memberships
    }

}

} // verus!
