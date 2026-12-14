//! Port of openraft `openraft/src/proposer/leader.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::type_config_impl::C;
use std::collections::BTreeSet;
use std::fmt;
use std::time::Duration;


use crate::ports::openraft::LogIdOptionExt;
use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::base::shared_id_generator::SharedIdGenerator;
use crate::ports::openraft::engine::leader_log_ids::LeaderLogIds;
use crate::ports::openraft::errors::QuorumNotEnough;
use crate::ports::openraft::progress::IdVal;
use crate::ports::openraft::progress::VecProgress;
use crate::ports::openraft::progress::entry::ProgressEntry;
use crate::ports::openraft::progress::stream_id::StreamId;
use crate::ports::openraft::quorum::QuorumSet;
use crate::ports::openraft::type_config::TypeConfigExt;
use crate::ports::openraft::type_config::alias::CommittedLeaderIdOf;
use crate::ports::openraft::type_config::alias::CommittedVoteOf;
use crate::ports::openraft::type_config::alias::InstantOf;
use crate::ports::openraft::type_config::alias::LogIdOf;
use crate::ports::openraft::vote::raft_vote::RaftVoteExt;
use vstd::prelude::*;
use crate::ports::openraft::shims::verus_glue::UnwrapGlue;

verus! {

/// Leading state data.
///
/// Openraft leading state is the combination of Leader and Candidate in original raft.
/// A node becomes Leading at once when starting election, although at this time, it cannot propose
/// any new log, because its `vote` has not yet been granted by a quorum. I.e., A leader without
/// commit vote is a Candidate in original raft.
///
/// When the leader's vote is committed, i.e., granted by a quorum,
/// `Vote.committed` is set to true.
/// Then such a leader is the Leader in original raft.
///
/// By combining candidate and leader into one stage, openraft does not need to lose leadership when
/// a higher `leader_id`(roughly the `term` in original raft) is seen.
/// But instead it will be able to upgrade its `leader_id` without losing leadership.
#[derive(Clone, Debug)]
pub struct Leader<QS: QuorumSet<Id = <C as crate::ports::openraft::RaftTypeConfig>::NodeId>>
{
    /// Whether this Leader is marked as transferring to another node.
    ///
    /// Proposing is disabled when Leader has been transferring to another node.
    /// Indicates whether the current Leader is in the process of transferring leadership to another
    /// node.
    ///
    /// Leadership transfers disable proposing new logs.
    pub transfer_to: Option<<C as crate::ports::openraft::RaftTypeConfig>::NodeId>,

    /// The vote this leader works in.
    ///
    /// `self.voting` may be in progress requesting vote for a higher vote.
    pub committed_vote: CommittedVoteOf,

    /// The time to send next heartbeat.
    pub next_heartbeat: InstantOf,

    pub last_log_id: Option<LogIdOf>,

    /// The log id of the first log entry proposed by this leader,
    /// i.e., the `noop` log(AKA blank log) after leader established.
    ///
    /// It is set when leader established.
    pub noop_log_id: LogIdOf,

    /// Tracks the replication progress and committed index
    pub progress: VecProgress<ProgressEntry, QS>,

    /// Tracks the clock time acknowledged by other nodes.
    ///
    /// Tracks the sending time(not receiving time) of the last heartbeat RPC to each follower.
    /// The leader's own entry is always updated with the current time when calculating
    /// the quorum-acknowledged time, as the leader is assumed to have the most up-to-date
    /// clock time. When a follower receives a heartbeat RPC, it resets its election timeout
    /// and won't start an election for at least the duration of `leader_lease`. If we denote
    /// the sending time of the heartbeat as `t`, then the leader can be sure that no follower
    /// can become a leader until `t + leader_lease`. This is the basis for the leader lease
    ///
    /// See [`docs::leader_lease`] for more details.
    ///
    /// [`docs::leader_lease`]: `crate::ports::openraft::docs::protocol::replication::leader_lease`
    pub clock_progress: VecProgress<IdVal<<C as crate::ports::openraft::RaftTypeConfig>::NodeId, Option<InstantOf>>, QS>,
}

/// [contract audit, B row 14] Every entry's search window ends at most one past `last` (`Leader::ends_ok`).
#[verifier::opaque]
pub(crate) open spec fn ends_le(entries: Seq<ProgressEntry>, last: Option<LogIdOf>) -> bool {
    forall|j: int| #![trigger entries[j]] 0 <= j < entries.len() ==> entries[j].data.searching_end <= <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&last)
}

/// [contract audit, S row 43] No entry allows a log reversion (`Leader::no_reversion`).
#[verifier::opaque]
pub(crate) open spec fn no_revert(entries: Seq<ProgressEntry>) -> bool {
    forall|j: int| #![trigger entries[j]] 0 <= j < entries.len() ==> !entries[j].data.allow_log_reversion
}

/// [contract audit, S row 43] Entries that are each one of `b`'s (a reordering, a subset) allow no reversion when `b`'s do not.
pub(crate) proof fn lemma_no_revert_members(a: Seq<ProgressEntry>, b: Seq<ProgressEntry>)
    requires no_revert(b), crate::ports::openraft::coupling::quorum::members_of(a, b),
    ensures no_revert(a),
{
    reveal(no_revert);
    assert forall|j: int| #![trigger a[j]] 0 <= j < a.len() implies !a[j].data.allow_log_reversion by {
        let k = choose|k: int| 0 <= k < b.len() && b[k] == a[j];
        assert(!b[k].data.allow_log_reversion);
    }
}

/// [contract audit, S row 43] Entries whose flags are `b`'s, position by position, allow no reversion when `b`'s do not.
pub(crate) proof fn lemma_no_revert_same(a: Seq<ProgressEntry>, b: Seq<ProgressEntry>)
    requires no_revert(b), a.len() == b.len(),
        forall|j: int| #![trigger a[j]] 0 <= j < a.len() ==> (a[j].data.allow_log_reversion ==> b[j].data.allow_log_reversion),
    ensures no_revert(a),
{
    reveal(no_revert);
    assert forall|j: int| #![trigger a[j]] 0 <= j < a.len() implies !a[j].data.allow_log_reversion by {
        assert(!b[j].data.allow_log_reversion);
    }
}

impl<QS> Leader<QS>
where
    QS: QuorumSet<Id = <C as crate::ports::openraft::RaftTypeConfig>::NodeId> + Clone + fmt::Debug + 'static,
{
    /// Create a new Leader.
    ///
    /// `last_leader_log_ids` is the first and last log id proposed by the last leader.
    /// [O2] The two progress vectors are well formed (their voters are a prefix).
    pub(crate) open spec fn wf(&self) -> bool {
        self.progress.wf() && self.clock_progress.wf()
            && self.progress.inv()   // [O4-3] the replication progress's quorum invariant (O4-Q)
            && self.clock_progress.inv()   // [O4-7] the read clock's quorum invariant (O4-Q)
            && self.ends_ok()   // [contract audit, B row 14]
            && self.no_reversion()   // [contract audit, S row 43]
            && self.clock_progress.voters_ok()   // [contract audit, B row 51] the read clock's voters are its quorum set's (stated outright since Verus
                                                 // 0.2026.12: `ids_cond` is prophetic there, so `new` requires it instead of `wf` guarding on it)
    }

    /// [contract audit, B row 14] Every progress entry's search window ends at most one past this leader's last log
    /// id (upstream's `next_send` debug check; a new entry starts there, an acknowledgement moves it to at most one
    /// past an id of the log, a conflict only lowers it).
    pub(crate) open spec fn ends_ok(&self) -> bool {
        ends_le(self.progress.entries@, self.last_log_id)
    }

    /// [contract audit, S row 43] No progress entry allows a log reversion: an entry starts with the flag off
    /// (`ProgressData::new`), only `ReplicationHandler::allow_next_revert` sets it (required off there: the entry's
    /// half of K8), and no step but the conflict updater, which clears it, writes it.
    pub(crate) open spec fn no_reversion(&self) -> bool {
        no_revert(self.progress.entries@)
    }

    // leader_id: Copy is feature gated
    #[allow(clippy::clone_on_copy)]
    pub(crate) fn new(
        vote: CommittedVoteOf,
        quorum_set: QS,
        learner_ids: Vec<<C as crate::ports::openraft::RaftTypeConfig>::NodeId>,
        last_leader_log_ids: Option<LeaderLogIds<CommittedLeaderIdOf>>,
        id_gen: SharedIdGenerator,
    ) -> (r: Self)
        requires QS::ids_cond(),   // [contract audit, B row 51] the ids' order and copy (what `voters_ok` in `wf` rests on)
            match last_leader_log_ids { None => true, Some(l) => <CommittedLeaderIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&crate::ports::openraft::vote::RaftLeaderId::to_committed_spec(&vote.leader_id), &l.committed_leader_id) matches Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal) },
        ensures crate::ports::openraft::shims::verus_glue::clone_is_identity::<QS>() ==> r.progress.quorum_set == quorum_set,   // [O4-3]
            crate::ports::openraft::shims::verus_glue::clone_is_identity::<QS>() ==> r.clock_progress.quorum_set == r.progress.quorum_set,   // [O4-7] the read clock counts the same voters
            forall|j: int| 0 <= j < r.progress.entries@.len() ==> (#[trigger] r.progress.entries@[j]).matching is None,   // [O4-3] a new leader's voters match nothing ([O8-3d] its learners too)
            r.transfer_to is None, r.committed_vote == vote, r.wf(), r.last_log_id == (match last_leader_log_ids { None => None, Some(l) => Some(crate::ports::openraft::log_id::LogId { leader_id: l.committed_leader_id, index: l.last }) }),
            // [O4-7] the blank entry: the vote's, the first of this leader's run, else past the last id
            r.noop_log_id.leader_id == crate::ports::openraft::vote::RaftLeaderId::to_committed_spec(&vote.leader_id),
            forall|t: int| 0 <= t < r.clock_progress.entries@.len() ==> (#[trigger] r.clock_progress.entries@[t]).val is None || r.clock_progress.entries@[t].id == crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&vote.leader_id),   // [O4-7] a new leader's clock: only its own ([O8-3d] per entry, a learner's too)
            match last_leader_log_ids { None => r.noop_log_id.index == 0, Some(l) => if l.committed_leader_id == crate::ports::openraft::vote::RaftLeaderId::to_committed_spec(&vote.leader_id) { r.noop_log_id.index == l.first } else { r.noop_log_id.index == crate::ports::openraft::shims::verus_glue::succ_spec(l.last) } },
            QS::ids_cond() ==> crate::ports::openraft::coupling::quorum::ids_from(r.progress.entries@, r.progress.quorum_set.ids_spec(), learner_ids@),   // [contract audit, B row 13] every entry is a voter's or a given learner's
    {
        proof { crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv(); reveal(ends_le); reveal(no_revert); }
        let cl_id = vote.committed_leader_id();

        if let Some(log_ids) = &last_leader_log_ids {
            crate::ports::openraft::shims::verus_glue::debug_assert!(
                Some(&cl_id) >= Some(log_ids.last_ref().committed_leader_id()),
                "vote {} must GE last_leader_log_ids.last_log_id() {:?}",
                vote,
                last_leader_log_ids
            );
            crate::ports::openraft::shims::verus_glue::debug_assert!(
                Some(&cl_id) >= Some(log_ids.first_ref().committed_leader_id()),
                "vote {} must GE last_leader_log_ids.first_log_id() {:?}",
                vote,
                last_leader_log_ids
            );
        }

        let first_ref = match last_leader_log_ids.as_ref() { Some(x) => Some(x.first_ref()), None => None };   // [O3, T3] `Option::map` with a closure (no postcondition)
        let last_ref = match last_leader_log_ids.as_ref() { Some(x) => Some(x.last_ref()), None => None };

        let noop_log_id = if (match first_ref.as_ref() { Some(x) => x.committed_leader_id() == &cl_id, None => false }) {
            // There is already log id proposed by this leader.
            // E.g. the Leader is restarted without losing leadership.
            //
            // Set to the first log id proposed by this Leader.
            //
            // Safe unwrap: first.map() == Some() is checked above.
            first_ref.unwrap_glue().into_log_id()
        } else {
            // Set to a log id that will be proposed.
            LogIdOf::new(cl_id, last_ref.next_index())
        };

        let last_log_id = match last_ref { Some(r) => Some(r.into_log_id()), None => None };

        proof { crate::ports::openraft::coupling::quorum::lemma_vp_facts_log_id(); }   // [O4-3]
        let learner_ids_c = learner_ids.clone();   // [contract audit, T3] the copy named for its proof (B row 13)
        proof { assert forall|a: &u64, b: u64| #[trigger] call_ensures(<u64 as Clone>::clone, (a,), b) implies b == *a by {} assert(learner_ids_c@ =~= learner_ids@); }   // [contract audit, B row 13] a copy of the learners
        let progress = VecProgress::new(quorum_set.clone(), learner_ids_c, |id: <C as crate::ports::openraft::RaftTypeConfig>::NodeId| -> (e: ProgressEntry) ensures e.id == id, e.matching is None, e.data.searching_end == <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&last_log_id), !e.data.allow_log_reversion {   // [O4-3, T3] the closure's contract: a fresh entry matches nothing
            let stream_id = StreamId::new(id_gen.next_id());
            ProgressEntry::empty(id, stream_id, last_log_id.next_index())
        });

        let now = crate::ports::openraft::shims::verus_glue::now();
        proof {   // [O4-3] the fresh voters match nothing
            broadcast use vstd::laws_cmp::group_laws_cmp;
            assert(vstd::laws_cmp::obeys_cmp::<u64>());
            assert forall|j: int| 0 <= j < progress.entries@.len() implies (#[trigger] progress.entries@[j]).matching is None by {}
            // [contract audit, B row 14] a fresh entry's search window ends one past the last log id
            assert forall|j: int| 0 <= j < progress.entries@.len() implies (#[trigger] progress.entries@[j]).data.searching_end == <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&last_log_id) by {}
            assert forall|j: int| 0 <= j < progress.entries@.len() implies !(#[trigger] progress.entries@[j]).data.allow_log_reversion by {}   // [contract audit, S row 43] a fresh entry allows no reversion
        }
        let mut clock_progress = VecProgress::new(quorum_set, learner_ids, |id: <C as crate::ports::openraft::RaftTypeConfig>::NodeId| -> (e: IdVal<<C as crate::ports::openraft::RaftTypeConfig>::NodeId, Option<InstantOf>>) ensures e.id == id, e.val is None { IdVal::new(id, None) });   // [O4-7, T3] `IdVal::new_default` as the closure it is (`Option::default()` is `None`), with its contract
        proof {   // [O4-7] no voter has a clock yet
            broadcast use vstd::laws_cmp::group_laws_cmp, vstd::set::Set::lemma_map_contains, vstd::set::lemma_set_filter;
            assert(vstd::laws_cmp::obeys_cmp::<u64>());
            assert forall|j: int| 0 <= j < clock_progress.entries@.len() implies (#[trigger] clock_progress.entries@[j]).val is None by {}
            crate::ports::openraft::coupling::quorum::lemma_vp_facts_instant();   // [O4-7] the read clock is sound
        }
        let leader_node_id = vote.to_leader_node_id();
        proof { crate::ports::openraft::shims::verus_glue::lemma_progress_facts_instant(); crate::ports::openraft::shims::verus_glue::lemma_eq_structural_u64(); }
        let ghost c0 = clock_progress;   // [O8-3d]
        clock_progress.increase_to(&leader_node_id, Some(now));
        proof {   // [O8-3d] every clock entry is one of the fresh ones (no clock yet) or the leader's own
            assert forall|t: int| 0 <= t < clock_progress.entries@.len() implies (#[trigger] clock_progress.entries@[t]).val is None || clock_progress.entries@[t].id == crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&vote.leader_id) by {
                if c0.entries@.contains(clock_progress.entries@[t]) {
                    let k = choose|k: int| 0 <= k < c0.entries@.len() && c0.entries@[k] == clock_progress.entries@[t];
                    assert(c0.entries@[k].val is None);
                }
            }
        }

        Self {
            transfer_to: None,
            committed_vote: vote,
            next_heartbeat: now,
            last_log_id: last_log_id.clone(),
            noop_log_id,
            progress: (progress),
            clock_progress: (clock_progress),
        }
    }

    pub(crate) fn noop_log_id(&self) -> (r: &LogIdOf)
        ensures *r == self.noop_log_id,   // [O4-7]
    {
        &self.noop_log_id
    }

    /// Return the last log id this leader knows of.
    ///
    /// The leader's last log id may be different from the local RaftState.last_log_id.
    /// The later is used by the `Acceptor` part of a Raft node.
    pub(crate) fn last_log_id(&self) -> (r: Option<&LogIdOf>)
        ensures match r { Some(x) => self.last_log_id == Some(*x), None => self.last_log_id is None },
    {
        self.last_log_id.as_ref()
    }

    pub(crate) fn committed_vote_ref(&self) -> (r: &CommittedVoteOf)
        ensures *r == self.committed_vote,
    {
        &self.committed_vote
    }

    pub(crate) fn mark_transfer(&mut self, to: <C as crate::ports::openraft::RaftTypeConfig>::NodeId)
        ensures *self == (Leader { transfer_to: Some(to), ..*old(self) }),   // [O4-7]
    {
        self.transfer_to = Some(to);
    }

    pub(crate) fn get_transfer_to(&self) -> (r: Option<&<C as crate::ports::openraft::RaftTypeConfig>::NodeId>)
        ensures r is Some == self.transfer_to is Some,
    {
        self.transfer_to.as_ref()
    }

    /// Allocate a range of log IDs for new entries.
    ///
    /// Returns a [`LeaderLogIds`] containing the allocated log IDs, or `None` if count is 0.
    /// Updates `self.last_log_id` to the last allocated log ID.
    ///
    /// The caller is responsible for assigning the log IDs to entries.
    pub(crate) fn assign_log_ids(&mut self, count: usize) -> (r: Option<LeaderLogIds<CommittedLeaderIdOf>>)
        requires self.transfer_to is None,
        ensures
            r is None ==> count == 0 && *self == *old(self),
            r is Some ==> count > 0,   // [O4]
            r is Some ==> r.unwrap().committed_leader_id == crate::ports::openraft::vote::RaftLeaderId::to_committed_spec(&self.committed_vote.leader_id)
                && r.unwrap().first == <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&old(self).last_log_id) && r.unwrap().first <= r.unwrap().last
                && self.last_log_id == Some(crate::ports::openraft::log_id::LogId { leader_id: r.unwrap().committed_leader_id, index: r.unwrap().last }),
            self.committed_vote == old(self).committed_vote, self.transfer_to == old(self).transfer_to, self.progress == old(self).progress, self.clock_progress == old(self).clock_progress, self.noop_log_id == old(self).noop_log_id, r is Some && r.unwrap().first as int + count as int - 1 <= u64::MAX as int ==> r.unwrap().last as int == r.unwrap().first as int + count as int - 1,
            old(self).ends_ok() ==> self.ends_ok(),   // [contract audit, B row 14] the last log id only grows
    {
        proof { reveal(ends_le); }
        crate::ports::openraft::shims::verus_glue::debug_assert!(self.transfer_to.is_none(), "leader is disabled to propose new log");

        if count == 0 {
            return None;
        }

        let committed_leader_id = self.committed_vote.committed_leader_id();
        let first = self.last_log_id().next_index();
        let last = crate::ports::openraft::shims::verus_glue::add_sat(first, count as u64 - 1);

        self.last_log_id = Some(LogIdOf::new(committed_leader_id.clone(), last));

        Some(LeaderLogIds::new(committed_leader_id, first, last))
    }

    /// Update the clock acknowledged by `target` and return the time acknowledged by a quorum.
    pub(crate) fn update_clock(&mut self, target: &<C as crate::ports::openraft::RaftTypeConfig>::NodeId, sending_time: InstantOf) -> Option<InstantOf>
        requires exists|i: int| 0 <= i < self.clock_progress.entries.len() && #[trigger] crate::ports::openraft::quorum_set::VecProgressEntry::id_spec(&self.clock_progress.entries[i]) == *target,
        ensures self.progress == old(self).progress, self.committed_vote == old(self).committed_vote, self.last_log_id == old(self).last_log_id, self.noop_log_id == old(self).noop_log_id, self.transfer_to == old(self).transfer_to,
            old(self).wf() ==> self.wf(),   // [O4-7] only the clock progress moves ([contract audit, B row 51] its voters' ids stay)
            self.clock_progress.quorum_set == old(self).clock_progress.quorum_set,   // [O4-7]
            // [O4-7] every clock entry after is one before, or this leader's or the target's, set to `sending_time` ([O8-3d] per entry, a learner's too)
            forall|t: int| 0 <= t < self.clock_progress.entries.len() ==> old(self).clock_progress.entries@.contains(#[trigger] self.clock_progress.entries@[t])
                || ((self.clock_progress.entries@[t].id == crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&self.committed_vote.leader_id) || self.clock_progress.entries@[t].id == *target) && self.clock_progress.entries@[t].val == Some(sending_time)),
    {
        proof { crate::ports::openraft::shims::verus_glue::lemma_progress_facts_instant(); crate::ports::openraft::shims::verus_glue::lemma_eq_structural_u64(); crate::ports::openraft::coupling::quorum::lemma_vp_facts_instant(); }
        let leader_node_id = self.committed_vote.to_leader_node_id();
        self.clock_progress.increase_to(&leader_node_id, Some(sending_time));
        let ghost c1 = self.clock_progress;   // [O8-3d]

        proof {   // [O3, S row 22; contract audit, proved 2026-12-05] the first increase keeps every id (`ids_kept`), the target's too
            let i = choose|i: int| 0 <= i < old(self).clock_progress.entries.len() && #[trigger] crate::ports::openraft::quorum_set::VecProgressEntry::id_spec(&old(self).clock_progress.entries[i]) == *target;
            assert(old(self).clock_progress.entries@[i] == old(self).clock_progress.entries[i]);
            reveal(crate::ports::openraft::coupling::quorum::ids_kept);
            assert(crate::ports::openraft::coupling::quorum::has_id(c1.entries@, *target));
            let j = choose|j: int| 0 <= j < c1.entries@.len() && #[trigger] crate::ports::openraft::quorum_set::VecProgressEntry::id_spec(&c1.entries@[j]) == *target;
            assert(crate::ports::openraft::quorum_set::VecProgressEntry::id_spec(&self.clock_progress.entries[j]) == *target);
        }
        let r = *self   // [O8-3d, T3] the result named: the per-entry clause is proved after the second increase
            .clock_progress
            .increase_to(target, Some(sending_time))
            .expect_glue("the target must exist in clock progress");
        proof {   // [O8-3d] an entry after the two increases is one of `c1`'s (one before, or the leader's at `sending_time`) or the target's at `sending_time`
            assert forall|t: int| 0 <= t < self.clock_progress.entries.len() implies old(self).clock_progress.entries@.contains(#[trigger] self.clock_progress.entries@[t])
                || ((self.clock_progress.entries@[t].id == crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&self.committed_vote.leader_id) || self.clock_progress.entries@[t].id == *target) && self.clock_progress.entries@[t].val == Some(sending_time)) by {
                if c1.entries@.contains(self.clock_progress.entries@[t]) {
                    let k = choose|k: int| 0 <= k < c1.entries@.len() && c1.entries@[k] == self.clock_progress.entries@[t];
                    assert(old(self).clock_progress.entries@.contains(c1.entries@[k]) || (c1.entries@[k].id == leader_node_id && c1.entries@[k].val == Some(sending_time)));
                }
            }
        }
        r
    }

    /// Get the last timestamp acknowledged by a quorum.
    pub(crate) fn last_quorum_acked_time(&self) -> (r: Option<InstantOf>)
        ensures r == self.clock_progress.quorum_accepted,   // [O4-7]
    {
        *self.clock_progress.quorum_accepted()
    }

    /// Report the clock progress as a [`QuorumNotEnough`] error.
    ///
    /// The reported `got` set names the voters whose last acknowledged RPC was sent after
    /// `min_acked_at`, so the caller can see how far the clock is from a quorum. Learners are left
    /// out because they never grant a value. This leader is always included when it is a voter: it
    /// grants its own RPCs, while [`Self::update_clock`] records that grant only once a follower
    /// responds.
    #[verifier::loop_isolation(false)]
    pub(crate) fn clock_quorum_not_enough(&self, min_acked_at: InstantOf) -> QuorumNotEnough
    where QS: fmt::Display {
        let voter_count = self.clock_progress.voter_count();

        let mut got: BTreeSet<<C as crate::ports::openraft::RaftTypeConfig>::NodeId> = BTreeSet::new();
        let mut taken = 0;
        for entry in self.clock_progress.entries.iter() {
            if taken >= voter_count {
                break;
            }
            taken += 1;
            let acked_in_time = match entry.val {
                Some(acked_at) => acked_at > min_acked_at,
                None => false,
            };
            if acked_in_time {
                got.insert(entry.id.clone());
            }
        }

        let leader_node_id = self.committed_vote.to_leader_node_id();
        if self.clock_progress.is_voter(&leader_node_id) == Some(true) {
            got.insert(leader_node_id);
        }

        QuorumNotEnough {
            cluster: self.clock_progress.quorum_set().to_string(),
            got,
        }
    }

    /// Return whether this leader's lease is valid.
    pub(crate) fn is_lease_valid(&self, leader_lease: Duration) -> bool
        requires self.clock_progress.voter_count <= self.clock_progress.entries.len(),
    {
        if self.is_self_quorum() {
            return true;
        }

        let now = crate::ports::openraft::shims::verus_glue::now();
        self.last_quorum_acked_time().is_some_and(|acked| now < crate::ports::openraft::shims::verus_glue::instant_add(acked, leader_lease))
    }

    /// Return whether this leader alone constitutes a quorum.
    pub(crate) fn is_self_quorum(&self) -> (r: bool)
        requires self.clock_progress.voter_count <= self.clock_progress.entries.len(),
        ensures r == (self.clock_progress.voter_count == 1   // [contract audit, B row 51] one voter, this leader
            && crate::ports::openraft::quorum_set::VecProgressEntry::id_spec(&self.clock_progress.entries@[0]) == crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&self.committed_vote.leader_id)),
    {
        if self.clock_progress.voter_count() != 1 {
            return false;
        }

        let leader_node_id = self.committed_vote.to_leader_node_id();
        self.clock_progress.entries[0].id == leader_node_id   // [O3, T3] the first entry (`iter().next()`)
    }

    /// Decide whether a heartbeat needs to be sent to `target` at time `now`.
    ///
    /// A heartbeat is redundant if `target` has recently acknowledged an RPC (log replication
    /// or heartbeat): the acknowledgment proves the follower's liveness and already extended
    /// the leader lease via [`Self::clock_progress`], which records the *sending* time of the
    /// last acknowledged RPC.
    ///
    /// `min_interval` is [`Config::heartbeat_min_interval`]; `0` disables suppression so that
    /// a heartbeat is always sent.
    ///
    /// [`Config::heartbeat_min_interval`]: `crate::ports::openraft::Config::heartbeat_min_interval`
    pub(crate) fn need_heartbeat(&self, target: &<C as crate::ports::openraft::RaftTypeConfig>::NodeId, now: InstantOf, min_interval: Duration) -> bool {
        let acked = self.clock_progress.try_get(target).and_then(|entry| entry.val);
        acked.is_none_or(|sending_time| now >= crate::ports::openraft::shims::verus_glue::instant_add(sending_time, min_interval))
    }

    pub(crate) fn is_replication_stream_valid(&self, target: &<C as crate::ports::openraft::RaftTypeConfig>::NodeId, stream_id: StreamId) -> bool {
        if let Some(entry) = self.progress.try_get(target) {
        if entry.data.stream_id == stream_id {
            return true;
        }
        }

        crate::ports::openraft::shims::tracing::warn_!(
            "{}: target node {} stream_id:{} not found in progress tracker. It may be from a delayed message, ignore",
            func_name!(),
            target,
            stream_id,
        );

        false
    }
}

#[cfg(test)]
#[verifier::external]
mod tests {
    use crate::ports::openraft::type_config_impl::C;
    use std::collections::BTreeSet;
    use std::sync::Arc;
    use std::time::Duration;

    use crate::ports::openraft::shims::maplit::btreeset;

    use crate::ports::openraft::Membership;
    use crate::ports::openraft::Vote;
    use crate::ports::openraft::base::shared_id_generator::SharedIdGenerator;
    use crate::ports::openraft::engine::leader_log_ids::LeaderLogIds;
    use crate::ports::openraft::engine::testing::log_id;
    use crate::ports::openraft::proposer::Leader;
    use crate::ports::openraft::type_config::TypeConfigExt;
    use crate::ports::openraft::vote::raft_vote::RaftVoteExt;

    #[test]
    fn test_leader_new_with_proposed_log_id() {
        crate::ports::openraft::shims::tracing::info!("--- vote greater than last log id, create new noop_log_id");
        {
            let vote = Vote::new(2, 2).to_committed();
            let leader = Leader::<_>::new(
                vote,
                vec![btreeset! {1, 2, 3}],
                vec![],
                Some(LeaderLogIds::new(*log_id(1, 2, 0).committed_leader_id(), 1, 3)),
                SharedIdGenerator::new());

            assert_eq!(leader.noop_log_id(), &log_id(2, 2, 4));
            assert_eq!(leader.last_log_id(), Some(&log_id(1, 2, 3)));
        }

        crate::ports::openraft::shims::tracing::info!("--- vote equals last log id, reuse noop_log_id");
        {
            let vote = Vote::new(1, 2).to_committed();
            let leader = Leader::<_>::new(
                vote,
                vec![btreeset! {1, 2, 3}],
                vec![],
                Some(LeaderLogIds::new(*log_id(1, 2, 0).committed_leader_id(), 1, 3)),
                SharedIdGenerator::new());

            assert_eq!(leader.noop_log_id(), &log_id(1, 2, 1));
            assert_eq!(leader.last_log_id(), Some(&log_id(1, 2, 3)));
        }

        crate::ports::openraft::shims::tracing::info!("--- vote equals last log id, reuse noop_log_id, last_leader_log_id.len()==1");
        {
            let vote = Vote::new(1, 2).to_committed();
            let leader = Leader::<_>::new(
                vote,
                vec![btreeset! {1, 2, 3}],
                vec![],
                Some(LeaderLogIds::new_single(log_id(1, 2, 3))),
                SharedIdGenerator::new());

            assert_eq!(leader.noop_log_id(), &log_id(1, 2, 3));
            assert_eq!(leader.last_log_id(), Some(&log_id(1, 2, 3)));
        }

        crate::ports::openraft::shims::tracing::info!("--- no last log ids, create new noop_log_id, last_leader_log_id.len()==0");
        {
            let vote = Vote::new(1, 2).to_committed();
            let leader =
                Leader::<_>::new(vote, vec![btreeset! {1, 2, 3}], vec![], None, SharedIdGenerator::new());

            assert_eq!(leader.noop_log_id(), &log_id(1, 2, 0));
            assert_eq!(leader.last_log_id(), None);
        }
    }

    #[test]
    fn test_leader_established() {
        let vote = Vote::new(2, 2).to_committed();
        let mut leader = Leader::<_>::new(
            vote,
            vec![btreeset! {1, 2, 3}],
            vec![],
            Some(LeaderLogIds::new_single(log_id(1, 2, 3))),
            SharedIdGenerator::new());

        let log_ids: Vec<_> = leader.assign_log_ids(1).unwrap().into_iter().collect();

        assert_eq!(
            log_ids,
            vec![log_id(2, 2, 4)],
            "entry log id assigned following last-log-id"
        );
        assert_eq!(Some(log_id(2, 2, 4)), leader.last_log_id);
    }

    #[test]
    fn test_1_entry_none_last_log_id() {
        let vote = Vote::new(0, 0).to_committed();
        let mut leading =
            Leader::<_>::new(vote, vec![btreeset! {1, 2, 3}], vec![], None, SharedIdGenerator::new());

        let log_ids: Vec<_> = leading.assign_log_ids(1).unwrap().into_iter().collect();

        assert_eq!(log_ids, vec![log_id(0, 0, 0)]);
        assert_eq!(Some(log_id(0, 0, 0)), leading.last_log_id);
    }

    #[test]
    fn test_no_entries_provided() {
        let vote = Vote::new(2, 2).to_committed();
        let mut leading = Leader::<_>::new(
            vote,
            vec![btreeset! {1, 2, 3}],
            vec![],
            Some(LeaderLogIds::new_single(log_id(1, 1, 8))),
            SharedIdGenerator::new());

        let log_ids = leading.assign_log_ids(0);
        assert_eq!(log_ids, None);
        assert_eq!(Some(log_id(1, 1, 8)), leading.last_log_id);
    }

    #[test]
    fn test_multiple_entries() {
        let vote = Vote::new(2, 2).to_committed();
        let mut leading = Leader::<_>::new(
            vote,
            vec![btreeset! {1, 2, 3}],
            vec![],
            Some(LeaderLogIds::new_single(log_id(1, 1, 8))),
            SharedIdGenerator::new());

        let log_ids: Vec<_> = leading.assign_log_ids(3).unwrap().into_iter().collect();
        assert_eq!(log_ids, vec![log_id(2, 2, 9), log_id(2, 2, 10), log_id(2, 2, 11)]);
        assert_eq!(Some(log_id(2, 2, 11)), leading.last_log_id);
    }

    #[test]
    fn test_leading_last_quorum_acked_time_leader_is_voter() {
        let mut leading = Leader::<Vec<BTreeSet<u64>>>::new(
            Vote::new(2, 1).to_committed(),
            vec![btreeset! {1, 2, 3}],
            vec![4],
            None,
            SharedIdGenerator::new());

        let now1 = crate::ports::openraft::shims::verus_glue::now();

        leading.update_clock(&2, now1);
        let t1 = leading.last_quorum_acked_time();
        assert_eq!(Some(now1), t1, "n1(leader) and n2 acked, t1 > t2");
    }

    #[test]
    fn test_leading_last_quorum_acked_time_leader_is_learner() {
        let mut leading = Leader::<Vec<BTreeSet<u64>>>::new(
            Vote::new(2, 4).to_committed(),
            vec![btreeset! {1, 2, 3}],
            vec![4],
            None,
            SharedIdGenerator::new());

        let t2 = crate::ports::openraft::shims::verus_glue::now();
        leading.update_clock(&2, t2);
        let t = leading.last_quorum_acked_time();
        assert!(t.is_none(), "n1(leader+learner) does not count in quorum");

        let t3 = crate::ports::openraft::shims::verus_glue::now();
        leading.update_clock(&3, t3);
        let t = leading.last_quorum_acked_time();
        assert_eq!(Some(t2), t, "n2 and n3 acked");
    }

    #[test]
    fn test_leading_last_quorum_acked_time_leader_is_not_member() {
        let mut leading = Leader::<Vec<BTreeSet<u64>>>::new(
            Vote::new(2, 5).to_committed(),
            vec![btreeset! {1, 2, 3}],
            vec![4],
            None,
            SharedIdGenerator::new());

        let t2 = crate::ports::openraft::shims::verus_glue::now();
        leading.update_clock(&2, t2);
        let t = leading.last_quorum_acked_time();
        assert!(t.is_none(), "n1(leader+learner) does not count in quorum");

        let t3 = crate::ports::openraft::shims::verus_glue::now();
        leading.update_clock(&3, t3);
        let t = leading.last_quorum_acked_time();
        assert_eq!(Some(t2), t, "n2 and n3 acked");
    }

    #[test]
    fn test_clock_quorum_not_enough() {
        // Voters {1,2,3} with learner {4}; node 1 is the leader.
        let membership = Membership::<u64, crate::ports::openraft::EmptyNode>::new_with_defaults(vec![btreeset! {1, 2, 3}], vec![4]);
        let quorum_set = Arc::new(membership);
        let mut leading = Leader::<_>::new(
            Vote::new(2, 1).to_committed(),
            quorum_set.clone(),
            vec![4],
            None,
            SharedIdGenerator::new());

        let t1 = crate::ports::openraft::shims::verus_glue::now();
        let t2 = t1 + Duration::from_millis(10);

        let err = leading.clock_quorum_not_enough(t1);
        assert_eq!(
            btreeset! {1},
            err.got,
            "the leader grants its own RPCs before any response"
        );
        assert_eq!(quorum_set.to_string(), err.cluster);

        leading.update_clock(&2, t1);
        let err = leading.clock_quorum_not_enough(t1);
        assert_eq!(btreeset! {1}, err.got, "an RPC sent at t1 is not newer than t1");

        leading.update_clock(&2, t2);
        let err = leading.clock_quorum_not_enough(t1);
        assert_eq!(btreeset! {1, 2}, err.got, "n2 acked an RPC sent after t1");

        leading.update_clock(&4, t2);
        let err = leading.clock_quorum_not_enough(t2);
        assert_eq!(
            btreeset! {1},
            err.got,
            "learner n4 is not counted, and n2's ack is too old"
        );
    }

    #[test]
    fn test_need_heartbeat() {
        let mut leading = Leader::<Vec<BTreeSet<u64>>>::new(
            Vote::new(2, 1).to_committed(),
            vec![btreeset! {1, 2, 3}],
            vec![4],
            None,
            SharedIdGenerator::new());

        let min_interval = Duration::from_millis(100);
        let t0 = crate::ports::openraft::shims::verus_glue::now();

        assert!(
            leading.need_heartbeat(&2, t0, min_interval),
            "never acknowledged: must send"
        );
        assert!(
            leading.need_heartbeat(&9, t0, min_interval),
            "unknown target: must send"
        );

        leading.clock_progress.increase_to(&2, Some(t0));

        assert!(
            !leading.need_heartbeat(&2, t0 + Duration::from_millis(99), min_interval),
            "acked RPC sent within min_interval: suppressed"
        );
        assert!(
            leading.need_heartbeat(&2, t0 + Duration::from_millis(100), min_interval),
            "acked RPC sending time is min_interval old: must send"
        );
        assert!(
            leading.need_heartbeat(&2, t0, Duration::ZERO),
            "zero min_interval disables suppression"
        );
        assert!(
            leading.need_heartbeat(&3, t0 + Duration::from_millis(99), min_interval),
            "only the acked follower is suppressed"
        );
    }
}

} // verus!
