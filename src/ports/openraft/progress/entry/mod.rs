//! Port of openraft `openraft/src/progress/entry/mod.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::type_config_impl::C;
pub(crate) mod update;

use std::error::Error;
use std::fmt::Debug;
use std::fmt::Display;
use std::fmt::Formatter;

use crate::ports::openraft::shims::display_more::DisplayOptionExt;
use crate::ports::openraft::shims::validit::Validate;

use crate::ports::openraft::LogIdOptionExt;
use crate::ports::openraft::RaftState;
use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::engine::EngineConfig;
use crate::ports::openraft::progress::VecProgressEntry;
use crate::ports::openraft::progress::VecProgressEntryData;
use crate::ports::openraft::progress::entry::update::Updater;
use crate::ports::openraft::progress::inflight::Inflight;
use crate::ports::openraft::progress::stream_id::StreamId;
use crate::ports::openraft::raft_state::LogStateReader;
use crate::ports::openraft::type_config::alias::LogIdOf;
use vstd::prelude::*;

verus! {

/// State of replication to a target node.
#[derive(Clone, Copy, Debug)]
#[derive(PartialEq, Eq)]
pub struct ProgressEntry
{
    pub id: <C as crate::ports::openraft::RaftTypeConfig>::NodeId,

    /// The id of the last matching log on the target following node.
    pub matching: Option<LogIdOf>,

    pub data: ProgressData,
}

/// Application-owned replication state that is not used for quorum calculation.
#[derive(Clone, Copy, Debug)]
#[derive(PartialEq, Eq)]
pub struct ProgressData
{
    pub stream_id: StreamId,

    /// The data being transmitted in flight.
    ///
    /// A non-none inflight expects a response when the data was successfully sent or failed.
    pub inflight: Inflight,

    /// One plus the max log index on the following node that might match the leader log.
    pub searching_end: u64,

    /// If true, reset the progress by setting matching to `None` when the follower's
    /// log is found reverted to an early state.
    ///
    /// This allows the target node to clean its data and wait for the leader to replicate all data
    /// to it.
    ///
    /// This flag will be cleared after the progress entry is reset.
    pub allow_log_reversion: bool,
}

impl ProgressEntry
{
    #[allow(dead_code)]
    pub(crate) fn testing_new(id: <C as crate::ports::openraft::RaftTypeConfig>::NodeId, matching: Option<LogIdOf>) -> Self {
        Self {
            id,
            matching: matching.clone(),
            data: ProgressData::new(StreamId::new(0), matching.next_index()),
        }
    }

    /// Create a progress entry that does not have any matching log id.
    ///
    /// It's going to initiate a binary search to find the minimal matching log id.
    pub(crate) fn empty(id: <C as crate::ports::openraft::RaftTypeConfig>::NodeId, stream_id: StreamId, end: u64) -> (r: Self)
        ensures r.id == id, r.matching is None,   // [O4-3]
            r.data.searching_end == end,   // [contract audit, B row 14]
            !r.data.allow_log_reversion,   // [contract audit, S row 43] a fresh entry allows no reversion
    {
        Self {
            id,
            matching: None,
            data: ProgressData::new(stream_id, end),
        }
    }

    pub(crate) fn matching(&self) -> (r: Option<&LogIdOf>)
        ensures match r { Some(x) => self.matching == Some(*x), None => self.matching is None },
    {
        self.matching.as_ref()
    }

    // This method is only used by tests.
    #[allow(dead_code)]
    pub(crate) fn with_inflight(self, inflight: Inflight) -> Self
        requires self.data.inflight == Inflight::None,
    {
        let mut this = self;
        crate::ports::openraft::shims::verus_glue::debug_assert_eq!(this.data.inflight, Inflight::None);

        this.data.inflight = inflight;
        this
    }

    #[verifier::deprecated_postcondition_mut_ref_style(false)]   // [contract audit, B rows 11/14] `final` names the entry the handle writes through to
    pub(crate) fn new_updater<'a>(&'a mut self, engine_config: &'a EngineConfig) -> (r: Updater<'a>)
        ensures r.engine_config == engine_config, *r.entry == *old(self), *final(r.entry) == *final(self),   // [contract audit, B rows 11/14] the handle writes through to the entry
    {
        Updater::new(engine_config, self)
    }
}

impl ProgressData
{
    pub(crate) fn new(stream_id: StreamId, searching_end: u64) -> (r: Self)
        ensures r.searching_end == searching_end,   // [contract audit, B row 14]
            !r.allow_log_reversion,   // [contract audit, S row 43]
    {
        Self {
            stream_id,
            inflight: Inflight::None,
            searching_end,
            allow_log_reversion: false,
        }
    }
}

impl VecProgressEntry for ProgressEntry
{
    type Id = <C as crate::ports::openraft::RaftTypeConfig>::NodeId;
    type Progress = Option<LogIdOf>;

    open spec fn id_spec(&self) -> Self::Id { self.id }

    open spec fn progress_spec(&self) -> Option<LogIdOf> { self.matching }

    fn id(&self) -> (r: &Self::Id)
        ensures *r == self.id_spec(),
    {
        &self.id
    }

    fn progress(&self) -> (r: &Self::Progress)
        ensures *r == self.progress_spec(),
    {
        &self.matching
    }

    fn progress_mut(&mut self) -> &mut Self::Progress {
        &mut self.matching
    }

    fn set_progress(&mut self, progress: Self::Progress)
        ensures self.progress_spec() == progress, self.id_spec() == old(self).id_spec(),
    {
        self.matching = progress;
    }
}

impl VecProgressEntryData for ProgressEntry
{
    type Data = ProgressData;

    fn data(&self) -> &Self::Data {
        &self.data
    }

    fn data_mut(&mut self) -> &mut Self::Data {
        &mut self.data
    }
}

impl ProgressEntry
{
    /// Return if a range of log id `..=log_id` is inflight sending.
    ///
    /// `prev_log_id` is never inflight.
    pub(crate) fn is_log_range_inflight(&self, upto: &LogIdOf) -> bool {
        match &self.data.inflight {
            Inflight::None => false,
            Inflight::Probe { log_id_range, .. } => {
                let lid = Some(upto);
                lid > log_id_range.prev.as_ref()
            }
            Inflight::Snapshot { inflight_id: _ } => false,
            Inflight::LogsSince { prev, .. } => {
                // All logs after prev are inflight in streaming mode
                let lid = Some(upto);
                lid > prev.as_ref()
            }
        }
    }

    /// Initialize a replication action: sending log entries or sending a snapshot.
    ///
    /// If there is an action in progress, i.e., `inflight` is not None, it returns an `Err`
    /// containing the current `inflight` data.
    ///
    /// See: [Algorithm to find the last matching log id on a Follower][algo].
    ///
    /// # Decision logic
    ///
    /// The follower's last log id matching the leader's log is known to lie in the range
    /// `[matching, searching_end)`; the invariant `matching.next_index() <= searching_end`
    /// always holds. This puts the progress in one of two regimes:
    ///
    /// - **Probing** (`matching.next_index() < searching_end`): the exact matching point is not yet
    ///   determined. Send one AppendEntries from the candidate range `(prev, last]`
    ///   ([`Inflight::Probe`]) with `prev` at a binary-search midpoint: a success response raises
    ///   `matching`, a conflict response lowers `searching_end`, until the range collapses.
    ///
    /// - **Pipeline** (`matching.next_index() == searching_end`): the matching point is exactly
    ///   `matching`. Stream all logs after it, with no fixed upper bound ([`Inflight::LogsSince`]).
    ///
    /// Purging constrains what AppendEntries can be built: log entries at index
    /// `<= purge_upto` are deleted, and only the log id at `purge_upto` itself is still
    /// known, as the snapshot's last log id. Thus the lowest usable `prev` is `purge_upto`.
    /// A snapshot must be sent instead of logs in exactly two situations:
    ///
    /// 1. `searching_end < purge_upto_next`, in either regime: every candidate matching position
    ///    lies strictly below the purge boundary. The lowest possible probe, `prev = purge_upto`,
    ///    sits at an index `>= searching_end` — a position already known not to match — so the
    ///    follower would reply with a conflict at that same index, which carries no new information
    ///    and is discarded (see [`Updater::update_conflicting`]): log replication cannot make
    ///    progress. `searching_end == purge_upto_next` is excluded: `prev = purge_upto` is then at
    ///    index `searching_end - 1`, still a candidate position worth probing.
    ///
    /// 2. Probing while the leader log is fully purged (`purge_upto == last_log_id`, which makes
    ///    the send range empty: `start == end`): the probe cannot carry any entry, and
    ///    [`Inflight::probe`] cannot represent an AppendEntries without payload — an empty range
    ///    collapses to [`Inflight::None`]. Pipeline mode is not affected: [`Inflight::LogsSince`]
    ///    is an open-ended stream, and an empty tail is valid.
    ///
    /// [algo]: crate::ports::openraft::docs::protocol::replication::log_replication#algorithm-to-find-the-last-matching-log-id-on-a-follower
    /// [`Updater::update_conflicting`]: crate::ports::openraft::progress::entry::update::Updater::update_conflicting
    pub(crate) fn next_send(
        &mut self,
        log_state: &mut RaftState,
        max_entries: u64,
    ) -> (r: Result<&Inflight, &Inflight>)
        requires self.data.searching_end <= <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&log_state.log_ids.last_spec()),
            old(log_state).log_ids.wf(), old(log_state).log_ids.last_index_view() < u64::MAX, old(log_state).probe_ok(),   // [contract audit, B row 15] the probe range's ends are ids of the log, in order
        ensures log_state.gs == old(log_state).gs, log_state.snapshot_meta == old(log_state).snapshot_meta, log_state.purge_upto == old(log_state).purge_upto, crate::ports::openraft::coupling::member::mem_frame(old(log_state).membership_state, log_state.membership_state), log_state.membership_state == old(log_state).membership_state, log_state.vote == old(log_state).vote, log_state.log_ids == old(log_state).log_ids, log_state.membership_state == old(log_state).membership_state, log_state.io_state == old(log_state).io_state,
            self.id == old(self).id, self.matching == old(self).matching,   // [O4-3] only the inflight state changes
            self.data.searching_end == old(self).data.searching_end,   // [contract audit, B row 14]
            self.data.allow_log_reversion == old(self).data.allow_log_reversion,   // [contract audit, S row 43]
            r matches Ok(i) ==> !(*i is None),   // [contract audit, B row 15] an inflight handed out is not empty
    {
        if !self.data.inflight.is_none() {
            return Err(&self.data.inflight);
        }

        let last_next = log_state.last_log_id().next_index();
        crate::ports::openraft::shims::verus_glue::debug_assert!(
            self.data.searching_end <= last_next,
            "expect: searching_end: {} <= last_log_id.next_index: {}",
            self.data.searching_end,
            last_next
        );

        let purge_upto_next = log_state.purge_upto().next_index();
        let inflight_id = log_state.new_inflight_id();

        // Snapshot condition 1: all candidate matching positions are purged.
        if self.data.searching_end < purge_upto_next {
            self.data.inflight = Inflight::snapshot(inflight_id);
            return Ok(&self.data.inflight);
        }

        let matching_next = self.matching().next_index();
        let is_probing = matching_next < self.data.searching_end;

        if is_probing {
            // Probe at the binary-search midpoint, but not below the purge boundary.
            // `start <= searching_end` still holds: `mid <= searching_end` by construction,
            // and `purge_upto_next <= searching_end` by snapshot condition 1 above.
            let mid = Self::calc_mid(matching_next, self.data.searching_end);
            let start = std::cmp::max(mid, purge_upto_next);
            let end = std::cmp::min(crate::ports::openraft::shims::verus_glue::add_sat(start, max_entries), last_next);

            // Snapshot condition 2: the leader log is fully purged; there is no entry
            // for the probe to carry.
            if start == end {
                self.data.inflight = Inflight::snapshot(inflight_id);
                return Ok(&self.data.inflight);
            }

            let prev = log_state.prev_log_id(start);
            let last = log_state.prev_log_id(end);
            proof {   // [contract audit, B row 15, proved] the range is non-empty: `start < end` (`searching_end` bounds `start`,
                // row 14), both ends are ids of the log (at or above the purge, `probe_ok`), and its leaders do not decrease
                reveal(crate::ports::openraft::engine::LogIdList::wf);
                reveal(crate::ports::openraft::coupling::view::probe_ok_of);
                broadcast use vstd::laws_cmp::group_laws_cmp;
                assert(vstd::laws_cmp::obeys_cmp::<u64>());
                crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv();
                crate::ports::openraft::coupling::quorum::lemma_clone_clid();
                let l = log_state.log_ids;
                assert(start < end);
                assert(l.last_spec() is Some);
                let b = (end - 1) as int;
                assert(l.at_view(b) is Some);
                assert(last == l.at_view(b));
                if start > 0 {
                    let a = (start - 1) as int;
                    assert(l.at_view(a) is Some);
                    assert(prev == l.at_view(a));
                    assert(crate::ports::openraft::coupling::quorum::p_ge(l.at_view(b).unwrap().leader_id, l.at_view(a).unwrap().leader_id));
                }
            }
            self.data.inflight = Inflight::probe(prev, last, inflight_id);
        } else {
            // Pipeline: stream every log after the known matching point.
            // Snapshot condition 1 ensured `matching >= purge_upto`: no needed log is purged.
            self.data.inflight = Inflight::LogsSince {
                prev: self.matching.clone(),
                inflight_id,
            };
        }

        Ok(&self.data.inflight)
    }

    /// Return the index range (`[start,end]`) of the first log in the next AppendEntries.
    ///
    /// The returned range is left close and right close.
    #[allow(dead_code)]
    pub(crate) fn sending_start(&self) -> (u64, u64)
        requires <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&self.matching) <= self.data.searching_end,
    {
        let mid = Self::calc_mid(self.matching().next_index(), self.data.searching_end);
        (mid, self.data.searching_end)
    }

    fn calc_mid(matching_next: u64, end: u64) -> (r: u64)
        requires matching_next <= end,
        ensures matching_next <= r <= end,   // [contract audit, B row 15] the midpoint lies in the window
    {
        crate::ports::openraft::shims::verus_glue::debug_assert!(matching_next <= end);
        let d = crate::ports::openraft::shims::verus_glue::sub_sat(end, matching_next);
        let offset = d / 16 * 8;
        proof { assert(offset <= d) by (nonlinear_arith) requires offset == d / 16 * 8; }   // [contract audit, B row 15]
        matching_next + offset
    }
}

#[verifier::external]
impl Display for ProgressEntry
{
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "{{P({})[{}, {}), inflight:{}}}",
            self.data.stream_id,
            self.matching().display(),
            self.data.searching_end,
            self.data.inflight,
        )
    }
}

#[verifier::external]
impl Validate for ProgressEntry
{
    fn validate(&self) -> Result<(), Box<dyn Error>> {
        crate::ports::openraft::shims::validit::less_equal!(self.matching().next_index(), self.data.searching_end);

        self.data.inflight.validate()?;

        match &self.data.inflight {
            Inflight::None => {}
            Inflight::Probe { log_id_range, .. } => {
                // matching <= prev_log_id              <= last_log_id
                //             prev_log_id.next_index() <= searching_end
                crate::ports::openraft::shims::validit::less_equal!(self.matching(), log_id_range.prev.as_ref());
                crate::ports::openraft::shims::validit::less_equal!(log_id_range.prev.next_index(), self.data.searching_end);
            }
            Inflight::Snapshot { inflight_id: _ } => {}
            Inflight::LogsSince { .. } => {}
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests;

} // verus!
