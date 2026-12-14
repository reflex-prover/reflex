//! Port of openraft `openraft/src/progress/entry/update.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::shims::display_more::DisplayOptionExt;

use crate::ports::openraft::LogIdOptionExt;
use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::engine::EngineConfig;
use crate::ports::openraft::progress::Inflight;
use crate::ports::openraft::progress::entry::ProgressEntry;
use crate::ports::openraft::progress::inflight_id::InflightId;
use crate::ports::openraft::type_config::alias::LogIdOf;
use vstd::prelude::*;

verus! {

/// It implements updating operations for a [`ProgressEntry`]
pub struct Updater<'a>
{
    pub engine_config: &'a EngineConfig,
    pub entry: &'a mut ProgressEntry,
}

impl<'a> Updater<'a>
{
    #[verifier::deprecated_postcondition_mut_ref_style(false)]   // [contract audit, B rows 11/14] `final` names the entry the handle writes through to
    pub(crate) fn new(engine_config: &'a EngineConfig, entry: &'a mut ProgressEntry) -> (r: Self)
        ensures r.engine_config == engine_config, *r.entry == *old(entry), *final(r.entry) == *final(entry),   // [contract audit, B rows 11/14] the handle writes through to the entry
    {
        Self { engine_config, entry }
    }

    /// Update the conflicting log index for this follower.
    ///
    /// The conflicting log index is the last log index found on a follower that does not match
    /// the leader's log at that position.
    ///
    /// If `inflight_id` is `Some`, the inflight state is reset because the response corresponds
    /// to a replication request with log payload. If `None`, the response is from an RPC without
    /// payload (e.g., heartbeat), and inflight state is not modified. A payload response with a
    /// stale inflight ID leaves the entire progress entry unchanged.
    ///
    /// Normally, the `conflict` index should be greater than or equal to the `matching` index
    /// when follower data is intact. However, for testing purposes, a follower may clean its
    /// data and require the leader to replicate all data from the beginning.
    ///
    /// To allow follower log reversion, enable [`Config::allow_log_reversion`].
    ///
    /// When log reversion is allowed and the conflict is before the last known matching log,
    /// this method resets `matching` to `None`. This lowers the progress value, so the caller
    /// must apply it via `VecProgress::reset_entry_with()`, which moves the entry down to keep
    /// the progress ordering while keeping the already quorum-accepted value: a value accepted
    /// by a quorum must never be withdrawn.
    ///
    /// [`Config::allow_log_reversion`]: `crate::ports::openraft::config::Config::allow_log_reversion`
    #[verifier::deprecated_postcondition_mut_ref_style(false)]   // [contract audit, B rows 11/14] `final` names the entry the handle writes through to
    pub(crate) fn update_conflicting(&mut self, conflict: u64, inflight_id: Option<InflightId>)
        ensures   // [contract audit, B rows 11/14] the entry keeps its id; the search window only shrinks; matching stays or is reset
            *final(final(self).entry) == *final(old(self).entry), final(self).engine_config == old(self).engine_config,
            final(self).entry.id == old(self).entry.id,
            final(self).entry.data.searching_end <= old(self).entry.data.searching_end,
            final(self).entry.matching == old(self).entry.matching || final(self).entry.matching is None,
            // [contract audit, S row 43] with log reversion off (the entry's flag and the configuration's, K8) the matching stays; the flag is only ever cleared here
            (!old(self).entry.data.allow_log_reversion && old(self).engine_config.no_reversion()) ==> final(self).entry.matching == old(self).entry.matching,
            final(self).entry.data.allow_log_reversion ==> old(self).entry.data.allow_log_reversion,
    {
        crate::ports::openraft::shims::tracing::debug!(
            "update_conflict: current progress_entry: {}; conflict: {}",
            self.entry,
            conflict
        );

        // The inflight may be None if the conflict is caused by a heartbeat response.
        if let Some(inflight_id) = inflight_id {
            let applied = self.entry.data.inflight.conflict(conflict, inflight_id);
            if !applied {
                return;
            }
        }

        if conflict >= self.entry.data.searching_end {
            crate::ports::openraft::shims::tracing::debug!(
                "conflict {} >= searching_end {}; no need to update",
                conflict,
                self.entry.data.searching_end
            );
            return;
        }

        self.entry.data.searching_end = conflict;

        // An already matching log id is found lost:
        //
        // - If log reversion is allowed, just restart the binary search from the beginning.
        // - Otherwise, panic it.

        let allow_reset = self.entry.data.allow_log_reversion || self.engine_config.allow_log_reversion;

        if allow_reset {
            if conflict < self.entry.matching().next_index() {
                crate::ports::openraft::shims::tracing::warn_!(
                    "conflict {} < last matching {}: \
                    follower log is reverted; \
                    with 'allow_log_reversion' enabled, this is allowed.",
                    conflict,
                    self.entry.matching().display(),
                );

                // This is the only place replication progress is allowed to move backward.
                // The caller applies it via `VecProgress::reset_entry_with()`, which restores
                // the progress ordering without lowering the quorum-accepted value.
                self.entry.matching = None;
                self.entry.data.allow_log_reversion = false;

                // Reset pipeline mode when logs are reverted
                if self.entry.data.inflight.is_logs_since() {
                    self.entry.data.inflight = Inflight::None;
                }
            }
        } else {
            // [O3, K8] host contract: without `allow_log_reversion` a follower never reports a conflict below
            // the position it acknowledged (openraft's own run-time check; the gate K8 keeps the flag off)
            crate::ports::openraft::shims::verus_glue::debug_assert_host!(
                conflict >= self.entry.matching().next_index(),
                "follower log reversion is not allowed \
                without `allow_log_reversion` enabled; \
                matching: {}; conflict: {}",
                self.entry.matching().display(),
                conflict
            );
        }
    }

    /// Update the matching log id for this follower when replication succeeds.
    ///
    /// If `inflight_id` is `Some`, the inflight state is acknowledged because the response
    /// corresponds to a replication request with log payload. If `None`, the response is from
    /// an RPC without payload (e.g., heartbeat), and inflight state is not modified.
    #[verifier::deprecated_postcondition_mut_ref_style(false)]   // [contract audit, B rows 11/14] `final` names the entry the handle writes through to
    pub(crate) fn update_matching(&mut self, matching: Option<LogIdOf>, inflight_id: Option<InflightId>)
        ensures   // [contract audit, B rows 11/14] the entry keeps its id; matching stays or moves up to `matching`, and the search window ends at most past it
            *final(final(self).entry) == *final(old(self).entry), final(self).engine_config == old(self).engine_config,
            final(self).entry.id == old(self).entry.id,
            final(self).entry.matching == old(self).entry.matching
                || (final(self).entry.matching == matching && crate::ports::openraft::coupling::quorum::p_gt(matching, old(self).entry.matching)),
            final(self).entry.data.searching_end == old(self).entry.data.searching_end
                || final(self).entry.data.searching_end == <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&matching),
            final(self).entry.data.allow_log_reversion == old(self).entry.data.allow_log_reversion,   // [contract audit, S row 43]
    {
        crate::ports::openraft::shims::tracing::debug!(
            "update_matching: current progress_entry: {}; matching: {}",
            self.entry,
            matching.display()
        );

        if let Some(inflight_id) = inflight_id {
            let applied = self.entry.data.inflight.ack(matching.clone(), inflight_id);
            if !applied {
                // Stale payload ack: a newer request superseded this one, or a concurrent log
                // reversion cleared the inflight to `None` (see `update_conflicting`). Do not
                // advance `matching`: the follower no longer holds the acked logs, and counting
                // them as matched could form a false quorum over data the follower has reverted.
                return;
            }
        }

        // An acknowledgement may clear inflight without advancing matching.
        if matching <= self.entry.matching {
            return;
        }

        proof {   // [O3] `!(matching <= old)` gives `matching >= old`: the log-id order is total
            if let (Some(a), Some(b)) = (matching, self.entry.matching) { crate::ports::openraft::shims::verus_glue::lemma_log_id_order_total(a, b); }
        }
        crate::ports::openraft::shims::verus_glue::debug_assert!(matching.is_some(), "a valid update can never set matching to None");
        crate::ports::openraft::shims::verus_glue::debug_assert!(matching.as_ref() >= self.entry.matching());
        self.entry.matching = matching;

        let matching_next = self.entry.matching().next_index();
        self.entry.data.searching_end = std::cmp::max(self.entry.data.searching_end, matching_next);
    }
}

} // verus!
