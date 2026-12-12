//! Port of openraft `openraft/src/engine/pending_responds.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use std::collections::VecDeque;
use std::fmt;

use crate::ports::openraft::RaftTypeConfig;
use crate::ports::openraft::engine::Respond;
use crate::ports::openraft::engine::respond_command::PendingRespond;
use crate::ports::openraft::raft_state::IOId;
use crate::ports::openraft::raft_state::io_state::IOState;
use crate::ports::openraft::type_config::alias::LogIdOf;
use vstd::prelude::*;

verus! {

/// Queues of pending responds waiting for IO conditions to be satisfied.
#[derive(Debug, Default)]
pub struct PendingResponds
{
    /// Responds waiting for log IO to be flushed to storage.
    pub on_log_io: VecDeque<PendingRespond<IOId>>,

    /// Responds waiting for log entries to be flushed to storage.
    pub on_log_flush: VecDeque<PendingRespond<LogIdOf>>,

    /// Responds waiting for log entries to be applied to state machine.
    pub on_apply: VecDeque<PendingRespond<LogIdOf>>,

    /// Responds waiting for snapshot to be built.
    pub on_snapshot: VecDeque<PendingRespond<LogIdOf>>,
}

impl PendingResponds
{
    pub(crate) fn new(capacity: usize) -> Self {
        Self {
            on_log_io: VecDeque::with_capacity(capacity),
            on_log_flush: VecDeque::with_capacity(capacity),
            on_apply: VecDeque::with_capacity(capacity),
            on_snapshot: VecDeque::with_capacity(capacity),
        }
    }

    /// Drain all satisfied responds based on the current IO state.
    ///
    /// Returns an iterator that yields all responds whose conditions are met by the provided
    /// IO state. The responds are removed from their respective queues as they are yielded.
    pub(crate) fn drain_satisfied<'a>(&'a mut self, io_state: &'a IOState) -> DrainSatisfied<'a> {
        DrainSatisfied {
            pending_responds: self,
            io_state,
            phase: DrainPhase::LogIO,
        }
    }
}

/// Pop the first respond from the queue if the actual value satisfies the pending condition.
pub(crate) fn pop_if_satisfied<V>(queue: &mut VecDeque<PendingRespond<V>>, actual: &V) -> (r: Option<Respond>)
where
    V: PartialOrd,
    requires <V as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec(),
    // [O10-13] what the release theorem needs of the host's pop: the front reply leaves only once its io is at or
    // below the actual cursor, and the queue loses exactly it
    ensures match r {
        Some(resp) => old(queue)@.len() > 0 && resp == old(queue)@[0].respond
            && (<V as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(actual, &old(queue)@[0].wait_for) matches Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal))
            && queue@ == old(queue)@.skip(1),
        None => queue@ == old(queue)@,
    },
{
    let front_item = queue.front()?;

    if actual >= front_item.wait_for() {
        return queue.pop_front().map(|p: PendingRespond<V>| -> (r: Respond) ensures r == p.respond { p.into_respond() });   // [O10-13, T3] the closure's contract (its body is unchanged)
    }
    None
}

/// [port-own, OCH-10] One phase of the drain as a verified loop: the replies at the front of `queue` whose condition
/// `actual` meets, in order (`pop_if_satisfied` until it yields none, as `DrainSatisfied::next` does within a phase).
/// What left is a front part of the queue, each reply with a condition at or below `actual`; the rest stays.
pub(crate) fn take_satisfied<V>(queue: &mut VecDeque<PendingRespond<V>>, actual: &V) -> (r: Vec<Respond>)
where
    V: PartialOrd,
    requires <V as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec(),
    ensures
        r@.len() <= old(queue)@.len(),
        queue@ == old(queue)@.skip(r@.len() as int),
        forall|j: int| #![trigger old(queue)@[j]] 0 <= j < r@.len() ==> r@[j] == old(queue)@[j].respond
            && (<V as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(actual, &old(queue)@[j].wait_for) matches Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal)),
{
    let mut out: Vec<Respond> = Vec::new();
    let ghost q0 = queue@;
    loop
        invariant
            <V as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec(),
            q0 == old(queue)@,
            out@.len() <= q0.len(),
            queue@ == q0.skip(out@.len() as int),
            forall|j: int| #![trigger q0[j]] 0 <= j < out@.len() ==> out@[j] == q0[j].respond
                && (<V as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(actual, &q0[j].wait_for) matches Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal)),
        decreases queue@.len(),
    {
        let ghost n = out@.len() as int;
        match pop_if_satisfied(queue, actual) {
            Some(resp) => {
                proof {
                    assert(q0.skip(n)[0] == q0[n]);
                    assert(q0.skip(n).skip(1) =~= q0.skip(n + 1));
                }
                out.push(resp);
            }
            None => { break; }
        }
    }
    out
}

/// Iterator that drains satisfied responds from pending queues.
///
/// Iterates through all phases (LogIO, LogFlush, Apply, Snapshot) and yields responds
/// whose waiting conditions are satisfied by the current IO state.
pub struct DrainSatisfied<'a>
{
    pub pending_responds: &'a mut PendingResponds,
    pub io_state: &'a IOState,
    pub phase: DrainPhase,
}

/// Phases for draining satisfied responds from pending queues.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DrainPhase {
    /// Draining responds waiting for log IO to be flushed.
    LogIO,
    /// Draining responds waiting for log entries to be flushed.
    LogFlush,
    /// Draining responds waiting for log entries to be applied.
    Apply,
    /// Draining responds waiting for snapshot to be built.
    Snapshot,
    /// All phases completed.
    Done,
}

#[verifier::external]
impl fmt::Display for DrainPhase {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DrainPhase::LogIO => write!(f, "log_io"),
            DrainPhase::LogFlush => write!(f, "log_flush"),
            DrainPhase::Apply => write!(f, "apply"),
            DrainPhase::Snapshot => write!(f, "snapshot"),
            DrainPhase::Done => write!(f, "done"),
        }
    }
}

impl<'a> Iterator for DrainSatisfied<'a>
{
    type Item = (DrainPhase, Respond);

    #[verifier::exec_allows_no_decreases_clause]
    #[verifier::loop_isolation(false)]
    fn next(&mut self) -> Option<Self::Item> {
        loop {
            match self.phase {
                DrainPhase::LogIO => {
                    if let Some(flushed) = self.io_state.log_progress.flushed() {
                    if let Some(respond) = pop_if_satisfied(&mut self.pending_responds.on_log_io, flushed) {
                        return Some((self.phase, respond));
                    }
                    }
                    self.phase = DrainPhase::LogFlush;
                }
                DrainPhase::LogFlush => {
                    if let Some(flushed) = self.io_state.log_progress.flushed() {
                    if let Some(log_id) = flushed.last_log_id() {
                    if let Some(respond) = pop_if_satisfied(&mut self.pending_responds.on_log_flush, log_id) {
                        return Some((self.phase, respond));
                    }
                    }
                    }
                    self.phase = DrainPhase::Apply;
                }
                DrainPhase::Apply => {
                    if let Some(applied) = self.io_state.apply_progress.flushed() {
                    if let Some(respond) = pop_if_satisfied(&mut self.pending_responds.on_apply, applied) {
                        return Some((self.phase, respond));
                    }
                    }
                    self.phase = DrainPhase::Snapshot;
                }
                DrainPhase::Snapshot => {
                    if let Some(snapshot) = self.io_state.snapshot.flushed() {
                    if let Some(respond) = pop_if_satisfied(&mut self.pending_responds.on_snapshot, snapshot) {
                        return Some((self.phase, respond));
                    }
                    }
                    self.phase = DrainPhase::Done;
                }
                DrainPhase::Done => {
                    return None;
                }
            }
        }
    }
}

#[cfg(test)]
#[verifier::external]
mod tests {
    use crate::ports::openraft::shims::host_runtime::HostRuntime as TokioRuntime;

    use super::*;
    use crate::ports::openraft::AsyncRuntime;
    use crate::ports::openraft::Vote;
    use crate::ports::openraft::engine::Respond;
    use crate::ports::openraft::engine::respond_command::PendingRespond;
    use crate::ports::openraft::engine::testing::log_id;
    use crate::ports::openraft::raft::VoteResponse;
    use crate::ports::openraft::raft_state::IOId;
    use crate::ports::openraft::raft_state::io_state::IOState;
    use crate::ports::openraft::raft_state::io_state::io_progress::IOProgress;
    use crate::ports::openraft::type_config::async_runtime::oneshot::Oneshot;

    type TestIOId = IOId;
    type TestLogId = LogIdOf;

    fn new_respond() -> Respond {
        let (tx, _rx) = <TokioRuntime as AsyncRuntime>::Oneshot::channel();
        Respond::new(VoteResponse::new(&Vote::new(1, 1), None, false), tx)
    }

    fn new_io_state(
        log_io: Option<TestIOId>,
        applied: Option<TestLogId>,
        snapshot: Option<TestLogId>,
    ) -> IOState {
        let vote = Vote::new(1, 1);
        let mut io_state = IOState::new("xx", &vote, applied, snapshot, None);
        if let Some(id) = log_io {
            io_state.log_progress = (IOProgress::new_synchronized(Some(id), ("xx").to_string(), "log"));
        }
        io_state
    }

    #[test]
    fn test_pop_if_satisfied() {
        let mut queue = VecDeque::new();
        queue.push_back(PendingRespond::new(log_id(1, 1, 3), new_respond()));
        queue.push_back(PendingRespond::new(log_id(1, 1, 5), new_respond()));

        assert!(pop_if_satisfied(&mut queue, &log_id(1, 1, 2)).is_none());
        assert_eq!(queue.len(), 2);

        assert!(pop_if_satisfied(&mut queue, &log_id(1, 1, 3)).is_some());
        assert_eq!(queue.len(), 1);

        assert!(pop_if_satisfied(&mut queue, &log_id(1, 1, 10)).is_some());
        assert_eq!(queue.len(), 0);

        assert!(pop_if_satisfied(&mut queue, &log_id(1, 1, 10)).is_none());
    }

    #[test]
    fn test_drain_satisfied_empty_queues() {
        let mut pending = PendingResponds::new(10);
        let io_state = new_io_state(None, None, None);

        let collected: Vec<_> = pending.drain_satisfied(&io_state).collect();
        assert_eq!(collected.len(), 0);
    }

    #[test]
    fn test_drain_satisfied_all_unsatisfied() {
        let mut pending = PendingResponds::new(10);
        pending.on_log_flush.push_back(PendingRespond::new(log_id(1, 1, 5), new_respond()));
        pending.on_apply.push_back(PendingRespond::new(log_id(1, 1, 5), new_respond()));

        let io_state = new_io_state(None, None, None);

        let collected: Vec<_> = pending.drain_satisfied(&io_state).collect();
        assert_eq!(collected.len(), 0);
        assert_eq!(pending.on_log_flush.len(), 1);
        assert_eq!(pending.on_apply.len(), 1);
    }

    #[test]
    fn test_drain_satisfied_log_io() {
        let mut pending = PendingResponds::new(10);
        let io_id = TestIOId::new_log_io(Default::default(), Some(log_id(1, 1, 3)));
        pending.on_log_io.push_back(PendingRespond::new(io_id, new_respond()));

        let flushed_io_id = TestIOId::new_log_io(Default::default(), Some(log_id(1, 1, 5)));
        let io_state = new_io_state(Some(flushed_io_id), None, None);

        let collected: Vec<_> = pending.drain_satisfied(&io_state).collect();
        assert_eq!(collected.len(), 1);
        assert_eq!(collected[0].0, DrainPhase::LogIO);
        assert_eq!(pending.on_log_io.len(), 0);
    }

    #[test]
    fn test_drain_satisfied_log_flush() {
        let mut pending = PendingResponds::new(10);
        pending.on_log_flush.push_back(PendingRespond::new(log_id(1, 1, 3), new_respond()));

        let flushed_io_id = TestIOId::new_log_io(Default::default(), Some(log_id(1, 1, 5)));
        let io_state = new_io_state(Some(flushed_io_id), None, None);

        let collected: Vec<_> = pending.drain_satisfied(&io_state).collect();
        assert_eq!(collected.len(), 1);
        assert_eq!(collected[0].0, DrainPhase::LogFlush);
        assert_eq!(pending.on_log_flush.len(), 0);
    }

    #[test]
    fn test_drain_satisfied_apply() {
        let mut pending = PendingResponds::new(10);
        pending.on_apply.push_back(PendingRespond::new(log_id(1, 1, 3), new_respond()));

        let io_state = new_io_state(None, Some(log_id(1, 1, 5)), None);

        let collected: Vec<_> = pending.drain_satisfied(&io_state).collect();
        assert_eq!(collected.len(), 1);
        assert_eq!(collected[0].0, DrainPhase::Apply);
        assert_eq!(pending.on_apply.len(), 0);
    }

    #[test]
    fn test_drain_satisfied_snapshot() {
        let mut pending = PendingResponds::new(10);
        pending.on_snapshot.push_back(PendingRespond::new(log_id(1, 1, 3), new_respond()));

        let io_state = new_io_state(None, None, Some(log_id(1, 1, 5)));

        let collected: Vec<_> = pending.drain_satisfied(&io_state).collect();
        assert_eq!(collected.len(), 1);
        assert_eq!(collected[0].0, DrainPhase::Snapshot);
        assert_eq!(pending.on_snapshot.len(), 0);
    }

    #[test]
    fn test_drain_satisfied_multiple_phases() {
        let mut pending = PendingResponds::new(10);
        let io_id = TestIOId::new_log_io(Default::default(), Some(log_id(1, 1, 3)));
        pending.on_log_io.push_back(PendingRespond::new(io_id, new_respond()));
        pending.on_log_flush.push_back(PendingRespond::new(log_id(1, 1, 3), new_respond()));
        pending.on_apply.push_back(PendingRespond::new(log_id(1, 1, 3), new_respond()));
        pending.on_snapshot.push_back(PendingRespond::new(log_id(1, 1, 3), new_respond()));

        let flushed_io_id = TestIOId::new_log_io(Default::default(), Some(log_id(1, 1, 5)));
        let io_state = new_io_state(Some(flushed_io_id), Some(log_id(1, 1, 5)), Some(log_id(1, 1, 5)));

        let collected: Vec<_> = pending.drain_satisfied(&io_state).collect();
        assert_eq!(collected.len(), 4);
        assert_eq!(collected[0].0, DrainPhase::LogIO);
        assert_eq!(collected[1].0, DrainPhase::LogFlush);
        assert_eq!(collected[2].0, DrainPhase::Apply);
        assert_eq!(collected[3].0, DrainPhase::Snapshot);
    }

    #[test]
    fn test_drain_satisfied_partial_satisfaction() {
        let mut pending = PendingResponds::new(10);
        pending.on_log_flush.push_back(PendingRespond::new(log_id(1, 1, 3), new_respond()));
        pending.on_log_flush.push_back(PendingRespond::new(log_id(1, 1, 5), new_respond()));
        pending.on_log_flush.push_back(PendingRespond::new(log_id(1, 1, 7), new_respond()));

        let flushed_io_id = TestIOId::new_log_io(Default::default(), Some(log_id(1, 1, 5)));
        let io_state = new_io_state(Some(flushed_io_id), None, None);

        let collected: Vec<_> = pending.drain_satisfied(&io_state).collect();
        assert_eq!(collected.len(), 2);
        assert_eq!(pending.on_log_flush.len(), 1);
    }

    #[test]
    fn test_drain_satisfied_multiple_items_per_phase() {
        let mut pending = PendingResponds::new(10);

        let io_id1 = TestIOId::new_log_io(Default::default(), Some(log_id(1, 1, 2)));
        let io_id2 = TestIOId::new_log_io(Default::default(), Some(log_id(1, 1, 3)));
        let io_id3 = TestIOId::new_log_io(Default::default(), Some(log_id(1, 1, 7)));
        pending.on_log_io.push_back(PendingRespond::new(io_id1, new_respond()));
        pending.on_log_io.push_back(PendingRespond::new(io_id2, new_respond()));
        pending.on_log_io.push_back(PendingRespond::new(io_id3, new_respond()));

        pending.on_log_flush.push_back(PendingRespond::new(log_id(1, 1, 2), new_respond()));
        pending.on_log_flush.push_back(PendingRespond::new(log_id(1, 1, 3), new_respond()));
        pending.on_log_flush.push_back(PendingRespond::new(log_id(1, 1, 4), new_respond()));
        pending.on_log_flush.push_back(PendingRespond::new(log_id(1, 1, 8), new_respond()));

        pending.on_apply.push_back(PendingRespond::new(log_id(1, 1, 2), new_respond()));
        pending.on_apply.push_back(PendingRespond::new(log_id(1, 1, 4), new_respond()));
        pending.on_apply.push_back(PendingRespond::new(log_id(1, 1, 9), new_respond()));

        pending.on_snapshot.push_back(PendingRespond::new(log_id(1, 1, 3), new_respond()));
        pending.on_snapshot.push_back(PendingRespond::new(log_id(1, 1, 10), new_respond()));

        let flushed_io_id = TestIOId::new_log_io(Default::default(), Some(log_id(1, 1, 5)));
        let io_state = new_io_state(Some(flushed_io_id), Some(log_id(1, 1, 5)), Some(log_id(1, 1, 5)));

        let collected: Vec<_> = pending.drain_satisfied(&io_state).collect();
        assert_eq!(collected.len(), 8);

        assert_eq!(collected[0].0, DrainPhase::LogIO);
        assert_eq!(collected[1].0, DrainPhase::LogIO);
        assert_eq!(collected[2].0, DrainPhase::LogFlush);
        assert_eq!(collected[3].0, DrainPhase::LogFlush);
        assert_eq!(collected[4].0, DrainPhase::LogFlush);
        assert_eq!(collected[5].0, DrainPhase::Apply);
        assert_eq!(collected[6].0, DrainPhase::Apply);
        assert_eq!(collected[7].0, DrainPhase::Snapshot);

        assert_eq!(pending.on_log_io.len(), 1);
        assert_eq!(pending.on_log_flush.len(), 1);
        assert_eq!(pending.on_apply.len(), 1);
        assert_eq!(pending.on_snapshot.len(), 1);
    }

    #[test]
    #[verifier::external_body]
    fn test_drain_phase_display() {
        assert_eq!(format!("{}", DrainPhase::LogIO), "log_io");
        assert_eq!(format!("{}", DrainPhase::LogFlush), "log_flush");
        assert_eq!(format!("{}", DrainPhase::Apply), "apply");
        assert_eq!(format!("{}", DrainPhase::Snapshot), "snapshot");
        assert_eq!(format!("{}", DrainPhase::Done), "done");
    }
}

// [O2] iterator spec deferred: `obeys_prophetic_iter_laws` is false (the iterator is driven by hand, not by
// a `for` loop)
impl<'a> vstd::std_specs::iter::IteratorSpecImpl for DrainSatisfied<'a>
{
    open spec fn obeys_prophetic_iter_laws(&self) -> bool { false }
    #[verifier::prophetic]
    open spec fn remaining(&self) -> Seq<(DrainPhase, Respond)> { Seq::empty() }
    #[verifier::prophetic]
    open spec fn produces(&self) -> Seq<bool> { Seq::empty() }
    open spec fn decrease(&self) -> Option<nat> { None }
    open spec fn peek(&self, index: int) -> Option<(DrainPhase, Respond)> { None }
}

} // verus!
