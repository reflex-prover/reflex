//! Port of openraft `openraft/src/engine/leader_log_ids_iter.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use crate::ports::openraft::LogId;
use crate::ports::openraft::vote::RaftCommittedLeaderId;
use vstd::prelude::*;

verus! {

/// Iterator over log IDs in a [`LeaderLogIds`](super::leader_log_ids::LeaderLogIds) range.
///
/// Uses half-open range `[start, end)` where `start` is inclusive and `end` is exclusive.
/// When `start == end`, the iterator is exhausted.
/// Implements `DoubleEndedIterator` and `ExactSizeIterator`.
#[derive(Debug, Clone)]
pub struct LeaderLogIdsIter<CLID>
where CLID: RaftCommittedLeaderId
{
    pub committed_leader_id: CLID,

    /// Next index to yield from the front (inclusive).
    pub start: u64,

    /// One past the last index to yield (exclusive).
    pub end: u64,
}

impl<CLID> LeaderLogIdsIter<CLID>
where CLID: RaftCommittedLeaderId
{
    pub(crate) fn new(committed_leader_id: CLID, start: u64, end: u64) -> (r: Self)
        ensures r.committed_leader_id == committed_leader_id, r.start == start, r.end == end,   // [O8-3d]
    {
        Self {
            committed_leader_id,
            start,
            end,
        }
    }

    fn len(&self) -> usize {
        if self.start >= self.end {
            0
        } else {
            (self.end - self.start) as usize
        }
    }
}

impl<CLID> Iterator for LeaderLogIdsIter<CLID>
where CLID: RaftCommittedLeaderId
{
    type Item = LogId<CLID>;

    fn next(&mut self) -> (r: Option<Self::Item>)
        ensures   // [O8-3d] the next id of the range, or none past it
            old(self).start >= old(self).end ==> r is None && *self == *old(self),
            (old(self).start < old(self).end && crate::ports::openraft::shims::verus_glue::clone_is_identity::<CLID>()) ==> r == Some((LogId::<CLID> { leader_id: old(self).committed_leader_id, index: old(self).start })) && self.start == old(self).start + 1 && self.end == old(self).end && self.committed_leader_id == old(self).committed_leader_id,
    {
        if self.start >= self.end {
            return None;
        }

        let index = self.start;
        self.start += 1;
        Some(LogId::<CLID>::new(self.committed_leader_id.clone(), index))
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let len = self.len();
        (len, Some(len))
    }
}

impl<CLID> DoubleEndedIterator for LeaderLogIdsIter<CLID>
where CLID: RaftCommittedLeaderId
{
    fn next_back(&mut self) -> Option<Self::Item> {
        if self.start >= self.end {
            return None;
        }

        self.end -= 1;
        Some(LogId::<CLID>::new(self.committed_leader_id.clone(), self.end))
    }
}

impl<CLID> ExactSizeIterator for LeaderLogIdsIter<CLID> where CLID: RaftCommittedLeaderId {}

#[cfg(test)]
#[verifier::external]
mod tests {
    use super::*;
    use crate::ports::openraft::engine::testing::UtClid;
    use crate::ports::openraft::engine::testing::log_id;

    fn committed_leader_id(term: u64, node_id: u64) -> UtClid {
        *log_id(term, node_id, 0).committed_leader_id()
    }

    #[test]
    fn test_empty_range() {
        // start == end means empty
        let iter = LeaderLogIdsIter::<UtClid>::new(committed_leader_id(1, 1), 5, 5);
        assert_eq!(iter.len(), 0);
        let ids: Vec<_> = iter.collect();
        assert!(ids.is_empty());
    }

    #[test]
    fn test_single_element() {
        // [0, 1) is a single element at index 0
        let iter = LeaderLogIdsIter::<UtClid>::new(committed_leader_id(1, 2), 0, 1);
        assert_eq!(iter.len(), 1);
        let ids: Vec<_> = iter.collect();
        assert_eq!(ids, vec![log_id(1, 2, 0)]);
    }

    #[test]
    fn test_forward_iteration() {
        let iter = LeaderLogIdsIter::<UtClid>::new(committed_leader_id(1, 2), 5, 8);
        let ids: Vec<_> = iter.collect();
        assert_eq!(ids, vec![log_id(1, 2, 5), log_id(1, 2, 6), log_id(1, 2, 7)]);
    }

    #[test]
    fn test_backward_iteration() {
        let mut iter = LeaderLogIdsIter::<UtClid>::new(committed_leader_id(1, 2), 5, 8);

        assert_eq!(iter.next_back(), Some(log_id(1, 2, 7)));
        assert_eq!(iter.next_back(), Some(log_id(1, 2, 6)));
        assert_eq!(iter.next_back(), Some(log_id(1, 2, 5)));
        assert!(iter.next_back().is_none());
    }

    #[test]
    fn test_mixed_iteration() {
        let mut iter = LeaderLogIdsIter::<UtClid>::new(committed_leader_id(1, 2), 5, 8);

        assert_eq!(iter.next(), Some(log_id(1, 2, 5)));
        assert_eq!(iter.next_back(), Some(log_id(1, 2, 7)));
        assert_eq!(iter.next(), Some(log_id(1, 2, 6)));
        assert!(iter.next().is_none());
        assert!(iter.next_back().is_none());
    }

    #[test]
    fn test_start_at_zero_forward() {
        let iter = LeaderLogIdsIter::<UtClid>::new(committed_leader_id(1, 2), 0, 3);
        let ids: Vec<_> = iter.collect();
        assert_eq!(ids, vec![log_id(1, 2, 0), log_id(1, 2, 1), log_id(1, 2, 2)]);
    }

    #[test]
    fn test_start_at_zero_backward() {
        let mut iter = LeaderLogIdsIter::<UtClid>::new(committed_leader_id(1, 2), 0, 3);

        assert_eq!(iter.next_back(), Some(log_id(1, 2, 2)));
        assert_eq!(iter.next_back(), Some(log_id(1, 2, 1)));
        assert_eq!(iter.next_back(), Some(log_id(1, 2, 0)));
        assert!(iter.next_back().is_none());
        assert!(iter.next().is_none());
    }

    #[test]
    fn test_single_element_at_zero() {
        let mut iter = LeaderLogIdsIter::<UtClid>::new(committed_leader_id(1, 2), 0, 1);

        assert_eq!(iter.next_back(), Some(log_id(1, 2, 0)));
        assert!(iter.next_back().is_none());
        assert!(iter.next().is_none());
    }

    #[test]
    fn test_exact_size() {
        let iter = LeaderLogIdsIter::<UtClid>::new(committed_leader_id(1, 1), 10, 15);
        assert_eq!(iter.len(), 5);

        let mut iter = LeaderLogIdsIter::<UtClid>::new(committed_leader_id(1, 1), 10, 15);
        assert_eq!(iter.len(), 5);
        iter.next();
        assert_eq!(iter.len(), 4);
        iter.next_back();
        assert_eq!(iter.len(), 3);
    }

    #[test]
    fn test_clone() {
        let iter1 = LeaderLogIdsIter::<UtClid>::new(committed_leader_id(1, 1), 5, 8);
        let iter2 = iter1.clone();

        let ids1: Vec<_> = iter1.collect();
        let ids2: Vec<_> = iter2.collect();
        assert_eq!(ids1, ids2);
    }
}

// [O2] iterator spec deferred: `obeys_prophetic_iter_laws` is false (the iterator is driven by hand, not by
// a `for` loop)
impl<CLID> vstd::std_specs::iter::IteratorSpecImpl for LeaderLogIdsIter<CLID>
where CLID: RaftCommittedLeaderId
{
    open spec fn obeys_prophetic_iter_laws(&self) -> bool { false }
    #[verifier::prophetic]
    open spec fn remaining(&self) -> Seq<LogId<CLID>> { Seq::empty() }
    #[verifier::prophetic]
    open spec fn produces(&self) -> Seq<bool> { Seq::empty() }
    open spec fn decrease(&self) -> Option<nat> { None }
    open spec fn peek(&self, index: int) -> Option<LogId<CLID>> { None }
}

impl<CLID> vstd::std_specs::iter::DoubleEndedIteratorSpecImpl for LeaderLogIdsIter<CLID>
where CLID: RaftCommittedLeaderId
{
    open spec fn peek_back(&self, index: int) -> Option<LogId<CLID>> { None }
}

} // verus!
