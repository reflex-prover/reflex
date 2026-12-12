//! TiKV `tikv_kv/src/stats.rs`, reduced to its counters (T9-subset): `CfStatistics` and `Statistics` with
//! the fields the cursor and the readers update, the `StatsCollector` the cursor wraps each iterator
//! operation in (counting the operation and the tombstones the engine skipped), and `FlowStatistics`. The
//! prometheus and protobuf conversions of the original are left out.
//!
//! [T-slice] The counters are a `Counter` newtype over `usize` with **wrapping** `+=` and `+`: statistics are
//! instrumentation (reported in the reply's execution details, never read by a decision), so the port's
//! counting sites (`stats.lock.get += 1`, `processed_size += ..`) carry no overflow obligation. The one
//! site that reads a counter as a number, `stat.write.next as u64` in `actions/common.rs`, reads `.0`.
use vstd::prelude::*;
use crate::ports::tikv::shims::engine_traits::{CF_DEFAULT, CF_LOCK, CF_WRITE, CfName, IterMetricsCollector};
pub use crate::ports::tikv::shims::raftstore::store::FlowStatistics;

verus! {

/// A wrapping statistics counter.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Structural)]
pub struct Counter(pub usize);

impl Counter {
    pub fn saturating_add(self, other: Counter) -> (r: Counter)
        ensures r.0 == if self.0 + other.0 <= usize::MAX { self.0 + other.0 } else { usize::MAX as int }
    {
        Counter(if self.0 <= usize::MAX - other.0 { self.0 + other.0 } else { usize::MAX })
    }
}

// vstd specifies the operators through `AddAssignSpecImpl` / `AddSpecImpl`: no precondition, wrapping result
impl vstd::std_specs::ops::AddAssignSpecImpl<usize> for Counter {
    open spec fn obeys_add_assign_spec() -> bool { true }
    open spec fn add_assign_req(&self, rhs: usize) -> bool { true }
    open spec fn add_assign_spec(&self, rhs: usize) -> &Counter { &Counter(((self.0 + rhs) % (usize::MAX as int + 1)) as usize) }
}

impl core::ops::AddAssign<usize> for Counter {
    /// `c += n`, wrapping.
    fn add_assign(&mut self, rhs: usize)
        ensures self.0 == ((old(self).0 + rhs) % (usize::MAX as int + 1)) as usize
    {
        self.0 = self.0.wrapping_add(rhs);
    }
}

impl vstd::std_specs::ops::AddSpecImpl<Counter> for Counter {
    open spec fn obeys_add_spec() -> bool { true }
    open spec fn add_req(self, rhs: Counter) -> bool { true }
    open spec fn add_spec(self, rhs: Counter) -> Counter { Counter(((self.0 + rhs.0) % (usize::MAX as int + 1)) as usize) }
}

impl core::ops::Add<Counter> for Counter {
    type Output = Counter;
    /// `a + b`, wrapping.
    fn add(self, rhs: Counter) -> (r: Counter)
        ensures r.0 == ((self.0 + rhs.0) % (usize::MAX as int + 1)) as usize
    {
        Counter(self.0.wrapping_add(rhs.0))
    }
}

pub enum StatsKind { Next, Prev, Seek, SeekForPrev }

#[derive(Default, Clone, Copy, Debug)]
pub struct CfStatistics {
    pub processed_keys: Counter,
    pub get: Counter,
    pub next: Counter,
    pub prev: Counter,
    pub seek: Counter,
    pub seek_for_prev: Counter,
    pub over_seek_bound: Counter,
    pub flow_stats: FlowStatistics,
    pub next_tombstone: Counter,
    pub prev_tombstone: Counter,
    pub seek_tombstone: Counter,
    pub seek_for_prev_tombstone: Counter,
    pub raw_value_tombstone: Counter,
    pub hit_missing_range: Counter,
    pub cache_missing_range: Counter,
}

impl CfStatistics {
    pub fn total_op_count(&self) -> Counter { self.get + self.next + self.prev + self.seek + self.seek_for_prev }
    pub fn add(&mut self, other: &Self) {
        self.processed_keys = self.processed_keys.saturating_add(other.processed_keys);
        self.get = self.get.saturating_add(other.get);
        self.next = self.next.saturating_add(other.next);
        self.prev = self.prev.saturating_add(other.prev);
        self.seek = self.seek.saturating_add(other.seek);
        self.seek_for_prev = self.seek_for_prev.saturating_add(other.seek_for_prev);
        self.over_seek_bound = self.over_seek_bound.saturating_add(other.over_seek_bound);
        self.flow_stats.add(&other.flow_stats);
        self.next_tombstone = self.next_tombstone.saturating_add(other.next_tombstone);
        self.prev_tombstone = self.prev_tombstone.saturating_add(other.prev_tombstone);
        self.seek_tombstone = self.seek_tombstone.saturating_add(other.seek_tombstone);
        self.seek_for_prev_tombstone = self.seek_for_prev_tombstone.saturating_add(other.seek_for_prev_tombstone);
        self.raw_value_tombstone = self.raw_value_tombstone.saturating_add(other.raw_value_tombstone);
        self.hit_missing_range = self.hit_missing_range.saturating_add(other.hit_missing_range);
        self.cache_missing_range = self.cache_missing_range.saturating_add(other.cache_missing_range);
    }
}

#[derive(Default, Debug)]
#[verifier::external_derive(Debug)] // recursive through `Option<Box<Self>>`: a verified derive is a cyclic definition for Verus
pub struct Statistics {
    pub lock: CfStatistics,
    pub write: CfStatistics,
    pub data: CfStatistics,
    // Number of bytes of user key-value pairs.
    pub processed_size: Counter,
    pub latest_stats_sample: Option<Box<Statistics>>,
}

impl Statistics {
    pub fn total_op_count(&self) -> Counter { self.lock.total_op_count() + self.write.total_op_count() + self.data.total_op_count() }
    pub fn add(&mut self, other: &Self) {
        self.lock.add(&other.lock); self.write.add(&other.write); self.data.add(&other.data);
        self.processed_size = self.processed_size.saturating_add(other.processed_size);
    }
    #[verifier::external_body] // the column-family dispatch on names
    pub fn mut_cf_statistics(&mut self, cf: CfName) -> &mut CfStatistics {
        if cf.is_empty() { return &mut self.data; }
        match cf { CF_DEFAULT => &mut self.data, CF_LOCK => &mut self.lock, CF_WRITE => &mut self.write, _ => unreachable!() }
    }
    pub fn write_keys(&self) -> Counter { self.lock.flow_stats.read_keys + self.write.flow_stats.read_keys + self.data.flow_stats.read_keys }
}

} // verus!

// `Clone` outside `verus!`: the derive over the recursive `Option<Box<Statistics>>` is a cycle for the verifier.
impl Clone for Statistics {
    fn clone(&self) -> Self {
        Statistics { lock: self.lock, write: self.write, data: self.data, processed_size: self.processed_size,
                     latest_stats_sample: self.latest_stats_sample.clone() }
    }
}

/// The collector the cursor wraps an iterator operation in: counts the operation and the tombstones skipped.
pub struct StatsCollector<'a, T: IterMetricsCollector> {
    collector: T,
    stats: &'a mut CfStatistics,
    kind: StatsKind,
    internal_tombstone: usize,
}

impl<'a, T: IterMetricsCollector> StatsCollector<'a, T> {
    pub fn new(collector: T, kind: StatsKind, stats: &'a mut CfStatistics) -> Self {
        let internal_tombstone = collector.internal_delete_skipped_count() as usize;
        StatsCollector { collector, stats, kind, internal_tombstone }
    }
}

impl<T: IterMetricsCollector> Drop for StatsCollector<'_, T> {
    fn drop(&mut self) {
        let internal_tombstone = (self.collector.internal_delete_skipped_count() as usize).wrapping_sub(self.internal_tombstone);
        match self.kind {
            StatsKind::Next => { self.stats.next += 1; self.stats.next_tombstone += internal_tombstone; }
            StatsKind::Prev => { self.stats.prev += 1; self.stats.prev_tombstone += internal_tombstone; }
            StatsKind::Seek => { self.stats.seek += 1; self.stats.seek_tombstone += internal_tombstone; }
            StatsKind::SeekForPrev => { self.stats.seek_for_prev += 1; self.stats.seek_for_prev_tombstone += internal_tombstone; }
        }
    }
}
