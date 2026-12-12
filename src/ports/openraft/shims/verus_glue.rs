//! [O2] Glue between the ported code and Verus: the panic macros of the originals
//! (`assert!`, `debug_assert!`, `unreachable!`, `panic!`, …) are rejected inside
//! `verus!`, so the seed script routes them here. For O2 every site is a trusted
//! no-op (`external_body`) so that the exec obligations can be discharged first;
//! O3 turns `check*` into proof obligations and `abort` into `requires false`
//! (roadmap §4, O3). Each routed site is counted in the ledger.

use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::collections::VecDeque;
use std::sync::Arc;
use std::time::Duration;

use crate::ports::openraft::base::shared_id_generator::SharedIdGenerator;
use crate::ports::openraft::config::Config;
use crate::ports::openraft::core::sm;
use crate::ports::openraft::engine::SMCommandName;
use crate::ports::openraft::log_id::raft_log_id::RaftLogId;
use crate::ports::openraft::raft_state::io_state::log_io_id::LogIOId;
use crate::ports::openraft::shims::host_runtime::HostInstant;
use crate::ports::openraft::shims::host_runtime::HostOneshotSender;
use crate::ports::openraft::shims::openraft_rt::instant::Instant;
use crate::ports::openraft::shims::openraft_rt::oneshot::OneshotSender;
use crate::ports::openraft::raft::responder::core_responder::CoreResponder;
use crate::ports::openraft::type_config::alias::InstantOf;
use crate::ports::openraft::type_config::alias::LeaderIdOf;
use crate::ports::openraft::raft_state::io_state::io_id::IOId;
use crate::ports::openraft::type_config::alias::LogIdOf;
use crate::ports::openraft::type_config::alias::SmSnapshotOf;
use crate::ports::openraft::type_config::TypeConfigExt;
use crate::ports::openraft::type_config_impl::C;
// [O2 step 5] the carrier's host fields and the operations it calls on them
use std::sync::atomic::Ordering;
use crate::ports::openraft::config::RuntimeConfig;
use crate::ports::openraft::core::ClientResponderQueue;
use crate::ports::openraft::core::NotificationName;
use crate::ports::openraft::core::PendingRead;
use crate::ports::openraft::core::PendingReadDeadlineNotifier;
use crate::ports::openraft::core::PendingReadQueue;
use crate::ports::openraft::core::raft_msg::ClientReadTx;
use crate::ports::openraft::core::stage::Stage;
use crate::ports::openraft::errors::LinearizableReadError;
use crate::ports::openraft::raft::ClientWriteResult;
use crate::ports::openraft::raft::linearizable_read::Linearizer;
use crate::ports::openraft::raft::linearizable_read::ReadLogId;
use crate::ports::openraft::raft::responder::Responder;
use crate::ports::openraft::raft::responder::impls::ProgressResponder;
use crate::ports::openraft::shims::metrics::HostMetricsRecorder;
use crate::ports::openraft::shims::metrics::RuntimeStats;
use vstd::prelude::*;

verus! {

// ---- host operations the tier reaches through a function (T11) ----------------------------------
// A provided method of an external trait (`TypeConfigExt::now`, `Instant::saturating_duration_since`,
// `Rng::random_range`) and an associated constant (`Duration::ZERO`) have no Verus form.

#[verifier::external_body]
pub fn now() -> InstantOf {
    C::now()
}

#[verifier::external_body]
pub fn saturating_duration_since(later: InstantOf, earlier: InstantOf) -> Duration {
    later.saturating_duration_since(earlier)
}

#[verifier::external_body]
pub fn random_range(lo: u64, hi: u64) -> (r: u64)
    ensures lo < hi ==> lo <= r < hi,
{
    use crate::ports::openraft::shims::rand::RngExt;
    use crate::ports::openraft::shims::openraft_rt::AsyncRuntime;
    crate::ports::openraft::shims::host_runtime::HostRuntime::thread_rng().random_range(lo..hi)
}

#[verifier::external_body]
pub fn duration_zero() -> Duration {
    Duration::ZERO
}

#[verifier::external_body]
pub fn vec_swap<T>(v: &mut Vec<T>, i: usize, j: usize)
    requires i < old(v).len(), j < old(v).len(),
    ensures v@ == old(v)@.update(i as int, old(v)@[j as int]).update(j as int, old(v)@[i as int]),
{
    v.swap(i, j)
}

/// [T6] `Vec::sort_by` (quorum-set sorts the voter progress; the specification comes with O3)
#[verifier::external_body]
pub fn sort_by<T, F: Fn(&T, &T) -> core::cmp::Ordering>(v: &mut Vec<T>, cmp: F)
    ensures v@.len() == old(v)@.len(),
{
    v.sort_by(|a, b| cmp(a, b))
}

/// [O4-Q, T6] `VecProgress`'s sort of the voters, descending by progress (the original's
/// `entries.sort_by(|a, b| b.progress().cmp(a.progress()))`, closure included): a permutation, in descending
/// order of `cmp` (trusted: `slice::sort_by`'s contract with a total order).
#[verifier::external_body]
pub fn sort_progress_desc<E: crate::ports::openraft::quorum_set::VecProgressEntry>(v: &mut Vec<E>)
    ensures
        v@.len() == old(v)@.len(),
        v@.to_multiset() == old(v)@.to_multiset(),
        <E::Progress as vstd::std_specs::cmp::OrdSpec>::obeys_cmp_spec() ==> forall|i: int, j: int| #![trigger v@[i], v@[j]] 0 <= i < j < v@.len()
            ==> <E::Progress as vstd::std_specs::cmp::OrdSpec>::cmp_spec(&v@[j].progress_spec(), &v@[i].progress_spec()) != core::cmp::Ordering::Greater,
{
    v.sort_by(|a, b| b.progress().cmp(a.progress()))
}

/// [O4-4] The indices strictly ascend (adjacent pairs).
pub open spec fn index_ascends<T: RaftLogId>(v: Seq<T>) -> bool {
    forall|i: int, j: int| #![trigger v[i], v[j]] 0 <= i < v.len() - 1 && j == i + 1 ==> v[i].index_spec() < v[j].index_spec()
}

/// [T11] `binary_search_by` on the index of a sorted log-id list: the bounds of the result, and, on a strictly
/// ascending list, std's contract (`Ok` at the index found; `Err` at the insertion point: below it the indices are
/// smaller, at it larger) [O4-4]
#[verifier::external_body]
pub fn binary_search_by_index<T: RaftLogId>(v: &Vec<T>, at: u64) -> (r: Result<usize, usize>)
    ensures match r { Ok(i) => i < v@.len() && i < usize::MAX, Err(i) => i <= v@.len() },
        index_ascends(v@) ==> match r {
            Ok(i) => v@[i as int].index_spec() == at,
            Err(i) => (forall|j: int| 0 <= j < i ==> (#[trigger] v@[j]).index_spec() < at) && (i < v@.len() ==> v@[i as int].index_spec() > at),
        },
{
    v.binary_search_by(|log_id| log_id.index().cmp(&at))
}

// ---- index arithmetic (T9: saturating at the type bound, which no reachable state approaches; the
// specification says exactly what the function returns) ---------------------------------------------

/// [O3] `succ` in specifications (the saturating successor)
pub open spec fn succ_spec(i: u64) -> u64 { if i < u64::MAX { (i + 1) as u64 } else { u64::MAX } }

pub fn succ(i: u64) -> (r: u64)
    ensures r == succ_spec(i),
{
    i.saturating_add(1)
}

pub fn add_sat(a: u64, b: u64) -> (r: u64)
    ensures r == if a + b <= u64::MAX { a + b } else { u64::MAX as int },
{
    a.saturating_add(b)
}

pub fn sub_sat(a: u64, b: u64) -> (r: u64)
    ensures r == if a >= b { a - b } else { 0int },
{
    a.saturating_sub(b)
}

// ---- the panic family's `unwrap`/`expect` (O3) --------------------------------------------------
// Routed like the macros: trusted here, so that the exec obligations can be discharged first; O3 turns
// each site into a proof obligation (vstd's `unwrap` requires `is_some()`).
pub trait UnwrapGlue {
    type Out;
    /// [O3] the value is there (`is Some` / `is Ok`): the precondition of `unwrap`/`expect`
    spec fn present(&self) -> bool;
    spec fn value(&self) -> Self::Out;
    fn unwrap_glue(self) -> (r: Self::Out)
        requires self.present(),
        ensures r == self.value();
    fn expect_glue(self, msg: &str) -> (r: Self::Out)
        requires self.present(),
        ensures r == self.value();
}

impl<T> UnwrapGlue for Option<T> {
    type Out = T;
    open spec fn present(&self) -> bool { self is Some }
    open spec fn value(&self) -> T { self->Some_0 }
    // the bodies are `unwrap` itself; trusted, since Verus does not connect the trait-declared
    // precondition to these impls (probe 2026-10-06), while every caller proves `present()`
    #[verifier::external_body]
    fn unwrap_glue(self) -> (r: T) { self.unwrap() }
    #[verifier::external_body]
    fn expect_glue(self, msg: &str) -> (r: T) { self.expect(msg) }
}

impl<T, E: core::fmt::Debug> UnwrapGlue for Result<T, E> {
    type Out = T;
    open spec fn present(&self) -> bool { self is Ok }
    open spec fn value(&self) -> T { self->Ok_0 }
    #[verifier::external_body]
    fn unwrap_glue(self) -> (r: T) { self.unwrap() }
    #[verifier::external_body]
    fn expect_glue(self, msg: &str) -> (r: T) { self.expect(msg) }
}

// ---- clock arithmetic (T11; the host clock is opaque, its arithmetic trusted) ---------------------

#[verifier::external_body]
pub fn instant_add<I: Instant>(i: I, d: Duration) -> I { i + d }

#[verifier::external_body]
pub fn duration_sub(a: Duration, b: Duration) -> Duration { a - b }

#[verifier::external_body]
pub fn nanos_div(a: Duration, b: Duration) -> u128 { a.as_nanos() / b.as_nanos() }

// ---- set and map iteration (T11) ----------------------------------------------------------------
// Verus's `for` loops over a `BTreeSet`/`BTreeMap` iterator need a concrete key type (the ghost
// iterator of vstd); the region's keys are generic (`NID`), so a loop reads the elements off a
// vector snapshot. The order is the set's (ascending); the specification says what the proofs need.

#[verifier::external_body]
pub fn set_to_vec<T: Clone>(s: &BTreeSet<T>) -> (v: Vec<T>)
    ensures
        v@.len() == s@.len(),
        forall|i: int| 0 <= i < v@.len() ==> s@.contains(#[trigger] v@[i]),
        forall|x: T| s@.contains(x) ==> #[trigger] v@.contains(x),
        v@.no_duplicates(),
{
    s.iter().cloned().collect()
}

#[verifier::external_body]
pub fn map_keys_vec<K: Clone, V>(m: &BTreeMap<K, V>) -> (v: Vec<K>)
    ensures
        v@.len() == m@.dom().len(),
        forall|i: int| 0 <= i < v@.len() ==> m@.dom().contains(#[trigger] v@[i]),
        forall|k: K| m@.dom().contains(k) ==> #[trigger] v@.contains(k),
        v@.no_duplicates(),
{
    m.keys().cloned().collect()
}

#[verifier::external_body]
pub fn map_entries_vec<K: Clone, V: Clone>(m: &BTreeMap<K, V>) -> (v: Vec<(K, V)>)
    ensures
        v@.len() == m@.dom().len(),
        forall|i: int| 0 <= i < v@.len() ==> m@.dom().contains(#[trigger] v@[i].0) && m@[v@[i].0] == v@[i].1,
        forall|k: K| m@.dom().contains(k) ==> exists|i: int| 0 <= i < v@.len() && #[trigger] v@[i].0 == k,
{
    m.iter().map(|(k, v)| (k.clone(), v.clone())).collect()
}

// ---- display labels (T8) ------------------------------------------------------------------------

#[verifier::external_body]
pub fn text(s: &str) -> String {
    s.to_string()
}

// ---- host types the tier holds, opaque to Verus --------------------------------------------------

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExHostInstant(HostInstant);

// the sender holds its `T` (a std channel): a positive use
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
pub struct ExHostOneshotSender<T>(HostOneshotSender<T>);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExSharedIdGenerator(SharedIdGenerator);

// [O4-8] The replication stream's channel reads (T3: `rx.borrow_watched().clone()` and
// `rx.borrow_and_update().clone()` on a watch receiver, whose guard type Verus does not take).
/// The published accepted io.
#[verifier::external_body]
pub fn read_accepted(rx: &crate::ports::openraft::type_config::alias::WatchReceiverOf<crate::ports::openraft::raft_state::IOId>) -> crate::ports::openraft::raft_state::IOId {
    use crate::ports::openraft::async_runtime::watch::WatchReceiver;
    rx.borrow_watched().clone()
}

/// [K row 52] The published commit: a value the core sent on the committed channel, which it does only for a
/// `ReplicateCommitted` the Engine pushed while leading at some vote (`published`); the channel says nothing of which.
#[verifier::external_body]
pub fn read_committed(rx: &mut crate::ports::openraft::type_config::alias::WatchReceiverOf<Option<LogIdOf>>) -> (r: Option<LogIdOf>)
    ensures r is None || exists|v: crate::ports::openraft::type_config::alias::LeaderIdOf| #[trigger] crate::ports::openraft::coupling::stream::published(v, r.unwrap()),
{
    use crate::ports::openraft::async_runtime::watch::WatchReceiver;
    rx.borrow_and_update().clone()
}

/// [fix, F-O1; K row 60] The stream's two channel reads in the fixed order: the published commit first, then the
/// published accepted io. What the row says: (a) the core publishes a leader's accepted io (`io_broadcast.accepted`,
/// on its vote and append commands) before any commit of that leader (`ReplicateCommitted`), and a watch channel's
/// values only grow, so a commit read before the accepted io was published by the leader of that io or by an
/// earlier leader of this node; (b) a commit this node published while leading at an earlier vote lies within its
/// commit at every later vote it leads at (the commit index only grows), so the leader of the later vote shares
/// it (`published`). Hence the commit read is one the leader of the accepted io published. With the reads in the
/// original order (accepted io first) no such row holds: F-O1 (findings.md) is the run where the commit read
/// after the check was a later leader's.
#[verifier::external_body]
pub fn read_commit_then_accepted(ew: &mut crate::ports::openraft::replication::event_watcher::EventWatcher) -> (r: (Option<LogIdOf>, crate::ports::openraft::raft_state::IOId))
    ensures
        ew.replicate_rx == old(ew).replicate_rx, ew.io_accepted_rx == old(ew).io_accepted_rx, ew.io_submitted_rx == old(ew).io_submitted_rx,
        r.0 is None || crate::ports::openraft::coupling::stream::published(r.1.io_vote_parts().0, r.0.unwrap()),
{
    use crate::ports::openraft::async_runtime::watch::WatchReceiver;
    let commit = ew.committed_rx.borrow_and_update().clone();
    let accepted = ew.io_accepted_rx.borrow_watched().clone();
    (commit, accepted)
}

/// [O4-8, TO5] Host: `ReplicationContext::notify_storage_error`, called (the lifted builder is synchronous).
#[verifier::external_body]
pub fn notify_storage_error(rc: &crate::ports::openraft::replication::replication_context::ReplicationContext, error: crate::ports::openraft::StorageError) {
    unimplemented!("host: replication/replication_context.rs notify_storage_error")
}

/// The replication batch histogram is compiled out (T1).
pub assume_specification[ crate::ports::openraft::shims::metrics::SharedReplicateBatch::record ](h: &crate::ports::openraft::shims::metrics::SharedReplicateBatch, value: u64);

// [O4-8] the replication stream's channels and its batch histogram
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
pub struct ExHostWatchReceiver<T>(crate::ports::openraft::shims::host_runtime::HostWatchReceiver<T>);

#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
pub struct ExHostMpscSender<T>(crate::ports::openraft::shims::host_runtime::HostMpscSender<T>);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExSharedReplicateBatch(crate::ports::openraft::shims::metrics::SharedReplicateBatch);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExConfig(Config);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExSmCommand(sm::Command);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExStorageError(crate::ports::openraft::errors::storage_error::StorageError);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExCoreResponder(CoreResponder);

pub assume_specification[ Config::max_append_entries ](c: &Config) -> u64;

pub assume_specification[ SharedIdGenerator::new ]() -> SharedIdGenerator;
pub assume_specification[ SharedIdGenerator::next_id ](g: &SharedIdGenerator) -> u64;
pub assume_specification[ <SharedIdGenerator as Clone>::clone ](g: &SharedIdGenerator) -> SharedIdGenerator;

pub assume_specification<T: crate::ports::openraft::base::OptionalSend>[ <HostOneshotSender<T> as OneshotSender<T>>::send ](s: HostOneshotSender<T>, t: T) -> Result<(), T>;

pub assume_specification[ sm::Command::build_snapshot ]() -> sm::Command;
pub assume_specification[ sm::Command::install_full_snapshot ](snapshot: SmSnapshotOf, log_io_id: LogIOId) -> sm::Command;
pub assume_specification[ sm::Command::apply ](first: LogIdOf, last: LogIdOf, client_resp_channels: Vec<(u64, CoreResponder)>) -> sm::Command;
pub assume_specification[ sm::Command::name ](c: &sm::Command) -> SMCommandName;

// ---- std operations without a vstd specification -------------------------------------------------

// `core::cmp::max` / `core::cmp::min`: vstd states them since 0.2026.12 (through `Ord::max` / `Ord::min`: the larger /
// smaller by `cmp_spec`, `max` taking the second and `min` the first on a tie), so the port's own specifications of
// both are gone.

pub assume_specification<T>[ core::mem::replace::<T> ](dest: &mut T, src: T) -> (r: T)
    ensures *dest == src, r == *old(dest);

pub assume_specification[ Duration::from_millis ](ms: u64) -> Duration;
// `Duration::is_zero` is specified once for the crate, in `ports::kad::shims::std_specs` (merged from main).
pub assume_specification[ Duration::as_nanos ](d: &Duration) -> u128;
pub assume_specification[ <Duration as core::ops::Sub>::sub ](a: Duration, b: Duration) -> Duration;

// `Option::or` is specified once for the crate, in `ports::kad::shims::std_specs` (merged from main).

// `Option::or_else` is specified once for the crate, in `ports::kad::shims::std_specs` (merged from main).

pub assume_specification<T, F: FnOnce(T) -> bool>[ Option::<T>::is_some_and ](o: Option<T>, f: F) -> bool;
pub assume_specification<T, F: FnOnce(T) -> bool>[ Option::<T>::is_none_or ](o: Option<T>, f: F) -> bool;


pub assume_specification<T, A: core::alloc::Allocator>[ VecDeque::<T, A>::front ](d: &VecDeque<T, A>) -> (r: Option<&T>)
    ensures
        d@.len() == 0 ==> r is None,
        d@.len() > 0 ==> r is Some && *r.unwrap() == d@[0];

// `<Arc as AsRef>::as_ref` and [O4-3] `<Arc as Clone>::clone` (a new handle to the same value): vstd states both since
// 0.2026.12 (`&**a` and `*a`), so the port's own specifications are gone.

// [O3] `bool`'s order (`false < true`; vstd has no specification for it): `RefVote::partial_cmp` orders two
// votes with equal leader ids by their committed flags
pub assume_specification[ <bool as PartialOrd<bool>>::partial_cmp ](a: &bool, b: &bool) -> (r: Option<core::cmp::Ordering>)
    ensures r == (if *a == *b { Some(core::cmp::Ordering::Equal) } else if *a { Some(core::cmp::Ordering::Greater) } else { Some(core::cmp::Ordering::Less) });

// ---- [O2 step 5] the carrier's host fields (opaque) and the operations it calls on them -----------
// The read queue, the responder queue, the deadline notifier, the runtime flags and the stats recorders
// are host bookkeeping (the lease-read completion is boundary row K in O4); the carrier holds them and
// calls these operations, trusted here.

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExRuntimeConfig(RuntimeConfig);

#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
pub struct ExClientResponderQueue<T>(ClientResponderQueue<T>);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExPendingReadQueue(PendingReadQueue);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExPendingRead(PendingRead);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExPendingReadDeadlineNotifier(PendingReadDeadlineNotifier);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExRuntimeStats(RuntimeStats);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExHostMetricsRecorder(HostMetricsRecorder);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExLinearizer(Linearizer);

#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::accept_recursive_types(T)]
pub struct ExProgressResponder<T: crate::ports::openraft::base::OptionalSend>(ProgressResponder<T>);

pub assume_specification[ PendingReadQueue::push ](q: &mut PendingReadQueue, min_quorum_acked_at: InstantOf, pending_read: PendingRead);
pub assume_specification<F: FnMut(InstantOf) -> LinearizableReadError>[ PendingReadQueue::drain_expired::<F> ](q: &mut PendingReadQueue, now: InstantOf, make_error: F);
pub assume_specification[ PendingReadQueue::drain_satisfied ](q: &mut PendingReadQueue, quorum_acked_at: InstantOf, applied: Option<LogIdOf>);
pub assume_specification[ PendingReadQueue::drain_all_with_error ](q: &mut PendingReadQueue, err: LinearizableReadError);
pub assume_specification[ PendingReadQueue::earliest_deadline ](q: &PendingReadQueue) -> Option<InstantOf>;
pub assume_specification[ PendingRead::new ](deadline: InstantOf, linearizer: Linearizer, response_tx: ClientReadTx) -> PendingRead;
pub assume_specification[ PendingReadDeadlineNotifier::set_deadline ](n: &PendingReadDeadlineNotifier, deadline: Option<InstantOf>);
pub assume_specification<T>[ ClientResponderQueue::<T>::push ](q: &mut ClientResponderQueue<T>, index: u64, responder: T);
pub assume_specification[ RuntimeStats::record_notification ](s: &mut RuntimeStats, name: NotificationName);
pub assume_specification[ RuntimeStats::record_log_stage_now ](s: &mut RuntimeStats, stage: Stage, index: u64);
pub assume_specification[ HostMetricsRecorder::record_write_batch ](r: &HostMetricsRecorder, entry_count: u64);
pub assume_specification[ HostMetricsRecorder::increment_append ](r: &HostMetricsRecorder);
pub assume_specification[ HostMetricsRecorder::increment_heartbeat ](r: &HostMetricsRecorder);
pub assume_specification[ Linearizer::new ](node_id: <C as crate::ports::openraft::RaftTypeConfig>::NodeId, read_log_id: ReadLogId, applied: Option<LogIdOf>) -> Linearizer;

// the host config's field, the runtime flags (atomics), more clock arithmetic, the responders (T11)
#[verifier::external_body]
pub fn heartbeat_interval(c: &Config) -> u64 { c.heartbeat_interval }

#[verifier::external_body]
pub fn enable_heartbeat(r: &RuntimeConfig) -> bool { r.enable_heartbeat.load(Ordering::Relaxed) }

#[verifier::external_body]
pub fn enable_elect(r: &RuntimeConfig) -> bool { r.enable_elect.load(Ordering::Relaxed) }

#[verifier::external_body]
pub fn enable_pre_vote(r: &RuntimeConfig) -> bool { r.enable_pre_vote.load(Ordering::Relaxed) }

#[verifier::external_body]
pub fn instant_sub<I: Instant>(i: I, d: Duration) -> I { i - d }

#[verifier::external_body]
pub fn duration_add(a: Duration, b: Duration) -> Duration { a + b }

#[verifier::external_body]
pub fn core_responder_progress(tx: ProgressResponder<ClientWriteResult>) -> CoreResponder { CoreResponder::Progress(tx) }

#[verifier::external_body]
pub fn respond(tx: CoreResponder, res: ClientWriteResult) { tx.on_complete(res) }

#[verifier::external_body]
pub fn progress_respond(tx: ProgressResponder<ClientWriteResult>, res: ClientWriteResult) { tx.on_complete(res) }


// ---- [O3] the panic family as proof obligations (A5's rule) ----------------------------------------
// A routed `assert!`/`debug_assert!` requires its condition; `assert_eq!`/`assert_ne!` require the
// (structural) equality or inequality; a routed `panic!`/`unreachable!` requires `false`. Each site is
// therefore proved unreachable from the surrounding logic, or forces the precondition that makes it so.
pub fn check(b: bool)
    requires b,
{}

pub fn check_eq<T: PartialEq>(a: &T, b: &T)
    requires a == b,
{}

pub fn check_ne<T: PartialEq>(a: &T, b: &T)
    requires a != b,
{}

/// Diverges, so that a routed `panic!`/`unreachable!` keeps the original's type `!`
/// (a statement, or the last expression of a match arm of any type).
#[verifier::external_body]
pub fn abort() -> !
    requires false,
{
    panic!("abort: an unreachable site of the port (O3 obligation)")
}

// ---- [O3] host contract checks (K rows) ------------------------------------------------------------
// A run-time check of the original whose condition is a property of the host or the network (the
// replication task's acknowledgements, the clock, the storage), not of the Engine's logic: assumed here,
// each site labelled with its K row and listed in the ledger (`check_host`/`abort_host` stay trusted).
#[verifier::external_body]
pub fn check_host(_b: bool) {}

#[verifier::external_body]
pub fn abort_host() -> ! {
    panic!("abort: a host contract (K row) does not hold")
}

// ---- [O3] generic order and clone facts the progress vectors require of their progress type -------
/// Every result of `T::clone` equals its argument.
#[verifier::prophetic] // Verus 0.2026.12: `call_ensures` is prophetic
pub open spec fn clone_is_identity<T: Clone>() -> bool {
    forall|a: &T, b: T| #[trigger] call_ensures(<T as Clone>::clone, (a,), b) ==> b == *a
}

/// The order's specification is reflexive.
pub open spec fn order_reflexive<T: PartialOrd>() -> bool {
    forall|a: T| #[trigger] <T as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &a) == Some(core::cmp::Ordering::Equal)
}

/// An IO cursor may move to `new_value`: it is unset, or at most `new_value` (the order specified).
pub open spec fn cursor_le<T: PartialOrd>(cursor: Option<T>, new_value: T) -> bool {
    &&& <T as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec()
    &&& match cursor {
        None => true,
        Some(c) => <T as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&c, &new_value) matches Some(core::cmp::Ordering::Less | core::cmp::Ordering::Equal),
    }
}

/// The equality's specification is the structural one.
pub open spec fn eq_is_structural<T: PartialEq>() -> bool {
    &&& <T as vstd::std_specs::cmp::PartialEqSpec>::obeys_eq_spec()
    &&& forall|a: T, b: T| #[trigger] <T as vstd::std_specs::cmp::PartialEqSpec>::eq_spec(&a, &b) == (a == b)
}

/// What the generic log-id code asks of a committed leader id type: its orders and equality are specified.
pub open spec fn clid_ok<CLID: crate::ports::openraft::vote::RaftCommittedLeaderId>() -> bool {
    &&& <CLID as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec()
    &&& <CLID as vstd::std_specs::cmp::OrdSpec>::obeys_cmp_spec()
    &&& eq_is_structural::<CLID>()
    &&& order_reflexive::<CLID>()
    &&& order_antisym::<CLID>()
    &&& order_eq_is_eq::<CLID>()
}

/// A greater-than one way is a less-than the other way.
pub open spec fn order_antisym<T: PartialOrd>() -> bool {
    forall|a: T, b: T| (#[trigger] <T as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &b) == Some(core::cmp::Ordering::Greater)) == (<T as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&b, &a) == Some(core::cmp::Ordering::Less))
}

/// Comparing equal is being equal.
pub open spec fn order_eq_is_eq<T: PartialOrd>() -> bool {
    forall|a: T, b: T| (#[trigger] <T as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &b) == Some(core::cmp::Ordering::Equal)) == (a == b)
}

/// The accepted IO's vote does not go backwards (`RaftState::accept_log_io`'s run-time check).
/// [fix, F-O2] The vote demoted in memory (upstream #2236's `startup`): a restarted former leader's vote `v` is its
/// stored, committed vote made uncommitted, and the accepted io `cur` is still the stored vote's (the same leader id,
/// committed, naming no log id) until the next vote change. Upstream keeps the committed vote in storage on purpose:
/// no vote lies strictly between the two (the leader ids are totally ordered), so the next vote is above both.
/// Opaque: most proofs only carry it.
#[verifier::opaque]
pub open spec fn io_demoted(cur: Option<IOId>, v: crate::ports::openraft::type_config::alias::VoteOf) -> bool {
    &&& !v.committed
    &&& cur is Some
    &&& cur.unwrap().io_vote_parts() == (v.leader_id, true)
    &&& cur.unwrap().last_log_id_spec() is None
}

/// [fix, F-O2] A vote above the demoted vote (strictly, or committed) is at or above the stored one: the io of the
/// stored vote is at most the io of such a vote.
pub proof fn lemma_io_demoted_le(cur: Option<IOId>, v: crate::ports::openraft::type_config::alias::VoteOf, b: LeaderIdOf, bc: bool)
    requires
        io_demoted(cur, v),
        crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(b, bc, v.leader_id, false) matches Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal),
        bc || crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(b, bc, v.leader_id, false) == Some(core::cmp::Ordering::Greater),
    ensures
        cur is Some, crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(cur.unwrap().io_vote_parts().0, cur.unwrap().io_vote_parts().1, b, bc) matches Some(core::cmp::Ordering::Less | core::cmp::Ordering::Equal),
{
    reveal(io_demoted);
    let a = v.leader_id;
    lemma_clid_ok_adv();
    lemma_ref_vote_ge_leader(b, bc, a, false);
    lemma_ref_vote_order(b, bc, a, false);
    lemma_ref_vote_order(a, true, b, bc);
    if <LeaderIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&b, &a) == Some(core::cmp::Ordering::Equal) {
        assert(b == a);
        assert(bc);
    } else {
        assert(<LeaderIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&b, &a) == Some(core::cmp::Ordering::Greater));
        assert(<LeaderIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &b) == Some(core::cmp::Ordering::Less));
    }
}

/// [fix, F-O2] Accepting the io of a vote above the demoted vote: the new io is above the stored vote's, or (the new
/// vote is the stored one, committed) it is the same io.
pub proof fn lemma_io_demoted_accept(cur: Option<IOId>, v: crate::ports::openraft::type_config::alias::VoteOf, nv: crate::ports::openraft::type_config::alias::VoteOf)
    requires
        io_demoted(cur, v),
        crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(nv.leader_id, nv.committed, v.leader_id, false) == Some(core::cmp::Ordering::Greater),
    ensures
        <Option<IOId> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some(IOId::of_vote_spec(nv)), &cur) == Some(core::cmp::Ordering::Greater)
            || cur == Some(IOId::of_vote_spec(nv)),
{
    reveal(io_demoted);
    let a = v.leader_id;
    let b = nv.leader_id;
    lemma_clid_ok_adv();
    lemma_ref_vote_ge_leader(b, nv.committed, a, false);
    lemma_ref_vote_order(b, nv.committed, a, false);
    let io = cur.unwrap();
    if <LeaderIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&b, &a) == Some(core::cmp::Ordering::Equal) {
        assert(b == a);
        assert(nv.committed);
        match io {
            IOId::Log(l) => {
                assert(l.committed_vote.leader_id == a);
                assert(l.log_id is None);
                assert(l == LogIOId { committed_vote: crate::ports::openraft::vote::committed::CommittedVote { leader_id: b }, log_id: None });
            },
            IOId::Vote(_) => { assert(false); },
        }
        assert(cur == Some(IOId::of_vote_spec(nv)));
    } else {
        assert(<LeaderIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&b, &a) == Some(core::cmp::Ordering::Greater));
        assert(IOId::of_vote_spec(nv).io_vote_parts() == (b, nv.committed));
        assert(crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(b, nv.committed, a, true) == Some(core::cmp::Ordering::Greater));
        assert(<IOId as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&IOId::of_vote_spec(nv), &io) == Some(core::cmp::Ordering::Greater));
    }
}

pub open spec fn io_vote_le(cur: Option<IOId>, new: IOId) -> bool {
    match cur {
        None => true,
        Some(c) => {
            let (a, ac) = c.io_vote_parts();
            let (b, bc) = new.io_vote_parts();
            crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(a, ac, b, bc) matches Some(core::cmp::Ordering::Less | core::cmp::Ordering::Equal)
        }
    }
}

pub proof fn lemma_eq_structural_u64()
    ensures eq_is_structural::<u64>(),
{
}

/// The type configuration's leader id (`LeaderId<u64, u64>`) satisfies `clid_ok`; its equality is structural.
pub proof fn lemma_clid_ok_adv()
    ensures clid_ok::<LeaderIdOf>(), eq_is_structural::<LeaderIdOf>(), eq_is_structural::<LogIdOf>(), eq_is_structural::<Option<LogIdOf>>(),
{
    assert forall|a: LeaderIdOf, b: LeaderIdOf| #[trigger] <LeaderIdOf as vstd::std_specs::cmp::PartialEqSpec>::eq_spec(&a, &b) == (a == b) by {}
    assert forall|a: LeaderIdOf| #[trigger] <LeaderIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &a) == Some(core::cmp::Ordering::Equal) by {}
    assert forall|a: LeaderIdOf, b: LeaderIdOf| (#[trigger] <LeaderIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &b) == Some(core::cmp::Ordering::Greater)) == (<LeaderIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&b, &a) == Some(core::cmp::Ordering::Less)) by { broadcast use vstd::laws_cmp::group_laws_cmp; }
    assert forall|a: LeaderIdOf, b: LeaderIdOf| (#[trigger] <LeaderIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &b) == Some(core::cmp::Ordering::Equal)) == (a == b) by { broadcast use vstd::laws_cmp::group_laws_cmp; }
    assert forall|a: LogIdOf, b: LogIdOf| #[trigger] <LogIdOf as vstd::std_specs::cmp::PartialEqSpec>::eq_spec(&a, &b) == (a == b) by {}
    assert forall|a: Option<LogIdOf>, b: Option<LogIdOf>| #[trigger] <Option<LogIdOf> as vstd::std_specs::cmp::PartialEqSpec>::eq_spec(&a, &b) == (a == b) by {}
}

/// The log-id order is total and antisymmetric (lexicographic over integers).
pub proof fn lemma_log_id_order(a: LogIdOf, b: LogIdOf)
    ensures
        <LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &b) is Some,
        (<LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &b) == Some(core::cmp::Ordering::Greater))
            == (<LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&b, &a) == Some(core::cmp::Ordering::Less)),
        (<LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &b) == Some(core::cmp::Ordering::Equal)) == (a == b),
        <LogIdOf as vstd::std_specs::cmp::OrdSpec>::obeys_cmp_spec(),
        <LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &b) == Some(<LogIdOf as vstd::std_specs::cmp::OrdSpec>::cmp_spec(&a, &b)),
{
}

/// The vote order is total and antisymmetric at the type configuration (the leader ids are totally ordered).
pub proof fn lemma_ref_vote_order(a: LeaderIdOf, ac: bool, b: LeaderIdOf, bc: bool)
    ensures
        crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(a, ac, b, bc) is Some,
        (crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(a, ac, b, bc) == Some(core::cmp::Ordering::Less))
            == (crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(b, bc, a, ac) == Some(core::cmp::Ordering::Greater)),
        (crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(a, ac, b, bc) == Some(core::cmp::Ordering::Equal))
            == (crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(b, bc, a, ac) == Some(core::cmp::Ordering::Equal)),
        crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(a, ac, b, bc) == Some(core::cmp::Ordering::Equal) ==> a == b && ac == bc,
{
}

/// A vote at least another has a leader id at least the other's (the type configuration's total order).
pub proof fn lemma_ref_vote_ge_leader(a: LeaderIdOf, ac: bool, b: LeaderIdOf, bc: bool)
    ensures
        crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(a, ac, b, bc) matches Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal)
            ==> <LeaderIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &b) matches Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal),
{
}

/// The vote order is transitive through a greater-or-equal step, and reflexive (the type configuration's
/// lexicographic order over u64; proved from the specifications).
pub proof fn lemma_ref_vote_le_trans(a: LeaderIdOf, ac: bool, b: LeaderIdOf, bc: bool, c: LeaderIdOf, cc: bool)
    ensures is_le(crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(a, ac, b, bc)) && is_ge(crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(c, cc, b, bc)) ==> is_le(crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(a, ac, c, cc)),
{
    broadcast use vstd::laws_cmp::group_laws_cmp;
}

/// [O4-4] A vote greater than one at least another is greater than it.
pub proof fn lemma_ref_vote_gt_trans(c: LeaderIdOf, cc: bool, b: LeaderIdOf, bc: bool, a: LeaderIdOf, ac: bool)
    ensures crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(c, cc, b, bc) == Some(core::cmp::Ordering::Greater) && is_le(crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(a, ac, b, bc))
        ==> crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(c, cc, a, ac) == Some(core::cmp::Ordering::Greater),
{
    broadcast use vstd::laws_cmp::group_laws_cmp;
}

pub proof fn lemma_ref_vote_refl(a: LeaderIdOf, ac: bool)
    ensures crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(a, ac, a, ac) == Some(core::cmp::Ordering::Equal),
{
    broadcast use vstd::laws_cmp::group_laws_cmp;
}

/// The leader-id order is transitive through greater-or-equal steps.
pub proof fn lemma_leader_id_ge_trans(a: LeaderIdOf, b: LeaderIdOf, c: LeaderIdOf)
    ensures is_ge(<LeaderIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &b)) && is_ge(<LeaderIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&b, &c))
        ==> is_ge(<LeaderIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &c)),
{
    broadcast use vstd::laws_cmp::group_laws_cmp;
}

/// [O4] A pending row: the coupling invariant `inv`, trusted at a call from code O4 has not instrumented yet into an
/// entry point it has (the carrier until O4-7, the uninstrumented Engine entry points until their step). `row` is the
/// row's number in `docs/ghost-log/openraft/coupling.md` §9; every call is listed there, and O4 ends with none.
#[verifier::external_body]
pub proof fn o4_pending(row: int, b: bool)
    ensures b,
{
}

/// [O4-6] A finding row: a clause of a spec action's guard that the code does not establish, recorded where the proof
/// needs it while a witness on upstream decides whether it is a defect (coupling.md §2.10, findings.md). Not a trusted
/// assumption about the host: each use names the finding it stands for.
/// [O4-5, trusted std spec] A derived `Clone` of snapshot metadata copies every field (the fields' clones are the
/// identity: log ids are `Copy`, the stored membership's `Clone` is derived over `Arc`, maps and vectors).
#[verifier::external_body]
pub proof fn lemma_clone_snap_meta()
    ensures clone_is_identity::<crate::ports::openraft::type_config::alias::SnapshotMetaOf>(),
{
}

/// [O8-3d, trusted std spec] A derived `Clone` of a progress tracker copies every field (a vector of `Copy`-like
/// entries, an `Arc` quorum set, a progress value and statistics; as `lemma_clone_snap_meta`).
#[verifier::external_body]
pub proof fn lemma_clone_vec_progress<E: crate::ports::openraft::quorum_set::VecProgressEntry + Clone, QS: crate::ports::openraft::quorum_set::QuorumSet<Id = E::Id> + Clone>()
    ensures clone_is_identity::<crate::ports::openraft::quorum_set::VecProgress<E, QS>>(),
{
}

/// [S9 §4f] An index order read off the log-id order's index comparison (`LogIdOptionExt::index_spec`): a log id
/// at or above another's index, when the other is some, is some and at or above it.
pub proof fn lemma_opt_index_ge(a: Option<crate::ports::openraft::type_config::alias::LogIdOf>, b: Option<crate::ports::openraft::type_config::alias::LogIdOf>)
    requires
        <Option<u64> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(
            &<Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::index_spec(&a),
            &<Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::index_spec(&b)) matches Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal),
        b is Some,
    ensures a is Some && a.unwrap().index >= b.unwrap().index,
{
    let ia = <Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::index_spec(&a);
    let ib = <Option<crate::ports::openraft::type_config::alias::LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::index_spec(&b);
    assert(ib == Some(b.unwrap().index));
    match a {
        None => {
            assert(ia == None::<u64>);
            assert(<Option<u64> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&ia, &ib) == Some(core::cmp::Ordering::Less));
        },
        Some(x) => {
            assert(ia == Some(x.index));
            assert(<Option<u64> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&ia, &ib) == <u64 as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&x.index, &b.unwrap().index));
        },
    }
}

#[verifier::external_body]
pub proof fn finding_row(name: int, b: bool)
    ensures b,
{
}

/// [O3] A boundary row: a protocol-level fact the code relies on at this site, trusted here and discharged by O4's
/// coupling invariant. `row` is the row's number in `docs/ghost-log/openraft/port-audit.md` §10.2; every call is
/// listed there.
#[verifier::external_body]
pub proof fn boundary_row(row: int, b: bool)
    ensures b,
{
}

/// Shorthands over a comparison result.
pub open spec fn is_le(o: Option<core::cmp::Ordering>) -> bool { o matches Some(core::cmp::Ordering::Less | core::cmp::Ordering::Equal) }
pub open spec fn is_ge(o: Option<core::cmp::Ordering>) -> bool { o matches Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal) }

/// The IO id's order is total and antisymmetric at the type configuration (the vote part is a total
/// order of integers with the committed flag; the log part is the log-id order).
pub proof fn lemma_io_id_order(a: IOId, b: IOId)
    ensures
        <IOId as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &b) is Some,
        (<IOId as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &b) == Some(core::cmp::Ordering::Greater))
            == (<IOId as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&b, &a) == Some(core::cmp::Ordering::Less)),
        <IOId as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &b) matches Some(core::cmp::Ordering::Less | core::cmp::Ordering::Equal) ==> io_vote_le(Some(a), b),
{
    if let (Some(x), Some(y)) = (a.last_log_id_spec(), b.last_log_id_spec()) { lemma_log_id_order(x, y); }
}

// ---- [O3] the orders of `bool` and of the host clock -----------------------------------------------
// vstd specifies neither. `bool`: `false < true`. The host clock (`std::time::Instant`, opaque here) is
// totally ordered: an uninterpreted comparison with the laws of a total order (trusted).
/// `bool`'s order (`false < true`): vstd has no specification impl, and the orphan rule forbids one here,
/// so the facts are stated as a trusted lemma about the (otherwise uninterpreted) specification.
#[verifier::external_body]
pub proof fn lemma_bool_order()
    ensures
        <bool as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec(),
        forall|a: bool, b: bool| #[trigger] <bool as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &b)
            == Some(if a == b { core::cmp::Ordering::Equal } else if a { core::cmp::Ordering::Greater } else { core::cmp::Ordering::Less }),
{
}

pub uninterp spec fn instant_cmp(a: HostInstant, b: HostInstant) -> core::cmp::Ordering;

#[verifier::assume_external_impl]
impl vstd::std_specs::cmp::PartialOrdSpecImpl for HostInstant {
    open spec fn obeys_partial_cmp_spec() -> bool { true }
    open spec fn partial_cmp_spec(&self, other: &HostInstant) -> Option<core::cmp::Ordering> { Some(instant_cmp(*self, *other)) }
}
#[verifier::assume_external_impl]
impl vstd::std_specs::cmp::OrdSpecImpl for HostInstant {
    open spec fn obeys_cmp_spec() -> bool { true }
    open spec fn cmp_spec(&self, other: &HostInstant) -> core::cmp::Ordering { instant_cmp(*self, *other) }
}

/// The host clock's order is a total order (trusted: `std::time::Instant: Ord`).
#[verifier::external_body]
pub proof fn lemma_instant_order(a: HostInstant, b: HostInstant, c: HostInstant)
    ensures
        instant_cmp(a, a) == core::cmp::Ordering::Equal,
        (instant_cmp(a, b) == core::cmp::Ordering::Less) == (instant_cmp(b, a) == core::cmp::Ordering::Greater),
        (instant_cmp(a, b) == core::cmp::Ordering::Equal) == (instant_cmp(b, a) == core::cmp::Ordering::Equal),
        instant_cmp(a, b) == core::cmp::Ordering::Equal ==> a == b,
        instant_cmp(a, b) != core::cmp::Ordering::Greater && instant_cmp(b, c) != core::cmp::Ordering::Greater ==> instant_cmp(a, c) != core::cmp::Ordering::Greater,
{
}

/// [O4-7] The host clock's equality is structural (trusted: `HostInstant` derives `PartialEq` over `std::time::Instant`,
/// whose equality is the derived one).
#[verifier::assume_external_impl]
impl vstd::std_specs::cmp::PartialEqSpecImpl for HostInstant {
    open spec fn obeys_eq_spec() -> bool { true }
    open spec fn eq_spec(&self, other: &HostInstant) -> bool { *self == *other }
}

/// [O4-7] The clock values' equality is structural.
pub proof fn lemma_eq_structural_instant()
    ensures eq_is_structural::<HostInstant>(), eq_is_structural::<Option<HostInstant>>(),
{
    assert forall|a: Option<HostInstant>, b: Option<HostInstant>| #[trigger] <Option<HostInstant> as vstd::std_specs::cmp::PartialEqSpec>::eq_spec(&a, &b) == (a == b) by {}
}

/// The host clock's clone is the identity (trusted: `Instant: Copy`).
pub assume_specification[ <HostInstant as Clone>::clone ](a: &HostInstant) -> (r: HostInstant)
    ensures r == *a;

// the three progress types' clones are identities and their orders reflexive (what the progress
// vectors require; proved from the specifications above)
pub proof fn lemma_progress_facts_log_id()
    ensures clone_is_identity::<Option<LogIdOf>>(), order_reflexive::<Option<LogIdOf>>(),
{
    assert forall|a: &Option<LogIdOf>, b: Option<LogIdOf>| #[trigger] call_ensures(<Option<LogIdOf> as Clone>::clone, (a,), b) implies b == *a by {
        if a is Some { assert(vstd::pervasive::cloned::<LogIdOf>(a.unwrap(), b.unwrap())); }
    }
    assert forall|a: Option<LogIdOf>| #[trigger] <Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &a) == Some(core::cmp::Ordering::Equal) by {}
}

pub proof fn lemma_progress_facts_instant()
    ensures clone_is_identity::<Option<HostInstant>>(), order_reflexive::<Option<HostInstant>>(),
{
    assert forall|a: &Option<HostInstant>, b: Option<HostInstant>| #[trigger] call_ensures(<Option<HostInstant> as Clone>::clone, (a,), b) implies b == *a by {
        if a is Some { assert(vstd::pervasive::cloned::<HostInstant>(a.unwrap(), b.unwrap())); }
    }
    assert forall|a: Option<HostInstant>| #[trigger] <Option<HostInstant> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &a) == Some(core::cmp::Ordering::Equal) by {
        if a is Some { lemma_instant_order(a.unwrap(), a.unwrap(), a.unwrap()); }
    }
}

pub proof fn lemma_progress_facts_bool()
    ensures clone_is_identity::<bool>(), order_reflexive::<bool>(), <bool as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec(),
{
    lemma_bool_order();
}

// ---- [O3] the order of the type configuration's log ids is total ----------------------------------
// (`LogIdOf` = `LogId<LeaderId<u64, u64>>`: lexicographic over integers; the derived order's
// specification unfolds to it). Called where a proof needs it (a broadcast into every module of the
// region makes Verus's definition graph cyclic through the glue).
pub proof fn lemma_log_id_order_total(a: LogIdOf, b: LogIdOf)
    ensures <LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &b) is Some,
{
}

// ---- [O4-Q] the progress orders are total orders ---------------------------------------------------
// The law bundle `VecProgress`'s quorum proof needs from its progress type (defined, total, antisymmetric,
// equality is identity, strict order transitive), with the three instances the port uses.
pub open spec fn total_order<T: PartialOrd>() -> bool {
    &&& <T as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec()
    &&& forall|a: T, b: T| #[trigger] <T as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &b) is Some
    &&& forall|a: T, b: T| (#[trigger] <T as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &b) == Some(core::cmp::Ordering::Greater))
            == (<T as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&b, &a) == Some(core::cmp::Ordering::Less))
    &&& forall|a: T, b: T| (#[trigger] <T as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &b) == Some(core::cmp::Ordering::Equal)) == (a == b)
    &&& forall|a: T, b: T, c: T| #![trigger <T as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &b), <T as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&b, &c)]
            <T as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &b) == Some(core::cmp::Ordering::Greater)
            && <T as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&b, &c) == Some(core::cmp::Ordering::Greater)
            ==> <T as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &c) == Some(core::cmp::Ordering::Greater)
}

/// `Ord::cmp` agrees with the partial order (the sort's comparator reads `cmp`).
pub open spec fn cmp_agrees<T: Ord>() -> bool {
    &&& <T as vstd::std_specs::cmp::OrdSpec>::obeys_cmp_spec()
    &&& forall|a: T, b: T| #[trigger] <T as vstd::std_specs::cmp::OrdSpec>::cmp_spec(&a, &b) == <T as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &b).unwrap()
}

/// `bool`'s `cmp` agrees with its order (trusted, like `lemma_bool_order`: vstd has no specification impl for
/// `bool`'s `Ord`, and the orphan rule forbids one here).
#[verifier::external_body]
pub proof fn lemma_cmp_agrees_bool()
    ensures cmp_agrees::<bool>(),
{
}

pub proof fn lemma_cmp_agrees_log_id()
    ensures cmp_agrees::<Option<LogIdOf>>(),
{
    broadcast use vstd::laws_cmp::group_laws_cmp;
    assert forall|a: Option<LogIdOf>, b: Option<LogIdOf>| #[trigger] <Option<LogIdOf> as vstd::std_specs::cmp::OrdSpec>::cmp_spec(&a, &b) == <Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &b).unwrap() by {
        if let (Some(x), Some(y)) = (a, b) { lemma_log_id_order(x, y); }
    }
    let z = LogIdOf { leader_id: crate::ports::openraft::vote::leader_id::leader_id_adv::LeaderId { term: 0, node_id: 0 }, index: 0 };
    lemma_log_id_order(z, z);
}

pub proof fn lemma_cmp_agrees_instant()
    ensures cmp_agrees::<Option<HostInstant>>(),
{
}

pub proof fn lemma_total_order_bool()
    ensures total_order::<bool>(),
{
    lemma_bool_order();
}

pub proof fn lemma_total_order_log_id()
    ensures total_order::<Option<LogIdOf>>(),
{
    broadcast use vstd::laws_cmp::group_laws_cmp;
    assert forall|a: Option<LogIdOf>, b: Option<LogIdOf>| #[trigger] <Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &b) is Some by {
        if let (Some(x), Some(y)) = (a, b) { lemma_log_id_order(x, y); }
    }
    assert forall|a: Option<LogIdOf>, b: Option<LogIdOf>| (#[trigger] <Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &b) == Some(core::cmp::Ordering::Greater))
        == (<Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&b, &a) == Some(core::cmp::Ordering::Less)) by {
        if let (Some(x), Some(y)) = (a, b) { lemma_log_id_order(x, y); }
    }
    assert forall|a: Option<LogIdOf>, b: Option<LogIdOf>| (#[trigger] <Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &b) == Some(core::cmp::Ordering::Equal)) == (a == b) by {
        if let (Some(x), Some(y)) = (a, b) { lemma_log_id_order(x, y); }
    }
    assert forall|a: Option<LogIdOf>, b: Option<LogIdOf>, c: Option<LogIdOf>|
        #![trigger <Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &b), <Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&b, &c)]
        <Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &b) == Some(core::cmp::Ordering::Greater)
        && <Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&b, &c) == Some(core::cmp::Ordering::Greater)
        implies <Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &c) == Some(core::cmp::Ordering::Greater) by {
        if let (Some(x), Some(y), Some(z)) = (a, b, c) { lemma_log_id_order(x, y); lemma_log_id_order(y, z); lemma_log_id_order(x, z); }
    }
}

pub proof fn lemma_total_order_instant()
    ensures total_order::<Option<HostInstant>>(),
{
    assert forall|a: Option<HostInstant>, b: Option<HostInstant>| (#[trigger] <Option<HostInstant> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &b) == Some(core::cmp::Ordering::Greater))
        == (<Option<HostInstant> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&b, &a) == Some(core::cmp::Ordering::Less)) by {
        if let (Some(x), Some(y)) = (a, b) { lemma_instant_order(x, y, x); }
    }
    assert forall|a: Option<HostInstant>, b: Option<HostInstant>| (#[trigger] <Option<HostInstant> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &b) == Some(core::cmp::Ordering::Equal)) == (a == b) by {
        if let (Some(x), Some(y)) = (a, b) { lemma_instant_order(x, y, x); }
    }
    assert forall|a: Option<HostInstant>, b: Option<HostInstant>, c: Option<HostInstant>|
        #![trigger <Option<HostInstant> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &b), <Option<HostInstant> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&b, &c)]
        <Option<HostInstant> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &b) == Some(core::cmp::Ordering::Greater)
        && <Option<HostInstant> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&b, &c) == Some(core::cmp::Ordering::Greater)
        implies <Option<HostInstant> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &c) == Some(core::cmp::Ordering::Greater) by {
        if let (Some(x), Some(y), Some(z)) = (a, b, c) {
            lemma_instant_order(z, y, x); lemma_instant_order(x, y, z); lemma_instant_order(x, z, x); lemma_instant_order(y, z, y); lemma_instant_order(x, y, x);
        }
    }
}

// ---- external traits in the bounds of verified items ---------------------------------------------
// `AppData` (`D: AppData` of the payload types) and the runtime's `Instant` (`I: Instant` of the
// leased vote); the mirror repeats each trait's own supertrait list.
/// [O4-8] `ToString`, declared to the verifier (`ReplicationClosed::new` takes an `impl ToString`). No contract. Verus
/// 0.2026.12 rejects a bound on a trait it has not been told of (a warning before).
#[verifier::external_trait_specification]
pub trait ExToString {
    type ExternalTraitSpecificationFor: std::string::ToString;

    fn to_string(&self) -> String;
}

#[verifier::external_trait_specification]
pub trait ExAppData: crate::ports::openraft::base::OptionalFeatures + core::fmt::Debug + core::fmt::Display + 'static {
    type ExternalTraitSpecificationFor: crate::ports::openraft::AppData;
}

#[verifier::external_trait_specification]
pub trait ExInstant:
    core::ops::Add<Duration, Output = Self>
    + core::ops::AddAssign<Duration>
    + Clone
    + Copy
    + core::fmt::Debug
    + Eq
    + Ord
    + PartialEq
    + PartialOrd
    + crate::ports::openraft::base::OptionalSend
    + core::ops::Sub<Duration, Output = Self>
    + core::ops::Sub<Self, Output = Duration>
    + core::ops::SubAssign<Duration>
    + crate::ports::openraft::base::OptionalSync
    + 'static
{
    type ExternalTraitSpecificationFor: Instant;
}

// ---- marker traits ------------------------------------------------------------------------------
// The marker traits of `base` sit above the tier's traits (`Node`, `NodeId`, `RaftVote`, …) as
// supertraits; Verus needs them declared, with the same supertrait chain, to check those traits.
#[verifier::external_trait_specification]
pub trait ExOptionalSend: Send {
    type ExternalTraitSpecificationFor: crate::ports::openraft::base::OptionalSend;
}
#[verifier::external_trait_specification]
pub trait ExOptionalSync: Sync {
    type ExternalTraitSpecificationFor: crate::ports::openraft::base::OptionalSync;
}
#[verifier::external_trait_specification]
pub trait ExOptionalSerde {
    type ExternalTraitSpecificationFor: crate::ports::openraft::base::OptionalSerde;
}
#[verifier::external_trait_specification]
pub trait ExOptionalFeatures: crate::ports::openraft::base::OptionalSend + crate::ports::openraft::base::OptionalSync + crate::ports::openraft::base::OptionalSerde {
    type ExternalTraitSpecificationFor: crate::ports::openraft::base::OptionalFeatures;
}

} // verus!

macro_rules! debug_assert {
    ($c:expr $(,)?) => { $crate::ports::openraft::shims::verus_glue::check($c) };
    ($c:expr, $($arg:tt)*) => { $crate::ports::openraft::shims::verus_glue::check($c) };
}
macro_rules! debug_assert_eq {
    ($a:expr, $b:expr $(,)?) => { $crate::ports::openraft::shims::verus_glue::check_eq(&$a, &$b) };
    ($a:expr, $b:expr, $($arg:tt)*) => { $crate::ports::openraft::shims::verus_glue::check_eq(&$a, &$b) };
}
macro_rules! debug_assert_ne {
    ($a:expr, $b:expr $(,)?) => { $crate::ports::openraft::shims::verus_glue::check_ne(&$a, &$b) };
    ($a:expr, $b:expr, $($arg:tt)*) => { $crate::ports::openraft::shims::verus_glue::check_ne(&$a, &$b) };
}
macro_rules! assert {
    ($c:expr $(,)?) => { $crate::ports::openraft::shims::verus_glue::check($c) };
    ($c:expr, $($arg:tt)*) => { $crate::ports::openraft::shims::verus_glue::check($c) };
}
macro_rules! assert_eq {
    ($a:expr, $b:expr $(,)?) => { $crate::ports::openraft::shims::verus_glue::check_eq(&$a, &$b) };
    ($a:expr, $b:expr, $($arg:tt)*) => { $crate::ports::openraft::shims::verus_glue::check_eq(&$a, &$b) };
}
macro_rules! assert_ne {
    ($a:expr, $b:expr $(,)?) => { $crate::ports::openraft::shims::verus_glue::check_ne(&$a, &$b) };
    ($a:expr, $b:expr, $($arg:tt)*) => { $crate::ports::openraft::shims::verus_glue::check_ne(&$a, &$b) };
}
macro_rules! unreachable {
    ($($arg:tt)*) => { $crate::ports::openraft::shims::verus_glue::abort() };
}
// [O3] the host-contract forms (K rows)
macro_rules! debug_assert_host {
    ($c:expr $(,)?) => { $crate::ports::openraft::shims::verus_glue::check_host($c) };
    ($c:expr, $($arg:tt)*) => { $crate::ports::openraft::shims::verus_glue::check_host($c) };
}
macro_rules! unreachable_host {
    ($($arg:tt)*) => { $crate::ports::openraft::shims::verus_glue::abort_host() };
}
macro_rules! panic {
    ($($arg:tt)*) => { $crate::ports::openraft::shims::verus_glue::abort() };
}
pub(crate) use {assert, assert_eq, assert_ne, debug_assert, debug_assert_eq, debug_assert_host, debug_assert_ne, panic, unreachable, unreachable_host};
