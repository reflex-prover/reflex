//! Port of TiKV `src/storage/txn/scheduler.rs` (pinned: third_party/tikv.lock, v8.5.8).
//! Seeded verbatim by scripts/port_seed_tikv.py (import re-anchoring, dropping the thiserror
//! derive and the declarations of unported modules only); every further edit is logged in
//! docs/ghost-log/tikv/port-audit.md.

// [port, T2, T9-exclude] An item subset of the original (scripts/port_seed_tikv.py ITEM_SUBSETS): the synchronous parts around the latches; the worker pool, `execute`, `process`, the async write and the pessimistic-lock paths are the host's steps (roadmap §3.6 (a), §5 T2-3).
// Not carried (29 items, 2098 lines; [PL-8] `IN_MEMORY_PESSIMISTIC_LOCK`, `PessimisticLockMode` and `pessimistic_lock_mode` carried since, the last on the concurrent scheduler): TxnSchedulerInner::too_busy, TxnSchedulerInner::dump_wait_for_entries, TxnSchedulerInner::scale_pool_size, TxnScheduler::new, TxnScheduler::dump_wait_for_entries, TxnScheduler::scale_pool_size, TxnScheduler::memory_quota_capacity, TxnScheduler::set_memory_quota_capacity, TxnScheduler::fail_with_busy, TxnScheduler::apply_admission_control, TxnScheduler::schedule_after_admission_delay, TxnScheduler::run_cmd, TxnScheduler::execute, TxnScheduler::on_wait_for_lock, TxnScheduler::on_release_locks, TxnScheduler::wake_up_legacy_pessimistic_locks, TxnScheduler::process, TxnScheduler::process_read, TxnScheduler::handle_task, TxnScheduler::handle_non_persistent_write_result, TxnScheduler::handle_flow_control, TxnScheduler::handle_async_write, TxnScheduler::process_write, TxnScheduler::try_write_in_memory_pessimistic_locks, TxnScheduler::make_lock_waiting, TxnScheduler::make_lock_waiting_after_resuming, TxnScheduler::on_wait_for_lock_after_resuming, fn get_raw_ext, mod tests.
// Stubbed (signature kept, `unreachable!` body): TxnScheduler::schedule_awakened_pessimistic_locks.

// Copyright 2016 TiKV Project Authors. Licensed under Apache-2.0.

// #[PerformanceCriticalPath
//! TxnScheduler which schedules the execution of `storage::Command`s.
//!
//! There is one scheduler for each store. It receives commands from clients,
//! executes them against the MVCC layer storage engine.
//!
//! Logically, the data organization hierarchy from bottom to top is row ->
//! region -> store -> database. But each region is replicated onto N stores for
//! reliability, the replicas form a Raft group, one of which acts as the
//! leader. When the client read or write a row, the command is sent to the
//! scheduler which is on the region leader's store.
//!
//! TxnScheduler runs in a single-thread event loop, but command executions are
//! delegated to a pool of worker thread.
//!
//! TxnScheduler keeps track of all the running commands and uses latches to
//! ensure serialized access to the overlapping rows involved in concurrent
//! commands. But note that scheduler only ensures serialized access to the
//! overlapping rows at command level, but a transaction may consist of multiple
//! commands, therefore conflicts may happen at transaction level. Transaction
//! semantics is ensured by the transaction protocol implemented in the client
//! library, which is transparent to the scheduler.

use vstd::prelude::*; // [port, T2-3b] the sync parts are in `verus!`
use super::sched_view::CtxView; // [T2-4b]
use super::latch::{Toks, hash_set, lemma_first_some_contains}; // [port, T2-3b, T9-ghost] the task context's tokens; a queue lemma
use crate::ports::tikv::surface::views::{HashSlice, slice_of}; // [port, T2-3b] the tokens' value type; [T2-3c] the store's slices
use crate::ports::tikv::surface::codec::keys_covered; // [T2-3c] a commit's lock covers its keys
// [T2-3c] the host's steps (`Host`, below) live in this module: a scheduler datatype in another module's signature
// makes Verus panic (vir/context.rs:233; `surface/host.rs` was the first home)
use crate::protocol::TiKV::ghost_log::{TCfg, replay};
use crate::ports::tikv::surface::codec::{kid, key_hash};
use crate::ports::tikv::surface::views::{MvccView, view_ok, key_same, lemma_slice_frame};
use crate::ports::tikv::surface::couple::{fresh_at, commit_chain};
use crate::ports::tikv::surface::segments::{commit_log, lemma_commit_segments, lemma_commit_chain_stable_same, lemma_commit_chain_held, lemma_commit_log_extends, lemma_extends_refl};
use crate::ports::tikv::surface::compose_bridge::{commit_sched, lemma_commit_log_composed};
use crate::ports::tikv::surface::drivers::{run_ok, commit_ready, commit_evidence, lemma_commit_gate};
use crate::ports::tikv::surface::ready::{cmd_ready, cmd_view_ok, cmd_overlap_free, cmd_keys, cmd_has_txn, txns_disjoint, log_frame, lemma_ready_kept, lemma_stable_of_ready, cmd_stable, cmd_ticketed}; // [T2-3d] [T3b-4 step 2b]
use crate::ports::tikv::surface::compose_bridge::{run_wf, lemma_run_wf}; // [T2-3d]
use crate::ports::tikv::storage::mvcc::MvccTxn;
use crate::ports::tikv::storage::txn::commands::{Commit, WriteCommand};
use crate::ports::tikv::surface::couple::{batch_held, view_after}; // [T2-3c] the effect hook's contract
use crate::ports::tikv::surface::segments::extends;
use crate::ports::tikv::surface::store::{Receipt, store_inv};
use crate::ports::tikv::surface::compose_bridge::store_composed;
use crate::protocol::TiKV::ghost_log::Entry;
use crate::ports::tikv::surface::host_types::undetermined; // [port, T2-3b] the engine error kind the host contract names
use crate::ports::tikv::shims::tracker::Tracker; // [port, T2-3b] the tracker closures' parameter type
use vstd::imap::IMap; // [port, T2-3b]
// [T2-4b (b3)] the concurrent scheduler's parts (`csched` section at the end of this file)
use vstd::rwlock::{RwLock, RwLockPredicate};
use vstd::resource::ghost_var::{GhostVar, GhostVarAuth};
use vstd::resource::imap::{GhostIMapAuth, GhostIPointsTo};
use vstd::resource::Loc;
use vstd::atomic::{PAtomicU64, PermissionU64};
use vstd::invariant::{AtomicInvariant, InvariantPredicate, create_open_invariant_credit};
use vstd::open_atomic_invariant;
use vstd::iset::ISet;
use super::clatch::CLatches;
use crate::ports::tikv::shims::kvproto::kvrpcpb::ExtraOp; // [T2-4c (3)] the worker's write context
use super::sched_store::{StoreSt, StoreView, st_run_ok, store_ok, live_cmd, st_of, env_grows};
use super::sched_ghost::{ghost_store_arrive, ghost_store_env, ghost_store_decide, ghost_store_decide_for, ghost_store_served, ghost_store_other, ghost_store_reply}; // [CS-3] ghost_store_reply
use crate::ports::tikv::surface::compose_bridge::{begun, ticketed, lemma_env_begin, lemma_env_snapshot, lemma_env_issue_commit, begin_label, snapshot_label, issue_label, lemma_decide_composed, decide_label, decide_fresh, decide_segs};
use crate::protocol::TiKV::ghost_log::action_seg;
use crate::ports::tikv::surface::effects::{run_effect, run_effect_exec, lemma_effect_certify, cmd_gate, lemma_cmd_gate, effect_ok, effect_cert, keys_carried};
use vstd::pervasive::proof_from_false;
use super::sched_ghost::{SchedK, SchedGhost, SchedInv, FinePred, k_matches, ghost_gen_id, ghost_issued_unslotted, ghost_ctx_insert, ghost_ctx_take_task, ghost_ctx_remove, ghost_ctx_own, ghost_ctx_deadline, ghost_ctx_effect, ghost_ctx_reply, ghost_store_facts, ghost_exec_facts, ghost_pool_push, ghost_pool_pop, ghost_woken_facts, AcqClient, RelClient, lemma_acq_ctx_exec, lemma_collect_ctx_exec, lemma_wakes_of_members, ctx_after_steps, CmdTok, tok_is};
use super::clatch::{wakes_of, acq_steps};
use super::clatch::LatchClient;
use super::clatch::PreKind;
use super::sched_view::{SchedView, CmdState};
use super::latch::LView;
use crate::ports::tikv::shims::tikv_util::deadline::Deadline; // [port, T2-3b] the pre-check hook's argument
use std::{
    marker::PhantomData,
    mem,
    sync::{
        Arc,
        atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering},
    },
    time::Duration,
    u64,
};
use std::collections::VecDeque; // [fix 2026-11-03] the pool cell's queue of deferred error finishes

use crate::ports::tikv::shims::causal_ts::CausalTsProviderImpl;
use crate::ports::tikv::shims::collections::HashMap;
use crate::ports::tikv::shims::concurrency_manager::{ConcurrencyManager, KeyHandleGuard};
use crate::ports::tikv::shims::crossbeam::utils::CachePadded;
use crate::ports::tikv::shims::engine_traits::{CF_DEFAULT, CF_LOCK, CF_WRITE};
use crate::ports::tikv::shims::futures::{FutureExt as _, StreamExt, compat::Future01CompatExt};
use crate::ports::tikv::shims::kvproto::{
    kvrpcpb::{self, CommandPri, Context, DiskFullOpt},
    pdpb::QueryKind,
};
use crate::ports::tikv::shims::parking_lot::{Mutex, MutexGuard, RwLockWriteGuard};
use crate::ports::tikv::shims::pd_client::{Feature, FeatureGate};
use crate::ports::tikv::shims::raftstore::store::TxnExt;
use crate::ports::tikv::shims::resource_control::{ResourceController, ResourceGroupManager, TaskMetadata};
use crate::ports::tikv::shims::resource_metering::{
    FutureExt, ResourceTagFactory, record_logical_read_bytes, record_logical_write_bytes,
    record_network_in_bytes,
};
use crate::ports::tikv::shims::smallvec::{SmallVec};
use crate::ports::tikv::storage::kv::{Modify, Snapshot, SnapshotExt, WriteData};
use crate::ports::tikv::shims::tikv_util::{
    memory::MemoryQuota, quota_limiter::QuotaLimiter, time::Instant, timer::GLOBAL_TIMER_HANDLE,
};
use crate::ports::tikv::shims::tracker::{GLOBAL_TRACKERS, TrackerToken, TrackerTokenArray, set_tls_tracker_token};
use crate::ports::tikv::txn_types::{LockInfoExt, TimeStamp};

use super::task::Task;
use crate::ports::tikv::{
    server::lock_manager::waiter_manager,
    storage::{
        Error as StorageError, ErrorInner as StorageErrorInner,
        PessimisticLockKeyResult, PessimisticLockResults,
        errors::SharedError,
        get_priority_tag, 
        kv::{
            self, Engine, Result as EngineResult, Statistics,
            with_tls_engine,
        },
        lock_manager::{
            self, DiagnosticContext, LockManager, LockWaitToken,
            lock_wait_context::{PessimisticLockKeyCallback},
            lock_waiting_queue::{DelayedNotifyAllFuture, LockWaitEntry, LockWaitQueues},
        },
        metrics::*,
        mvcc::{Error as MvccError, ErrorInner as MvccErrorInner, ReleasedLock},
        txn::{
            Error, ErrorInner, ProcessResult, commands,
            commands::{
                Command, RawExt, ReleasedLocks, ResponsePolicy, WriteContext, WriteResult,
                WriteResultLockInfo,
            },
            flow_controller::FlowController,
            latch::{Latches, Lock},
            sched_pool::{SchedPool, tls_collect_query, tls_collect_scan_details},
            txn_status_cache::TxnStatusCache,
        },
        types::StorageCallback,
    },
};
verus! { // [port, T2-3b] the scheduler's synchronous parts, in the verifier's view


pub const TASKS_SLOTS_NUM: usize = 1 << 12; // [port, T2-3b, T9-vis] read by the specifications ([T2-4b] `pub`: the fine invariant's public bodies)

} // verus!

 // 4096 slots.

// The default limit is set to be very large. Then, requests without
// `max_exectuion_duration` will not be aborted unexpectedly.
pub const DEFAULT_EXECUTION_DURATION_LIMIT: Duration = Duration::from_secs(24 * 60 * 60);
pub const LAST_CHANGE_TS: Feature = Feature::require(6, 5, 0);
const IN_MEMORY_PESSIMISTIC_LOCK: Feature = Feature::require(6, 0, 0); // [PL-8] carried

type SVec<T> = SmallVec<T>; // [port, T2-3a, T9-syntax] the alias the seed keeps for the `SmallVec` shim

verus! { // [port, T2-3b] the scheduler's synchronous parts, in the verifier's view

 // [port, T2-3b, T9-syntax] the shim's `SmallVec` is generic over the element (the inline array is a layout matter)

struct CmdTimer {
    tag: CommandKind,
    begin: Instant,
}
} // verus!

#[verifier::external] // [port, T2-3b] a std trait's impl, outside the verifier's view

impl Drop for CmdTimer {
    fn drop(&mut self) {
        SCHED_HISTOGRAM_VEC_STATIC
            .get(self.tag)
            .observe(self.begin.saturating_elapsed_secs());
    }
}
verus! { // [port, T2-3b] the scheduler's synchronous parts, in the verifier's view

broadcast use {vstd::std_specs::hash::group_hash_axioms, crate::ports::tikv::surface::state_match::lemma_couple_format, crate::ports::hash_wf::group_tables_wf}; // group_tables_wf: [trusted, Verus 0.2026.12] see ports/hash_wf.rs

/// [port, T2-3b, T9-call] a `panic!`: a write command without a lock (unreachable: a write request carries keys, `gen_lock`'s contract)
#[verifier::external_body]
fn write_lock_expected(cmd: &Command)
    requires false,
{
    panic!("write lock is expected for command {}", cmd);
}

/// [port, T2-3c, T9-call] the `unwrap` of a missing context: unreachable (`agree_hook` requires the cid slotted)
#[verifier::external_body]
fn unreachable_no_ctx()
    requires false,
{
    unreachable!("the cid is not slotted")
}

/// [port, T2-3b, T9-call] the `unwrap` of a taken task: unreachable (the callers require the task present)
#[verifier::external_body]
fn unreachable_no_task() -> (r: &'static Command)
    requires false,
{
    unreachable!("the context's task was taken")
}

/// [port, T2-3b, T9-call] upstream's `panic!` on an undetermined engine error (the server exits): unreachable under the
/// host contract (the host's engine reports determined outcomes: `on_write_finished` requires it)
#[verifier::external_body]
fn panic_undetermined()
    requires false,
{
    panic!("undetermined error: the host's engine reported an undetermined write outcome")
}

/// [port, T2-3b, T9-call] upstream's `assert!(pipelined || async_apply_prewrite)` on a callback already taken:
/// unreachable under the host contract (the finishing path owns the callback: `on_write_finished` requires it)
#[verifier::external_body]
fn unreachable_cb_taken()
    requires false,
{
    unreachable!("the callback was taken by another path")
}

/// [port, PL-7, T9-call] upstream's `assert!(pipelined || async_apply_prewrite)` on a callback already taken, in the
/// concurrent scheduler: the early reply of a pipelined acquire took it (the `Done` token's flag says so)
#[verifier::external_body]
fn assert_cb_taken_early(pipelined: bool, async_apply_prewrite: bool)
    requires pipelined || async_apply_prewrite,
{
    assert!(pipelined || async_apply_prewrite);
}

// It stores context of a task.
// [port, T2-3b, T9-vis] `pub(crate)` on the struct and its fields: the specifications read them
pub(crate) struct TaskContext {
    pub(crate) task: Option<Task>,

    pub(crate) lock: Lock,
    pub(crate) cb: Option<SchedulerTaskCallback>,
    pub(crate) pr: Option<ProcessResult>,
    pub(crate) woken_up_resumable_lock_requests: SVec<Box<LockWaitEntry>>,
    // The one who sets `owned` from false to true is allowed to take
    // `cb` and `pr` safely.
    // [port, T2-3b, T9-syntax] `AtomicBool` as a flag behind `&mut` (the slot mutex made explicit, below)
    pub(crate) owned: bool,
    /// [T2] the tokens of the hashes this command's lock owns (`latch.rs`: `holds(toks, lock)`)
    pub(crate) toks: Tracked<Toks>,
    /// [T2-4b, T9-ghost] parked at its pending hash by its last acquire step (`sched_view.rs::CtxView::parked`; the
    /// sequential proofs do not read it)
    pub(crate) parked: Ghost<bool>,
    pub(crate) write_bytes: usize,
    pub(crate) tag: CommandKind,
    // How long it waits on latches.
    // latch_timer: Option<Instant>,
    pub(crate) latch_timer: Instant,
    // Total duration of a command.
    pub(crate) _cmd_timer: CmdTimer,
}

impl TaskContext {
    /// [port, T2-3b, T9-ghost] `toks`: the tokens the context starts with (none: the lock is fresh)
    fn new(task: Task, cb: SchedulerTaskCallback, prepared_latches: Option<Lock>, toks: Tracked<Toks>) -> (r: TaskContext)
        requires
            task.has_cmd(),
            prepared_latches is None, // the pessimistic resume path prepares latches: outside the gate
        ensures
            r.lock.wf(), r.lock.owned_count == 0, r.toks == toks, r.task == Some(task), r.cb is Some, r.pr is None,
            !r.parked@, // [T2-4b]
            !r.owned, r.woken_up_resumable_lock_requests.0@.len() == 0,
            // [T2-3c] a commit's lock covers its keys (`gen_lock`'s contract)
            cmd_covers(task.spec_cmd(), r.lock),
    {
        let tag = task.cmd().tag();
        // [port, T2-3b, T3] `prepared_latches.unwrap_or_else(|| task.cmd().gen_lock())` as a match
        let lock = match prepared_latches { Some(l) => l, None => task.cmd().gen_lock() };
        // The initial locks should be either all acquired or all not acquired.
        // [port, T2-3b, T3] `assert!` as the verifier's assertion
        assert(lock.owned_count == 0 || lock.owned_count == lock.required_hashes.len());
        // Write command should acquire write lock.
        if !task.cmd().readonly() && !lock.is_write_lock() {
            write_lock_expected(task.cmd()); // [port, T2-3b, T3] the `panic!` as an unreachable helper
        }
        let write_bytes = if lock.is_write_lock() {
            task.cmd().write_bytes()
        } else {
            0
        };

        TaskContext {
            task: Some(task),
            lock,
            cb: Some(cb),
            pr: None,
            woken_up_resumable_lock_requests: smallvec![],
            owned: false, // [port, T2-3b, T9-syntax] `AtomicBool` behind `&mut self` (§4.20)
            toks,
            parked: Ghost(false),
            write_bytes,
            tag,
            latch_timer: Instant::now(),
            _cmd_timer: CmdTimer {
                tag,
                begin: Instant::now(),
            },
        }
    }

    fn on_schedule(&mut self)
        ensures *self == *old(self),
    {
        // [port, T2-3b, T3] the elapsed `Duration` read as nanoseconds and as seconds in two calls (no `Duration` for the verifier)
        let elapsed_nanos = self.latch_timer.saturating_elapsed_nanos();
        let elapsed_secs = self.latch_timer.saturating_elapsed_secs();
        // [port, T2-3b, T3] `if let Some(task) = &self.task.as_ref()` as a match on the field
        match &self.task {
            Some(task) => {
                GLOBAL_TRACKERS.with_tracker(task.tracker_token(), |tracker: &mut Tracker| {
                    tracker.metrics.latch_wait_nanos = elapsed_nanos;
                });
            }
            None => {}
        }
        SCHED_LATCH_HISTOGRAM_VEC
            .get(self.tag)
            .observe(elapsed_secs);
    }

    // Try to own this TaskContext by setting `owned` from false to true.
    // Returns whether it succeeds to own the TaskContext.
    // [port, T2-3b, T3] the compare-and-exchange `false -> true` as a test-and-set behind `&mut`
    fn try_own(&mut self) -> (r: bool)
        ensures r == !old(self).owned, *self == (TaskContext { owned: true, ..*old(self) }),
    {
        if !self.owned {
            self.owned = true;
            true
        } else {
            false
        }
    }
}

pub enum SchedulerTaskCallback {
    NormalRequestCallback(StorageCallback),
    LockKeyCallbacks(Vec<PessimisticLockKeyCallback>),
}

impl SchedulerTaskCallback {
    /// [port, SR] The reply interface: every reply to a client leaves through here. `rep` (ghost) is the reply the
    /// step recorded for the specification, if any (`ghost_store_reply`, which requires its record in the store's
    /// history); the result handed to the client must be what that reply says (`reply_says`). The body is the call.
    /// [TIO-1, A24] The send wrapper: the hand-over to the client (`execute`, trusted), then the reply crosses the send
    /// record with its reading (`rep`: the recorded reply, or `None` for one the spec does not observe).
    fn execute_recorded(self, pr: ProcessResult, Ghost(rep): Ghost<Option<crate::ports::tikv::surface::store::Reply>>,
        Tracked(outs): Tracked<&mut crate::protocol::ghost_log_io::IoRec<crate::ports::tikv::surface::store::Out>>)
        requires crate::ports::tikv::surface::store::reply_says(pr, rep),
        ensures
            // [TIO-4c] the record gained what crossed: this result, with its reading
            crate::protocol::ghost_log_io::sent_gains(old(outs)@, outs@,
                seq![crate::ports::tikv::surface::store::Out { handed: crate::ports::tikv::surface::store::Handed::Result { pr }, rep }]),
            crate::ports::tikv::surface::store::replied(old(outs)@, outs@, rep),
    {
        let ghost x = crate::ports::tikv::surface::store::Out { handed: crate::ports::tikv::surface::store::Handed::Result { pr }, rep }; // [TIO-4c] what crosses
        self.execute(pr);
        proof {
            outs.cross(seq![x]); // [TIO-1] the reply crossed
            crate::protocol::ghost_log_io::lemma_crossed_one(old(outs)@, outs@, x);
            crate::ports::tikv::surface::store::lemma_replied_cross(old(outs)@, x);
        }
    }

    /// [TIO-4, A24] The concurrent host's send wrapper: the reply crosses the send record in the atomic invariant
    /// (`ghost_store_hand_over`) with its reading, then the hand-over to the client (`execute`); a reply the spec
    /// observes brings the ticket of its record.
    fn execute_recorded_c(self, pr: ProcessResult, Ghost(rep): Ghost<Option<crate::ports::tikv::surface::store::Reply>>,
        Tracked(inv): Tracked<&super::sched_ghost::SchedInv>, Tracked(tk): Tracked<Option<vstd::resource::imap::GhostIPointsTo<nat, crate::ports::tikv::surface::store::Reply>>>)
        requires
            crate::ports::tikv::surface::store::reply_says(pr, rep),
            (rep is Some) == (tk is Some),
            tk is Some ==> tk->Some_0.id() == inv.constant().pend_id && tk->Some_0.value() == rep->Some_0,
    {
        let ghost x = crate::ports::tikv::surface::store::Out { handed: crate::ports::tikv::surface::store::Handed::Result { pr }, rep }; // [TIO-4c] what crosses
        // [TIO-6.2] the crossing first, then the hand-over ("record before hand-out"): the reply leaves after its
        // crossing's instant, which the run theorem's premise on requests reads
        let tracked cred = create_open_invariant_credit();
        proof { super::sched_ghost::ghost_store_hand_over(inv, x, tk, cred); } // [TIO-4]
        self.execute(pr);
    }

    #[verifier::external_body] // [port, T2-3b] verified in T2-3b (iii)
    fn execute(self, pr: ProcessResult) {
        match self {
            Self::NormalRequestCallback(cb) => cb.execute(pr),
            Self::LockKeyCallbacks(cbs) => match pr {
                ProcessResult::Failed { err }
                | ProcessResult::PessimisticLockRes { res: Err(err) } => {
                    let err = SharedError::from(err);
                    for cb in cbs {
                        (cb.0)(Err(err.clone()), false); // [port, T2-3b, T9-syntax] the newtype's field
                    }
                }
                ProcessResult::PessimisticLockRes { res: Ok(v) } => {
                    assert_eq!(v.0.len(), cbs.len());
                    for (res, cb) in v.0.into_iter().zip(cbs) {
                        (cb.0)(Ok(res), false) // [port, T2-3b, T9-syntax] the newtype's field
                    }
                }
                _ => unreachable!(),
            },
        }
    }

    #[verifier::external_body] // [port, T2-3b] verified in T2-3b (iii)
    fn unwrap_normal_request_callback(self) -> StorageCallback {
        match self {
            Self::NormalRequestCallback(cb) => cb,
            _ => panic!(""),
        }
    }
}
} // verus!

#[verifier::external] // [port, T2-3b] a std trait's impl, outside the verifier's view

impl From<StorageCallback> for SchedulerTaskCallback {
    fn from(cb: StorageCallback) -> Self {
        Self::NormalRequestCallback(cb)
    }
}
verus! { // [port, T2-3b] the scheduler's synchronous parts, in the verifier's view


#[verifier::reject_recursive_types(L)] // [port, T2-3b] the verifier's positivity check on the lock manager's type
// [port, T2-3b, T9-vis] `pub(crate)` on the struct and its fields: the specifications read them
pub(crate) struct TxnSchedulerInner<L: LockManager> {
    // slot_id -> { cid -> `TaskContext` } in the slot.
    // [port, T2-3b, T9-syntax] the slot mutexes made explicit as `&mut self` (as the latches' were in T-slice): the
    // scheduler's sync parts run as one atomic step each in the model (roadmap §5 T2-3); T2-4 puts the locks back
    pub(crate) task_slots: Vec<HashMap<u64, TaskContext>>,

    // cmd id generator
    // [port, T2-3b, T9-syntax] `AtomicU64` behind `&mut self`
    pub(crate) id_alloc: u64,

    // write concurrency control
    // [port, T2-3, T9-syntax] `Latches`' slot mutexes were made explicit as `&mut self` in T-slice (latch.rs); the
    // scheduler reaches them through `&mut self` too (T2-4 puts the mutexes back inside the slots)
    pub(crate) latches: Latches,

    pub(crate) sched_pending_write_threshold: usize,

    // all tasks are executed in this pool
    pub(crate) sched_worker_pool: SchedPool,

    // resource group manager for Tier-1 high-priority throttle on writes.
    pub(crate) resource_manager: Option<Arc<ResourceGroupManager>>,

    // used to control write flow
    // [port, T2-3b, T9-syntax] `AtomicUsize` behind `&mut self`
    pub(crate) running_write_bytes: usize,

    pub(crate) flow_controller: Arc<FlowController>,

    // used for apiv2
    pub(crate) causal_ts_provider: Option<Arc<CausalTsProviderImpl>>,

    pub(crate) control_mutex: Arc<crate::ports::tikv::shims::tokio::sync::Mutex<bool>>,

    pub(crate) lock_mgr: L,

    pub(crate) concurrency_manager: ConcurrencyManager,

    pub(crate) pipelined_pessimistic_lock: Arc<AtomicBool>,

    pub(crate) in_memory_pessimistic_lock: Arc<AtomicBool>,

    pub(crate) enable_async_apply_prewrite: bool,

    pub(crate) pessimistic_lock_wake_up_delay_duration_ms: Arc<AtomicU64>,

    pub(crate) resource_tag_factory: ResourceTagFactory,

    pub(crate) lock_wait_queues: LockWaitQueues<L>,

    pub(crate) quota_limiter: Arc<QuotaLimiter>,
    pub(crate) feature_gate: FeatureGate,

    pub(crate) txn_status_cache: Arc<TxnStatusCache>,

    pub(crate) memory_quota: Arc<MemoryQuota>,

    pub(crate) in_memory_peer_size_limit: Arc<AtomicU64>,
    pub(crate) in_memory_instance_size_limit: Arc<AtomicU64>,
}

/// [T2-3b] the slot of a cid, as the specifications read it
pub open spec fn id_index_spec(cid: u64) -> int { (cid as int) % 4096 }   // `TASKS_SLOTS_NUM`, as a literal the solver knows

#[inline]
fn id_index(cid: u64) -> (r: usize)
    ensures r == id_index_spec(cid), r < TASKS_SLOTS_NUM,
{
    proof { lemma_slots_num(); }
    cid as usize % TASKS_SLOTS_NUM
}

/// The slot count's value, for the proofs (the constant is opaque to the solver).
pub proof fn lemma_slots_num()
    ensures TASKS_SLOTS_NUM == 4096,
{
    assert(TASKS_SLOTS_NUM == 4096) by (compute);
}

/// [port, T2-3b, T9-call] the slot map taken out of the vector and put back (as `latch.rs`'s `take_slot` / `put_slot`): the
/// [T2-3c] A command's lock covers its keys (a commit's: `gen_lock`'s contract; the other kinds claim nothing yet).
/// [T2-4b] A context's view: what the fine-grained invariant (`sched_view.rs`) reads of it.
pub(crate) open spec fn ctx_view(c: TaskContext) -> CtxView {
    CtxView {
        lock: c.lock,
        toks_id: c.toks@.id(),
        toks: c.toks@@,
        task: c.task,
        owned: c.owned,
        cb_some: c.cb is Some,
        pr_none: c.pr is None,
        woken_empty: c.woken_up_resumable_lock_requests.0@.len() == 0,
        parked: c.parked@,
    }
}

pub open spec fn cmd_covers(cmd: Command, lock: Lock) -> bool {
    keys_covered(cmd_keys(cmd), lock.hashes())
}

/// [T2-3c] The commit a command is, if it is one.
pub(crate) open spec fn commit_of(cmd: Command) -> Option<Commit> {
    match cmd { Command::Commit(k) => Some(k), _ => None }
}

/// [T2-3c] The cover is a fact of the lock's hashes alone.
pub(crate) proof fn lemma_cmd_covers_same(cmd: Command, l1: Lock, l2: Lock)
    requires cmd_covers(cmd, l1), l1.hashes() == l2.hashes(),
    ensures cmd_covers(cmd, l2),
{
}

/// verifier's form of `&mut self.task_slots[idx]`
#[verifier::external_body]
fn take_map(v: &mut Vec<HashMap<u64, TaskContext>>, idx: usize) -> (r: HashMap<u64, TaskContext>)
    requires idx < old(v)@.len(),
    ensures
        r == old(v)@[idx as int], v@.len() == old(v)@.len(),
        forall|s: int| 0 <= s < v@.len() && s != idx ==> v@[s] == old(v)@[s],
{
    core::mem::take(&mut v[idx])
}

#[verifier::external_body]
fn put_map(v: &mut Vec<HashMap<u64, TaskContext>>, idx: usize, m: HashMap<u64, TaskContext>)
    requires idx < old(v)@.len(),
    ensures v@ == old(v)@.update(idx as int, m),
{
    v[idx] = m;
}

impl<L: LockManager> TxnSchedulerInner<L> {
    /// [T2-3b] A slotted command and its context.
    pub(crate) open spec fn slotted(&self, cid: u64) -> bool {
        self.task_slots@[id_index_spec(cid)]@.contains_key(cid)
    }
    pub(crate) open spec fn ctx_of(&self, cid: u64) -> TaskContext {
        self.task_slots@[id_index_spec(cid)]@[cid]
    }

    /// [T2-3b] A context's state between the scheduler's steps (roadmap §3.5): its lock is well formed; it holds the
    /// tokens of the hashes it owns; it is ready to (re-)acquire or parked; the pessimistic wake-up list is empty
    /// (the gate); its callback is in place until the host's deadline event or the executor takes it (`owned`).
    pub(crate) open spec fn ctx_ok(&self, cid: u64, c: TaskContext) -> bool {
        &&& c.lock.wf()
        &&& self.latches.holds(c.toks@, c.lock)
        &&& (self.latches.lock_ready(c.lock, cid) || self.latches.lock_waiting(c.lock, cid))
        &&& c.woken_up_resumable_lock_requests.0@.len() == 0
        &&& (!c.owned ==> c.cb is Some)
        // a context whose task was taken (it is in the pool or executing) holds all its latches
        &&& (c.task is None ==> c.lock.owned_count == c.lock.hashes().len())
        // a present task is the context's own command, and the lock covers its keys
        &&& (c.task is Some ==> c.task.unwrap().spec_cid() == cid && c.task.unwrap().has_cmd() && cmd_covers(c.task.unwrap().spec_cmd(), c.lock))
        // [T2-3c] no reply is parked in the context (the pipelined paths that set one are outside the gate)
        &&& c.pr is None
    }

    /// [T2-3b] The slots and the pool as the invariant reads them, less the queue clause (which `sched_inv_except`
    /// weakens for a command being finished).
    pub(crate) open spec fn slots_ok(&self) -> bool {
        &&& self.latches.wf()
        &&& self.task_slots@.len() == TASKS_SLOTS_NUM
        &&& forall|s: int| 0 <= s < TASKS_SLOTS_NUM ==> (#[trigger] self.task_slots@[s]@).dom().finite()
        &&& forall|s: int, cid: u64| 0 <= s < TASKS_SLOTS_NUM && #[trigger] self.task_slots@[s]@.contains_key(cid) ==>
            s == id_index_spec(cid) && self.ctx_ok(cid, self.task_slots@[s]@[cid]) && cid <= self.id_alloc
        &&& forall|i: int| 0 <= i < self.sched_worker_pool.ready@.len() ==> {
            let cid = (#[trigger] self.sched_worker_pool.ready@[i]).spec_cid();
            &&& self.slotted(cid)
            &&& self.ctx_of(cid).task is None
            &&& self.ctx_of(cid).lock.owned_count == self.ctx_of(cid).lock.hashes().len()
            &&& self.sched_worker_pool.ready@[i].has_cmd()
            &&& cmd_covers(self.sched_worker_pool.ready@[i].spec_cmd(), self.ctx_of(cid).lock)
        }
        &&& forall|i: int, i2: int| 0 <= i < self.sched_worker_pool.ready@.len() && 0 <= i2 < self.sched_worker_pool.ready@.len() && i != i2 ==>
            (#[trigger] self.sched_worker_pool.ready@[i]).spec_cid() != (#[trigger] self.sched_worker_pool.ready@[i2]).spec_cid()
    }

    /// [T2-3b] The invariant with one command's queue entries admitted besides the slotted commands': `gcid`'s, on
    /// `glock`'s hashes (a command between its dequeue and the release of its latches, while the scheduler goes on:
    /// the next command it chains is scheduled under this form).
    pub(crate) open spec fn inv_mod(&self, gcid: u64, glock: Lock) -> bool {
        &&& self.slots_ok()
        &&& forall|h: u64, c: u64| #[trigger] self.latches.queued(h, c) ==>
            (self.slotted(c) && self.ctx_of(c).lock.hashes().contains(h)) || (c == gcid && glock.hashes().contains(h))
    }

    /// [T2-3b] The invariant between a command's dequeue and the release of its latches: `cid` is queued (on its owned
    /// hashes) but no longer slotted.
    pub(crate) open spec fn sched_inv_except(&self, cid: u64, lock: Lock) -> bool {
        &&& self.inv_mod(cid, lock)
        &&& !self.slotted(cid)
    }

    pub(crate) proof fn lemma_inv_mod_of_inv(self, gcid: u64, glock: Lock)
        requires self.sched_inv(),
        ensures self.inv_mod(gcid, glock),
    {
    }

    /// [T2-3b] The admitted entries are a slotted command's, on its own lock's hashes: the invariant proper.
    pub(crate) proof fn lemma_inv_of_mod_slotted(self, gcid: u64)
        requires self.inv_mod(gcid, self.ctx_of(gcid).lock), self.slotted(gcid),
        ensures self.sched_inv(),
    {
    }

    /// [T2-3b] A context ready to re-acquire: slotted, with hashes left, and at the front of its pending hash (woken).
    pub(crate) open spec fn ready_ctx(&self, c: u64) -> bool {
        &&& self.slotted(c)
        &&& self.ctx_of(c).lock.owned_count < self.ctx_of(c).lock.hashes().len()
        &&& self.latches.owner(self.ctx_of(c).lock.hashes()[self.ctx_of(c).lock.owned_count as int]) == Some(c)
    }

    /// [T2-3b] A step of command `cid` leaves every other ready context as it was, still ready (what the wake-up loop of
    /// a release relies on).
    pub(crate) open spec fn others_ready_kept(s0: Self, s1: Self, cid: u64) -> bool {
        forall|c: u64| c != cid && #[trigger] s0.ready_ctx(c) ==> s1.ready_ctx(c) && s1.ctx_of(c) == s0.ctx_of(c)
    }

    /// [T2-3b] No context was added (what the wake-up loop of a release relies on to keep `cid` gone).
    pub(crate) open spec fn no_new_ctx(s0: Self, s1: Self) -> bool {
        forall|c: u64| #[trigger] s1.slotted(c) ==> s0.slotted(c)
    }

    /// [T2-3b] The pool only grew (the tasks it held are a prefix).
    pub(crate) open spec fn pool_grew(s0: Self, s1: Self) -> bool {
        &&& s1.sched_worker_pool.ready@.len() >= s0.sched_worker_pool.ready@.len()
        &&& s1.sched_worker_pool.ready@.take(s0.sched_worker_pool.ready@.len() as int) == s0.sched_worker_pool.ready@
    }

    pub(crate) proof fn lemma_pool_grew_trans(a: Self, b: Self, c: Self)
        requires Self::pool_grew(a, b), Self::pool_grew(b, c),
        ensures Self::pool_grew(a, c),
    {
        let la = a.sched_worker_pool.ready@.len() as int;
        let lb = b.sched_worker_pool.ready@.len() as int;
        assert forall|i: int| 0 <= i < la implies c.sched_worker_pool.ready@[i] == a.sched_worker_pool.ready@[i] by {
            assert(c.sched_worker_pool.ready@.take(lb)[i] == b.sched_worker_pool.ready@[i]);
            assert(b.sched_worker_pool.ready@.take(la)[i] == a.sched_worker_pool.ready@[i]);
        }
        assert(c.sched_worker_pool.ready@.take(la) =~= a.sched_worker_pool.ready@);
    }

    /// [T2-3b] A task enqueued on the pool: its command is slotted, its task taken, its latches all held, and it was
    /// not in the pool.
    pub(crate) proof fn lemma_enqueue_inv_mod(self, s1: Self, task: Task, gcid: u64, glock: Lock)
        requires
            self.inv_mod(gcid, glock),
            s1 == (TxnSchedulerInner { sched_worker_pool: s1.sched_worker_pool, ..self }),
            s1.sched_worker_pool.ready@ == self.sched_worker_pool.ready@.push(task),
            self.slotted(task.spec_cid()), self.ctx_of(task.spec_cid()).task is None,
            self.ctx_of(task.spec_cid()).lock.owned_count == self.ctx_of(task.spec_cid()).lock.hashes().len(),
            forall|i: int| 0 <= i < self.sched_worker_pool.ready@.len() ==> (#[trigger] self.sched_worker_pool.ready@[i]).spec_cid() != task.spec_cid(),
            task.has_cmd(), cmd_covers(task.spec_cmd(), self.ctx_of(task.spec_cid()).lock),
        ensures s1.inv_mod(gcid, glock), Self::pool_grew(self, s1),
    {
        let p = s1.sched_worker_pool.ready@;
        let n = self.sched_worker_pool.ready@.len() as int;
        assert forall|i: int| 0 <= i < p.len() implies {
            let c = (#[trigger] p[i]).spec_cid();
            &&& s1.slotted(c)
            &&& s1.ctx_of(c).task is None
            &&& s1.ctx_of(c).lock.owned_count == s1.ctx_of(c).lock.hashes().len()
            &&& p[i].has_cmd()
            &&& cmd_covers(p[i].spec_cmd(), s1.ctx_of(c).lock)
        } by {
            if i < n { assert(p[i] == self.sched_worker_pool.ready@[i]); } else { assert(p[i] == task); }
        }
        assert forall|i: int, i2: int| 0 <= i < p.len() && 0 <= i2 < p.len() && i != i2 implies
            (#[trigger] p[i]).spec_cid() != (#[trigger] p[i2]).spec_cid() by {
            if i < n && i2 < n {
                assert(p[i] == self.sched_worker_pool.ready@[i] && p[i2] == self.sched_worker_pool.ready@[i2]);
            } else if i < n { assert(p[i] == self.sched_worker_pool.ready@[i] && p[i2] == task); }
            else { assert(p[i2] == self.sched_worker_pool.ready@[i2] && p[i] == task); }
        }
        assert(p.take(n) =~= self.sched_worker_pool.ready@);
    }

    /// [T2-3c] A task of `c` is in the pool (the pool's cids are distinct: one at most).
    pub(crate) open spec fn pooled(&self, c: u64) -> bool {
        exists|i: int| 0 <= i < self.sched_worker_pool.ready@.len() && (#[trigger] self.sched_worker_pool.ready@[i]).spec_cid() == c
    }
    pub(crate) open spec fn pool_task(&self, c: u64) -> Task {
        let i = choose|i: int| 0 <= i < self.sched_worker_pool.ready@.len() && (#[trigger] self.sched_worker_pool.ready@[i]).spec_cid() == c;
        self.sched_worker_pool.ready@[i]
    }
    /// [T2-3c] The command of a live cid as the scheduler holds it: in its context's task (queued or parked), or in
    /// the pool's task (ready to run); none for a cid whose task the host took (executing) or that is gone.
    pub(crate) open spec fn cmd_of(&self, c: u64) -> Option<Command> {
        if self.slotted(c) && self.ctx_of(c).task is Some { Some(self.ctx_of(c).task.unwrap().spec_cmd()) }
        else if self.pooled(c) { Some(self.pool_task(c).spec_cmd()) }
        else { None }
    }
    /// [T2-3c] A step changes no live command and introduces none: a cid's command afterwards is the one before.
    pub(crate) open spec fn cmds_kept(s0: Self, s1: Self) -> bool {
        forall|c: u64| (#[trigger] s1.cmd_of(c)) is Some ==> s0.cmd_of(c) == s1.cmd_of(c)
    }
    /// [T2-3c] The same but for `cid` (a command scheduled anew).
    pub(crate) open spec fn cmds_kept_but(s0: Self, s1: Self, cid: u64) -> bool {
        forall|c: u64| c != cid && (#[trigger] s1.cmd_of(c)) is Some ==> s0.cmd_of(c) == s1.cmd_of(c)
    }
    /// [T2-3c] A step of `cid` leaves every other executing context (its task taken) slotted and as it was (the
    /// host's in-flight facts rest on its lock, its tokens, its ownership).
    pub(crate) open spec fn exec_kept(s0: Self, s1: Self, cid: u64) -> bool {
        forall|c: u64| c != cid && #[trigger] s0.slotted(c) && s0.ctx_of(c).task is None ==>
            s1.slotted(c) && s1.ctx_of(c) == s0.ctx_of(c)
    }

    pub(crate) proof fn lemma_pool_task(self, c: u64, i: int)
        requires self.slots_ok(), 0 <= i < self.sched_worker_pool.ready@.len(), self.sched_worker_pool.ready@[i].spec_cid() == c,
        ensures self.pooled(c), self.pool_task(c) == self.sched_worker_pool.ready@[i],
    {
        let j = choose|j: int| 0 <= j < self.sched_worker_pool.ready@.len() && (#[trigger] self.sched_worker_pool.ready@[j]).spec_cid() == c;
        if j != i { assert(self.sched_worker_pool.ready@[j].spec_cid() != self.sched_worker_pool.ready@[i].spec_cid()); }
    }

    /// [T2-3c] The frame of a step of `cid`: the other contexts as they were (none added or removed), the pool as it
    /// was plus tasks of `cid`: the other live commands are kept and the other executing contexts untouched.
    pub(crate) proof fn lemma_kept_frame(s0: Self, s1: Self, cid: u64)
        requires
            s0.slots_ok(), s1.task_slots@.len() == TASKS_SLOTS_NUM,
            forall|s: int| 0 <= s < TASKS_SLOTS_NUM && s != id_index_spec(cid) ==> s1.task_slots@[s] == s0.task_slots@[s],
            forall|c2: u64| c2 != cid ==> (#[trigger] s1.task_slots@[id_index_spec(cid)]@.contains_key(c2)) == s0.task_slots@[id_index_spec(cid)]@.contains_key(c2),
            forall|c2: u64| c2 != cid && #[trigger] s1.task_slots@[id_index_spec(cid)]@.contains_key(c2) ==>
                s1.task_slots@[id_index_spec(cid)]@[c2] == s0.task_slots@[id_index_spec(cid)]@[c2],
            Self::pool_grew(s0, s1),
            forall|i: int| s0.sched_worker_pool.ready@.len() <= i < s1.sched_worker_pool.ready@.len() ==> (#[trigger] s1.sched_worker_pool.ready@[i]).spec_cid() == cid,
            forall|i: int, i2: int| 0 <= i < s1.sched_worker_pool.ready@.len() && 0 <= i2 < s1.sched_worker_pool.ready@.len() && i != i2 ==>
                (#[trigger] s1.sched_worker_pool.ready@[i]).spec_cid() != (#[trigger] s1.sched_worker_pool.ready@[i2]).spec_cid(),
        ensures Self::cmds_kept_but(s0, s1, cid), Self::exec_kept(s0, s1, cid),
    {
        lemma_slots_num();
        let idx = id_index_spec(cid);
        let n0 = s0.sched_worker_pool.ready@.len() as int;
        assert forall|c: u64| c != cid implies s1.slotted(c) == s0.slotted(c) && (s1.slotted(c) ==> s1.ctx_of(c) == s0.ctx_of(c)) by {
            if id_index_spec(c) != idx { assert(s1.task_slots@[id_index_spec(c)] == s0.task_slots@[id_index_spec(c)]); }
        }
        assert forall|c: u64| c != cid && (#[trigger] s1.cmd_of(c)) is Some implies s0.cmd_of(c) == s1.cmd_of(c) by {
            if !(s1.slotted(c) && s1.ctx_of(c).task is Some) {
                let i = choose|i: int| 0 <= i < s1.sched_worker_pool.ready@.len() && (#[trigger] s1.sched_worker_pool.ready@[i]).spec_cid() == c;
                assert(i < n0);
                assert(s1.sched_worker_pool.ready@.take(n0)[i] == s0.sched_worker_pool.ready@[i]);
                s0.lemma_pool_task(c, i);
                // the chosen index of `s1` is `i` too (distinct cids)
                let j = choose|j: int| 0 <= j < s1.sched_worker_pool.ready@.len() && (#[trigger] s1.sched_worker_pool.ready@[j]).spec_cid() == c;
                if j != i { assert(s1.sched_worker_pool.ready@[j].spec_cid() != s1.sched_worker_pool.ready@[i].spec_cid()); }
                assert(s1.pool_task(c) == s1.sched_worker_pool.ready@[i]);
            }
        }
    }

    pub(crate) proof fn lemma_cmds_kept_trans(a: Self, b: Self, c: Self)
        requires Self::cmds_kept(a, b), Self::cmds_kept(b, c),
        ensures Self::cmds_kept(a, c),
    {
    }

    pub(crate) proof fn lemma_exec_kept_trans(a: Self, b: Self, c: Self, cid: u64)
        requires Self::exec_kept(a, b, cid), Self::exec_kept(b, c, cid),
        ensures Self::exec_kept(a, c, cid),
    {
    }

    /// [T2-3c] A step of a command that is not executing (`w`, its task present) leaves every executing context alone.
    pub(crate) proof fn lemma_exec_kept_nonexec(s0: Self, s1: Self, w: u64, cid: u64)
        requires Self::exec_kept(s0, s1, w), s0.slotted(w) ==> s0.ctx_of(w).task is Some,
        ensures Self::exec_kept(s0, s1, cid),
    {
    }

    /// [T2-3b] The admitted entries are a command's that is queued nowhere: the invariant proper.
    pub(crate) proof fn lemma_inv_of_mod_unqueued(self, gcid: u64, glock: Lock)
        requires self.inv_mod(gcid, glock), forall|h: u64| !self.latches.queued(h, gcid),
        ensures self.sched_inv(),
    {
    }

    /// [T2-3b] The number of slotted contexts: the measure of the release / wake-up / finish recursion.
    pub(crate) open spec fn ctx_count_upto(slots: Seq<HashMap<u64, TaskContext>>, n: int) -> nat
        decreases n,
    {
        if n <= 0 { 0 } else { Self::ctx_count_upto(slots, n - 1) + slots[n - 1]@.dom().len() }
    }
    pub(crate) open spec fn ctx_count(&self) -> nat { Self::ctx_count_upto(self.task_slots@, TASKS_SLOTS_NUM as int) }

    pub(crate) proof fn lemma_count_empty(a: Seq<HashMap<u64, TaskContext>>, n: int)
        requires forall|s: int| 0 <= s < n ==> (#[trigger] a[s]@) == Map::<u64, TaskContext>::empty(),
        ensures Self::ctx_count_upto(a, n) == 0,
        decreases n,
    {
        if n > 0 { Self::lemma_count_empty(a, n - 1); }
    }

    pub(crate) proof fn lemma_count_same(a: Seq<HashMap<u64, TaskContext>>, b: Seq<HashMap<u64, TaskContext>>, n: int)
        requires forall|s: int| 0 <= s < n ==> (#[trigger] a[s]@).dom() == b[s]@.dom(),
        ensures Self::ctx_count_upto(a, n) == Self::ctx_count_upto(b, n),
        decreases n,
    {
        if n > 0 { Self::lemma_count_same(a, b, n - 1); }
    }

    pub(crate) proof fn lemma_count_remove(a: Seq<HashMap<u64, TaskContext>>, b: Seq<HashMap<u64, TaskContext>>, n: int, idx: int, cid: u64)
        requires
            0 <= idx < n, a[idx]@.dom().finite(), a[idx]@.contains_key(cid), b[idx]@ == a[idx]@.remove(cid),
            forall|s: int| 0 <= s < n && s != idx ==> (#[trigger] a[s]@).dom() == b[s]@.dom(),
        ensures Self::ctx_count_upto(b, n) + 1 == Self::ctx_count_upto(a, n),
        decreases n,
    {
        if n - 1 == idx {
            Self::lemma_count_same(a, b, n - 1);
            assert(b[idx]@.dom() =~= a[idx]@.dom().remove(cid));
            vstd::set::lemma_set_remove_len(a[idx]@.dom(), cid);
        } else {
            Self::lemma_count_remove(a, b, n - 1, idx, cid);
        }
    }

    /// [T2-3b] The scheduler's invariant: the latches are well formed; every slotted context sits in its cid's slot,
    /// is `ctx_ok`, and its cid was generated; every queued cid is slotted (a wake-up finds its context); every task
    /// the pool holds is slotted, taken out of its context, and holds all its latches.
    pub(crate) open spec fn sched_inv(&self) -> bool {
        &&& self.slots_ok()
        &&& forall|h: u64, c: u64| #[trigger] self.latches.queued(h, c) ==> self.slotted(c) && self.ctx_of(c).lock.hashes().contains(h)
    }

    /// [T2-3b] A command queued on a hash it is not at the front of: the hash is its pending one (its owned prefix is
    /// fronted by it; beyond the pending hash it is queued nowhere).
    pub(crate) proof fn lemma_queued_is_pending(self, c: u64, h: u64)
        requires
            self.slots_ok(), self.slotted(c), self.ctx_of(c).lock.hashes().contains(h),
            self.latches.queued(h, c), self.latches.owner(h) != Some(c),
        ensures
            self.ctx_of(c).lock.owned_count < self.ctx_of(c).lock.hashes().len(),
            h == self.ctx_of(c).lock.hashes()[self.ctx_of(c).lock.owned_count as int],
    {
        lemma_slots_num();
        let ctx = self.ctx_of(c);
        assert(self.ctx_ok(c, ctx));
        let j = choose|j: int| 0 <= j < ctx.lock.hashes().len() && ctx.lock.hashes()[j] == h;
        if j < ctx.lock.owned_count {
            assert(self.latches.owner(ctx.lock.hashes()[j]) == Some(c));
        } else if j > ctx.lock.owned_count {
            assert(!self.latches.queued(ctx.lock.hashes()[j], c));
        }
    }

    /// [T2-3b] One context's step on the latches (an acquire, or the pending hash collected): the invariant holds again.
    /// `self` is the state before; `s1` after. Only `cid`'s context changed; a hash's front is as before unless `cid`
    /// came to own a free hash; `cid` alone was queued anew; the collected hashes grew by `cid`'s owned ones.
    pub(crate) proof fn lemma_inv_after_ctx(self, s1: Self, cid: u64)
        requires
            self.sched_inv(), self.slotted(cid),
            s1.task_slots@.len() == TASKS_SLOTS_NUM, s1.id_alloc == self.id_alloc, s1.sched_worker_pool == self.sched_worker_pool,
            forall|s: int| 0 <= s < TASKS_SLOTS_NUM && s != id_index_spec(cid) ==> s1.task_slots@[s] == self.task_slots@[s],
            s1.task_slots@[id_index_spec(cid)]@.dom() == self.task_slots@[id_index_spec(cid)]@.dom(),
            forall|c2: u64| c2 != cid && #[trigger] s1.task_slots@[id_index_spec(cid)]@.contains_key(c2) ==>
                s1.task_slots@[id_index_spec(cid)]@[c2] == self.task_slots@[id_index_spec(cid)]@[c2],
            s1.latches.wf(), s1.latches.tok_id == self.latches.tok_id,
            forall|h: u64| #[trigger] s1.latches.owner(h) == self.latches.owner(h)
                || (self.latches.owner(h) is None && s1.latches.owner(h) == Some(cid)),
            forall|h: u64, c: u64| #[trigger] s1.latches.queued(h, c) == self.latches.queued(h, c)
                || (c == cid && s1.ctx_of(cid).lock.hashes().contains(h)),
            forall|h: u64| #[trigger] s1.latches.collected(h) == (self.latches.collected(h) || hash_set(s1.ctx_of(cid).lock.owned()).contains(h)),
            s1.ctx_ok(cid, s1.ctx_of(cid)),
            self.ctx_of(cid).task is Some,
            s1.ctx_of(cid).lock.required_hashes == self.ctx_of(cid).lock.required_hashes,
        ensures s1.sched_inv(),
    {
        lemma_slots_num();
        let idx = id_index_spec(cid);
        let glock = s1.ctx_of(cid).lock;
        self.lemma_inv_mod_of_inv(cid, glock);
        // `cid` is not in the pool: its task is present, a pooled task's context has none
        assert forall|i: int| 0 <= i < self.sched_worker_pool.ready@.len() implies (#[trigger] self.sched_worker_pool.ready@[i]).spec_cid() != cid by {
            assert(self.ctx_of(self.sched_worker_pool.ready@[i].spec_cid()).task is None);
        }
        assert(s1.task_slots@[idx]@.dom() =~= self.task_slots@[idx]@.dom().insert(cid));
        self.lemma_inv_mod_after_ctx(s1, cid, cid, glock);
        s1.lemma_inv_of_mod_slotted(cid);
    }

    /// [T2-3b] The invariant across a change of one command's context (`cid`, slotted before or inserted now), under
    /// the admitted entries of `gcid`. `self` is the state before; `s1` after. Only `cid`'s context changed; a hash's
    /// front is as before unless `cid` came to own a free hash; `cid` alone was queued anew, on its lock's hashes; the
    /// collected hashes grew by `cid`'s owned ones; `cid` is not in the pool.
    pub(crate) proof fn lemma_inv_mod_after_ctx(self, s1: Self, cid: u64, gcid: u64, glock: Lock)
        requires
            self.inv_mod(gcid, glock), cid <= self.id_alloc,
            s1.task_slots@.len() == TASKS_SLOTS_NUM, s1.id_alloc == self.id_alloc, s1.sched_worker_pool == self.sched_worker_pool,
            forall|s: int| 0 <= s < TASKS_SLOTS_NUM && s != id_index_spec(cid) ==> s1.task_slots@[s] == self.task_slots@[s],
            s1.task_slots@[id_index_spec(cid)]@.dom() == self.task_slots@[id_index_spec(cid)]@.dom().insert(cid),
            forall|c2: u64| c2 != cid && #[trigger] s1.task_slots@[id_index_spec(cid)]@.contains_key(c2) ==>
                s1.task_slots@[id_index_spec(cid)]@[c2] == self.task_slots@[id_index_spec(cid)]@[c2],
            s1.latches.wf(), s1.latches.tok_id == self.latches.tok_id,
            forall|h: u64| #[trigger] s1.latches.owner(h) == self.latches.owner(h)
                || (self.latches.owner(h) is None && s1.latches.owner(h) == Some(cid)),
            forall|h: u64, c: u64| #[trigger] s1.latches.queued(h, c) == self.latches.queued(h, c)
                || (c == cid && s1.ctx_of(cid).lock.hashes().contains(h)),
            forall|h: u64| #[trigger] s1.latches.collected(h) == (self.latches.collected(h) || hash_set(s1.ctx_of(cid).lock.owned()).contains(h)),
            s1.ctx_ok(cid, s1.ctx_of(cid)),
            forall|i: int| 0 <= i < self.sched_worker_pool.ready@.len() ==> (#[trigger] self.sched_worker_pool.ready@[i]).spec_cid() != cid,
            self.slotted(cid) ==> s1.ctx_of(cid).lock.required_hashes == self.ctx_of(cid).lock.required_hashes,
        ensures s1.inv_mod(gcid, glock), s1.slotted(cid),
    {
        lemma_slots_num();
        let idx = id_index_spec(cid);
        let c1 = s1.ctx_of(cid);
        // `cid`'s owned hashes are fronted by `cid` in `s1` (its lock is ready or waiting: the owned prefix is owned)
        assert forall|h: u64| #[trigger] hash_set(c1.lock.owned()).contains(h) implies s1.latches.owner(h) == Some(cid) by {
            let j = choose|j: int| 0 <= j < c1.lock.owned().len() && c1.lock.owned()[j] == h;
            assert(c1.lock.hashes()[j] == h);
        }
        assert forall|s: int, cid2: u64| 0 <= s < TASKS_SLOTS_NUM && #[trigger] s1.task_slots@[s]@.contains_key(cid2) implies
            s == id_index_spec(cid2) && s1.ctx_ok(cid2, s1.task_slots@[s]@[cid2]) && cid2 <= s1.id_alloc by {
            if s == idx {
                if cid2 != cid { assert(self.task_slots@[s]@.contains_key(cid2)); }
            } else {
                assert(s1.task_slots@[s] == self.task_slots@[s]);
                assert(self.task_slots@[s]@.contains_key(cid2));
            }
            if cid2 != cid {
                assert(s == id_index_spec(cid2) && cid2 <= self.id_alloc);
                let c = self.task_slots@[s]@[cid2];
                assert(s1.task_slots@[s]@[cid2] == c);
                assert(self.ctx_ok(cid2, c));
                // the owned prefix stays fronted by `cid2` and collected
                assert forall|j: int| 0 <= j < c.lock.owned_count implies
                    s1.latches.owner(#[trigger] c.lock.hashes()[j]) == Some(cid2) && s1.latches.collected(c.lock.hashes()[j]) by {
                    assert(self.latches.owner(c.lock.hashes()[j]) == Some(cid2));
                    assert(self.latches.collected(c.lock.hashes()[j]));
                }
                assert forall|j: int| c.lock.owned_count < j < c.lock.hashes().len() implies !s1.latches.queued(#[trigger] c.lock.hashes()[j], cid2) by {
                    assert(!self.latches.queued(c.lock.hashes()[j], cid2));
                }
                if c.lock.owned_count < c.lock.hashes().len() {
                    let hp = c.lock.hashes()[c.lock.owned_count as int];
                    if self.latches.lock_ready(c.lock, cid2) {
                        if !self.latches.queued(hp, cid2) {
                            assert(!s1.latches.queued(hp, cid2));
                        } else {
                            assert(self.latches.owner(hp) == Some(cid2) && !self.latches.collected(hp));
                            assert(s1.latches.owner(hp) == Some(cid2));
                            // `hp` is not one of `cid`'s owned hashes: those are fronted by `cid`
                            assert(!hash_set(c1.lock.owned()).contains(hp));
                            assert(!s1.latches.collected(hp));
                        }
                        assert(s1.latches.lock_ready(c.lock, cid2));
                    } else {
                        assert(self.latches.lock_waiting(c.lock, cid2));
                        assert(s1.latches.queued(hp, cid2));
                        assert(s1.latches.owner(hp) != Some(cid2));
                        assert(s1.latches.lock_waiting(c.lock, cid2));
                    }
                } else {
                    assert(s1.latches.lock_ready(c.lock, cid2));
                }
                assert(s1.ctx_ok(cid2, c));
            }
        }
        assert forall|h: u64, c: u64| #[trigger] s1.latches.queued(h, c) implies
            (s1.slotted(c) && s1.ctx_of(c).lock.hashes().contains(h)) || (c == gcid && glock.hashes().contains(h)) by {
            if c == cid {
                assert(s1.slotted(cid));
                if self.latches.queued(h, c) && self.slotted(cid) && self.ctx_of(cid).lock.hashes().contains(h) {
                    assert(s1.ctx_of(cid).lock.hashes().contains(h));
                }
            } else {
                assert(self.latches.queued(h, c));
                if self.slotted(c) && self.ctx_of(c).lock.hashes().contains(h) {
                    if id_index_spec(c) != idx { assert(s1.task_slots@[id_index_spec(c)] == self.task_slots@[id_index_spec(c)]); }
                    else { assert(s1.task_slots@[idx]@.contains_key(c)); }
                    assert(s1.ctx_of(c) == self.ctx_of(c));
                }
            }
        }
        assert forall|i: int| 0 <= i < s1.sched_worker_pool.ready@.len() implies {
            let cid2 = (#[trigger] s1.sched_worker_pool.ready@[i]).spec_cid();
            &&& s1.slotted(cid2)
            &&& s1.ctx_of(cid2).task is None
            &&& s1.ctx_of(cid2).lock.owned_count == s1.ctx_of(cid2).lock.hashes().len()
            &&& s1.sched_worker_pool.ready@[i].has_cmd()
            &&& cmd_covers(s1.sched_worker_pool.ready@[i].spec_cmd(), s1.ctx_of(cid2).lock)
        } by {
            let cid2 = s1.sched_worker_pool.ready@[i].spec_cid();
            assert(self.slotted(cid2) && self.ctx_of(cid2).task is None);
            if id_index_spec(cid2) != idx { assert(s1.task_slots@[id_index_spec(cid2)] == self.task_slots@[id_index_spec(cid2)]); }
            else { assert(s1.task_slots@[idx]@.contains_key(cid2)); }
            assert(s1.ctx_of(cid2) == self.ctx_of(cid2));
        }
        assert forall|s: int| 0 <= s < TASKS_SLOTS_NUM implies (#[trigger] s1.task_slots@[s]@).dom().finite() by {
            if s != idx { assert(s1.task_slots@[s] == self.task_slots@[s]); }
        }
    }

    /// [T2-3b] A command dequeued: the slots and pool stay as the invariant reads them, with `cid` gone; its queue entries
    /// remain until its latches are released (`sched_inv_except`); the context count fell by one.
    pub(crate) proof fn lemma_dequeue_inv(self, s1: Self, cid: u64)
        requires
            self.sched_inv(), self.slotted(cid),
            forall|i: int| 0 <= i < self.sched_worker_pool.ready@.len() ==> (#[trigger] self.sched_worker_pool.ready@[i]).spec_cid() != cid,
            s1.task_slots@.len() == TASKS_SLOTS_NUM,
            s1.task_slots@[id_index_spec(cid)]@ == self.task_slots@[id_index_spec(cid)]@.remove(cid),
            forall|s: int| 0 <= s < TASKS_SLOTS_NUM && s != id_index_spec(cid) ==> s1.task_slots@[s] == self.task_slots@[s],
            s1.latches == self.latches, s1.id_alloc == self.id_alloc, s1.sched_worker_pool == self.sched_worker_pool,
        ensures s1.sched_inv_except(cid, self.ctx_of(cid).lock), s1.ctx_count() + 1 == self.ctx_count(),
    {
        lemma_slots_num();
        let idx = id_index_spec(cid);
        assert forall|s: int, c: u64| 0 <= s < TASKS_SLOTS_NUM && #[trigger] s1.task_slots@[s]@.contains_key(c) implies
            s == id_index_spec(c) && s1.ctx_ok(c, s1.task_slots@[s]@[c]) && c <= s1.id_alloc by {
            if s != idx { assert(s1.task_slots@[s] == self.task_slots@[s]); }
            assert(self.task_slots@[s]@.contains_key(c));
            assert(s1.task_slots@[s]@[c] == self.task_slots@[s]@[c]);
            assert(self.ctx_ok(c, self.task_slots@[s]@[c]));
        }
        assert forall|s: int| 0 <= s < TASKS_SLOTS_NUM implies (#[trigger] s1.task_slots@[s]@).dom().finite() by {
            if s != idx { assert(s1.task_slots@[s] == self.task_slots@[s]); }
            else { assert(s1.task_slots@[s]@.dom() =~= self.task_slots@[s]@.dom().remove(cid)); }
        }
        assert forall|i: int| 0 <= i < s1.sched_worker_pool.ready@.len() implies {
            let c = (#[trigger] s1.sched_worker_pool.ready@[i]).spec_cid();
            &&& s1.slotted(c)
            &&& s1.ctx_of(c).task is None
            &&& s1.ctx_of(c).lock.owned_count == s1.ctx_of(c).lock.hashes().len()
        } by {
            let c = s1.sched_worker_pool.ready@[i].spec_cid();
            assert(self.slotted(c) && c != cid);
            if id_index_spec(c) != idx { assert(s1.task_slots@[id_index_spec(c)] == self.task_slots@[id_index_spec(c)]); }
            assert(s1.ctx_of(c) == self.ctx_of(c));
        }
        assert forall|h: u64, c: u64| #[trigger] s1.latches.queued(h, c) implies
            (s1.slotted(c) && s1.ctx_of(c).lock.hashes().contains(h)) || (c == cid && self.ctx_of(cid).lock.hashes().contains(h)) by {
            assert(self.slotted(c) && self.ctx_of(c).lock.hashes().contains(h));
            if c != cid {
                if id_index_spec(c) != idx { assert(s1.task_slots@[id_index_spec(c)] == self.task_slots@[id_index_spec(c)]); }
                assert(s1.ctx_of(c) == self.ctx_of(c));
            }
        }
        assert forall|s: int| 0 <= s < TASKS_SLOTS_NUM && s != idx implies (#[trigger] self.task_slots@[s]@).dom() == s1.task_slots@[s]@.dom() by {
            assert(s1.task_slots@[s] == self.task_slots@[s]);
        }
        Self::lemma_count_remove(self.task_slots@, s1.task_slots@, TASKS_SLOTS_NUM as int, idx, cid);
    }

    /// [T2-3b] After a dequeued command's latches are released (`Latches::release`, no latch kept): the invariant holds
    /// again, the woken commands are ready and pairwise distinct, and the command is queued nowhere.
    pub(crate) proof fn lemma_released(self, lat1: Latches, lock: Lock, cid: u64, wl: Seq<u64>)
        requires
            self.sched_inv_except(cid, lock), lock.wf(),
            forall|j: int| 0 <= j < lock.owned_count ==> self.latches.owner(#[trigger] lock.hashes()[j]) == Some(cid),
            forall|j: int| lock.owned_count <= j < lock.hashes().len() ==> !self.latches.queued(#[trigger] lock.hashes()[j], cid),
            lat1.wf(), lat1.size == self.latches.size, lat1.tok_id == self.latches.tok_id,
            Latches::processed_ok(self.latches, lat1, lock, None, cid, lock.owned_count as int),
            Latches::untouched_ok(self.latches, lat1, lock, lock.owned_count as int),
            wl == Latches::wake_seq(lat1, lock, None, lock.owned_count as int),
            forall|h: u64| #[trigger] lat1.collected(h) == (self.latches.collected(h) && !lock.owned().contains(h)),
        ensures
            (TxnSchedulerInner { latches: lat1, ..self }).sched_inv(),
            forall|h: u64| !(#[trigger] lat1.queued(h, cid)),
            forall|k: int| 0 <= k < wl.len() ==> (TxnSchedulerInner { latches: lat1, ..self }).ready_ctx(#[trigger] wl[k]) && wl[k] != cid
                && self.latches.owner(self.ctx_of(wl[k]).lock.hashes()[self.ctx_of(wl[k]).lock.owned_count as int]) == Some(cid),
            forall|k1: int, k2: int| 0 <= k1 < wl.len() && 0 <= k2 < wl.len() && k1 != k2 ==> wl[k1] != wl[k2],
    {
        lemma_slots_num();
        let s1 = TxnSchedulerInner { latches: lat1, ..self };
        let lat0 = self.latches;
        let keep: Option<(u64, Lock)> = None;
        assert(lock.hashes().take(lock.owned_count as int) == lock.owned());
        // an owned hash of `lock` is released; any other hash is untouched
        assert forall|h: u64| #[trigger] lock.owned().contains(h) implies Latches::released(lat0, lat1, keep, cid, h) by {
            let j = choose|j: int| 0 <= j < lock.owned().len() && lock.owned()[j] == h;
            assert(lock.hashes()[j] == h);
        }
        // `cid` is queued nowhere: its owned hashes released it, and it was never queued elsewhere (every entry of a
        // command is on one of its lock's hashes; from `owned_count` on it is queued nowhere)
        assert forall|h: u64| !(#[trigger] lat1.queued(h, cid)) by {
            if lock.owned().contains(h) {
                assert(Latches::released(lat0, lat1, keep, cid, h));
            } else {
                assert(lat1.queued(h, cid) == lat0.queued(h, cid));
                if lat0.queued(h, cid) {
                    assert(lock.hashes().contains(h));
                    let j = choose|j: int| 0 <= j < lock.hashes().len() && lock.hashes()[j] == h;
                    if j < lock.owned_count { assert(lock.owned()[j] == h); }
                }
            }
        }
        // the hashes a slotted command owns, waits on or is fronted by are not `lock`'s owned ones (those were `cid`'s)
        assert forall|h: u64| #[trigger] lat0.owner(h) is Some && lat0.owner(h) != Some(cid) implies !lock.owned().contains(h) by {
            if lock.owned().contains(h) {
                let j = choose|j: int| 0 <= j < lock.owned().len() && lock.owned()[j] == h;
                assert(lat0.owner(lock.hashes()[j]) == Some(cid));
            }
        }
        // every slotted context stays `ctx_ok`
        assert forall|sl: int, c: u64| 0 <= sl < TASKS_SLOTS_NUM && #[trigger] s1.task_slots@[sl]@.contains_key(c) implies
            sl == id_index_spec(c) && s1.ctx_ok(c, s1.task_slots@[sl]@[c]) && c <= s1.id_alloc by {
            let ctx = self.task_slots@[sl]@[c];
            assert(self.ctx_ok(c, ctx));
            assert(c != cid);
            assert forall|j: int| 0 <= j < ctx.lock.owned_count implies
                lat1.owner(#[trigger] ctx.lock.hashes()[j]) == Some(c) && lat1.collected(ctx.lock.hashes()[j]) by {
                let h = ctx.lock.hashes()[j];
                assert(lat0.owner(h) == Some(c));
                assert(!lock.owned().contains(h));
                assert(lat1.owner(h) == lat0.owner(h));
            }
            assert forall|j: int| ctx.lock.owned_count < j < ctx.lock.hashes().len() implies !lat1.queued(#[trigger] ctx.lock.hashes()[j], c) by {
                let h = ctx.lock.hashes()[j];
                if lock.owned().contains(h) { assert(Latches::released(lat0, lat1, keep, cid, h)); }
                else { assert(lat1.queued(h, c) == lat0.queued(h, c)); }
            }
            if ctx.lock.owned_count < ctx.lock.hashes().len() {
                let hp = ctx.lock.hashes()[ctx.lock.owned_count as int];
                if lat0.lock_ready(ctx.lock, c) {
                    if !lat0.queued(hp, c) {
                        if lock.owned().contains(hp) { assert(Latches::released(lat0, lat1, keep, cid, hp)); }
                        else { assert(lat1.queued(hp, c) == lat0.queued(hp, c)); }
                        assert(!lat1.queued(hp, c));
                    } else {
                        assert(lat0.owner(hp) == Some(c));
                        assert(!lock.owned().contains(hp));
                        assert(lat1.owner(hp) == Some(c));
                    }
                    assert(lat1.lock_ready(ctx.lock, c));
                } else {
                    assert(lat0.lock_waiting(ctx.lock, c));
                    if lock.owned().contains(hp) {
                        assert(Latches::released(lat0, lat1, keep, cid, hp));
                        assert(lat1.queued(hp, c));
                        if lat1.owner(hp) == Some(c) {
                            assert(lat1.lock_ready(ctx.lock, c));
                        } else {
                            assert(lat1.lock_waiting(ctx.lock, c));
                        }
                    } else {
                        assert(lat1.queued(hp, c) == lat0.queued(hp, c));
                        assert(lat1.owner(hp) == lat0.owner(hp));
                        assert(lat1.lock_waiting(ctx.lock, c));
                    }
                }
            } else {
                assert(lat1.lock_ready(ctx.lock, c));
            }
            assert(s1.ctx_ok(c, ctx));
        }
        // every queued command is slotted, on one of its lock's hashes
        assert forall|h: u64, c: u64| #[trigger] lat1.queued(h, c) implies s1.slotted(c) && s1.ctx_of(c).lock.hashes().contains(h) by {
            if lock.owned().contains(h) {
                assert(Latches::released(lat0, lat1, keep, cid, h));
                assert(lat0.queued(h, c) && c != cid);
            } else {
                assert(lat1.queued(h, c) == lat0.queued(h, c));
                assert(c != cid);
            }
        }
        // the woken commands: each is at the front of a released hash, which is its pending one
        assert forall|k: int| 0 <= k < wl.len() implies s1.ready_ctx(#[trigger] wl[k]) && wl[k] != cid
            && self.latches.owner(self.ctx_of(wl[k]).lock.hashes()[self.ctx_of(wl[k]).lock.owned_count as int]) == Some(cid) by {
            Latches::lemma_wake_seq_entries(lat1, lock, keep, lock.owned_count as int);
            let c = wl[k];
            assert(Latches::wake_entry_ok(lat1, lock, keep, lock.owned_count as int, c));
            let m = choose|m: int| 0 <= m < lock.owned_count && !Latches::kept(keep, lock.hashes()[m]) && lat1.owner(#[trigger] lock.hashes()[m]) == Some(c);
            let h = lock.hashes()[m];
            lemma_first_some_contains(lat1.queue(h), h);
            assert(lat1.queued(h, c));
            assert(c != cid);
            assert(lock.owned()[m] == h);
            assert(Latches::released(lat0, lat1, keep, cid, h));
            assert(lat0.queued(h, c));
            assert(lat0.owner(h) == Some(cid));
            self.lemma_queued_is_pending(c, h);
            assert(s1.ready_ctx(c));
        }
        // distinct released hashes have distinct new fronts: a front is the command's pending hash
        assert forall|m1: int, m2: int| 0 <= m1 < lock.owned_count && 0 <= m2 < lock.owned_count && m1 != m2
            && lat1.owner(#[trigger] lock.hashes()[m1]) is Some && lat1.owner(#[trigger] lock.hashes()[m2]) is Some
            implies lat1.owner(lock.hashes()[m1]) != lat1.owner(lock.hashes()[m2]) by {
            if lat1.owner(lock.hashes()[m1]) == lat1.owner(lock.hashes()[m2]) {
                let c = lat1.owner(lock.hashes()[m1]).unwrap();
                let h1 = lock.hashes()[m1];
                let h2 = lock.hashes()[m2];
                lemma_first_some_contains(lat1.queue(h1), h1);
                lemma_first_some_contains(lat1.queue(h2), h2);
                assert(lock.owned()[m1] == h1 && lock.owned()[m2] == h2);
                assert(Latches::released(lat0, lat1, keep, cid, h1));
                assert(Latches::released(lat0, lat1, keep, cid, h2));
                assert(lat0.queued(h1, c) && lat0.queued(h2, c) && c != cid);
                self.lemma_queued_is_pending(c, h1);
                self.lemma_queued_is_pending(c, h2);
                assert(h1 == h2);
            }
        }
        Latches::lemma_wake_seq_distinct(lat1, lock, keep, lock.owned_count as int);
    }

}

impl<L: LockManager> TxnSchedulerInner<L> {
    /// Generates the next command ID.
    #[inline]
    // [port, T2-3b, T3] `fetch_add(1)` as read-then-increment behind `&mut self`
    pub(crate) fn gen_id(&mut self) -> (r: u64)
        requires old(self).id_alloc < 0xFFFF_FFFF_FFFF_FFFFu64,
        ensures r == old(self).id_alloc + 1, *self == (TxnSchedulerInner { id_alloc: (old(self).id_alloc + 1) as u64, ..*old(self) }),
    {
        let id = self.id_alloc;
        self.id_alloc += 1;
        id + 1
    }

    fn new_task_context(
        &mut self, // [port, T2-3b, T9-syntax] interior mutability made explicit (§4.20)
        task: Task,
        callback: SchedulerTaskCallback,
        prepared_latches: Option<Lock>,
    ) -> (r: TaskContext)
        requires old(self).latches.wf(), task.has_cmd(), prepared_latches is None,
        ensures
            r.lock.wf(), r.lock.owned_count == 0, r.task == Some(task), r.cb is Some, r.pr is None, !r.owned,
            r.woken_up_resumable_lock_requests.0@.len() == 0,
            r.toks@.id() == self.latches.tok_id@, r.toks@@ == IMap::<u64, HashSlice>::empty(),
            cmd_covers(task.spec_cmd(), r.lock),
            *self == (TxnSchedulerInner { running_write_bytes: self.running_write_bytes, ..*old(self) }),
    {
        // [port, T2-3b, T9-ghost] a fresh context holds no tokens
        let toks = self.latches.empty_toks();
        let tctx = TaskContext::new(task, callback, prepared_latches, toks);
        // [port, T2-3b, T3] `fetch_add` as read-then-add behind `&mut self` (wrapping, as the atomic)
        let running_write_bytes = self.running_write_bytes as i64;
        self.running_write_bytes = self.running_write_bytes.wrapping_add(tctx.write_bytes);
        SCHED_WRITING_BYTES_GAUGE.set(running_write_bytes.wrapping_add(tctx.write_bytes as i64)); // [port, T2-3b, T3] wrapping, as the gauge's
        SCHED_CONTEX_GAUGE.inc();
        tctx
    }

    fn dequeue_task_context(&mut self, cid: u64) -> (r: TaskContext)
        requires old(self).task_slots@.len() == TASKS_SLOTS_NUM, old(self).slotted(cid),
        ensures
            r == old(self).ctx_of(cid),
            self.task_slots@.len() == TASKS_SLOTS_NUM,
            self.task_slots@[id_index_spec(cid)]@ == old(self).task_slots@[id_index_spec(cid)]@.remove(cid),
            forall|s: int| 0 <= s < TASKS_SLOTS_NUM && s != id_index_spec(cid) ==> self.task_slots@[s] == old(self).task_slots@[s],
            *self == (TxnSchedulerInner { task_slots: self.task_slots, running_write_bytes: self.running_write_bytes, ..*old(self) }),
    {
        // [port, T2-3b, T3] the slot as `take_map` / `put_map`
        let idx = id_index(cid);
        let mut slot = take_map(&mut self.task_slots, idx);
        let tctx = slot.remove(&cid).unwrap();
        put_map(&mut self.task_slots, idx, slot);
        // [port, T2-3b, T3] `fetch_sub` as read-then-subtract behind `&mut self` (wrapping, as the atomic)
        let running_write_bytes = self.running_write_bytes as i64;
        self.running_write_bytes = self.running_write_bytes.wrapping_sub(tctx.write_bytes);
        SCHED_WRITING_BYTES_GAUGE.set(running_write_bytes.wrapping_sub(tctx.write_bytes as i64)); // [port, T2-3b, T3] wrapping, as the gauge's
        SCHED_CONTEX_GAUGE.dec();

        tctx
    }

    /// Try to own the corresponding task context and take the callback.
    ///
    /// If the task is been processing, it should be owned.
    /// If it has been finished, then it is not in the slot.
    /// In both cases, cb should be None. Otherwise, cb should be some.
    fn try_own_and_take_cb(&mut self, cid: u64) -> (r: Option<SchedulerTaskCallback>)
        requires old(self).task_slots@.len() == TASKS_SLOTS_NUM,
        ensures
            self.task_slots@.len() == TASKS_SLOTS_NUM,
            forall|s: int| 0 <= s < TASKS_SLOTS_NUM && s != id_index_spec(cid) ==> self.task_slots@[s] == old(self).task_slots@[s],
            self.task_slots@[id_index_spec(cid)]@.dom() == old(self).task_slots@[id_index_spec(cid)]@.dom(),
            !old(self).slotted(cid) ==> r is None && self.task_slots@[id_index_spec(cid)]@ == old(self).task_slots@[id_index_spec(cid)]@,
            old(self).slotted(cid) ==> {
                let c0 = old(self).ctx_of(cid);
                &&& (if !c0.owned { r == c0.cb } else { r is None })
                &&& self.ctx_of(cid) == (TaskContext { owned: true, cb: if !c0.owned { None } else { c0.cb }, ..c0 })
                &&& forall|c2: u64| c2 != cid && #[trigger] self.task_slots@[id_index_spec(cid)]@.contains_key(c2) ==>
                    self.task_slots@[id_index_spec(cid)]@[c2] == old(self).task_slots@[id_index_spec(cid)]@[c2]
            },
            *self == (TxnSchedulerInner { task_slots: self.task_slots, ..*old(self) }),
    {
        // [port, T2-3b, T3] `get_mut(&cid).and_then(|tctx| ..)` as remove / insert on the slot (`take_map` / `put_map`)
        let idx = id_index(cid);
        let mut slot = take_map(&mut self.task_slots, idx);
        let r = match slot.remove(&cid) {
            Some(mut tctx) => {
                let r = if tctx.try_own() { tctx.cb.take() } else { None };
                slot.insert(cid, tctx);
                r
            }
            None => None,
        };
        put_map(&mut self.task_slots, idx, slot);
        r
    }

    #[verifier::external_body] // [port, T2-3b] verified in T2-3b (iii)
    fn take_task_cb(&mut self, cid: u64) -> Option<SchedulerTaskCallback> {
        self.get_task_slot(cid)
            .get_mut(&cid)
            .map(|tctx| tctx.cb.take())
            .unwrap_or(None)
    }

    #[verifier::external_body] // [port, T2-3b] verified in T2-3b (iii)
    fn store_lock_changes(
        &mut self, // [port, T2-3b, T9-syntax] interior mutability made explicit (§4.20)
        cid: u64,
        woken_up_resumable_lock_requests: SVec<Box<LockWaitEntry>>,
    ) {
        self.get_task_slot(cid)
            .get_mut(&cid)
            .map(move |tctx| {
                assert!(tctx.woken_up_resumable_lock_requests.is_empty());
                tctx.woken_up_resumable_lock_requests = woken_up_resumable_lock_requests;
            })
            .unwrap();
    }

    /// Tries to acquire all the required latches for a command when waken up by
    /// another finished command.
    ///
    /// Returns a deadline error if the deadline is exceeded. Returns the `Task`
    /// if all latches are acquired, returns `None` otherwise.
    /// [T2-3b] The contract of a wake-up (roadmap §3.5): the woken context (`cid`, slotted, its task not yet taken, its
    /// pending hash fronted by it) either re-acquires everything (its task returned, the context stays with all its
    /// latches and tokens), is parked again (another hash's owner is ahead), or, its deadline passed, takes the pending
    /// hash as owned with its token (an error reply follows, then the release).
    fn acquire_lock_on_wakeup(
        &mut self, // [port, T2-3b, T9-syntax] interior mutability made explicit (§4.20)
        cid: u64,
    ) -> (r: Result<Option<Task>, (String, TaskMetadata<'_>, CommandPri, StorageError)>)
        requires
            old(self).sched_inv(), old(self).slotted(cid),
            old(self).ctx_of(cid).task is Some, old(self).ctx_of(cid).task.unwrap().has_cmd(),
            old(self).ctx_of(cid).lock.owned_count < old(self).ctx_of(cid).lock.hashes().len(),
            old(self).latches.owner(old(self).ctx_of(cid).lock.hashes()[old(self).ctx_of(cid).lock.owned_count as int]) == Some(cid),
        ensures
            self.sched_inv(), self.slotted(cid),
            self.latches.size == old(self).latches.size, self.latches.tok_id == old(self).latches.tok_id,
            self.id_alloc == old(self).id_alloc, self.sched_worker_pool == old(self).sched_worker_pool,
            forall|s: int| 0 <= s < TASKS_SLOTS_NUM && s != id_index_spec(cid) ==> self.task_slots@[s] == old(self).task_slots@[s],
            self.task_slots@[id_index_spec(cid)]@.dom() == old(self).task_slots@[id_index_spec(cid)]@.dom(),
            forall|c2: u64| c2 != cid && #[trigger] self.task_slots@[id_index_spec(cid)]@.contains_key(c2) ==>
                self.task_slots@[id_index_spec(cid)]@[c2] == old(self).task_slots@[id_index_spec(cid)]@[c2],
            self.ctx_of(cid).lock.required_hashes == old(self).ctx_of(cid).lock.required_hashes,
            self.ctx_of(cid).cb == old(self).ctx_of(cid).cb, self.ctx_of(cid).owned == old(self).ctx_of(cid).owned,
            forall|h: u64| #[trigger] self.latches.owner(h) == old(self).latches.owner(h)
                || (old(self).latches.owner(h) is None && self.latches.owner(h) == Some(cid)),
            forall|h: u64, c: u64| #[trigger] self.latches.queued(h, c) == old(self).latches.queued(h, c) || c == cid,
            Self::cmds_kept_but(*old(self), *self, cid), Self::exec_kept(*old(self), *self, cid),
            match r {
                Ok(Some(task)) => {
                    &&& task == old(self).ctx_of(cid).task.unwrap()
                    &&& self.ctx_of(cid).task is None
                    &&& self.ctx_of(cid).lock.owned_count == self.ctx_of(cid).lock.hashes().len()
                },
                Ok(None) => {
                    &&& self.ctx_of(cid).task == old(self).ctx_of(cid).task
                    &&& self.latches.lock_waiting(self.ctx_of(cid).lock, cid)
                },
                Err(_) => {
                    &&& self.ctx_of(cid).task == old(self).ctx_of(cid).task
                    &&& self.ctx_of(cid).lock.owned_count == old(self).ctx_of(cid).lock.owned_count + 1
                    &&& self.latches.lock_ok(self.ctx_of(cid).lock, cid)
                    &&& forall|h: u64, c: u64| #[trigger] self.latches.queued(h, c) == old(self).latches.queued(h, c)
                },
            },
    {
        // [port, T2-3b, T3] the slot as `take_map` / `put_map`, the context taken out of it and put back on every path
        let idx = id_index(cid);
        let ghost s0 = *self;
        proof { lemma_slots_num(); }
        let mut slot = take_map(&mut self.task_slots, idx);
        let mut tctx = slot.remove(&cid).unwrap();
        let ghost c0 = tctx;
        proof { assert(s0.ctx_ok(cid, c0)); }
        // Check deadline early during acquiring latches to avoid expired requests
        // blocking other requests.
        // [port, T2-3b, T3] `tctx.task.as_ref().unwrap().cmd()` as a match on the field
        let cmd = match &tctx.task { Some(t) => t.cmd(), None => unreachable_no_task() };
        if let Err(e) = cmd.deadline().check() {
            // `acquire_lock_on_wakeup` is called when another command releases its locks
            // and wakes up command `cid`. This command inserted its lock before
            // and now the lock is at the front of the queue. The actual
            // acquired count is one more than the `owned_count` recorded in the
            // lock, so we increase one to make `release` work.
            let r = Err((
                cmd.ctx().request_source.clone(),
                TaskMetadata::from_ctx(cmd.resource_control_ctx()),
                cmd.priority(),
                StorageError::from(e), // [port, T2-3b, T3] `e.into()` as `from`
            ));
            // [port, T2-3b, T9-ghost] the pending hash's token comes with the count
            proof { lemma_slots_num(); assert(s0.ctx_ok(cid, c0)); }
            self.latches.collect_pending(&tctx.lock, cid, Tracked(tctx.toks.borrow_mut()));
            let n = tctx.lock.required_hashes.len(); // the count stays within the hashes (a `usize`)
            tctx.lock.owned_count += 1;
            let ghost c1 = tctx;
            let ghost hp = c0.lock.hashes()[c0.lock.owned_count as int];
            slot.insert(cid, tctx);
            put_map(&mut self.task_slots, idx, slot);
            proof {
                assert(self.ctx_of(cid) == c1);
                assert(c1.lock.owned() =~= c1.lock.hashes().take(c0.lock.owned_count + 1));
                assert forall|h: u64| #[trigger] self.latches.collected(h) == (s0.latches.collected(h) || hash_set(c1.lock.owned()).contains(h)) by {
                    if h == hp {
                        assert(hash_set(c1.lock.owned()).contains(hp)) by { assert(c1.lock.owned()[c0.lock.owned_count as int] == hp); }
                    } else if hash_set(c1.lock.owned()).contains(h) {
                        let j = choose|j: int| 0 <= j < c1.lock.owned().len() && c1.lock.owned()[j] == h;
                        assert(c0.lock.hashes()[j] == h);
                        assert(j < c0.lock.owned_count);
                        assert(s0.latches.collected(h));
                    }
                }
                assert forall|j: int| 0 <= j < c1.lock.owned_count implies self.latches.owner(#[trigger] c1.lock.hashes()[j]) == Some(cid) by {
                    if j < c0.lock.owned_count { assert(s0.latches.owner(c0.lock.hashes()[j]) == Some(cid)); }
                }
                assert(self.latches.lock_ok(c1.lock, cid));
                assert(self.latches.lock_ready(c1.lock, cid));
                assert(self.ctx_ok(cid, c1));
                s0.lemma_inv_after_ctx(*self, cid);
                assert(self.sched_worker_pool.ready@.take(s0.sched_worker_pool.ready@.len() as int) =~= s0.sched_worker_pool.ready@);
                Self::lemma_kept_frame(s0, *self, cid);
            }
            return r;
        }
        // [port, T2-3b, T9-ghost] the context's tokens go with the lock
        if self.latches.acquire(&mut tctx.lock, cid, Tracked(tctx.toks.borrow_mut())) {
            tctx.on_schedule();
            let r = Ok(tctx.task.take());
            let ghost c1 = tctx;
            slot.insert(cid, tctx);
            put_map(&mut self.task_slots, idx, slot);
            proof {
                lemma_slots_num();
                assert(s0.ctx_ok(cid, c0));
                assert(self.ctx_of(cid) == c1);
                assert(self.latches.lock_ready(c1.lock, cid));
                assert(self.ctx_ok(cid, c1));
                // the entries pushed are `cid`'s, on its lock's hashes
                assert forall|h: u64, c: u64| #[trigger] self.latches.queued(h, c) == s0.latches.queued(h, c) || (c == cid && c1.lock.hashes().contains(h)) by {
                    if self.latches.queued(h, c) && !s0.latches.queued(h, c) {
                        let j = choose|j: int| c0.lock.owned_count <= j < c1.lock.owned_count + 0int && j < c0.lock.hashes().len() && #[trigger] c0.lock.hashes()[j] == h && s0.latches.owner(h) != Some(cid);
                        assert(c1.lock.hashes()[j] == h);
                    }
                }
                s0.lemma_inv_after_ctx(*self, cid);
                assert(self.sched_worker_pool.ready@.take(s0.sched_worker_pool.ready@.len() as int) =~= s0.sched_worker_pool.ready@);
                Self::lemma_kept_frame(s0, *self, cid);
            }
            return r;
        }
        let ghost c1 = tctx;
        slot.insert(cid, tctx);
        put_map(&mut self.task_slots, idx, slot);
        proof {
            lemma_slots_num();
            assert(s0.ctx_ok(cid, c0));
            assert(self.ctx_of(cid) == c1);
            assert(self.ctx_ok(cid, c1));
            assert forall|h: u64, c: u64| #[trigger] self.latches.queued(h, c) == s0.latches.queued(h, c) || (c == cid && c1.lock.hashes().contains(h)) by {
                if self.latches.queued(h, c) && !s0.latches.queued(h, c) {
                    let j = choose|j: int| c0.lock.owned_count <= j < c1.lock.owned_count + 1int && j < c0.lock.hashes().len() && #[trigger] c0.lock.hashes()[j] == h && s0.latches.owner(h) != Some(cid);
                    assert(c1.lock.hashes()[j] == h);
                }
            }
            s0.lemma_inv_after_ctx(*self, cid);
            assert(self.sched_worker_pool.ready@.take(s0.sched_worker_pool.ready@.len() as int) =~= s0.sched_worker_pool.ready@);
            Self::lemma_kept_frame(s0, *self, cid);
        }
        Ok(None)
    }
}
} // verus!

// [port, T2-3b] members outside `verus!` (an `async` block, iterator-generic parameters, a `&mut` return): the
// pessimistic-lock paths and the slot accessor; reached from `external_body` bodies only
#[verifier::external]

impl<L: LockManager> TxnSchedulerInner<L> {
    #[inline]
    // [port, T2-3b, T9-syntax] the slot's `lock()` as the slot itself (`&mut`)
    fn get_task_slot(&mut self, cid: u64) -> &mut HashMap<u64, TaskContext> {
        &mut self.task_slots[id_index(cid)]
    }
}

verus! { // [port, T2-3b] the scheduler's synchronous parts, in the verifier's view


/// TxnScheduler which schedules the execution of `storage::Command`s.
// [port, T2-3, T9-syntax] `#[derive(Clone)]` written out below without the derive's `E: Clone` bound (upstream's
// `kv::Engine: Clone` supplied it; the store contract here is not `Clone`)
#[verifier::reject_recursive_types(E)]
#[verifier::reject_recursive_types(L)]
pub struct TxnScheduler<E: Engine, L: LockManager> {
    // [port, T2-3b, T9-syntax] the shared handle (`Arc`) as the owner: the sync parts run through `&mut self`
    pub(crate) inner: TxnSchedulerInner<L>,
    // The engine can be fetched from the thread local storage of scheduler threads.
    // So, we don't store the engine here.
    pub(crate) _engine: PhantomData<E>,
}
} // verus!

#[verifier::external] // [port, T2-3b] a std trait's impl, outside the verifier's view

unsafe impl<E: Engine, L: LockManager> Send for TxnScheduler<E, L> {}
verus! { // [port, T2-3b] the scheduler's synchronous parts, in the verifier's view


impl<E: Engine, L: LockManager> TxnScheduler<E, L> {
    /// Releases all the latches held by a command.
    /// [port, T2-3b, T9-ghost] `toks`: the released command's tokens, back to the slots
    /// [T2-3b] The contract (roadmap §3.5): `cid` is dequeued and its lock has a finished command's shape (the owned prefix
    /// fronted by it and collected; queued nowhere from `owned_count` on). Afterwards the invariant holds again, `cid` is
    /// queued nowhere, the contexts that were ready are untouched, the pool only grew, and no context was added.
    fn release_latches(
        &mut self,
        lock: Lock,
        cid: u64,
        keep_latches_for_next_cmd: Option<(u64, &Lock)>,
        toks: Tracked<Toks>,
        Tracked(outs): Tracked<&mut crate::protocol::ghost_log_io::IoRec<crate::ports::tikv::surface::store::Out>>, // [TIO-1] the send record: a woken command may fail
    )
        requires
            old(self).inner.sched_inv_except(cid, lock), keep_latches_for_next_cmd is None,
            lock.wf(), old(self).inner.latches.holds(toks@, lock),
            forall|j: int| 0 <= j < lock.owned_count ==>
                old(self).inner.latches.owner(#[trigger] lock.hashes()[j]) == Some(cid) && old(self).inner.latches.collected(lock.hashes()[j]),
            forall|j: int| lock.owned_count <= j < lock.hashes().len() ==> !old(self).inner.latches.queued(#[trigger] lock.hashes()[j], cid),
        ensures
            self.inner.sched_inv(), !self.inner.slotted(cid),
            self.inner.ctx_count() <= old(self).inner.ctx_count(),
            self.inner.id_alloc == old(self).inner.id_alloc,
            self.inner.latches.size == old(self).inner.latches.size, self.inner.latches.tok_id == old(self).inner.latches.tok_id,
            TxnSchedulerInner::others_ready_kept(old(self).inner, self.inner, cid),
            TxnSchedulerInner::pool_grew(old(self).inner, self.inner),
            TxnSchedulerInner::no_new_ctx(old(self).inner, self.inner),
            TxnSchedulerInner::cmds_kept(old(self).inner, self.inner),
            TxnSchedulerInner::exec_kept(old(self).inner, self.inner, cid),
            crate::ports::tikv::surface::store::replied(old(outs)@, outs@, None), // [TIO-1] the woken commands' errors only
        // the release / wake-up / finish recursion: a finish drops a context, the phases order the three
        decreases old(self).inner.ctx_count(), 2int,
    {
        let ghost s0 = self.inner;
        let ghost o0 = outs@; // [TIO-1]
        proof { crate::ports::tikv::surface::store::lemma_replied_refl(o0, None); }
        let wakeup_list = self
            .inner
            .latches
            .release(&lock, cid, keep_latches_for_next_cmd, toks);
        let ghost s1 = self.inner;
        proof {
            lemma_slots_num();
            assert(Latches::keep_view(keep_latches_for_next_cmd) is None);
            s0.lemma_released(s1.latches, lock, cid, wakeup_list@);
            assert(s1 == (TxnSchedulerInner { latches: s1.latches, ..s0 }));
            TxnSchedulerInner::<L>::lemma_count_same(s0.task_slots@, s1.task_slots@, TASKS_SLOTS_NUM as int);
            assert(s1.sched_worker_pool.ready@.take(s0.sched_worker_pool.ready@.len() as int) =~= s0.sched_worker_pool.ready@);
            // the slots and the pool as they were: the live commands and the executing contexts untouched
            assert forall|c: u64| (#[trigger] s1.cmd_of(c)) is Some implies s0.cmd_of(c) == s1.cmd_of(c) by {}
        }
        // [port, T2-3b, T3] `for wcid in wakeup_list` as an index loop
        let mut i: usize = 0;
        while i < wakeup_list.len()
            invariant
                s0 == old(self).inner, // the measure of the recursion is read off the entry state
                o0 == old(outs)@, crate::ports::tikv::surface::store::replied(o0, outs@, None), // [TIO-1]
                i <= wakeup_list@.len(),
                self.inner.sched_inv(), !self.inner.slotted(cid),
                self.inner.ctx_count() <= s0.ctx_count(),
                self.inner.id_alloc == s0.id_alloc,
                self.inner.latches.size == s0.latches.size, self.inner.latches.tok_id == s0.latches.tok_id,
                // the entries not yet woken are ready, as the release left them; the entries are pairwise distinct
                forall|k: int| i <= k < wakeup_list@.len() ==>
                    self.inner.ready_ctx(#[trigger] wakeup_list@[k]) && self.inner.ctx_of(wakeup_list@[k]) == s1.ctx_of(wakeup_list@[k]),
                forall|k1: int, k2: int| 0 <= k1 < wakeup_list@.len() && 0 <= k2 < wakeup_list@.len() && k1 != k2 ==> wakeup_list@[k1] != wakeup_list@[k2],
                // the woken commands' pending hashes were `cid`'s: none of them was ready before the release
                forall|k: int| 0 <= k < wakeup_list@.len() ==> #[trigger] wakeup_list@[k] != cid
                    && s0.latches.owner(s0.ctx_of(wakeup_list@[k]).lock.hashes()[s0.ctx_of(wakeup_list@[k]).lock.owned_count as int]) == Some(cid)
                    && s1.ctx_of(wakeup_list@[k]) == s0.ctx_of(wakeup_list@[k]),
                TxnSchedulerInner::others_ready_kept(s0, self.inner, cid),
                TxnSchedulerInner::pool_grew(s0, self.inner),
                TxnSchedulerInner::no_new_ctx(s0, self.inner),
                TxnSchedulerInner::cmds_kept(s0, self.inner),
                TxnSchedulerInner::exec_kept(s0, self.inner, cid),
            decreases wakeup_list@.len() - i,
        {
            let wcid = wakeup_list[i];
            let ghost before = self.inner;
            let ghost ob = outs@; // [TIO-1]
            self.try_to_wake_up(wcid, Tracked(outs));
            proof {
                crate::ports::tikv::surface::store::lemma_replied_trans(o0, ob, outs@, None, None); // [TIO-1]
                lemma_slots_num();
                // the later entries are distinct from `wcid`: ready before the wake-up, untouched by it
                assert forall|k: int| i + 1 <= k < wakeup_list@.len() implies
                    self.inner.ready_ctx(#[trigger] wakeup_list@[k]) && self.inner.ctx_of(wakeup_list@[k]) == s1.ctx_of(wakeup_list@[k]) by {
                    assert(wakeup_list@[k] != wcid);
                    assert(before.ready_ctx(wakeup_list@[k]));
                }
                // a context ready before the release is not a woken one (a woken one's pending hash was `cid`'s)
                assert forall|c: u64| c != cid && #[trigger] s0.ready_ctx(c) implies self.inner.ready_ctx(c) && self.inner.ctx_of(c) == s0.ctx_of(c) by {
                    assert(before.ready_ctx(c) && before.ctx_of(c) == s0.ctx_of(c));
                    if c == wcid {
                        assert(s0.latches.owner(s0.ctx_of(wcid).lock.hashes()[s0.ctx_of(wcid).lock.owned_count as int]) == Some(cid));
                        assert(false);
                    }
                }
                TxnSchedulerInner::<L>::lemma_pool_grew_trans(s0, before, self.inner);
                TxnSchedulerInner::<L>::lemma_cmds_kept_trans(s0, before, self.inner);
                // the woken command is not executing (its task is present): the executing contexts are untouched
                assert(before.ctx_ok(wcid, before.ctx_of(wcid)));
                TxnSchedulerInner::<L>::lemma_exec_kept_nonexec(before, self.inner, wcid, cid);
                TxnSchedulerInner::<L>::lemma_exec_kept_trans(s0, before, self.inner, cid);
            }
            i += 1;
        }
    }

    /// [T2-3b] The contract of scheduling a fresh command (its cid generated, unslotted, queued nowhere) under the
    /// admitted entries of `gcid` (the caller may be finishing `gcid`: `on_read_finished` / `on_write_finished` chain
    /// the next command before releasing): the invariant holds afterwards with the command slotted; the other ready
    /// contexts are untouched; a hash's front changed only from free to `cid`; only `cid` was queued anew; the
    /// collected hashes only grew; the pool only grew.
    // [port, T2-3b, T9-ghost] the admitted entries (`gcid`, `glock`) as ghost parameters
    pub(crate) fn schedule_command(
        &mut self,
        task: Task,
        callback: SchedulerTaskCallback,
        prepared_latches: Option<Lock>,
        Ghost(gcid): Ghost<u64>,
        Ghost(glock): Ghost<Lock>,
    )
        requires
            old(self).inner.inv_mod(gcid, glock), task.has_cmd(), prepared_latches is None,
            !old(self).inner.slotted(task.spec_cid()), task.spec_cid() <= old(self).inner.id_alloc,
            forall|h: u64| !old(self).inner.latches.queued(h, task.spec_cid()),
        ensures
            self.inner.inv_mod(gcid, glock), self.inner.slotted(task.spec_cid()),
            self.inner.ctx_count() == old(self).inner.ctx_count() + 1,
            self.inner.id_alloc == old(self).inner.id_alloc,
            self.inner.latches.size == old(self).inner.latches.size, self.inner.latches.tok_id == old(self).inner.latches.tok_id,
            forall|c: u64| #[trigger] self.inner.slotted(c) == (old(self).inner.slotted(c) || c == task.spec_cid()),
            forall|h: u64| #[trigger] self.inner.latches.owner(h) == old(self).inner.latches.owner(h)
                || (old(self).inner.latches.owner(h) is None && self.inner.latches.owner(h) == Some(task.spec_cid())),
            forall|h: u64, c: u64| #[trigger] self.inner.latches.queued(h, c) == old(self).inner.latches.queued(h, c) || c == task.spec_cid(),
            forall|h: u64| old(self).inner.latches.collected(h) ==> #[trigger] self.inner.latches.collected(h),
            TxnSchedulerInner::others_ready_kept(old(self).inner, self.inner, task.spec_cid()),
            TxnSchedulerInner::pool_grew(old(self).inner, self.inner),
            // [T2-3c] the live commands: the others untouched, this one in its context or the pool; the executing
            // contexts untouched; a commit's lock covers its keys
            TxnSchedulerInner::cmds_kept_but(old(self).inner, self.inner, task.spec_cid()),
            self.inner.cmd_of(task.spec_cid()) == Some(task.spec_cmd()),
            TxnSchedulerInner::exec_kept(old(self).inner, self.inner, task.spec_cid()),
            cmd_covers(task.spec_cmd(), self.inner.ctx_of(task.spec_cid()).lock),
    {
        let now = Instant::now();
        let cid = task.cid();
        let tracker_token = task.tracker_token();
        let cmd = task.cmd();
        debug!("received new command"; "cid" => cid, "cmd" => ?cmd, "tracker" => ?tracker_token);

        let tag = cmd.tag();
        let priority_tag = get_priority_tag(cmd.priority());
        let cmd_type = cmd.request_type();
        cmd.incr_cmd_metric();
        SCHED_STAGE_COUNTER_VEC.get(tag).new.inc();
        SCHED_COMMANDS_PRI_COUNTER_VEC_STATIC
            .get(priority_tag)
            .inc();

        let ghost s0 = self.inner;
        proof { lemma_slots_num(); }
        // [port, T2-3b, T3] `task_slot.entry(cid).or_insert_with(|| new_task_context(..))` as: the context built first,
        // inserted if the slot has none for the cid (the cids are fresh: `gen_id`); the slot as `take_map` / `put_map`
        let new_tctx = self.inner.new_task_context(task, callback, prepared_latches);
        let idx = id_index(cid);
        let mut slot = take_map(&mut self.inner.task_slots, idx);
        if !slot.contains_key(&cid) {
            slot.insert(cid, new_tctx);
        }
        // [port, T2-3b, T3] `task_slot.get_mut(&cid).unwrap()` as the context taken out of the slot and put back on
        // every path
        let mut tctx = slot.remove(&cid).unwrap();
        let ghost c0 = tctx;
        GLOBAL_TRACKERS.with_tracker(tracker_token, |tracker: &mut Tracker| {
            // [port, T2-3b, T3] the elapsed `Duration` read as nanoseconds (no `Duration` for the verifier)
            tracker.metrics.grpc_process_nanos = now.saturating_elapsed_nanos();
            tracker.req_info.request_type = cmd_type;
            tracker.req_info.cid = cid;
        });
        proof {
            // the fresh context holds the tokens of its (no) owned hashes and is ready to acquire
            crate::ports::tikv::surface::drivers::lemma_empty_holds(s0.latches, c0.toks@, c0.lock);
            assert(s0.latches.lock_ready(c0.lock, cid));
        }
        // [port, T2-3b, T9-ghost] the context's tokens go with the lock
        if self.inner.latches.acquire(&mut tctx.lock, cid, Tracked(tctx.toks.borrow_mut())) {
            fail_point!("txn_scheduler_acquire_success");
            tctx.on_schedule();
            let task = tctx.task.take().unwrap();
            let ghost c1 = tctx;
            slot.insert(cid, tctx);
            put_map(&mut self.inner.task_slots, idx, slot);
            let ghost s2 = self.inner;
            proof {
                assert(s2.task_slots@[idx as int]@ =~= s0.task_slots@[idx as int]@.insert(cid, c1));
                Self::lemma_scheduled(s0, s2, cid, c0, c1, gcid, glock);
            }
            self.execute(task);
            proof {
                assert(cmd_covers(task.spec_cmd(), s2.ctx_of(cid).lock));
                s2.lemma_enqueue_inv_mod(self.inner, task, gcid, glock);
                TxnSchedulerInner::<L>::lemma_pool_grew_trans(s0, s2, self.inner);
                TxnSchedulerInner::<L>::lemma_kept_frame(s0, self.inner, cid);
                self.inner.lemma_pool_task(cid, s2.sched_worker_pool.ready@.len() as int);
            }
            return;
        }
        // [port, T2-3b, T3] `tctx.task.as_ref().unwrap().cmd()` as a match on the field; what the pre-check hook reads
        // of the command (its deadline) is copied out first
        let cmd = match &tctx.task { Some(t) => t.cmd(), None => unreachable_no_task() };
        let deadline = cmd.deadline();
        let ghost c1 = tctx;
        slot.insert(cid, tctx);
        put_map(&mut self.inner.task_slots, idx, slot);
        let ghost s2 = self.inner;
        proof {
            assert(s2.task_slots@[idx as int]@ =~= s0.task_slots@[idx as int]@.insert(cid, c1));
            Self::lemma_scheduled(s0, s2, cid, c0, c1, gcid, glock);
        }
        self.fail_fast_or_check_deadline(cid, deadline);
        proof {
            assert(self.inner.sched_worker_pool.ready@.take(s0.sched_worker_pool.ready@.len() as int) =~= s0.sched_worker_pool.ready@);
            TxnSchedulerInner::<L>::lemma_kept_frame(s0, self.inner, cid);
        }
        fail_point!("txn_scheduler_acquire_fail");
    }

    /// [T2-3b] The state after a fresh command's context was inserted and its `acquire` ran: `c0` the context as built
    /// (no latch owned), `c1` as `acquire` left it (and, on success, its task taken), the latches as `acquire` left them.
    proof fn lemma_scheduled(s0: TxnSchedulerInner<L>, s2: TxnSchedulerInner<L>, cid: u64, c0: TaskContext, c1: TaskContext, gcid: u64, glock: Lock)
        requires
            s0.inv_mod(gcid, glock), !s0.slotted(cid), cid <= s0.id_alloc,
            forall|h: u64| !s0.latches.queued(h, cid),
            s2.task_slots@.len() == TASKS_SLOTS_NUM, s2.id_alloc == s0.id_alloc, s2.sched_worker_pool == s0.sched_worker_pool,
            forall|s: int| 0 <= s < TASKS_SLOTS_NUM && s != id_index_spec(cid) ==> s2.task_slots@[s] == s0.task_slots@[s],
            s2.task_slots@[id_index_spec(cid)]@ == s0.task_slots@[id_index_spec(cid)]@.insert(cid, c1),
            // the context as built
            c0.lock.wf(), c0.lock.owned_count == 0, c0.task is Some, c0.task.unwrap().spec_cid() == cid, c0.task.unwrap().has_cmd(),
            c0.cb is Some, !c0.owned, c0.woken_up_resumable_lock_requests.0@.len() == 0, c0.pr is None,
            cmd_covers(c0.task.unwrap().spec_cmd(), c0.lock),
            c0.toks@.id() == s0.latches.tok_id@, c0.toks@@ == IMap::<u64, HashSlice>::empty(),
            // as `acquire` left it
            c1.lock.wf(), c1.lock.required_hashes == c0.lock.required_hashes,
            c1.cb == c0.cb, c1.owned == c0.owned, c1.woken_up_resumable_lock_requests == c0.woken_up_resumable_lock_requests, c1.pr == c0.pr,
            c1.task == c0.task || (c1.task is None && c1.lock.owned_count == c1.lock.hashes().len()),
            s2.latches.wf(), s2.latches.size == s0.latches.size, s2.latches.tok_id == s0.latches.tok_id,
            s2.latches.holds(c1.toks@, c1.lock),
            forall|h: u64| #[trigger] s2.latches.collected(h) == (s0.latches.collected(h) || hash_set(c1.lock.owned()).contains(h)),
            (c1.lock.owned_count == c1.lock.hashes().len()) ==> s2.latches.lock_ok(c1.lock, cid),
            (c1.lock.owned_count != c1.lock.hashes().len()) ==> s2.latches.lock_waiting(c1.lock, cid),
            forall|h: u64, c: u64| #[trigger] s2.latches.queued(h, c) ==
                (s0.latches.queued(h, c) || (c == cid && Latches::pushed_upto(c0.lock, c1.lock.owned_count + (if c1.lock.owned_count == c1.lock.hashes().len() { 0int } else { 1int }), s0.latches, cid, h))),
            forall|h: u64| #[trigger] s2.latches.owner(h) ==
                (if s0.latches.owner(h) is Some { s0.latches.owner(h) }
                 else if Latches::pushed_upto(c0.lock, c1.lock.owned_count + (if c1.lock.owned_count == c1.lock.hashes().len() { 0int } else { 1int }), s0.latches, cid, h) { Some(cid) } else { None }),
        ensures
            s2.inv_mod(gcid, glock), s2.slotted(cid), s2.ctx_of(cid) == c1,
            s2.ctx_count() == s0.ctx_count() + 1,
            forall|c: u64| #[trigger] s2.slotted(c) == (s0.slotted(c) || c == cid),
            forall|h: u64| #[trigger] s2.latches.owner(h) == s0.latches.owner(h)
                || (s0.latches.owner(h) is None && s2.latches.owner(h) == Some(cid)),
            forall|h: u64, c: u64| #[trigger] s2.latches.queued(h, c) == s0.latches.queued(h, c) || c == cid,
            forall|h: u64| s0.latches.collected(h) ==> #[trigger] s2.latches.collected(h),
            TxnSchedulerInner::others_ready_kept(s0, s2, cid),
            TxnSchedulerInner::pool_grew(s0, s2),
            forall|i: int| 0 <= i < s2.sched_worker_pool.ready@.len() ==> (#[trigger] s2.sched_worker_pool.ready@[i]).spec_cid() != cid,
    {
        lemma_slots_num();
        let idx = id_index_spec(cid);
        assert(s2.ctx_of(cid) == c1);
        assert(s2.sched_worker_pool.ready@.take(s0.sched_worker_pool.ready@.len() as int) =~= s0.sched_worker_pool.ready@);
        // the context is `ctx_ok`: ready (all latches held) or waiting
        if c1.lock.owned_count == c1.lock.hashes().len() {
            assert(s2.latches.lock_ready(c1.lock, cid));
        }
        assert(s2.ctx_ok(cid, c1));
        // `cid` is not in the pool: a pooled task's command is slotted in `s0`
        assert forall|i: int| 0 <= i < s0.sched_worker_pool.ready@.len() implies (#[trigger] s0.sched_worker_pool.ready@[i]).spec_cid() != cid by {
            assert(s0.slotted(s0.sched_worker_pool.ready@[i].spec_cid()));
        }
        // the entries pushed are `cid`'s, on its lock's hashes
        assert forall|h: u64, c: u64| #[trigger] s2.latches.queued(h, c) == s0.latches.queued(h, c) || (c == cid && c1.lock.hashes().contains(h)) by {
            if s2.latches.queued(h, c) && !s0.latches.queued(h, c) {
                let upto = c1.lock.owned_count + (if c1.lock.owned_count == c1.lock.hashes().len() { 0int } else { 1int });
                let j = choose|j: int| c0.lock.owned_count <= j < upto && j < c0.lock.hashes().len() && #[trigger] c0.lock.hashes()[j] == h && s0.latches.owner(h) != Some(cid);
                assert(c1.lock.hashes()[j] == h);
            }
        }
        assert(s2.task_slots@[idx]@.dom() =~= s0.task_slots@[idx]@.dom().insert(cid));
        s0.lemma_inv_mod_after_ctx(s2, cid, gcid, glock);
        // the count
        assert(s0.task_slots@[idx]@ =~= s2.task_slots@[idx]@.remove(cid));
        TxnSchedulerInner::<L>::lemma_count_remove(s2.task_slots@, s0.task_slots@, TASKS_SLOTS_NUM as int, idx, cid);
        // slotted as before, plus `cid`
        assert forall|c: u64| #[trigger] s2.slotted(c) == (s0.slotted(c) || c == cid) by {
            if id_index_spec(c) != idx { assert(s2.task_slots@[id_index_spec(c)] == s0.task_slots@[id_index_spec(c)]); }
        }
        // the other ready contexts: untouched, their pending hash's front (theirs) as before
        assert forall|c: u64| c != cid && #[trigger] s0.ready_ctx(c) implies s2.ready_ctx(c) && s2.ctx_of(c) == s0.ctx_of(c) by {
            if id_index_spec(c) != idx { assert(s2.task_slots@[id_index_spec(c)] == s0.task_slots@[id_index_spec(c)]); }
            let hp = s0.ctx_of(c).lock.hashes()[s0.ctx_of(c).lock.owned_count as int];
            assert(s2.latches.owner(hp) == s0.latches.owner(hp));
        }
    }

    /// [port, T2-3b, T9-hook] Upstream spawns, on the pool, a pre-check of the write with the engine (an early error
    /// reply if the region is gone) followed by a wait until the command's deadline (a `DeadlineExceeded` reply if
    /// the command is still parked then). Both are the host's asynchronous events: the hook records the parked
    /// command for the host, which may deliver either event through `host_deadline_exceeded` (roadmap §3.6 (a); the
    /// original body is in the pinned source, `scheduler.rs:682-737`).
    // [port, T2-3b, T3] the pool as the field path (`get_sched_pool` returns `&mut`, which the verifier does not take)
    fn fail_fast_or_check_deadline(&mut self, cid: u64, deadline: Deadline)
        ensures
            self.inner == (TxnSchedulerInner { sched_worker_pool: self.inner.sched_worker_pool, ..old(self).inner }),
            self.inner.sched_worker_pool.ready == old(self).inner.sched_worker_pool.ready,
            self.inner.sched_worker_pool.parked@ == old(self).inner.sched_worker_pool.parked@.push((cid, deadline)),
    {
        self.inner.sched_worker_pool.note_parked(cid, deadline);
    }

    /// [T2-3b] The contract of a wake-up: the woken context (`ready_ctx`) re-acquires and runs, is parked again, or is
    /// finished with a deadline error; the invariant holds afterwards, the other ready contexts are untouched, the pool
    /// only grew, no context was added.
    fn try_to_wake_up(&mut self, cid: u64, Tracked(outs): Tracked<&mut crate::protocol::ghost_log_io::IoRec<crate::ports::tikv::surface::store::Out>>)
        requires old(self).inner.sched_inv(), old(self).inner.ready_ctx(cid),
        ensures
            crate::ports::tikv::surface::store::replied(old(outs)@, outs@, None), // [TIO-1]
            self.inner.sched_inv(),
            self.inner.ctx_count() <= old(self).inner.ctx_count(),
            self.inner.id_alloc == old(self).inner.id_alloc,
            self.inner.latches.size == old(self).inner.latches.size, self.inner.latches.tok_id == old(self).inner.latches.tok_id,
            TxnSchedulerInner::others_ready_kept(old(self).inner, self.inner, cid),
            TxnSchedulerInner::pool_grew(old(self).inner, self.inner),
            TxnSchedulerInner::no_new_ctx(old(self).inner, self.inner),
            TxnSchedulerInner::cmds_kept(old(self).inner, self.inner),
            TxnSchedulerInner::exec_kept(old(self).inner, self.inner, cid),
        decreases old(self).inner.ctx_count(), 1int,
    {
        let ghost s0 = self.inner;
        proof { crate::ports::tikv::surface::store::lemma_replied_refl(outs@, None); } // [TIO-1]
        proof {
            lemma_slots_num();
            assert(s0.ctx_ok(cid, s0.ctx_of(cid)));
            assert(s0.cmd_of(cid) == Some(s0.ctx_of(cid).task.unwrap().spec_cmd()));
            // `cid` is not in the pool: a pooled task's context has no task, `cid`'s has one
            assert forall|i: int| 0 <= i < s0.sched_worker_pool.ready@.len() implies (#[trigger] s0.sched_worker_pool.ready@[i]).spec_cid() != cid by {
                assert(s0.ctx_of(s0.sched_worker_pool.ready@[i].spec_cid()).task is None);
            }
        }
        match self.inner.acquire_lock_on_wakeup(cid) {
            Ok(Some(task)) => {
                fail_point!("txn_scheduler_try_to_wake_up");
                let ghost s1 = self.inner;
                self.execute(task);
                proof {
                    s1.lemma_inv_mod_of_inv(cid, s1.ctx_of(cid).lock);
                    assert(cmd_covers(task.spec_cmd(), s1.ctx_of(cid).lock));
                    s1.lemma_enqueue_inv_mod(self.inner, task, cid, s1.ctx_of(cid).lock);
                    self.inner.lemma_inv_of_mod_slotted(cid);
                    assert(self.inner.sched_worker_pool.ready@.take(s0.sched_worker_pool.ready@.len() as int) =~= s0.sched_worker_pool.ready@);
                    Self::lemma_step_keeps_others(s0, self.inner, cid);
                    TxnSchedulerInner::<L>::lemma_count_same(s0.task_slots@, self.inner.task_slots@, TASKS_SLOTS_NUM as int);
                    // the live commands: `cid`'s moved from its context into the pool, the others untouched
                    TxnSchedulerInner::<L>::lemma_kept_frame(s0, self.inner, cid);
                    self.inner.lemma_pool_task(cid, s1.sched_worker_pool.ready@.len() as int);
                    assert(self.inner.cmd_of(cid) == s0.cmd_of(cid));
                }
            }
            Ok(None) => {
                proof {
                    assert(self.inner.sched_worker_pool.ready@.take(s0.sched_worker_pool.ready@.len() as int) =~= s0.sched_worker_pool.ready@);
                    Self::lemma_step_keeps_others(s0, self.inner, cid);
                    TxnSchedulerInner::<L>::lemma_count_same(s0.task_slots@, self.inner.task_slots@, TASKS_SLOTS_NUM as int);
                    assert(self.inner.cmd_of(cid) == s0.cmd_of(cid));
                }
            }
            // [port, T2-3b, T3] the spawn of the error reply (a stack-depth matter) run inline; the request source,
            // metadata and priority it carried (the spawn's resource tag) unused
            Err((_request_source, _metadata, _pri, err)) => {
                // Spawn the finish task to the pool to avoid stack overflow
                // when many queuing tasks fail successively.
                let ghost s1 = self.inner;
                proof {
                    let c1 = s1.ctx_of(cid);
                    // beyond its (now owned) pending hash `cid` is queued nowhere: `lock_ok` from the next index on, and
                    // the next index itself was beyond the old pending one (the queues did not change)
                    assert forall|j: int| c1.lock.owned_count <= j < c1.lock.hashes().len() implies
                        !s1.latches.queued(#[trigger] c1.lock.hashes()[j], cid) by {
                        if j == c1.lock.owned_count {
                            assert(!s0.latches.queued(s0.ctx_of(cid).lock.hashes()[j], cid));
                        }
                    }
                    assert(s1.sched_worker_pool.ready@.take(s0.sched_worker_pool.ready@.len() as int) =~= s0.sched_worker_pool.ready@);
                    Self::lemma_step_keeps_others(s0, s1, cid);
                    TxnSchedulerInner::<L>::lemma_count_same(s0.task_slots@, s1.task_slots@, TASKS_SLOTS_NUM as int);
                    assert(s1.cmd_of(cid) == s0.cmd_of(cid));
                    assert(TxnSchedulerInner::<L>::cmds_kept(s0, s1));
                }
                self.finish_with_err(cid, err, None, Tracked(outs));
                proof {
                    assert forall|c: u64| c != cid && #[trigger] s0.ready_ctx(c) implies self.inner.ready_ctx(c) && self.inner.ctx_of(c) == s0.ctx_of(c) by {
                        assert(s1.ready_ctx(c) && s1.ctx_of(c) == s0.ctx_of(c));
                    }
                    TxnSchedulerInner::<L>::lemma_pool_grew_trans(s0, s1, self.inner);
                    TxnSchedulerInner::<L>::lemma_cmds_kept_trans(s0, s1, self.inner);
                    TxnSchedulerInner::<L>::lemma_exec_kept_trans(s0, s1, self.inner, cid);
                }
            }
        }
    }

    /// [T2-3b] A step of `acquire_lock_on_wakeup` (and the enqueue after it) leaves the other ready contexts as they
    /// were: only `cid`'s context changed, and a hash's owner changed only from free to `cid`.
    proof fn lemma_step_keeps_others(s0: TxnSchedulerInner<L>, s1: TxnSchedulerInner<L>, cid: u64)
        requires
            s0.slots_ok(), s1.task_slots@.len() == TASKS_SLOTS_NUM,
            forall|s: int| 0 <= s < TASKS_SLOTS_NUM && s != id_index_spec(cid) ==> s1.task_slots@[s] == s0.task_slots@[s],
            s1.task_slots@[id_index_spec(cid)]@.dom() == s0.task_slots@[id_index_spec(cid)]@.dom(),
            forall|c2: u64| c2 != cid && #[trigger] s1.task_slots@[id_index_spec(cid)]@.contains_key(c2) ==>
                s1.task_slots@[id_index_spec(cid)]@[c2] == s0.task_slots@[id_index_spec(cid)]@[c2],
            forall|h: u64| #[trigger] s1.latches.owner(h) == s0.latches.owner(h)
                || (s0.latches.owner(h) is None && s1.latches.owner(h) == Some(cid)),
        ensures TxnSchedulerInner::others_ready_kept(s0, s1, cid), TxnSchedulerInner::no_new_ctx(s0, s1),
    {
        lemma_slots_num();
        assert forall|c: u64| c != cid && #[trigger] s0.ready_ctx(c) implies s1.ready_ctx(c) && s1.ctx_of(c) == s0.ctx_of(c) by {
            if id_index_spec(c) != id_index_spec(cid) { assert(s1.task_slots@[id_index_spec(c)] == s0.task_slots@[id_index_spec(c)]); }
            let hp = s0.ctx_of(c).lock.hashes()[s0.ctx_of(c).lock.owned_count as int];
            assert(s1.latches.owner(hp) == s0.latches.owner(hp));
        }
        assert forall|c: u64| #[trigger] s1.slotted(c) implies s0.slotted(c) by {
            if id_index_spec(c) != id_index_spec(cid) { assert(s1.task_slots@[id_index_spec(c)] == s0.task_slots@[id_index_spec(c)]); }
        }
    }

    #[verifier::external_body] // [port, T2-3b] verified in T2-3b (iii)
    fn schedule_awakened_pessimistic_locks(
        &mut self,
        specified_cid: Option<u64>,
        prepared_latches: Option<Lock>,
        mut awakened_entries: SVec<Box<LockWaitEntry>>,
    ) {
        // [port, T2, T9-stub] the pessimistic path (`woken_up_resumable_lock_requests` is empty under the gate)
        unreachable!("outside the gate: the pessimistic path")
    }

    // pub for test
    // [port, T2-3b, T9-syntax] `&mut`: the pool's queues are plain here (the mutexes made explicit)
    #[verifier::external_body] // [port, T2-3b] verified in T2-3b (iii)
    pub fn get_sched_pool(&mut self) -> &mut SchedPool {
        &mut self.inner.sched_worker_pool
    }

    /// Calls the callback with an error.
    // [port, T2-3b, T3] the generic error (`ER: Into<StorageError>`) as `StorageError`: the callers convert
    /// [T2-3b] The contract: `cid` is slotted, not in the pool, and queued nowhere from its `owned_count` on (an executing
    /// command holding all its latches, or a woken one whose deadline passed with the pending hash taken); afterwards it
    /// is gone, the invariant holds, the other ready contexts are untouched, the pool only grew.
    pub(crate) fn finish_with_err(&mut self, cid: u64, err: StorageError, sched_details: Option<&SchedulerDetails>,
        Tracked(outs): Tracked<&mut crate::protocol::ghost_log_io::IoRec<crate::ports::tikv::surface::store::Out>>) // [TIO-1]
        requires
            old(self).inner.sched_inv(), old(self).inner.slotted(cid),
            forall|i: int| 0 <= i < old(self).inner.sched_worker_pool.ready@.len() ==> (#[trigger] old(self).inner.sched_worker_pool.ready@[i]).spec_cid() != cid,
            forall|j: int| old(self).inner.ctx_of(cid).lock.owned_count <= j < old(self).inner.ctx_of(cid).lock.hashes().len() ==>
                !old(self).inner.latches.queued(#[trigger] old(self).inner.ctx_of(cid).lock.hashes()[j], cid),
        ensures
            self.inner.sched_inv(), !self.inner.slotted(cid),
            self.inner.ctx_count() < old(self).inner.ctx_count(),
            self.inner.id_alloc == old(self).inner.id_alloc,
            self.inner.latches.size == old(self).inner.latches.size, self.inner.latches.tok_id == old(self).inner.latches.tok_id,
            TxnSchedulerInner::others_ready_kept(old(self).inner, self.inner, cid),
            TxnSchedulerInner::pool_grew(old(self).inner, self.inner),
            TxnSchedulerInner::no_new_ctx(old(self).inner, self.inner),
            TxnSchedulerInner::cmds_kept(old(self).inner, self.inner),
            TxnSchedulerInner::exec_kept(old(self).inner, self.inner, cid),
            crate::ports::tikv::surface::store::replied(old(outs)@, outs@, None), // [TIO-1] the error, and the woken commands' errors
        decreases old(self).inner.ctx_count(), 0int,
    {
        debug!("write command finished with error"; "cid" => cid);
        let ghost o0 = outs@; // [TIO-1]
        let ghost s0 = self.inner;
        let ghost c0 = s0.ctx_of(cid);
        proof { lemma_slots_num(); assert(s0.ctx_ok(cid, c0)); }
        let tctx = self.inner.dequeue_task_context(cid);
        let ghost s1 = self.inner;
        proof {
            s0.lemma_dequeue_inv(s1, cid);
            assert(s1.sched_worker_pool.ready@.take(s0.sched_worker_pool.ready@.len() as int) =~= s0.sched_worker_pool.ready@);
            assert forall|c: u64| #[trigger] s1.slotted(c) implies s0.slotted(c) by {
                if id_index_spec(c) != id_index_spec(cid) { assert(s1.task_slots@[id_index_spec(c)] == s0.task_slots@[id_index_spec(c)]); }
            }
            // the live commands: `cid`'s gone (dequeued, not pooled), the others untouched
            TxnSchedulerInner::<L>::lemma_kept_frame(s0, s1, cid);
            assert(!s1.pooled(cid));
            assert(s1.cmd_of(cid) is None);
            assert(TxnSchedulerInner::<L>::cmds_kept(s0, s1));
        }
        // [port, T2-3b, T3] the context's fields taken apart (the verifier moves no field out of a struct piecemeal)
        let TaskContext { lock, cb, woken_up_resumable_lock_requests, toks, tag, .. } = tctx;

        SCHED_STAGE_COUNTER_VEC.get(tag).error.inc();

        let pr = ProcessResult::Failed {
            err, // [port, T2-3b, T3] `StorageError::from(err)` is the identity here
        };
        if let Some(details) = sched_details {
            let req_info = GLOBAL_TRACKERS.with_tracker(details.tracker, |tracker: &mut Tracker| {
                let now = Instant::now();
                // [port, T2-3b, T3] the `Duration` chain as one nanosecond call; the sum saturating (metrics)
                tracker.metrics.scheduler_process_nanos = now
                    .saturating_nanos_since(details.start_instant)
                    .saturating_sub(details.async_snapshot_nanos);
                tracker.metrics.scheduler_throttle_nanos =
                    details.flow_control_nanos.saturating_add(details.quota_limit_delay_nanos);
                tracker.req_info.cid // [port, T2-3b, T3] the request info's cid in place of its clone (the value feeds a debug line only)
            });
            debug!("write command finished with error"; "cid" => cid, "pr" => ?&pr, "req_info" => ?req_info);
        }
        let ghost had_cb = cb is Some; // [TIO-1]
        if let Some(cb) = cb {
            cb.execute_recorded(pr, Ghost(None), Tracked(outs)); // [port, SR] `execute`: an error, no reply recorded
        }
        let ghost o1 = outs@; // [TIO-1]
        proof { if !had_cb { crate::ports::tikv::surface::store::lemma_replied_refl(o0, None); } } // [TIO-1] with a callback, the wrapper's `replied`

        if !woken_up_resumable_lock_requests.is_empty() {
            self.put_back_lock_wait_entries(woken_up_resumable_lock_requests);
        }
        self.release_latches(lock, cid, None, toks, Tracked(outs));
        proof {
            crate::ports::tikv::surface::store::lemma_replied_trans(o0, o1, outs@, None, None); // [TIO-1]
            // a context ready before is untouched by the dequeue (its context and the latches are as they were) and by the release
            assert forall|c: u64| c != cid && #[trigger] s0.ready_ctx(c) implies self.inner.ready_ctx(c) && self.inner.ctx_of(c) == s0.ctx_of(c) by {
                if id_index_spec(c) != id_index_spec(cid) { assert(s1.task_slots@[id_index_spec(c)] == s0.task_slots@[id_index_spec(c)]); }
                assert(s1.ready_ctx(c) && s1.ctx_of(c) == s0.ctx_of(c));
            }
            TxnSchedulerInner::<L>::lemma_pool_grew_trans(s0, s1, self.inner);
            TxnSchedulerInner::<L>::lemma_cmds_kept_trans(s0, s1, self.inner);
            TxnSchedulerInner::<L>::lemma_exec_kept_trans(s0, s1, self.inner, cid);
        }
    }

    /// [port, T2-3b, T3] the iterator-generic parameter made concrete (its one call site's type); [T9-stub] the pessimistic
    /// lock-wait queues: unreachable under the gate (the lists are empty), which every call site proves
    #[verifier::external_body]
    fn put_back_lock_wait_entries(&mut self, entries: SVec<Box<LockWaitEntry>>)
        requires false,
    {
        for entry in entries.into_iter() {
            // TODO: Do not pass `default` as the lock info. Here we need another method
            // `put_back_lock_wait`, which doesn't require updating lock info and
            // additionally checks if the lock wait entry is already canceled.
            self.inner
                .lock_wait_queues
                .push_lock_wait(entry, Default::default());
        }
    }

    /// Event handler for the success of read.
    ///
    /// If a next command is present, continues to execute; otherwise, delivers
    /// the result to the callback.
    /// [T2-3b] The contract of a read's finish: `cid` executing (slotted, its task taken, so all its latches held;
    /// not in the pool; its callback owned by this path), a cid left to generate; afterwards `cid` is gone and the
    /// invariant holds (a chained command may have been scheduled).
    pub(crate) fn on_read_finished(&mut self, cid: u64, pr: ProcessResult, tag: CommandKind, Tracked(outs): Tracked<&mut crate::protocol::ghost_log_io::IoRec<crate::ports::tikv::surface::store::Out>>) // [TIO-1]
        requires
            old(self).inner.sched_inv(), old(self).inner.slotted(cid),
            old(self).inner.ctx_of(cid).task is None, old(self).inner.ctx_of(cid).cb is Some,
            forall|i: int| 0 <= i < old(self).inner.sched_worker_pool.ready@.len() ==> (#[trigger] old(self).inner.sched_worker_pool.ready@[i]).spec_cid() != cid,
            old(self).inner.id_alloc < 0xFFFF_FFFF_FFFF_FFFFu64,
        ensures
            self.inner.sched_inv(), !self.inner.slotted(cid),
            self.inner.ctx_count() <= old(self).inner.ctx_count(),
            self.inner.id_alloc >= old(self).inner.id_alloc,
            self.inner.latches.size == old(self).inner.latches.size, self.inner.latches.tok_id == old(self).inner.latches.tok_id,
            TxnSchedulerInner::pool_grew(old(self).inner, self.inner),
            !(pr is NextCommand) ==> TxnSchedulerInner::cmds_kept(old(self).inner, self.inner),
            TxnSchedulerInner::exec_kept(old(self).inner, self.inner, cid),
            crate::ports::tikv::surface::store::replied(old(outs)@, outs@, None), // [TIO-1] a read command's result (no reply the spec observes here)
    {
        SCHED_STAGE_COUNTER_VEC.get(tag).read_finish.inc();
        let ghost o0 = outs@; // [TIO-1]
        proof { crate::ports::tikv::surface::store::lemma_replied_refl(o0, None); }

        debug!("read command finished"; "cid" => cid);
        let ghost s0 = self.inner;
        let ghost c0 = s0.ctx_of(cid);
        proof { lemma_slots_num(); assert(s0.ctx_ok(cid, c0)); }
        let tctx = self.inner.dequeue_task_context(cid);
        let ghost s1 = self.inner;
        proof {
            s0.lemma_dequeue_inv(s1, cid);
            assert(s1.sched_worker_pool.ready@.take(s0.sched_worker_pool.ready@.len() as int) =~= s0.sched_worker_pool.ready@);
        }
        // [port, T2-3b, T3] the context's fields taken apart (the verifier moves no field out of a struct piecemeal)
        let TaskContext { lock, cb, toks, .. } = tctx;
        proof { Self::lemma_dequeued_kept(s0, s1, cid); }
        if let ProcessResult::NextCommand { cmd } = pr {
            SCHED_STAGE_COUNTER_VEC.get(tag).next_cmd.inc();
            let task = Task::force_create(self.inner.gen_id(), cmd);
            proof { Self::lemma_fresh_cid(s1, cid, lock, task.spec_cid()); }
            self.schedule_command(task, cb.unwrap(), None, Ghost(cid), Ghost(lock));
            proof {
                TxnSchedulerInner::<L>::lemma_pool_grew_trans(s0, s1, self.inner);
                TxnSchedulerInner::<L>::lemma_exec_kept_nonexec(s1, self.inner, task.spec_cid(), cid);
                TxnSchedulerInner::<L>::lemma_exec_kept_trans(s0, s1, self.inner, cid);
            }
        } else {
            cb.unwrap().execute_recorded(pr, Ghost(None), Tracked(outs)); // [port, SR] `execute`: a read command's result, no reply recorded here
        }
        let ghost o1 = outs@; // [TIO-1]
        let ghost s2 = self.inner;
        proof { Self::lemma_release_ready(s0, s1, s2, cid, lock); }
        self.release_latches(lock, cid, None, toks, Tracked(outs));
        proof {
            crate::ports::tikv::surface::store::lemma_replied_trans(o0, o1, outs@, None, None); // [TIO-1]
            TxnSchedulerInner::<L>::lemma_pool_grew_trans(s0, s2, self.inner);
            TxnSchedulerInner::<L>::lemma_exec_kept_trans(s0, s2, self.inner, cid);
            if !(pr is NextCommand) {
                TxnSchedulerInner::<L>::lemma_cmds_kept_trans(s0, s2, self.inner);
            }
        }
    }

    /// [T2-3c] A finishing command dequeued (`s0` → `s1`): its command is gone (it is not pooled), the other live
    /// commands and the executing contexts untouched.
    proof fn lemma_dequeued_kept(s0: TxnSchedulerInner<L>, s1: TxnSchedulerInner<L>, cid: u64)
        requires
            s0.sched_inv(), s0.slotted(cid),
            forall|i: int| 0 <= i < s0.sched_worker_pool.ready@.len() ==> (#[trigger] s0.sched_worker_pool.ready@[i]).spec_cid() != cid,
            s1.task_slots@.len() == TASKS_SLOTS_NUM,
            s1.task_slots@[id_index_spec(cid)]@ == s0.task_slots@[id_index_spec(cid)]@.remove(cid),
            forall|s: int| 0 <= s < TASKS_SLOTS_NUM && s != id_index_spec(cid) ==> s1.task_slots@[s] == s0.task_slots@[s],
            s1.sched_worker_pool == s0.sched_worker_pool,
        ensures TxnSchedulerInner::cmds_kept(s0, s1), TxnSchedulerInner::exec_kept(s0, s1, cid),
    {
        lemma_slots_num();
        assert(s1.sched_worker_pool.ready@.take(s0.sched_worker_pool.ready@.len() as int) =~= s0.sched_worker_pool.ready@);
        TxnSchedulerInner::<L>::lemma_kept_frame(s0, s1, cid);
        assert(!s1.pooled(cid));
        assert(s1.cmd_of(cid) is None);
    }

    /// [T2-3b] A cid above the allocator (one about to be generated) is fresh in the state `s` before the generation:
    /// unslotted, queued nowhere, not the one being finished (`cid`, generated earlier).
    proof fn lemma_fresh_cid(s: TxnSchedulerInner<L>, cid: u64, lock: Lock, fresh: u64)
        requires s.sched_inv_except(cid, lock), cid <= s.id_alloc, fresh > s.id_alloc,
        ensures !s.slotted(fresh), forall|h: u64| !s.latches.queued(h, fresh), fresh != cid,
    {
        lemma_slots_num();
        if s.slotted(fresh) { assert(fresh <= s.id_alloc); }
        assert forall|h: u64| !s.latches.queued(h, fresh) by {
            if s.latches.queued(h, fresh) { assert(s.slotted(fresh) || fresh == cid); }
        }
    }

    /// [T2-3b] The release's precondition after a finishing command's dequeue (`s0` → `s1`) and the scheduler's
    /// steps since (`s1` → `s2`: a chained command scheduled, or nothing): `cid`, which held all its latches, is still
    /// at their front with its tokens collected, and is queued nowhere else.
    proof fn lemma_release_ready(s0: TxnSchedulerInner<L>, s1: TxnSchedulerInner<L>, s2: TxnSchedulerInner<L>, cid: u64, lock: Lock)
        requires
            s0.sched_inv(), s0.slotted(cid), lock == s0.ctx_of(cid).lock, lock.owned_count == lock.hashes().len(),
            s1.sched_inv_except(cid, lock), s1.latches == s0.latches,
            s2.inv_mod(cid, lock), !s2.slotted(cid),
            s2.latches.tok_id == s1.latches.tok_id,
            forall|h: u64| #[trigger] s2.latches.owner(h) == s1.latches.owner(h) || s1.latches.owner(h) is None,
            forall|h: u64| s1.latches.collected(h) ==> #[trigger] s2.latches.collected(h),
            forall|h: u64, c: u64| #[trigger] s2.latches.queued(h, c) == s1.latches.queued(h, c) || c != cid,
        ensures
            s2.sched_inv_except(cid, lock), lock.wf(),
            forall|j: int| 0 <= j < lock.owned_count ==>
                s2.latches.owner(#[trigger] lock.hashes()[j]) == Some(cid) && s2.latches.collected(lock.hashes()[j]),
            forall|j: int| lock.owned_count <= j < lock.hashes().len() ==> !s2.latches.queued(#[trigger] lock.hashes()[j], cid),
    {
        lemma_slots_num();
        assert(s0.ctx_ok(cid, s0.ctx_of(cid)));
        assert(s0.latches.lock_ok(lock, cid));
        assert forall|j: int| 0 <= j < lock.owned_count implies
            s2.latches.owner(#[trigger] lock.hashes()[j]) == Some(cid) && s2.latches.collected(lock.hashes()[j]) by {
            assert(s1.latches.owner(lock.hashes()[j]) == Some(cid));
        }
    }

    /// Event handler for the success of write.
    /// [T2-3b] The contract: as `on_read_finished` (`cid` executing, its callback owned by this path), the outcome
    /// determined (the host contract: `is_undetermined_error`), a result to reply with, no pessimistic locks acquired
    /// (the gate); afterwards `cid` is gone and the invariant holds (a chained command may have been scheduled).
    pub(crate) fn on_write_finished(
        &mut self,
        cid: u64,
        pr: Option<ProcessResult>,
        result: EngineResult<()>,
        lock_guards: Vec<KeyHandleGuard>,
        pipelined: bool,
        async_apply_prewrite: bool,
        new_acquired_locks: Vec<kvrpcpb::LockInfo>,
        known_txn_status: Vec<(TimeStamp, TimeStamp)>,
        tag: CommandKind,
        request_source: &str,
        metadata: TaskMetadata<'_>,
        sched_details: &SchedulerDetails,
        Ghost(rep): Ghost<Option<crate::ports::tikv::surface::store::Reply>>, // [port, SR] the reply the step recorded, if any
        Tracked(outs): Tracked<&mut crate::protocol::ghost_log_io::IoRec<crate::ports::tikv::surface::store::Out>>, // [TIO-1] the send record
        Tracked(cached): Tracked<&mut crate::protocol::ghost_log_io::IoRec<(TimeStamp, TimeStamp)>>, // [TCH-5] the status cache's record
    )
        requires
            // [SR] a recorded reply goes with a successful write whose result is given here and says what it says
            rep is Some ==> (result is Ok && pr is Some && crate::ports::tikv::surface::store::reply_says(pr.unwrap(), rep)),
            old(self).inner.sched_inv(), old(self).inner.slotted(cid),
            old(self).inner.ctx_of(cid).task is None, old(self).inner.ctx_of(cid).cb is Some,
            forall|i: int| 0 <= i < old(self).inner.sched_worker_pool.ready@.len() ==> (#[trigger] old(self).inner.sched_worker_pool.ready@[i]).spec_cid() != cid,
            old(self).inner.id_alloc < 0xFFFF_FFFF_FFFF_FFFFu64,
            result is Err ==> !undetermined(result->Err_0),
            result is Ok ==> (pr is Some || old(self).inner.ctx_of(cid).pr is Some),
        ensures
            self.inner.sched_inv(), !self.inner.slotted(cid),
            self.inner.ctx_count() <= old(self).inner.ctx_count(),
            self.inner.id_alloc >= old(self).inner.id_alloc,
            self.inner.latches.size == old(self).inner.latches.size, self.inner.latches.tok_id == old(self).inner.latches.tok_id,
            TxnSchedulerInner::pool_grew(old(self).inner, self.inner),
            // [T2-3c] no chained command (the reply is not `NextCommand`): the live commands are kept
            ((pr is Some ==> !(pr.unwrap() is NextCommand)) && (old(self).inner.ctx_of(cid).pr is Some ==> !(old(self).inner.ctx_of(cid).pr.unwrap() is NextCommand)))
                ==> TxnSchedulerInner::cmds_kept(old(self).inner, self.inner) && self.inner.id_alloc == old(self).inner.id_alloc,
            TxnSchedulerInner::exec_kept(old(self).inner, self.inner, cid),
            crate::ports::tikv::surface::store::replied(old(outs)@, outs@, rep), // [TIO-1] its reply (none if it chains a command), then the woken commands' errors
            // [TCH-5] the cache was handed the statuses a successful write reports, in order, and nothing else
            cached@ == old(cached)@ + crate::ports::tikv::surface::store::cache_gain(result is Ok, known_txn_status@),
    {
        let ghost o0 = outs@; // [TIO-1]
        let ghost c0 = cached@; // [TCH-5]
        proof { assert(c0 + Seq::<(TimeStamp, TimeStamp)>::empty() =~= c0); }
        proof { crate::ports::tikv::surface::store::lemma_replied_refl(o0, rep); }
        // TODO: Does async apply prewrite worth a special metric here?
        if pipelined {
            SCHED_STAGE_COUNTER_VEC
                .get(tag)
                .pipelined_write_finish
                .inc();
        } else if async_apply_prewrite {
            SCHED_STAGE_COUNTER_VEC
                .get(tag)
                .async_apply_prewrite_finish
                .inc();
        } else {
            SCHED_STAGE_COUNTER_VEC.get(tag).write_finish.inc();
        }

        debug!("write_command_finished";
            "req_info" => TrackerTokenArray::new(&[sched_details.tracker]),
            "cid" => ?cid,
            "pipelined" => ?pipelined,
            "async_apply_prewrite" => ?async_apply_prewrite
        );
        drop(lock_guards);

        if result.is_ok() && !known_txn_status.is_empty() {
            // Update cache before calling the callback.
            // Reversing the order can lead to test failures as the cache may still
            // remain not updated after receiving signal from the callback.
            let now = std::time::SystemTime::now();
            // [port, T2-3b, T3] `for (start_ts, commit_ts) in known_txn_status` as an index loop
            let mut k: usize = 0;
            while k < known_txn_status.len()
                invariant *self == *old(self),
                    0 <= k <= known_txn_status@.len(), cached@ == c0 + known_txn_status@.take(k as int), // [TCH-5]
                decreases known_txn_status@.len() - k,
            {
                let (start_ts, commit_ts) = known_txn_status[k];
                self.inner
                    .txn_status_cache
                    .insert_committed(start_ts, commit_ts, now);
                proof { // [TCH-5] the status crosses to the cache
                    cached.cross(seq![(start_ts, commit_ts)]);
                    assert(known_txn_status@.take(k as int + 1) =~= known_txn_status@.take(k as int) + seq![(start_ts, commit_ts)]);
                    assert(cached@ =~= c0 + known_txn_status@.take(k as int + 1));
                }
                k += 1;
            }
            proof { assert(known_txn_status@.take(k as int) =~= known_txn_status@); }
        } else {
            proof { if result is Ok { assert(c0 + known_txn_status@ =~= c0); } }
        }

        let ghost s0 = self.inner;
        let ghost c0 = s0.ctx_of(cid);
        proof { lemma_slots_num(); assert(s0.ctx_ok(cid, c0)); }
        let tctx = self.inner.dequeue_task_context(cid);
        let ghost s1 = self.inner;
        proof {
            s0.lemma_dequeue_inv(s1, cid);
            assert(s1.sched_worker_pool.ready@.take(s0.sched_worker_pool.ready@.len() as int) =~= s0.sched_worker_pool.ready@);
        }
        // [port, T2-3b, T3] the context's fields taken apart (the verifier moves no field out of a struct piecemeal)
        let TaskContext { lock, cb, pr: tctx_pr, woken_up_resumable_lock_requests, toks, .. } = tctx;
        proof { Self::lemma_dequeued_kept(s0, s1, cid); }
        let ghost pr_in = pr;

        let mut do_wake_up = !woken_up_resumable_lock_requests.is_empty();
        // If pipelined pessimistic lock or async apply prewrite takes effect, it's not
        // guaranteed that the proposed or committed callback is surely invoked, which
        // takes and invokes `tctx.cb(tctx.pr)`.
        if let Some(cb) = cb {
            let pr = match result {
                // [port, T2-3b, T3] `pr.or(tctx.pr).unwrap()` as a match
                Ok(()) => match pr { Some(p) => p, None => tctx_pr.unwrap() },
                Err(e) => {
                    if !Self::is_undetermined_error(&e) {
                        do_wake_up = false;
                    } else {
                        // [port, T2-3b, T3] `panic!("undetermined error: ..")` as the unreachable helper
                        panic_undetermined();
                    }
                    ProcessResult::Failed {
                        err: StorageError::from(e),
                    }
                }
            };
            let ghost chained = pr is NextCommand;
            if let ProcessResult::NextCommand { cmd } = pr {
                SCHED_STAGE_COUNTER_VEC.get(tag).next_cmd.inc();
                let task = Task::force_create(self.inner.gen_id(), cmd);
                proof { Self::lemma_fresh_cid(s1, cid, lock, task.spec_cid()); }
                self.schedule_command(task, cb, None, Ghost(cid), Ghost(lock));
                proof {
                    TxnSchedulerInner::<L>::lemma_pool_grew_trans(s0, s1, self.inner);
                    TxnSchedulerInner::<L>::lemma_exec_kept_nonexec(s1, self.inner, task.spec_cid(), cid);
                    TxnSchedulerInner::<L>::lemma_exec_kept_trans(s0, s1, self.inner, cid);
                    // a chained command came from the reply given or the context's
                    assert((pr_in is Some && pr_in.unwrap() is NextCommand) || (c0.pr is Some && c0.pr.unwrap() is NextCommand));
                }
            } else {
                GLOBAL_TRACKERS.with_tracker(sched_details.tracker, |tracker: &mut Tracker| {
                    let now = Instant::now();
                    // [port, T2-3b, T3] the `Duration` chain as one nanosecond call; the sum saturating (metrics)
                    tracker.metrics.scheduler_process_nanos = now
                        .saturating_nanos_since(sched_details.start_instant)
                        .saturating_sub(sched_details.async_snapshot_nanos);
                    tracker.metrics.scheduler_throttle_nanos =
                        sched_details.flow_control_nanos.saturating_add(sched_details.quota_limit_delay_nanos);
                });
                cb.execute_recorded(pr, Ghost(rep), Tracked(outs)); // [port, SR] `execute`: the result is what the recorded reply says
            }
        } else {
            // [port, T2-3b, T3] `assert!(pipelined || async_apply_prewrite)` as the unreachable helper
            unreachable_cb_taken();
        }

        self.on_acquired_locks_finished(request_source, metadata, new_acquired_locks);

        if do_wake_up {
            // [port, T2-3b, T3] the pessimistic wake-up (a chained lock-wait command scheduled under `cid`'s latches),
            // as one call: unreachable under the gate (the list is empty)
            self.wake_pessimistic_port(lock, cid, toks, woken_up_resumable_lock_requests, Tracked(outs));
        } else {
            if !woken_up_resumable_lock_requests.is_empty() {
                self.put_back_lock_wait_entries(woken_up_resumable_lock_requests);
            }
            let ghost s2 = self.inner;
            let ghost o1 = outs@; // [TIO-1]
            proof { Self::lemma_release_ready(s0, s1, s2, cid, lock); }
            self.release_latches(lock, cid, None, toks, Tracked(outs));
            proof {
                crate::ports::tikv::surface::store::lemma_replied_trans(o0, o1, outs@, rep, None); // [TIO-1]
                TxnSchedulerInner::<L>::lemma_pool_grew_trans(s0, s2, self.inner);
                TxnSchedulerInner::<L>::lemma_exec_kept_trans(s0, s2, self.inner, cid);
                if (pr_in is Some ==> !(pr_in.unwrap() is NextCommand)) && (c0.pr is Some ==> !(c0.pr.unwrap() is NextCommand)) {
                    assert(TxnSchedulerInner::<L>::cmds_kept(s1, s2));
                    TxnSchedulerInner::<L>::lemma_cmds_kept_trans(s0, s1, s2);
                    TxnSchedulerInner::<L>::lemma_cmds_kept_trans(s0, s2, self.inner);
                }
            }
        }
    }

    /// [port, T2-3b, T9-stub] the pessimistic wake-up branch of `on_write_finished`, verbatim: unreachable under the gate
    /// (`woken_up_resumable_lock_requests` is empty, the invariant's `ctx_ok`)
    #[verifier::external_body]
    fn wake_pessimistic_port(&mut self, lock: Lock, cid: u64, toks: Tracked<Toks>, woken_up_resumable_lock_requests: SVec<Box<LockWaitEntry>>,
        Tracked(outs): Tracked<&mut crate::protocol::ghost_log_io::IoRec<crate::ports::tikv::surface::store::Out>>) // [TIO-1]
        requires false,
    {
        let next_cid = self.inner.gen_id();
        let mut next_latches =
            Self::gen_latches_for_lock_wait_entries(woken_up_resumable_lock_requests.iter());

        self.release_latches(lock, cid, Some((next_cid, &next_latches)), toks, Tracked(outs));

        next_latches.force_assume_acquired();
        self.schedule_awakened_pessimistic_locks(
            Some(next_cid),
            Some(next_latches),
            woken_up_resumable_lock_requests,
        );
    }

    // Return true if raftstore returns error and the underlying write status could
    // not be decided.
    /// [T2-3b] The engine's error kind, read off the opaque error (`undetermined`: the host contract's name for it).
    #[verifier::external_body] // [port, T2-3b, T9-call] a match on the engine's error kind (an opaque type)
    fn is_undetermined_error(e: &crate::ports::tikv::storage::kv::Error) -> (r: bool)
        ensures r == undetermined(*e),
    {
        if let crate::ports::tikv::storage::kv::ErrorInner::Undetermined(err_msg) = &*(e.0) {
            error!(
                "undetermined error is encountered, exit the tikv-server msg={:?}",
                err_msg
            );
            true
        } else {
            false
        }
    }

    fn early_response(
        cid: u64,
        cb: SchedulerTaskCallback,
        pr: ProcessResult,
        tag: CommandKind,
        stage: CommandStageKind,
        Ghost(rep): Ghost<Option<crate::ports::tikv::surface::store::Reply>>, // [port, SR] the reply the step recorded, if any
        Tracked(outs): Tracked<&mut crate::protocol::ghost_log_io::IoRec<crate::ports::tikv::surface::store::Out>>, // [TIO-1]
    )
        requires crate::ports::tikv::surface::store::reply_says(pr, rep),
        ensures // [TIO-1], [TIO-4c] the record gained what crossed
            crate::protocol::ghost_log_io::sent_gains(old(outs)@, outs@,
                seq![crate::ports::tikv::surface::store::Out { handed: crate::ports::tikv::surface::store::Handed::Result { pr }, rep }]),
    {
        debug!("early return response"; "cid" => cid);
        SCHED_STAGE_COUNTER_VEC.get(tag).get(stage).inc();
        cb.execute_recorded(pr, Ghost(rep), Tracked(outs)); // [port, SR] `execute`
        // It won't release locks here until write finished.
    }

    /// [TIO-4] `early_response` for the concurrent host's pipelined path: the hand-over through the concurrent wrapper.
    fn early_response_c(
        cid: u64,
        cb: SchedulerTaskCallback,
        pr: ProcessResult,
        tag: CommandKind,
        stage: CommandStageKind,
        Ghost(rep): Ghost<Option<crate::ports::tikv::surface::store::Reply>>,
        Tracked(inv): Tracked<&super::sched_ghost::SchedInv>, Tracked(tk): Tracked<Option<vstd::resource::imap::GhostIPointsTo<nat, crate::ports::tikv::surface::store::Reply>>>, // [TIO-4]
    )
        requires
            crate::ports::tikv::surface::store::reply_says(pr, rep),
            (rep is Some) == (tk is Some),
            tk is Some ==> tk->Some_0.id() == inv.constant().pend_id && tk->Some_0.value() == rep->Some_0,
    {
        debug!("early return response"; "cid" => cid);
        SCHED_STAGE_COUNTER_VEC.get(tag).get(stage).inc();
        cb.execute_recorded_c(pr, Ghost(rep), Tracked(inv), Tracked(tk));
    }

    /// If the task has expired, return `true` and call the callback of
    /// the task with a `DeadlineExceeded` error.
    /// [T2-3b] The contract: the task's command is executing (slotted, its task taken, not in the pool); if its deadline
    /// passed it is finished with the error and gone, otherwise nothing changed.
    #[inline]
    pub(crate) fn check_task_deadline_exceeded(
        &mut self,
        task: &Task,
        sched_details: Option<&SchedulerDetails>,
        Tracked(outs): Tracked<&mut crate::protocol::ghost_log_io::IoRec<crate::ports::tikv::surface::store::Out>>, // [TIO-1]
    ) -> (r: bool)
        requires
            old(self).inner.sched_inv(), task.has_cmd(), old(self).inner.slotted(task.spec_cid()),
            old(self).inner.ctx_of(task.spec_cid()).task is None,
            forall|i: int| 0 <= i < old(self).inner.sched_worker_pool.ready@.len() ==> (#[trigger] old(self).inner.sched_worker_pool.ready@[i]).spec_cid() != task.spec_cid(),
        ensures
            self.inner.sched_inv(),
            self.inner.id_alloc == old(self).inner.id_alloc,
            self.inner.latches.size == old(self).inner.latches.size, self.inner.latches.tok_id == old(self).inner.latches.tok_id,
            TxnSchedulerInner::pool_grew(old(self).inner, self.inner),
            r ==> !self.inner.slotted(task.spec_cid()) && self.inner.ctx_count() < old(self).inner.ctx_count(),
            !r ==> *self == *old(self),
            TxnSchedulerInner::cmds_kept(old(self).inner, self.inner),
            TxnSchedulerInner::exec_kept(old(self).inner, self.inner, task.spec_cid()),
            crate::ports::tikv::surface::store::replied(old(outs)@, outs@, None), !r ==> outs@ == old(outs)@, // [TIO-1] the deadline error, and the woken commands'
    {
        proof { crate::ports::tikv::surface::store::lemma_replied_refl(outs@, None); } // [TIO-1]
        if let Err(e) = task.cmd().deadline().check() {
            proof {
                lemma_slots_num();
                let c0 = self.inner.ctx_of(task.spec_cid());
                assert(self.inner.ctx_ok(task.spec_cid(), c0));
            }
            self.finish_with_err(task.cid(), StorageError::from(e), sched_details, Tracked(outs)); // [port, T2-3b, T3] the conversion at the caller
            true
        } else {
            proof {
                assert(self.inner.sched_worker_pool.ready@.take(self.inner.sched_worker_pool.ready@.len() as int) =~= self.inner.sched_worker_pool.ready@);
            }
            false
        }
    }

    #[verifier::external_body] // [port, T2-3b] verified in T2-3b (iii)
    pub fn get_txn_status_cache(&self) -> Arc<TxnStatusCache> {
        self.inner.txn_status_cache.clone()
    }
}
/// [port, T2-3b, T9-stub] the pessimistic-lock bookkeeping after a write (an `async` block inside: outside `verus!`):
/// with no lock acquired it returns at once, the scheduler untouched (its first line; the gate admits no other call)
pub assume_specification<E: Engine, L: LockManager>[ TxnScheduler::<E, L>::on_acquired_locks_finished ](
    s: &mut TxnScheduler<E, L>, request_source: &str, metadata: TaskMetadata<'_>, new_acquired_locks: Vec<kvrpcpb::LockInfo>)
    ensures *s == *old(s);
} // verus!

// [port, T2-3b] members outside `verus!` (an `async` block, iterator-generic parameters, a `&mut` return): the
// pessimistic-lock paths and the slot accessor; reached from `external_body` bodies only
#[verifier::external]

impl<E: Engine, L: LockManager> TxnScheduler<E, L> {
    fn gen_latches_for_lock_wait_entries<'a>(
        entries: impl IntoIterator<Item = &'a Box<LockWaitEntry>>,
    ) -> Lock {
        Lock::new(entries.into_iter().map(|entry| &entry.key))
    }

    fn on_acquired_locks_finished(
        &mut self,
        request_source: &str,
        metadata: TaskMetadata<'_>,
        new_acquired_locks: Vec<kvrpcpb::LockInfo>,
    ) {
        if new_acquired_locks.is_empty() || self.inner.lock_wait_queues.is_empty() {
            return;
        }

        // If there are not too many new locks, do not spawn the task to the high
        // priority pool since it may consume more CPU.
        if new_acquired_locks.len() < 30 {
            self.inner
                .lock_wait_queues
                .update_lock_wait(new_acquired_locks);
        } else {
            let lock_wait_queues = self.inner.lock_wait_queues.clone();
            self.get_sched_pool()
                .spawn(
                    request_source,
                    metadata,
                    CommandPri::High,
                    async move {
                        lock_wait_queues.update_lock_wait(new_acquired_locks);
                    },
                    0,
                )
                .unwrap();
        }
    }

}

verus! { // [port, T2-3b] the scheduler's synchronous parts, in the verifier's view


#[derive(Debug)]
pub(crate) struct SchedulerDetails {
    tracker: TrackerToken,
    stat: Statistics,
    start_instant: Instant,
    // A write command processing can be divided into five stages:
    // 0. Take a consistent snapshot from the storage asynchronously.
    // 1. The command is processed using a snapshot to generate the write content.
    //   a. If the process involves block read, there will be IO time spent on reading blocks.
    // 2. If the quota is exceeded, there will be a delay.
    // 3. If the write flow exceeds the limit, it will be throttled.
    // 4. Finally, the write request is sent to raftkv and responses are awaited.
    cmd_process_nanos: u64,
    block_read_nanos: u64,
    quota_limit_delay_nanos: u64,
    flow_control_nanos: u64,
    async_snapshot_nanos: u64,
    async_write_nanos: u64,
}

impl SchedulerDetails {
    #[verifier::external_body] // [port, T2-3b, T9-ctor] `Default::default()` of the statistics, the clock
    pub(crate) fn new(tracker: TrackerToken) -> Self {
        SchedulerDetails {
            tracker,
            stat: Default::default(),
            start_instant: Instant::now(),
            cmd_process_nanos: 0,
            block_read_nanos: 0,
            quota_limit_delay_nanos: 0,
            flow_control_nanos: 0,
            async_snapshot_nanos: 0,
            async_write_nanos: 0,
        }
    }
}
// [port, T2-3] The hooks of the carried sync parts to the host's steps (roadmap §3.6 (a)): `execute` is called by
// `schedule_command` and `try_to_wake_up` once a command holds all its latches; upstream it spawns the command's
// processing (the snapshot, `process_write`, the async write, `on_write_finished`) on the worker pool. Here the task
// goes to the pool's ready queue, and the driver runs those steps against the store contract (`surface/drivers.rs`).
// `new_for_port` builds the scheduler from the parts the carried code reads (the original `new` takes TiKV's
// configuration and the engine; it is not carried).
impl<E: Engine, L: LockManager> TxnScheduler<E, L> {
    /// [port, T2-3, T9-hook] the task to the pool's ready queue (upstream: spawned on the pool)
    // [port, T2-3b, T3] the pool as the field path (`get_sched_pool` returns `&mut`, which the verifier does not take)
    fn execute(&mut self, task: Task)
        ensures
            self.inner == (TxnSchedulerInner { sched_worker_pool: self.inner.sched_worker_pool, ..old(self).inner }),
            self.inner.sched_worker_pool.ready@ == old(self).inner.sched_worker_pool.ready@.push(task),
            self.inner.sched_worker_pool.parked == old(self).inner.sched_worker_pool.parked,
    {
        self.inner.sched_worker_pool.enqueue(task);
    }

    /// [port, T2-3, T9-ctor] the scheduler over given latches, lock manager, concurrency manager and status cache;
    /// the other fields hold the shims' values (the paths that read them are the host's). [T2-3b] The interface says
    /// what the proofs read: the given latches, the allocator at zero, the slots empty, the pool empty
    /// (`lemma_new_inv`: the invariant holds when the latches are well formed with empty queues).
    #[verifier::external_body] // [port, T2-3b, T9-ctor] the shims' constructors (atomics, mutexes) are outside the verifier's view
    pub(crate) fn new_for_port(latches: Latches, lock_mgr: L, concurrency_manager: ConcurrencyManager, txn_status_cache: Arc<TxnStatusCache>) -> (r: Self) // [port, T2-3b, T9-vis] crate-visible: the drivers are in-crate
        ensures
            r.inner.latches == latches, r.inner.id_alloc == 0,
            r.inner.task_slots@.len() == TASKS_SLOTS_NUM,
            forall|s: int| 0 <= s < TASKS_SLOTS_NUM ==> (#[trigger] r.inner.task_slots@[s]@) == Map::<u64, TaskContext>::empty(),
            r.inner.sched_worker_pool.ready@.len() == 0, r.inner.sched_worker_pool.parked@.len() == 0,
    {
        let mut task_slots = Vec::with_capacity(TASKS_SLOTS_NUM);
        for _ in 0..TASKS_SLOTS_NUM {
            task_slots.push(HashMap::default());
        }
        let inner = TxnSchedulerInner {
            task_slots,
            id_alloc: 0,
            latches,
            sched_pending_write_threshold: usize::MAX,
            sched_worker_pool: SchedPool::new_for_port(),
            resource_manager: None,
            running_write_bytes: 0,
            flow_controller: Arc::new(FlowController),
            causal_ts_provider: None,
            control_mutex: Arc::new(crate::ports::tikv::shims::tokio::sync::Mutex::new(false)),
            lock_mgr,
            concurrency_manager,
            pipelined_pessimistic_lock: Arc::new(AtomicBool::new(false)),
            in_memory_pessimistic_lock: Arc::new(AtomicBool::new(false)),
            enable_async_apply_prewrite: false,
            pessimistic_lock_wake_up_delay_duration_ms: Arc::new(AtomicU64::new(0)),
            resource_tag_factory: ResourceTagFactory::default(),
            lock_wait_queues: LockWaitQueues::new_for_port(),
            quota_limiter: Arc::new(QuotaLimiter::default()),
            feature_gate: FeatureGate::default(),
            txn_status_cache,
            memory_quota: Arc::new(MemoryQuota::new(usize::MAX)),
            in_memory_peer_size_limit: Arc::new(AtomicU64::new(0)),
            in_memory_instance_size_limit: Arc::new(AtomicU64::new(0)),
        };
        TxnScheduler { inner, _engine: PhantomData }
    }

    /// [port, T2-3, T9-hook] the next task the pool holds for the host's steps
    // [port, T2-3b, T3] the pool as the field path (`get_sched_pool` returns `&mut`, which the verifier does not take)
    pub(crate) fn next_ready(&mut self) -> (r: Option<Task>) // [port, T2-3b, T9-hook] crate-visible: the drivers are in-crate
        requires old(self).inner.sched_inv(),
        ensures
            self.inner == (TxnSchedulerInner { sched_worker_pool: self.inner.sched_worker_pool, ..old(self).inner }),
            self.inner.sched_worker_pool.parked == old(self).inner.sched_worker_pool.parked,
            old(self).inner.sched_worker_pool.ready@.len() == 0 ==> r is None && self.inner.sched_worker_pool.ready@ == old(self).inner.sched_worker_pool.ready@,
            old(self).inner.sched_worker_pool.ready@.len() > 0 ==> r == Some(old(self).inner.sched_worker_pool.ready@[0])
                && self.inner.sched_worker_pool.ready@ == old(self).inner.sched_worker_pool.ready@.drop_first(),
            // [T2-3c] the invariant holds; the task taken is a live command's (slotted, its task taken, all latches
            // held, the command present) and no longer pooled; the other live commands are kept
            self.inner.sched_inv(),
            r is Some ==> old(self).inner.cmd_of(r.unwrap().spec_cid()) == Some(r.unwrap().spec_cmd()) && !self.inner.pooled(r.unwrap().spec_cid()),
            TxnSchedulerInner::cmds_kept(old(self).inner, self.inner),
    {
        let ghost s0 = self.inner;
        let r = self.inner.sched_worker_pool.next_ready();
        proof {
            lemma_slots_num();
            let p0 = s0.sched_worker_pool.ready@;
            let p1 = self.inner.sched_worker_pool.ready@;
            if p0.len() > 0 {
                assert forall|i: int| 0 <= i < p1.len() implies p1[i] == p0[i + 1] by {}
                let c = p0[0].spec_cid();
                s0.lemma_pool_task(c, 0);
                if self.inner.pooled(c) {
                    let i = choose|i: int| 0 <= i < p1.len() && (#[trigger] p1[i]).spec_cid() == c;
                    assert(p0[i + 1].spec_cid() == p0[0].spec_cid());
                }
            }
            assert forall|c: u64| (#[trigger] self.inner.cmd_of(c)) is Some implies s0.cmd_of(c) == self.inner.cmd_of(c) by {
                if !(self.inner.slotted(c) && self.inner.ctx_of(c).task is Some) {
                    let i = choose|i: int| 0 <= i < p1.len() && (#[trigger] p1[i]).spec_cid() == c;
                    assert(p1[i] == p0[i + 1]);
                    s0.lemma_pool_task(c, i + 1);
                    self.inner.lemma_pool_task(c, i);
                }
            }
        }
        r
    }

    /// [T2-3c] The host reads, from an executing command's tokens, the store's current slices of its hashes
    /// (`Engine::agree`): what carries an in-flight command's snapshot to the view at its effect.
    pub(crate) fn agree_hook(&self, e: &E, cid: u64)
        requires self.inner.sched_inv(), self.inner.slotted(cid), self.inner.latches.tok_id@ == e.toks_id(),
        ensures forall|h: u64| self.inner.ctx_of(cid).toks@@.dom().contains(h) ==> #[trigger] self.inner.ctx_of(cid).toks@@[h] == slice_of(e.view(), h),
    {
        proof { lemma_slots_num(); assert(self.inner.ctx_ok(cid, self.inner.ctx_of(cid))); }
        let idx = id_index(cid);
        let slot = &self.inner.task_slots[idx];
        // [port, T2-3c, T3] `get(&cid).unwrap()` as a match
        match slot.get(&cid) {
            Some(tctx) => { e.agree(Tracked(tctx.toks.borrow())); }
            None => { unreachable_no_ctx(); }
        }
    }

    /// [T2-3c] The executing path owns the context after its snapshot (upstream `process_write`, the `try_own` after
    /// the snapshot arrives: false when the deadline event owned it first, and the command is finished with
    /// `DeadlineExceeded`). Only `owned` changes; an owned context keeps its callback.
    pub(crate) fn try_own_hook(&mut self, cid: u64) -> (r: bool)
        requires
            old(self).inner.sched_inv(), old(self).inner.slotted(cid),
            forall|i: int| 0 <= i < old(self).inner.sched_worker_pool.ready@.len() ==> (#[trigger] old(self).inner.sched_worker_pool.ready@[i]).spec_cid() != cid,
        ensures
            self.inner.sched_inv(),
            r == !old(self).inner.ctx_of(cid).owned,
            self.inner == (TxnSchedulerInner { task_slots: self.inner.task_slots, ..old(self).inner }),
            forall|c: u64| #[trigger] self.inner.slotted(c) == old(self).inner.slotted(c),
            forall|c: u64| c != cid && #[trigger] self.inner.slotted(c) ==> self.inner.ctx_of(c) == old(self).inner.ctx_of(c),
            self.inner.ctx_of(cid) == (TaskContext { owned: true, ..old(self).inner.ctx_of(cid) }),
            r ==> self.inner.ctx_of(cid).cb is Some,
            TxnSchedulerInner::cmds_kept(old(self).inner, self.inner), TxnSchedulerInner::exec_kept(old(self).inner, self.inner, cid),
    {
        let ghost s0 = self.inner;
        let ghost c0 = s0.ctx_of(cid);
        proof { lemma_slots_num(); assert(s0.ctx_ok(cid, c0)); }
        let idx = id_index(cid);
        let mut slot = take_map(&mut self.inner.task_slots, idx);
        let mut tctx = slot.remove(&cid).unwrap();
        let r = tctx.try_own();
        let ghost c1 = tctx;
        slot.insert(cid, tctx);
        put_map(&mut self.inner.task_slots, idx, slot);
        proof {
            assert(self.inner.ctx_of(cid) == c1);
            assert(self.inner.task_slots@[idx as int]@.dom() =~= s0.task_slots@[idx as int]@.dom().insert(cid));
            assert(self.inner.ctx_ok(cid, c1));
            s0.lemma_inv_mod_of_inv(cid, c1.lock);
            s0.lemma_inv_mod_after_ctx(self.inner, cid, cid, c1.lock);
            self.inner.lemma_inv_of_mod_slotted(cid);
            assert forall|c: u64| #[trigger] self.inner.slotted(c) == s0.slotted(c) by {
                if id_index_spec(c) != idx { assert(self.inner.task_slots@[id_index_spec(c)] == s0.task_slots@[id_index_spec(c)]); }
            }
            assert forall|c: u64| c != cid && #[trigger] self.inner.slotted(c) implies self.inner.ctx_of(c) == s0.ctx_of(c) by {
                if id_index_spec(c) != idx { assert(self.inner.task_slots@[id_index_spec(c)] == s0.task_slots@[id_index_spec(c)]); }
            }
            assert(self.inner.sched_worker_pool.ready@.take(s0.sched_worker_pool.ready@.len() as int) =~= s0.sched_worker_pool.ready@);
            TxnSchedulerInner::<L>::lemma_kept_frame(s0, self.inner, cid);
            assert(self.inner.cmd_of(cid) == s0.cmd_of(cid));
        }
        r
    }

    /// [T2-3c] The write-effect event of an executing command, under its latches: `Engine::write_held` with the
    /// context's tokens, which come back valued at the new view. Only the tokens' values change in the scheduler.
    pub(crate) fn effect_hook(&mut self, e: &mut E, cid: u64, batch: WriteData, log2: Ghost<Seq<Entry>>, sched2: Ghost<Seq<int>>) -> (r: Ghost<Receipt>)
        requires
            old(self).inner.sched_inv(), old(self).inner.slotted(cid), old(self).inner.ctx_of(cid).task is None,
            forall|i: int| 0 <= i < old(self).inner.sched_worker_pool.ready@.len() ==> (#[trigger] old(self).inner.sched_worker_pool.ready@[i]).spec_cid() != cid,
            old(self).inner.latches.tok_id@ == old(e).toks_id(),
            batch_held(batch.modifies@, old(self).inner.ctx_of(cid).toks@@.dom()),
            extends(old(e).log(), log2@),
            store_inv(old(e).cfg(), old(e).id(), log2@, view_after(old(e).view(), batch.modifies@)),
            store_composed(old(e).cfg(), old(e).id(), log2@, old(e).env(), old(e).others(), sched2@),
        ensures
            self.inner.sched_inv(),
            e.log() == log2@, e.view() == view_after(old(e).view(), batch.modifies@),
            e.cfg() == old(e).cfg(), e.id() == old(e).id(), e.env() == old(e).env(), e.others() == old(e).others(), e.sched() == sched2@, e.toks_id() == old(e).toks_id(),
            r@.log == log2@, r@.view == e.view(),
            self.inner == (TxnSchedulerInner { task_slots: self.inner.task_slots, ..old(self).inner }),
            forall|c: u64| #[trigger] self.inner.slotted(c) == old(self).inner.slotted(c),
            forall|c: u64| c != cid && #[trigger] self.inner.slotted(c) ==> self.inner.ctx_of(c) == old(self).inner.ctx_of(c),
            self.inner.ctx_of(cid) == (TaskContext { toks: self.inner.ctx_of(cid).toks, ..old(self).inner.ctx_of(cid) }),
            self.inner.ctx_of(cid).toks@@.dom() == old(self).inner.ctx_of(cid).toks@@.dom(),
            forall|h: u64| self.inner.ctx_of(cid).toks@@.dom().contains(h) ==> #[trigger] self.inner.ctx_of(cid).toks@@[h] == slice_of(e.view(), h),
            TxnSchedulerInner::cmds_kept(old(self).inner, self.inner), TxnSchedulerInner::exec_kept(old(self).inner, self.inner, cid),
    {
        let ghost s0 = self.inner;
        let ghost c0 = s0.ctx_of(cid);
        proof { lemma_slots_num(); assert(s0.ctx_ok(cid, c0)); }
        let idx = id_index(cid);
        let mut slot = take_map(&mut self.inner.task_slots, idx);
        let mut tctx = slot.remove(&cid).unwrap();
        let r = e.write_held(batch, log2, sched2, Tracked(tctx.toks.borrow_mut()));
        let ghost c1 = tctx;
        slot.insert(cid, tctx);
        put_map(&mut self.inner.task_slots, idx, slot);
        proof {
            assert(self.inner.ctx_of(cid) == c1);
            assert(self.inner.task_slots@[idx as int]@.dom() =~= s0.task_slots@[idx as int]@.dom().insert(cid));
            assert(self.inner.latches.holds(c1.toks@, c1.lock));
            assert(self.inner.ctx_ok(cid, c1));
            s0.lemma_inv_mod_of_inv(cid, c1.lock);
            s0.lemma_inv_mod_after_ctx(self.inner, cid, cid, c1.lock);
            self.inner.lemma_inv_of_mod_slotted(cid);
            assert forall|c: u64| #[trigger] self.inner.slotted(c) == s0.slotted(c) by {
                if id_index_spec(c) != idx { assert(self.inner.task_slots@[id_index_spec(c)] == s0.task_slots@[id_index_spec(c)]); }
            }
            assert forall|c: u64| c != cid && #[trigger] self.inner.slotted(c) implies self.inner.ctx_of(c) == s0.ctx_of(c) by {
                if id_index_spec(c) != idx { assert(self.inner.task_slots@[id_index_spec(c)] == s0.task_slots@[id_index_spec(c)]); }
            }
            assert(self.inner.sched_worker_pool.ready@.take(s0.sched_worker_pool.ready@.len() as int) =~= s0.sched_worker_pool.ready@);
            TxnSchedulerInner::<L>::lemma_kept_frame(s0, self.inner, cid);
            assert(!self.inner.pooled(cid));
            assert(self.inner.cmd_of(cid) is None);
        }
        r
    }

    /// [port, T2-3b, T9-hook] the host's deadline event for a parked command (upstream: the spawned wait of
    /// `fail_fast_or_check_deadline` firing): the command's callback is taken and answered `DeadlineExceeded`; the
    /// command stays queued and finishes with the same error when woken (`acquire_lock_on_wakeup`)
    /// [T2-3b] The contract: the invariant holds afterwards; the slots' keys, the latches, the allocator and the pool
    /// are as they were (only `cid`'s context, if any, is marked owned with its callback taken).
    pub(crate) fn host_deadline_exceeded(&mut self, cid: u64, Tracked(outs): Tracked<&mut crate::protocol::ghost_log_io::IoRec<crate::ports::tikv::surface::store::Out>>) // [TIO-1]
        requires old(self).inner.sched_inv(),
        ensures
            crate::ports::tikv::surface::store::replied(old(outs)@, outs@, None), // [TIO-1] the deadline error, if the event owned the context
            self.inner.sched_inv(),
            self.inner.ctx_count() == old(self).inner.ctx_count(),
            forall|c: u64| #[trigger] self.inner.slotted(c) == old(self).inner.slotted(c),
            self.inner == (TxnSchedulerInner { task_slots: self.inner.task_slots, ..old(self).inner }),
            // [T2-3c] every context's task, lock and tokens as they were (only `cid`'s `owned` / `cb`)
            forall|c: u64| #[trigger] self.inner.slotted(c) ==> self.inner.ctx_of(c).task == old(self).inner.ctx_of(c).task
                && self.inner.ctx_of(c).lock == old(self).inner.ctx_of(c).lock && self.inner.ctx_of(c).toks == old(self).inner.ctx_of(c).toks,
            // an owned context (the executing path's) keeps its callback; the others are untouched
            forall|c: u64| #[trigger] self.inner.slotted(c) && old(self).inner.ctx_of(c).owned ==> self.inner.ctx_of(c) == old(self).inner.ctx_of(c),
            forall|c: u64| c != cid && #[trigger] self.inner.slotted(c) ==> self.inner.ctx_of(c) == old(self).inner.ctx_of(c),
            TxnSchedulerInner::cmds_kept(old(self).inner, self.inner),
    {
        let ghost s0 = self.inner;
        proof { lemma_slots_num(); }
        let cb = self.inner.try_own_and_take_cb(cid);
        proof {
            let idx = id_index_spec(cid);
            assert forall|c: u64| #[trigger] self.inner.slotted(c) implies self.inner.ctx_of(c).task == s0.ctx_of(c).task
                && self.inner.ctx_of(c).lock == s0.ctx_of(c).lock && self.inner.ctx_of(c).toks == s0.ctx_of(c).toks by {
                if id_index_spec(c) != idx { assert(self.inner.task_slots@[id_index_spec(c)] == s0.task_slots@[id_index_spec(c)]); }
                else if c != cid { assert(self.inner.task_slots@[idx]@[c] == s0.task_slots@[idx]@[c]); }
            }
            assert forall|c: u64| (#[trigger] self.inner.cmd_of(c)) is Some implies s0.cmd_of(c) == self.inner.cmd_of(c) by {}
            assert forall|c: u64| #[trigger] self.inner.slotted(c) == s0.slotted(c) by {
                if id_index_spec(c) != idx { assert(self.inner.task_slots@[id_index_spec(c)] == s0.task_slots@[id_index_spec(c)]); }
            }
            assert forall|s: int, c: u64| 0 <= s < TASKS_SLOTS_NUM && #[trigger] self.inner.task_slots@[s]@.contains_key(c) implies
                s == id_index_spec(c) && self.inner.ctx_ok(c, self.inner.task_slots@[s]@[c]) && c <= self.inner.id_alloc by {
                if s != idx { assert(self.inner.task_slots@[s] == s0.task_slots@[s]); }
                assert(s0.task_slots@[s]@.contains_key(c));
                assert(s0.ctx_ok(c, s0.task_slots@[s]@[c]));
                if s == idx && c == cid {
                    // owned now, the callback possibly taken: `ctx_ok` reads the lock, the tokens, the task and the list
                    assert(self.inner.ctx_of(cid).lock == s0.ctx_of(cid).lock);
                } else {
                    assert(self.inner.task_slots@[s]@[c] == s0.task_slots@[s]@[c]);
                }
            }
            assert forall|s: int| 0 <= s < TASKS_SLOTS_NUM implies (#[trigger] self.inner.task_slots@[s]@).dom().finite() by {
                if s != idx { assert(self.inner.task_slots@[s] == s0.task_slots@[s]); }
            }
            assert forall|i: int| 0 <= i < self.inner.sched_worker_pool.ready@.len() implies {
                let c = (#[trigger] self.inner.sched_worker_pool.ready@[i]).spec_cid();
                &&& self.inner.slotted(c)
                &&& self.inner.ctx_of(c).task is None
                &&& self.inner.ctx_of(c).lock.owned_count == self.inner.ctx_of(c).lock.hashes().len()
                &&& self.inner.sched_worker_pool.ready@[i].has_cmd()
                &&& cmd_covers(self.inner.sched_worker_pool.ready@[i].spec_cmd(), self.inner.ctx_of(c).lock)
            } by {
                let c = self.inner.sched_worker_pool.ready@[i].spec_cid();
                if id_index_spec(c) != idx { assert(self.inner.task_slots@[id_index_spec(c)] == s0.task_slots@[id_index_spec(c)]); }
                if c == cid { assert(self.inner.ctx_of(cid).lock == s0.ctx_of(cid).lock && self.inner.ctx_of(cid).task == s0.ctx_of(cid).task); }
                else { assert(self.inner.ctx_of(c) == s0.ctx_of(c)); }
            }
            assert forall|h: u64, c: u64| #[trigger] self.inner.latches.queued(h, c) implies self.inner.slotted(c) && self.inner.ctx_of(c).lock.hashes().contains(h) by {
                if id_index_spec(c) != idx { assert(self.inner.task_slots@[id_index_spec(c)] == s0.task_slots@[id_index_spec(c)]); }
                if c == cid { assert(self.inner.ctx_of(cid).lock == s0.ctx_of(cid).lock); }
                else { assert(self.inner.ctx_of(c) == s0.ctx_of(c)); }
            }
            TxnSchedulerInner::<L>::lemma_count_same(s0.task_slots@, self.inner.task_slots@, TASKS_SLOTS_NUM as int);
        }
        proof { crate::ports::tikv::surface::store::lemma_replied_refl(outs@, None); } // [TIO-1]
        if let Some(cb) = cb {
            cb.execute_recorded(ProcessResult::Failed {   // [port, SR] `execute`: an error, no reply recorded
                err: StorageError::from(StorageErrorInner::DeadlineExceeded), // [port, T2-3b, T3] `.into()` as `from`
            }, Ghost(None), Tracked(outs))
        }
    }

    /// [T2-3b] A fresh scheduler satisfies the invariant: no context, no queue entry, nothing collected.
    pub(crate) proof fn lemma_new_inv(self)
        requires
            self.inner.latches.wf(),
            forall|h: u64| #[trigger] self.inner.latches.queue(h) == Seq::<(u64, u64)>::empty(),
            self.inner.task_slots@.len() == TASKS_SLOTS_NUM,
            forall|s: int| 0 <= s < TASKS_SLOTS_NUM ==> (#[trigger] self.inner.task_slots@[s]@) == Map::<u64, TaskContext>::empty(),
            self.inner.sched_worker_pool.ready@.len() == 0,
        ensures self.inner.sched_inv(), self.inner.ctx_count() == 0,
    {
        lemma_slots_num();
        assert forall|h: u64, c: u64| !(#[trigger] self.inner.latches.queued(h, c)) by {
            assert(self.inner.latches.queue(h) == Seq::<(u64, u64)>::empty());
        }
        TxnSchedulerInner::<L>::lemma_count_empty(self.inner.task_slots@, TASKS_SLOTS_NUM as int);
    }
}
} // verus!


// [port, T2-3b, T9-syntax] the derived `Clone` of `TxnScheduler` (the shared handle's) is not carried: the sync parts run
// through `&mut self`, and the two `self.clone()` sites (the spawned replies) are the host's hooks / run inline

// [T2-3c] The host's atomic steps over the verified scheduler (`storage/txn/scheduler.rs`) and the store contract
// (`store.rs`), under any schedule. A `Host` holds the engine, the scheduler and the commands the host has taken
// out of the pool with their snapshots (`InFlight`). Its steps are the host's events (roadmap §5 T2-3,
// `host-contract.md` §3): a command arrives (`arrive`: scheduled, its latches acquired or the command parked), the
// host runs the next ready task (`run_next`: the deadline check, the snapshot, the ownership — in flight from then
// on), a command in flight takes effect (`effect`: its certificate computed at its snapshot, carried to the current
// view by its tokens, the write under its latches, the finish with its wake-ups), the deadline event of a parked
// command fires (`deadline`). `host_inv` is kept by every step: the store's `run_ok` (its run a behaviour of the
// spec, `theorem_host`), the scheduler's `sched_inv`, and the facts the in-flight commands rest on. Any sequence of
// steps — any schedule — keeps it: the theorem over interleaved executions is the conjunction of the four steps'
// contracts, each requiring and ensuring `host_inv` (the harness's scenario H drives one such schedule).
//
// This cut takes commit commands (the other kinds' readiness frames are not in `segments.rs` yet) with distinct
// commit timestamps among the live commands (a duplicate commit in flight is `drive_duplicate_in_flight`'s case,
// not this driver's).

verus! {


/// A command the host took out of the pool and snapshotted: executing until its effect. Its snapshot is held beside
/// it in `Host::snaps` (the same index): a `Vec` of a generic struct inside `Host` makes Verus panic
/// (vir/context.rs:233), a `Vec<S>` does not.
pub struct InFlight {
    pub cid: u64,
    pub tracker: TrackerToken,
    pub tag: CommandKind,
    pub metadata: TaskMetadata<'static>,
    pub cmd: Command,
    /// The snapshot's view (what the certificate is computed at).
    pub v: Ghost<MvccView>,
}

/// The commands in flight (a non-generic wrapper: a `Vec` of a local struct directly inside the generic `Host` makes
/// Verus panic, vir/context.rs:233; `Latches { slots: Vec<Latch> }` is the working shape).
pub struct InFlights {
    pub entries: Vec<InFlight>,
}

/// The host: the engine, the scheduler, the commands in flight with their snapshots. (An `impl` whose generics
/// carry an associated-type equality bound, `E: Engine<Snap = S>`, makes Verus panic, vir/context.rs:233: the
/// snapshot type is `E::Snap` throughout.)
#[verifier::reject_recursive_types(E)]
#[verifier::reject_recursive_types(L)]
pub struct Host<E: Engine, L: LockManager> {
    pub(crate) e: E,
    sched: TxnScheduler<E, L>,
    pub(crate) inflight: InFlights,
    snaps: Vec<E::Snap>,
    /// [TIO-1, A24] The send record: every reply handed to a client, with its reading (`Some`: one the spec observes),
    /// crossed by the reply interface (`SchedulerTaskCallback::execute_recorded`) only.
    outs: Tracked<crate::protocol::ghost_log_io::IoRec<crate::ports::tikv::surface::store::Out>>, // [CS-3] the replies sent
    /// [TG-1] the store's history behind the library's log handle: the host adds to it through `glog_record` alone
    glog: Tracked<crate::protocol::ghost_log_handle::GLog<crate::protocol::TiKV::ghost_log::TikvP>>,
    /// [TIO-2, A24] The receive record: every request handed to the host, as it came in, crossed at the arrival
    /// (`arrive`) only.
    ins: Tracked<crate::protocol::ghost_log_io::IoRec<Command>>,
    /// [TCH, A26's kinds] The write record: every batch handed to the engine, as it crossed, in order; crossed at the
    /// write effect (`effect`) only. The engine's applied view moves by these batches and by nothing else
    /// (`store::wrote`, in `host_call`).
    writes: Tracked<crate::protocol::ghost_log_io::IoRec<Seq<crate::ports::tikv::storage::kv::Modify>>>,
    /// [TCH-5, A26's kinds] The status cache's record: every status handed to the transaction status cache
    /// (`TxnStatusCache::insert_committed`), as it crossed, in order; crossed at the write's finish (`on_write_finished`) only.
    cached: Tracked<crate::protocol::ghost_log_io::IoRec<(TimeStamp, TimeStamp)>>,
}

impl<E: Engine, L: LockManager> Host<E, L> {
    // [TCH-4] The fields as the crate reads them in contracts: the records and the scheduler are the module's.
    pub(crate) closed spec fn e_s(&self) -> E { self.e }
    pub(crate) closed spec fn sched_s(&self) -> TxnScheduler<E, L> { self.sched }
    pub(crate) closed spec fn inflight_s(&self) -> InFlights { self.inflight }
    pub(crate) closed spec fn snaps_s(&self) -> Vec<E::Snap> { self.snaps }
    pub(crate) closed spec fn outs_s(&self) -> Tracked<crate::protocol::ghost_log_io::IoRec<crate::ports::tikv::surface::store::Out>> { self.outs }
    pub(crate) closed spec fn ins_s(&self) -> Tracked<crate::protocol::ghost_log_io::IoRec<Command>> { self.ins }
    pub(crate) closed spec fn writes_s(&self) -> Tracked<crate::protocol::ghost_log_io::IoRec<Seq<crate::ports::tikv::storage::kv::Modify>>> { self.writes }
    pub(crate) closed spec fn cached_s(&self) -> Tracked<crate::protocol::ghost_log_io::IoRec<(TimeStamp, TimeStamp)>> { self.cached }

    /// `c` is in flight.
    spec fn executing(&self, c: u64) -> bool {
        exists|i: int| 0 <= i < self.inflight.entries@.len() && (#[trigger] self.inflight.entries@[i]).cid == c
    }
    spec fn inflight_idx(&self, c: u64) -> int {
        choose|i: int| 0 <= i < self.inflight.entries@.len() && (#[trigger] self.inflight.entries@[i]).cid == c
    }
    /// The live command of a cid: in flight (the host holds it) or the scheduler's (queued, parked or pooled).
    pub(crate) closed spec fn live(&self, c: u64) -> Option<Command> {
        if self.executing(c) { Some(self.inflight.entries@[self.inflight_idx(c)].cmd) }
        else { self.sched.inner.cmd_of(c) }
    }
    /// What an in-flight command rests on: its context is slotted with its task taken, not pooled, owned by the
    /// executing path with its callback; its snapshot's view is well formed; its lock covers its keys; its tokens
    /// read its snapshot's slices.
    spec fn inflight_ok(&self, i: int) -> bool {
        let s = self.sched.inner;
        let f = self.inflight.entries@[i];
        &&& s.slotted(f.cid) && s.ctx_of(f.cid).task is None && !s.pooled(f.cid)
        &&& s.ctx_of(f.cid).owned && s.ctx_of(f.cid).cb is Some
        &&& self.snaps@[i].mvcc_view() == f.v@ && view_ok(f.v@) && cmd_view_ok(f.cmd, f.v@)
        &&& keys_covered(cmd_keys(f.cmd), s.ctx_of(f.cid).lock.hashes())
        &&& forall|h: u64| s.ctx_of(f.cid).toks@@.dom().contains(h) ==> #[trigger] s.ctx_of(f.cid).toks@@[h] == slice_of(f.v@, h)
    }
    /// [TIO-2] IOMatch's input half: every live command was handed in (it stands in the receive record).
    spec fn rx_ok(&self) -> bool {
        forall|c: u64| (#[trigger] self.live(c)) is Some ==> self.ins@@.contains(self.live(c).unwrap())
    }

    /// The host's invariant. [TIO-2] The facts on the scheduler, the store and the replies (`host_inv_core`), and that
    /// every live command was handed in (`rx_ok`).
    pub(crate) closed spec fn host_inv(&self) -> bool {
        self.host_inv_core() && self.rx_ok()
    }

    /// [TIO-2] The host's invariant but the receive record's clause (until TIO-2, `host_inv` itself).
    spec fn host_inv_core(&self) -> bool {
        let s = self.sched.inner;
        &&& run_ok(&self.e)
        &&& crate::ports::tikv::surface::onepc::onepc_prims_ok(self.e.cfg(), replay(self.e.log())) // [1PC-4c]
        &&& s.sched_inv()
        &&& s.latches.tok_id@ == self.e.toks_id()
        &&& s.id_alloc < 0xFFFF_FFFF_FFFF_FFFFu64
        &&& self.snaps@.len() == self.inflight.entries@.len()
        &&& forall|i: int| 0 <= i < self.inflight.entries@.len() ==> #[trigger] self.inflight_ok(i)
        &&& forall|i: int, i2: int| 0 <= i < self.inflight.entries@.len() && 0 <= i2 < self.inflight.entries@.len() && i != i2 ==>
            (#[trigger] self.inflight.entries@[i]).cid != (#[trigger] self.inflight.entries@[i2]).cid
        // every live command is ready at the current store with its evidence (`ready.rs`: the admitted kinds)
        &&& forall|c: u64| (#[trigger] self.live(c)) is Some ==> cmd_ready(self.e.cfg(), self.e.id(), self.e.log(), self.e.env(), self.e.others(), self.live(c).unwrap())
            && cmd_ticketed(self.e.env(), self.live(c).unwrap()) // [T3b-4 step 2b] the classic host: TSO-ticketed commits
        // the live commands act for distinct transactions
        &&& forall|c1: u64, c2: u64| c1 != c2 && (#[trigger] self.live(c1)) is Some && (#[trigger] self.live(c2)) is Some ==>
            txns_disjoint(self.live(c1).unwrap(), self.live(c2).unwrap())
        // [CS-3] IOMatch's output half: every reply sent has its record in the history
        &&& crate::ports::tikv::surface::store::io_out(self.e.log(), self.outs@@)
        // [TG-1] the handle holds the store's history
        &&& super::sched_store::glog_is(self.glog@, super::sched_store::st_of(&self.e))
    }

    /// [TIO-2] A request crossed the receive record at its arrival: the invariant holds of the host with the record grown.
    proof fn lemma_ins_cross(hb: Self, h1: Self, cid: u64, x: Command)
        requires
            hb.host_inv_core(),
            h1.e == hb.e, h1.sched == hb.sched, h1.inflight == hb.inflight, h1.snaps == hb.snaps, h1.outs == hb.outs, h1.glog == hb.glog,
            h1.ins@@ == hb.ins@@.push(x), hb.live(cid) == Some(x),
            forall|c2: u64| c2 != cid && (#[trigger] hb.live(c2)) is Some ==> hb.ins@@.contains(hb.live(c2).unwrap()),
        ensures h1.host_inv(),
    {
        // the record is outside the core invariant: every definition it reads is the same of both
        assert forall|c: u64| #[trigger] h1.live(c) == hb.live(c) by {
            assert(h1.executing(c) == hb.executing(c));
            if h1.executing(c) { assert(h1.inflight_idx(c) == hb.inflight_idx(c)); }
        }
        assert forall|i: int| #[trigger] h1.inflight_ok(i) == hb.inflight_ok(i) by {}
        assert(h1.host_inv_core());
        assert forall|c: u64| (#[trigger] h1.live(c)) is Some implies h1.ins@@.contains(h1.live(c).unwrap()) by {
            assert(h1.live(c) == hb.live(c));
            if c == cid {
                assert(h1.ins@@[hb.ins@@.len() as int] == x);
            } else {
                let k = choose|k: int| 0 <= k < hb.ins@@.len() && hb.ins@@[k] == hb.live(c).unwrap();
                assert(h1.ins@@[k] == hb.ins@@[k]);
            }
        }
    }

    /// The host over a store with the invariant: the latches hold the store's fresh token map; nothing is live.
    pub(crate) fn new(e: E, latch_size: usize, lock_mgr: L, concurrency_manager: ConcurrencyManager, txn_status_cache: Arc<TxnStatusCache>) -> (r: Host<E, L>)
        requires run_ok(&e), latch_size > 0,
            crate::ports::tikv::surface::onepc::onepc_prims_ok(e.cfg(), replay(e.log())), // [1PC-4c]
        ensures r.host_inv(), r.e_s().cfg() == e.cfg(), r.e_s().log() == e.log(), r.e_s().env() == e.env(), r.e_s().view() == e.view(),
    {
        let mut e1 = e;
        let toks = e1.fresh_tokens();
        let latches = Latches::new(latch_size, toks);
        let sched = TxnScheduler::<E, L>::new_for_port(latches, lock_mgr, concurrency_manager, txn_status_cache);
        let tracked glog = super::sched_store::glog_start(super::sched_store::st_of(&e1)); // [TG-1]
        let h = Host { e: e1, sched, inflight: InFlights { entries: Vec::new() }, snaps: Vec::new(), outs: Tracked(crate::protocol::ghost_log_io::IoRec::new()), glog: Tracked(glog), ins: Tracked(crate::protocol::ghost_log_io::IoRec::new()), writes: Tracked(crate::protocol::ghost_log_io::IoRec::new()), cached: Tracked(crate::protocol::ghost_log_io::IoRec::new()) }; // [TIO-1], [TIO-2], [TCH] fresh records
        proof {
            h.sched.lemma_new_inv();
            assert forall|c: u64| !(#[trigger] h.sched.inner.pooled(c)) by {}
            assert forall|c: u64| !(#[trigger] h.sched.inner.slotted(c)) by {
                lemma_slots_num();
            }
            assert forall|c: u64| !((#[trigger] h.live(c)) is Some) by {}
        }
        h
    }

    /// A request arrives: ready at the store with its evidence (`cmd_ready`: an admitted kind), acting for
    /// transactions no live command acts for. It is scheduled: its latches acquired and the task pooled, or the
    /// command parked.
    #[verifier::rlimit(60)] // [T2-3d] the live-command clauses over every kind
    pub(crate) fn arrive(&mut self, c: Command, cb: StorageCallback)
        requires
            old(self).host_inv(),
            cmd_ready(old(self).e_s().cfg(), old(self).e_s().id(), old(self).e_s().log(), old(self).e_s().env(), old(self).e_s().others(), c), cmd_ticketed(old(self).e_s().env(), c), // [T3b-4 step 2b]
            forall|c2: u64| (#[trigger] old(self).live(c2)) is Some ==> txns_disjoint(c, old(self).live(c2).unwrap()),
            old(self).sched_s().inner.id_alloc + 2 < 0xFFFF_FFFF_FFFF_FFFFu64,
        ensures self.host_inv(), self.e_s() == old(self).e_s(), self.inflight_s().entries@ == old(self).inflight_s().entries@, self.snaps_s()@ == old(self).snaps_s()@,
            crate::protocol::ghost_log_io::recvd_gains(old(self).ins_s()@@, self.ins_s()@@, seq![c]), // [TIO-2] the request crossed
            crate::protocol::ghost_log_io::sent_same(old(self).outs_s()@@, self.outs_s()@@), // [TIO-2] no reply
            host_call(*old(self), *self), // [TIO-5c] one call of a store, as the run model reads it
    {
        let ghost h0 = *self;
        let ghost s0 = self.sched.inner;
        let ghost cg = c;
        proof { lemma_slots_num(); }
        let cid = self.sched.inner.gen_id();
        let ghost s1 = self.sched.inner;
        let task = Task::force_create(cid, c);
        let ghost g: u64 = (cid + 1) as u64;
        let ghost glock: crate::ports::tikv::storage::txn::Lock = arbitrary();
        proof {
            // the allocator moved: the slots and the pool as they were
            assert(s1.slots_ok());
            assert(s1.sched_inv());
            // `cid` is fresh: unslotted (every slotted cid is at most the old allocator), queued nowhere
            if s1.slotted(cid) { assert(s0.slotted(cid)); assert(cid <= s0.id_alloc); }
            assert forall|h: u64| !s1.latches.queued(h, cid) by { if s1.latches.queued(h, cid) { assert(s1.slotted(cid)); } }
            s1.lemma_inv_mod_of_inv(g, glock);
        }
        self.sched.schedule_command(task, SchedulerTaskCallback::NormalRequestCallback(cb), None, Ghost(g), Ghost(glock));
        let ghost s2 = self.sched.inner;
        proof {
            // `g` (one above `cid`) is queued nowhere: the invariant proper
            assert forall|h: u64| !s2.latches.queued(h, g) by {
                if s2.latches.queued(h, g) { assert(s1.latches.queued(h, g)); assert(s1.slotted(g)); assert(g <= s1.id_alloc); }
            }
            s2.lemma_inv_of_mod_unqueued(g, glock);
            // the live commands: the others as they were (or gone), `cid`'s the request
            assert(s2.cmd_of(cid) == Some(cg));
            assert forall|c2: u64| c2 != cid implies s1.cmd_of(c2) == s0.cmd_of(c2) by {}
            assert forall|c2: u64| c2 != cid && (#[trigger] self.live(c2)) is Some implies self.live(c2) == h0.live(c2) by {
                assert(self.executing(c2) == h0.executing(c2));
                if self.executing(c2) { assert(self.inflight_idx(c2) == h0.inflight_idx(c2)); }
                else { assert(s1.cmd_of(c2) == s2.cmd_of(c2)); }
            }
            assert(!self.executing(cid)) by {
                if self.executing(cid) {
                    let i = self.inflight_idx(cid);
                    assert(h0.inflight_ok(i));
                    assert(s0.slotted(cid));
                }
            }
            assert(self.live(cid) == Some(cg));
            assert forall|c1: u64, c2: u64| c1 != c2 && (#[trigger] self.live(c1)) is Some && (#[trigger] self.live(c2)) is Some implies
                txns_disjoint(self.live(c1).unwrap(), self.live(c2).unwrap()) by {
                if c1 == cid { assert(txns_disjoint(cg, self.live(c2).unwrap())); }
                else if c2 == cid {
                    assert(txns_disjoint(cg, self.live(c1).unwrap()));
                    assert forall|t: int| !((#[trigger] cmd_has_txn(self.live(c1).unwrap(), t)) && cmd_has_txn(cg, t)) by {
                        assert(!(cmd_has_txn(cg, t) && cmd_has_txn(self.live(c1).unwrap(), t)));
                    }
                }
            }
            // the in-flight entries: untouched (a fresh cid's step keeps every executing context)
            assert forall|i: int| 0 <= i < self.inflight.entries@.len() implies #[trigger] self.inflight_ok(i) by {
                let f = self.inflight.entries@[i];
                assert(h0.inflight_ok(i));
                assert(s0.slotted(f.cid) && s0.ctx_of(f.cid).task is None);
                assert(f.cid <= s0.id_alloc);
                assert(f.cid != cid);
                assert(s1.slotted(f.cid) && s1.ctx_of(f.cid) == s0.ctx_of(f.cid));
                assert(TxnSchedulerInner::<L>::exec_kept(s1, s2, cid));
                assert(s2.ctx_of(f.cid) == s0.ctx_of(f.cid));
                if s2.pooled(f.cid) { assert(s2.cmd_of(f.cid) is Some); assert(s1.cmd_of(f.cid) is Some); }
            }
        }
        proof { // [TIO-2] the request crosses the receive record: the live commands were handed in, `cid`'s just now
            let hb = *self;
            assert(hb.host_inv_core());
            assert forall|c2: u64| c2 != cid && (#[trigger] hb.live(c2)) is Some implies hb.ins@@.contains(hb.live(c2).unwrap()) by {
                assert(hb.live(c2) == h0.live(c2));
            }
            self.ins.borrow_mut().cross(seq![cg]);
            crate::protocol::ghost_log_io::lemma_crossed_one(hb.ins@@, self.ins@@, cg);
            Self::lemma_ins_cross(hb, *self, cid, cg);
            lemma_call_arrive(h0, *self, cg); // [TIO-5c]
        }
    }

    /// The host runs the next ready task: the deadline check, the snapshot, the ownership of the context; the
    /// command is in flight from then on (or finished with `DeadlineExceeded`).
    #[verifier::rlimit(80)] // [T2-3c] the host's invariant is wide (the four facts per in-flight entry)
    pub(crate) fn run_next(&mut self)
        requires
            old(self).host_inv(),
            // [T2-3d] the host contract: the request about to run fits the byte counter at the view it snapshots (a check's
            // pushed record)
            old(self).sched_s().inner.sched_worker_pool.ready@.len() > 0 ==>
                cmd_view_ok(old(self).sched_s().inner.sched_worker_pool.ready@[0].spec_cmd(), old(self).e_s().view()),
        ensures self.host_inv(), self.e_s() == old(self).e_s(),
            // [TIO-3] IOMatch at the step: a deadline error at most (and the woken commands'), no request taken
            crate::ports::tikv::surface::store::replied(old(self).outs_s()@@, self.outs_s()@@, None), crate::protocol::ghost_log_io::recvd_same(old(self).ins_s()@@, self.ins_s()@@),
            host_call(*old(self), *self), // [TIO-5c] one call of a store, as the run model reads it
            // [TCH-6] the snapshot taken for the command is a projection of the replay of the history
            self.snaps_s()@.len() > old(self).snaps_s()@.len() ==>
                crate::ports::tikv::surface::store::snap_of(self.e_s().cfg(), self.e_s().id(), self.e_s().log(), self.snaps_s()@[self.snaps_s()@.len() - 1].mvcc_view()),
    {
        proof { crate::ports::tikv::surface::store::lemma_replied_refl(self.outs@@, None); } // [TIO-3]
        let ghost h0 = *self;
        let ghost s0 = self.sched.inner;
        proof { lemma_slots_num(); }
        let r = self.sched.next_ready();
        let ghost s1 = self.sched.inner;
        match r {
            None => {
                proof {
                    // the pool is as it was (its queues' views): the slots, the live commands and the in-flight entries too
                    assert forall|c: u64| #[trigger] s1.cmd_of(c) == s0.cmd_of(c) by {
                        assert(s1.pooled(c) == s0.pooled(c));
                        if s1.pooled(c) { assert(s1.pool_task(c) == s0.pool_task(c)); }
                    }
                    assert forall|c: u64| #[trigger] self.live(c) == h0.live(c) by {
                        assert(self.executing(c) == h0.executing(c));
                        if self.executing(c) { assert(self.inflight_idx(c) == h0.inflight_idx(c)); }
                    }
                    assert forall|i: int| 0 <= i < self.inflight.entries@.len() implies #[trigger] self.inflight_ok(i) by {
                        let f = self.inflight.entries@[i];
                        assert(h0.inflight_ok(i));
                        assert(s1.pooled(f.cid) == s0.pooled(f.cid));
                    }
                    // the invariant, conjunct by conjunct
                    assert(run_ok(&self.e));
                    assert(self.sched.inner.sched_inv());
                    assert(self.sched.inner.latches.tok_id@ == self.e.toks_id());
                    assert(self.sched.inner.id_alloc < 0xFFFF_FFFF_FFFF_FFFFu64);
                    assert(self.snaps@.len() == self.inflight.entries@.len());
                    assert(forall|i: int| 0 <= i < self.inflight.entries@.len() ==> #[trigger] self.inflight_ok(i));
                    assert(forall|c: u64| (#[trigger] self.live(c)) is Some ==> cmd_ready(self.e.cfg(), self.e.id(), self.e.log(), self.e.env(), self.e.others(), self.live(c).unwrap()));
                    assert(forall|c1: u64, c2: u64| c1 != c2 && (#[trigger] self.live(c1)) is Some && (#[trigger] self.live(c2)) is Some ==>
                        txns_disjoint(self.live(c1).unwrap(), self.live(c2).unwrap()));
                    assert(self.host_inv());
                    lemma_call_quiet(h0, *self, None); // [TIO-5c]
                }
            }
            Some(task) => {
                let cid = task.cid();
                let ghost tg = task;
                proof {
                    assert(s0.sched_worker_pool.ready@[0] == task);
                    assert(s0.slotted(cid) && s0.ctx_of(cid).task is None && s0.ctx_of(cid).lock.owned_count == s0.ctx_of(cid).lock.hashes().len());
                    assert(task.has_cmd() && cmd_covers(task.spec_cmd(), s0.ctx_of(cid).lock));
                    assert(s0.cmd_of(cid) == Some(task.spec_cmd()));
                    assert(keys_covered(cmd_keys(task.spec_cmd()), s0.ctx_of(cid).lock.hashes()));
                    assert(!self.executing(cid)) by {
                        if self.executing(cid) { let i = self.inflight_idx(cid); assert(h0.inflight_ok(i)); }
                    }
                    assert(h0.live(cid) == Some(task.spec_cmd()));
                    Self::lemma_kept_live(h0, *self, cid);
                    // the pool pop leaves the slots: the executing contexts untouched
                    assert(TxnSchedulerInner::<L>::exec_kept(s0, s1, cid));
                }
                if self.sched.check_task_deadline_exceeded(&task, None, Tracked(self.outs.borrow_mut())) {
                    proof {
                        TxnSchedulerInner::<L>::lemma_cmds_kept_trans(s0, s1, self.sched.inner);
                        TxnSchedulerInner::<L>::lemma_exec_kept_trans(s0, s1, self.sched.inner, cid);
                        Self::lemma_gone_live(h0, *self, cid);
                        lemma_call_quiet(h0, *self, None); // [TIO-5c]
                    }
                    return;
                }
                let tag = task.cmd().tag();
                let tracker = task.tracker_token();
                let metadata = TaskMetadata::from_ctx(task.cmd().resource_control_ctx());
                let cmd = task.into_cmd();
                let snap = self.e.snapshot();
                let ghost v = self.e.view();
                let owned = self.sched.try_own_hook(cid);
                let ghost s2 = self.sched.inner;
                proof {
                    TxnSchedulerInner::<L>::lemma_cmds_kept_trans(s0, s1, s2);
                    TxnSchedulerInner::<L>::lemma_exec_kept_trans(s0, s1, s2, cid);
                }
                if !owned {
                    // [port, T2-3c] upstream `process_write`: the deadline event owned the context first
                    proof { assert(s2.ctx_ok(cid, s2.ctx_of(cid))); }
                    self.sched.finish_with_err(cid, StorageError::from(StorageErrorInner::DeadlineExceeded), None, Tracked(self.outs.borrow_mut()));
                    proof {
                        TxnSchedulerInner::<L>::lemma_cmds_kept_trans(s0, s2, self.sched.inner);
                        TxnSchedulerInner::<L>::lemma_exec_kept_trans(s0, s2, self.sched.inner, cid);
                        Self::lemma_gone_live(h0, *self, cid);
                        lemma_call_quiet(h0, *self, None); // [TIO-5c]
                    }
                    return;
                }
                self.sched.agree_hook(&self.e, cid);
                self.inflight.entries.push(InFlight { cid, tracker, tag, metadata, cmd, v: Ghost(v) });
                self.snaps.push(snap);
                proof {
                    let n = h0.inflight.entries@.len() as int;
                    assert(self.inflight.entries@[n].cid == cid);
                    assert(self.inflight.entries@.take(n) =~= h0.inflight.entries@);
                    assert(self.snaps@.take(n) =~= h0.snaps@);
                    // the in-flight entries: the old ones untouched, the new one as the pool clause left its context
                    assert forall|i: int| 0 <= i < self.inflight.entries@.len() implies #[trigger] self.inflight_ok(i) by {
                        let f = self.inflight.entries@[i];
                        if i < n {
                            assert(f == h0.inflight.entries@[i]);
                            assert(self.snaps@[i] == h0.snaps@[i]);
                            assert(h0.inflight_ok(i));
                            assert(f.cid != cid);
                            assert(s2.ctx_of(f.cid) == s0.ctx_of(f.cid));
                            if s2.pooled(f.cid) { assert(s2.cmd_of(f.cid) is Some); assert(s1.cmd_of(f.cid) is Some); assert(s0.cmd_of(f.cid) is Some); }
                        } else {
                            assert(f.cid == cid);
                            assert(!s2.pooled(cid));
                        }
                    }
                    assert forall|i: int, i2: int| 0 <= i < self.inflight.entries@.len() && 0 <= i2 < self.inflight.entries@.len() && i != i2 implies
                        (#[trigger] self.inflight.entries@[i]).cid != (#[trigger] self.inflight.entries@[i2]).cid by {
                        if i == n { assert(h0.inflight_ok(i2)); assert(h0.inflight.entries@[i2].cid != cid); }
                        else if i2 == n { assert(h0.inflight_ok(i)); assert(h0.inflight.entries@[i].cid != cid); }
                    }
                    // the live commands as before: `cid`'s moved from the pool into the host's hands
                    assert forall|c: u64| (#[trigger] self.live(c)) is Some implies self.live(c) == h0.live(c) by {
                        if c == cid {
                            assert(self.executing(cid));
                            let i = self.inflight_idx(cid);
                            assert(i == n);
                            assert(self.live(cid) == Some(tg.spec_cmd()));
                        } else {
                            assert(self.executing(c) == h0.executing(c));
                            if self.executing(c) {
                                let i = self.inflight_idx(c);
                                assert(i < n);
                                assert(h0.inflight.entries@[i].cid == c);
                                assert(h0.inflight_idx(c) == i);
                            } else {
                                assert(s1.cmd_of(c) == s2.cmd_of(c));
                                assert(s0.cmd_of(c) == s1.cmd_of(c));
                            }
                        }
                    }
                    // the invariant, conjunct by conjunct
                    assert(run_ok(&self.e));
                    assert(self.sched.inner.sched_inv());
                    assert(self.sched.inner.latches.tok_id@ == self.e.toks_id());
                    assert(self.sched.inner.id_alloc < 0xFFFF_FFFF_FFFF_FFFFu64);
                    assert(self.snaps@.len() == self.inflight.entries@.len());
                    assert(forall|i: int| 0 <= i < self.inflight.entries@.len() ==> #[trigger] self.inflight_ok(i));
                    assert(forall|c: u64| (#[trigger] self.live(c)) is Some ==> cmd_ready(self.e.cfg(), self.e.id(), self.e.log(), self.e.env(), self.e.others(), self.live(c).unwrap()));
                    assert(forall|c1: u64, c2: u64| c1 != c2 && (#[trigger] self.live(c1)) is Some && (#[trigger] self.live(c2)) is Some ==>
                        txns_disjoint(self.live(c1).unwrap(), self.live(c2).unwrap()));
                    assert(self.host_inv());
                    lemma_call_quiet(h0, *self, None); // [TIO-5c]
                }
            }
        }
    }

    /// A scheduler step of `cid` that keeps the commands (`cmds_kept`) and the executing contexts, with the engine and
    /// the in-flight entries as they were: every other live command is as it was.
    proof fn lemma_kept_live(h0: Self, h1: Self, cid: u64)
        requires
            h1.e == h0.e, h1.inflight == h0.inflight, h1.snaps == h0.snaps,
            TxnSchedulerInner::cmds_kept(h0.sched.inner, h1.sched.inner),
        ensures forall|c: u64| c != cid && (#[trigger] h1.live(c)) is Some ==> h0.live(c) == h1.live(c),
    {
        assert forall|c: u64| c != cid && (#[trigger] h1.live(c)) is Some implies h0.live(c) == h1.live(c) by {
            assert(h1.executing(c) == h0.executing(c));
            if h1.executing(c) { assert(h1.inflight_idx(c) == h0.inflight_idx(c)); }
        }
    }

    /// A command finished by a scheduler step (`cid` gone: unslotted, not pooled, not in flight), the commands kept,
    /// the executing contexts kept, the engine untouched: the invariant holds again.
    proof fn lemma_gone_live(h0: Self, h1: Self, cid: u64)
        requires
            h0.host_inv(), h1.e == h0.e, h1.inflight == h0.inflight, h1.snaps == h0.snaps, h1.glog == h0.glog, h1.ins == h0.ins, // [TG-1], [TIO-2]
            crate::ports::tikv::surface::store::replied(h0.outs@@, h1.outs@@, None), // [TIO-1] the finish handed out errors only
            h1.sched.inner.sched_inv(), h1.sched.inner.latches.tok_id == h0.sched.inner.latches.tok_id,
            h1.sched.inner.id_alloc == h0.sched.inner.id_alloc,
            !h1.sched.inner.slotted(cid), !h0.executing(cid),
            TxnSchedulerInner::cmds_kept(h0.sched.inner, h1.sched.inner),
            TxnSchedulerInner::exec_kept(h0.sched.inner, h1.sched.inner, cid),
        ensures h1.host_inv(),
    {
        lemma_slots_num();
        crate::ports::tikv::surface::store::lemma_io_out_replied(h0.e.log(), h0.outs@@, h1.outs@@, None); // [TIO-1]
        let s0 = h0.sched.inner;
        let s1 = h1.sched.inner;
        Self::lemma_kept_live(h0, h1, cid);
        assert(h1.live(cid) is None) by {
            if s1.pooled(cid) { assert(s1.slotted(cid)); }
        }
        assert forall|i: int| 0 <= i < h1.inflight.entries@.len() implies #[trigger] h1.inflight_ok(i) by {
            let f = h1.inflight.entries@[i];
            assert(h0.inflight_ok(i));
            assert(f.cid != cid);
            assert(s1.ctx_of(f.cid) == s0.ctx_of(f.cid));
            if s1.pooled(f.cid) { assert(s1.cmd_of(f.cid) is Some); assert(s0.cmd_of(f.cid) is Some); }
        }
    }

    /// The command in flight at `idx` takes effect: its certificate at its snapshot, carried to the current view by
    /// its tokens (`agree_hook`, `lemma_slice_frame`, `lemma_commit_chain_stable_same`), its segments folded into the
    /// history and composed, the write under its latches (`effect_hook`), the finish with its wake-ups
    /// (`on_write_finished`); or, the certificate failing, the error reply and the release (`finish_with_err`).
    #[verifier::rlimit(80)] // [T2-3c] the host's invariant is wide (the four facts per in-flight entry)
    pub(crate) fn effect(&mut self, idx: usize, ctx: WriteContext<'_, L>)
        requires
            ctx.facts().extra_op == ExtraOp::Noop, // [T2-4g] the prewrite's gate reads it
            old(self).host_inv(), idx < old(self).inflight_s().entries@.len(),
        ensures
            self.host_inv(),
            self.e_s().cfg() == old(self).e_s().cfg(), self.e_s().env() == old(self).e_s().env(), extends(old(self).e_s().log(), self.e_s().log()),
            self.e_s().toks_id() == old(self).e_s().toks_id(),
            // [TIO-3] IOMatch at the step: the command's reply (its status, when the spec observes it) or its error, then
            // the woken commands' errors; no request taken
            exists|rep: Option<crate::ports::tikv::surface::store::Reply>| #[trigger] crate::ports::tikv::surface::store::replied(old(self).outs_s()@@, self.outs_s()@@, rep),
            crate::protocol::ghost_log_io::recvd_same(old(self).ins_s()@@, self.ins_s()@@),
            // [TIO-5c] the receive half per segment: a first-slice effect's segments claim only the facts its command carries
            self.e_s().id() == old(self).e_s().id(),
            crate::ports::tikv::surface::run_model::slice_eff(old(self).e_s().env(), old(self).inflight_s().entries@[idx as int].cmd) ==>
                crate::ports::tikv::surface::run_model::segs_claim(old(self).e_s().cfg(), old(self).e_s().log(), self.e_s().log(), old(self).inflight_s().entries@[idx as int].cmd),
            host_call(*old(self), *self), // [TIO-5c] one call of a store, as the run model reads it
    {
        proof { crate::ports::tikv::surface::store::lemma_replied_refl(self.outs@@, None); } // [TIO-3]
        let ghost h0 = *self;
        let ghost s0 = self.sched.inner;
        proof { lemma_slots_num(); }
        let f = self.inflight.entries.remove(idx);
        let snap = self.snaps.remove(idx);
        let InFlight { cid, tracker, tag, metadata, cmd, v: Ghost(v0) } = f;
        let ghost fg = h0.inflight.entries@[idx as int];
        let ghost cmdg = cmd;
        // [CS-3] a commit's status reply: its transaction, when the request names keys
        let obs: Option<u64> = match &cmd {
            Command::Commit(c) => if c.keys.len() > 0 { Some(c.lock_ts.into_inner()) } else { None },
            // [DS-W6] a status check: the status segment after it is what tells a rollback (`Aborted`)
            Command::CheckTxnStatus(c) => Some(c.lock_ts.into_inner()),
            _ => None,
        };
        let ghost cfg = self.e.cfg();
        let ghost si = self.e.id(); // [MS-2]
        let ghost h = self.e.log();
        let ghost vn = self.e.view();
        let ghost env0 = self.e.env();
        let ghost oth = self.e.others();
        let ghost sch0 = self.e.sched();
        proof {
            assert(h0.inflight_ok(idx as int));
            assert(h0.executing(cid));
            assert(h0.inflight_idx(cid) == idx);
            assert(h0.live(cid) == Some(cmdg));
            assert(cmd_ready(cfg, si, h, env0, oth, cmdg));
            lemma_stable_of_ready(cfg, si, h, env0, oth, cmdg); // [T2-4e]
            // the entry is out: the others' indices shifted, their cids distinct from `cid`
            assert forall|i: int| 0 <= i < self.inflight.entries@.len() implies #[trigger] self.inflight.entries@[i] == (if i < idx { h0.inflight.entries@[i] } else { h0.inflight.entries@[i + 1] }) by {}
            assert(!self.executing(cid)) by {
                if self.executing(cid) { let i = self.inflight_idx(cid); if i < idx { assert(h0.inflight.entries@[i].cid != h0.inflight.entries@[idx as int].cid); } else { assert(h0.inflight.entries@[i + 1].cid != h0.inflight.entries@[idx as int].cid); } }
            }
            assert(s0.ctx_ok(cid, s0.ctx_of(cid)));
        }
        // the tokens read the current view's slices of the command's hashes: its keys look the same as at the snapshot
        self.sched.agree_hook(&self.e, cid);
        let ghost toks_dom = s0.ctx_of(cid).toks@@.dom();
        proof {
            // the lock is full: its tokens are those of all its hashes, which cover the keys
            assert(s0.ctx_of(cid).lock.owned() =~= s0.ctx_of(cid).lock.hashes());
            assert forall|j: int| 0 <= j < cmd_keys(cmdg).len() implies
                key_same(v0, vn, (#[trigger] cmd_keys(cmdg)[j]).0@) && toks_dom.contains(key_hash(cmd_keys(cmdg)[j].0@)) by {
                let kb = cmd_keys(cmdg)[j].0@;
                let hh = key_hash(kb);
                assert(s0.ctx_of(cid).lock.hashes().contains(hh));
                assert(toks_dom.contains(hh));
                assert(slice_of(v0, hh) == s0.ctx_of(cid).toks@@[hh]);
                assert(slice_of(vn, hh) == s0.ctx_of(cid).toks@@[hh]);
                lemma_slice_frame(v0, vn, kb);
            }
            assert(crate::ports::tikv::surface::effects::keys_carried(cmdg, v0, vn, toks_dom));
        }
        let rc = crate::ports::tikv::surface::effects::run_effect::<E, L>(&self.e, cmd, snap, ctx, Ghost(cfg), Ghost(h), Ghost(vn), Ghost(env0), Ghost(oth), Ghost(sch0), Ghost(toks_dom)); // [T3b-6c-2] the engine in hand
        match rc {
            Err(err) => {
                let ghost o0 = self.outs@@; // [TIO-1]
                self.sched.finish_with_err(cid, StorageError::from(err), None, Tracked(self.outs.borrow_mut())); // [port, T2-3c, T3] the conversion at the caller
                proof {
                    crate::ports::tikv::surface::store::lemma_io_out_replied(self.e.log(), o0, self.outs@@, None); // [TIO-1]
                    Self::lemma_effect_done(h0, *self, cid, idx as int);
                    // [TIO-5c] no segment added
                    crate::ports::tikv::surface::run_model::lemma_segs_claim_refl(cfg, h, cmdg);
                    crate::ports::tikv::surface::asks::lemma_segs_ask_refl(cfg, h, cmdg); // [DS-W3]
                    crate::ports::tikv::surface::segments::lemma_extends_refl(h);
                    lemma_call_effect(h0, *self, idx as int, None);
                }
            }
            Ok(res) => {
                let (wr, log1g, sch1g) = res;
                let ghost log1 = log1g@;
                let ghost sch1 = sch1g@;
                proof {
                    assert(crate::ports::tikv::surface::effects::effect_ok(cfg, si, h, vn, env0, oth, sch0, toks_dom, cmdg, wr, log1, sch1));
                    // the other live commands stay ready: they act for other transactions, so their keys' freshness at
                    // their own timestamps survives this effect's segments (`log_frame`), and the evidence fields are untouched
                    lemma_run_wf(cfg, si, h, env0, oth, sch0);
                    assert forall|c2: u64| c2 != cid && (#[trigger] h0.live(c2)) is Some implies
                        cmd_ready(cfg, si, log1, env0, oth, h0.live(c2).unwrap()) && cmd_ticketed(env0, h0.live(c2).unwrap()) by {
                        lemma_ready_kept(cfg, si, h, log1, env0, oth, h0.live(c2).unwrap(), cmdg);
                    }
                }
                let WriteResult { to_be_write: batch, pr, lock_guards, new_acquired_locks, known_txn_status, ctx: wctx, .. } = wr;
                let ghost gbatch = batch.modifies@; // [TCH]
                let _receipt = self.sched.effect_hook(&mut self.e, cid, batch, Ghost(log1), Ghost(sch1));
                proof { self.writes.borrow_mut().cross(seq![gbatch]); } // [TCH] the batch crosses to the engine
                proof { crate::ports::tikv::surface::store::lemma_io_out_extends(h, log1, self.outs@@); }
                // [CS-3] the commit's status reply, before the reply leaves (`on_write_finished`): at the transaction's
                // primary's store the `ObserveStatus` record joins the history and the reply the replies sent, matched;
                // the other live commands stay ready (the authority only grows, `lemma_ready_observe`)
                let ghost mut rep_g: Option<crate::ports::tikv::surface::store::Reply> = None; // [SR] the reply recorded for this step, if any
                if let Some(tu) = obs {
                    let ghost t = tu as int;
                    let ghost v1 = self.e.view();
                    let ghost outs1 = self.outs@@;
                    proof {
                        match cmdg {
                            Command::Commit(cg) => {
                                assert(crate::ports::tikv::surface::ready::commit_static(cfg, si, cg));
                                assert(crate::ports::tikv::surface::drivers::commit_evidence(cfg, si, h, env0, oth, cg));
                            },
                            Command::CheckTxnStatus(cg) => { assert(crate::ports::tikv::surface::drivers::check_ready_log(cfg, si, h, env0, cg)); }, // [DS-W6]
                            _ => {},
                        }
                    }
                    self.e.observe(Ghost(t));
                    let ghost log2 = self.e.log();
                    let ghost primary_here = crate::protocol::TiKV::ghost_log::primary_home(cfg, t) == si;
                    proof {
                        if primary_here {
                            match cmdg {
                                Command::Commit(cg) => {
                                    crate::ports::tikv::surface::replies::lemma_commit_observe(cfg, si, log1, env0, oth, sch1, v1, t, cg.commit_ts.0 as int);
                                    assert(t == cg.lock_ts.0 as int);
                                    // [TIO-5c] the status segment claims the transaction begun, a fact the commit carries
                                    if crate::ports::tikv::surface::run_model::slice_eff(env0, cmdg) {
                                        crate::ports::tikv::surface::run_model::lemma_bounds_extends(h, log1);
                                        crate::ports::tikv::surface::run_model::lemma_observe_label_of_cmd(cfg, cg);
                                        crate::ports::tikv::surface::run_model::lemma_segs_claim_push(cfg, h, log1, crate::ports::tikv::surface::compose_bridge::observe_label(t), cmdg);
                                    }
                                    rep_g = Some(crate::ports::tikv::surface::store::Reply::Status { txn: t, cts: cg.commit_ts.0 as int, at: log2.len() as int }); // [SR]; [TIO-1] it crosses at the hand-over
                                },
                                Command::CheckTxnStatus(cg) => {
                                    // [DS-W6] the status segment of the checked transaction: no status reply of the first
                                    // slice; what it tells (a rollback's `Aborted`) leaves in the told record below
                                    crate::ports::tikv::surface::replies::lemma_status_observe(cfg, si, log1, env0, oth, sch1, v1, t);
                                    assert(t == cg.lock_ts.0 as int);
                                    assert(!crate::ports::tikv::surface::run_model::slice_eff(env0, cmdg));
                                },
                                _ => {},
                            }
                            crate::ports::tikv::surface::store::lemma_io_out_extends(log1, log2, outs1);
                            assert forall|c2: u64| c2 != cid && (#[trigger] h0.live(c2)) is Some implies
                                cmd_ready(cfg, si, log2, env0, oth, h0.live(c2).unwrap()) && cmd_ticketed(env0, h0.live(c2).unwrap()) by {
                                crate::ports::tikv::surface::replies::lemma_ready_observe(cfg, si, log1, log2, env0, oth, h0.live(c2).unwrap());
                            }
                            // [DS-W3] the status segment answers the status request, one the command asks for
                            crate::ports::tikv::surface::asks::lemma_cmd_covers(cfg, cmdg);
                            crate::ports::tikv::surface::asks::lemma_labels_asked();
                            crate::ports::tikv::surface::asks::lemma_segs_ask_push(cfg, h, log1, crate::ports::tikv::surface::compose_bridge::observe_label(t), cmdg);
                        }
                    }
                }
                proof {
                    // [DS-W5] a command that recorded no status reply hands out, with its result, what its segments told
                    // (a prewrite's acknowledgements, a fence)
                    if rep_g is None {
                        crate::ports::tikv::surface::store::lemma_told_since_matched(h, self.e.log());
                        rep_g = Some(crate::ports::tikv::surface::store::Reply::Told { reps: crate::ports::tikv::surface::store::told_since(h, self.e.log()), at: self.e.log().len() as int });
                    }
                }
                let ghost s1 = self.sched.inner;
                let details = SchedulerDetails::new(tracker);
                proof {
                    assert(s1.ctx_of(cid).cb is Some);
                }
                let ghost o1 = self.outs@@; // [TIO-1]
                let ghost log_r = self.e.log();
                self.sched.on_write_finished(cid, Some(pr), Ok(()), lock_guards, false, false, new_acquired_locks, known_txn_status,
                    tag, wctx.request_source.as_str(), metadata, &details, Ghost(rep_g), Tracked(self.outs.borrow_mut()), Tracked(self.cached.borrow_mut()));
                proof {
                    crate::ports::tikv::surface::store::lemma_io_out_replied(log_r, o1, self.outs@@, rep_g); // [TIO-1] the reply's record is in the history
                    TxnSchedulerInner::<L>::lemma_cmds_kept_trans(s0, s1, self.sched.inner);
                    TxnSchedulerInner::<L>::lemma_exec_kept_trans(s0, s1, self.sched.inner, cid);
                    // [TG-1] the command's segments (and the status reply's), recorded through the handle
                    super::sched_store::glog_record(self.glog.borrow_mut(), super::sched_store::st_of(&h0.e), super::sched_store::st_of(&self.e));
                    Self::lemma_effect_done(h0, *self, cid, idx as int);
                    lemma_call_effect(h0, *self, idx as int, rep_g); // [TIO-5c]
                }
            }
        }
        proof { assert(self.outs_s() == self.outs && h0.outs_s() == h0.outs); } // [TCH-4] the accessors' terms, for the reply's witness
    }

    /// After a command's effect or error (`cid` gone from the scheduler and the host's hands), with the other live
    /// commands ready at the new history: the invariant holds again.
    proof fn lemma_effect_done(h0: Self, h1: Self, cid: u64, idx: int)
        requires
            h0.host_inv(), 0 <= idx < h0.inflight.entries@.len(), h0.inflight.entries@[idx].cid == cid,
            h1.inflight.entries@ == h0.inflight.entries@.remove(idx), h1.snaps@ == h0.snaps@.remove(idx),
            h1.ins == h0.ins, // [TIO-2]
            h1.e.cfg() == h0.e.cfg(), h1.e.env() == h0.e.env(), h1.e.toks_id() == h0.e.toks_id(), run_ok(&h1.e),
            crate::ports::tikv::surface::onepc::onepc_prims_ok(h1.e.cfg(), replay(h1.e.log())), // [1PC-4c]
            h1.sched.inner.sched_inv(), h1.sched.inner.latches.tok_id == h0.sched.inner.latches.tok_id,
            h1.sched.inner.id_alloc >= h0.sched.inner.id_alloc, h1.sched.inner.id_alloc < 0xFFFF_FFFF_FFFF_FFFFu64,
            !h1.sched.inner.slotted(cid),
            TxnSchedulerInner::cmds_kept(h0.sched.inner, h1.sched.inner),
            TxnSchedulerInner::exec_kept(h0.sched.inner, h1.sched.inner, cid),
            forall|c2: u64| c2 != cid && (#[trigger] h0.live(c2)) is Some ==> cmd_ready(h1.e.cfg(), h1.e.id(), h1.e.log(), h1.e.env(), h1.e.others(), h0.live(c2).unwrap())
                && cmd_ticketed(h1.e.env(), h0.live(c2).unwrap()), // [T3b-4 step 2b]
            crate::ports::tikv::surface::store::io_out(h1.e.log(), h1.outs@@), // [CS-3]
            super::sched_store::glog_is(h1.glog@, super::sched_store::st_of(&h1.e)), // [TG-1]
        ensures h1.host_inv(),
    {
        lemma_slots_num();
        let s0 = h0.sched.inner;
        let s1 = h1.sched.inner;
        assert forall|i: int| 0 <= i < h1.inflight.entries@.len() implies #[trigger] h1.inflight.entries@[i] == (if i < idx { h0.inflight.entries@[i] } else { h0.inflight.entries@[i + 1] }) by {}
        assert forall|i: int| 0 <= i < h1.snaps@.len() implies #[trigger] h1.snaps@[i] == (if i < idx { h0.snaps@[i] } else { h0.snaps@[i + 1] }) by {}
        // the in-flight entries: the others, untouched
        assert forall|i: int| 0 <= i < h1.inflight.entries@.len() implies #[trigger] h1.inflight_ok(i) by {
            let f = h1.inflight.entries@[i];
            let i0 = if i < idx { i } else { i + 1 };
            assert(f == h0.inflight.entries@[i0]);
            assert(h1.snaps@[i] == h0.snaps@[i0]);
            assert(h0.inflight_ok(i0));
            assert(f.cid != cid);
            assert(s1.ctx_of(f.cid) == s0.ctx_of(f.cid));
            if s1.pooled(f.cid) { assert(s1.cmd_of(f.cid) is Some); assert(s0.cmd_of(f.cid) is Some); }
        }
        assert forall|i: int, i2: int| 0 <= i < h1.inflight.entries@.len() && 0 <= i2 < h1.inflight.entries@.len() && i != i2 implies
            (#[trigger] h1.inflight.entries@[i]).cid != (#[trigger] h1.inflight.entries@[i2]).cid by {
            let i0 = if i < idx { i } else { i + 1 };
            let i20 = if i2 < idx { i2 } else { i2 + 1 };
            assert(h0.inflight.entries@[i0].cid != h0.inflight.entries@[i20].cid);
        }
        // the live commands: the others as before or gone (a woken command whose deadline passed is finished by
        // the release), `cid`'s gone
        assert forall|c2: u64| c2 != cid && (#[trigger] h1.live(c2)) is Some implies h1.live(c2) == h0.live(c2) by {
            if h1.executing(c2) {
                let i = h1.inflight_idx(c2);
                let i0 = if i < idx { i } else { i + 1 };
                assert(h0.inflight.entries@[i0].cid == c2);
                assert(h0.executing(c2));
                assert(h0.inflight_idx(c2) == i0);
            } else {
                assert(!h0.executing(c2)) by {
                    if h0.executing(c2) {
                        let i0 = h0.inflight_idx(c2);
                        assert(i0 != idx);
                        let i = if i0 < idx { i0 } else { i0 - 1 };
                        assert(h1.inflight.entries@[i].cid == c2);
                    }
                }
                assert(s0.cmd_of(c2) == s1.cmd_of(c2));
            }
        }
        assert(h1.live(cid) is None) by {
            if h1.executing(cid) { let i = h1.inflight_idx(cid); let i0 = if i < idx { i } else { i + 1 }; assert(h0.inflight.entries@[i0].cid != h0.inflight.entries@[idx].cid); }
            if s1.pooled(cid) { assert(s1.slotted(cid)); }
        }
        // the live commands: ready at the new history, for distinct transactions
        assert forall|c: u64| (#[trigger] h1.live(c)) is Some implies cmd_ready(h1.e.cfg(), h1.e.id(), h1.e.log(), h1.e.env(), h1.e.others(), h1.live(c).unwrap())
            && cmd_ticketed(h1.e.env(), h1.live(c).unwrap()) by {
            assert(c != cid);
            assert(h1.live(c) == h0.live(c));
        }
        assert forall|c1: u64, c2: u64| c1 != c2 && (#[trigger] h1.live(c1)) is Some && (#[trigger] h1.live(c2)) is Some implies
            txns_disjoint(h1.live(c1).unwrap(), h1.live(c2).unwrap()) by {
            assert(c1 != cid && c2 != cid);
            assert(h1.live(c1) == h0.live(c1) && h1.live(c2) == h0.live(c2));
        }
        // [TIO-2] the live commands were handed in: the others as before, `cid`'s gone
        assert forall|c: u64| (#[trigger] h1.live(c)) is Some implies h1.ins@@.contains(h1.live(c).unwrap()) by {
            assert(c != cid);
            assert(h1.live(c) == h0.live(c));
        }
        assert(crate::ports::tikv::surface::store::io_out(h1.e.log(), h1.outs@@)); // [CS-3]
    }

    /// The deadline event of a command fires: its callback is taken and answered (if not owned already).
    pub(crate) fn deadline(&mut self, cid: u64)
        requires old(self).host_inv(),
        ensures self.host_inv(), self.e_s() == old(self).e_s(),
            // [TIO-3] IOMatch at the step: the deadline error, if the event owned the context; no request taken
            crate::ports::tikv::surface::store::replied(old(self).outs_s()@@, self.outs_s()@@, None), crate::protocol::ghost_log_io::recvd_same(old(self).ins_s()@@, self.ins_s()@@),
            host_call(*old(self), *self), // [TIO-5c] one call of a store, as the run model reads it
    {
        let ghost h0 = *self;
        let ghost s0 = self.sched.inner;
        self.sched.host_deadline_exceeded(cid, Tracked(self.outs.borrow_mut()));
        proof {
            crate::ports::tikv::surface::store::lemma_io_out_replied(self.e.log(), h0.outs@@, self.outs@@, None); // [TIO-1]
            let s1 = self.sched.inner;
            assert(s1.sched_worker_pool == s0.sched_worker_pool);
            assert forall|c: u64| #[trigger] s1.cmd_of(c) == s0.cmd_of(c) by {
                assert(s1.slotted(c) == s0.slotted(c));
                if s1.slotted(c) { assert(s1.ctx_of(c).task == s0.ctx_of(c).task); }
                assert(s1.pooled(c) == s0.pooled(c));
                if s1.pooled(c) { assert(s1.pool_task(c) == s0.pool_task(c)); }
            }
            assert forall|c: u64| #[trigger] self.live(c) == h0.live(c) by {
                assert(self.executing(c) == h0.executing(c));
                if self.executing(c) { assert(self.inflight_idx(c) == h0.inflight_idx(c)); }
            }
            assert forall|i: int| 0 <= i < self.inflight.entries@.len() implies #[trigger] self.inflight_ok(i) by {
                let f = self.inflight.entries@[i];
                assert(h0.inflight_ok(i));
                assert(s1.slotted(f.cid));
                // the executing context is owned: the deadline event leaves it (`cid` or not)
                assert(s0.ctx_of(f.cid).owned);
                assert(s1.ctx_of(f.cid) == s0.ctx_of(f.cid));
            }
            assert(self.host_inv());
            lemma_call_quiet(h0, *self, None); // [TIO-5c]
        }
    }
}

/// Any schedule of the host's steps keeps `host_inv` (each step's contract); at every point the store's run is a
/// behaviour of the spec with its invariant at every state (`drivers::theorem_run`).
proof fn theorem_host<E: Engine, L: LockManager>(h: &Host<E, L>)
    requires h.host_inv(),
    ensures run_ok(&h.e),
{
}

} // verus!

// ---------------------------------------------------------------------------------------------------
// [T2-4b (b3)] The concurrent scheduler: the task slots and the pool behind locks whose cells carry the halves of
// the authorities, the allocator an atomic with its half, the latches `CLatches`, the authorities in `SchedInv`.
// It lives here because the verifier panics on `TaskContext` named outside this module (roadmap §5 (b3)).
// ---------------------------------------------------------------------------------------------------
verus! {

/// The scheduler invariant's namespace, and the allocator's (vstd's atomics use 0; the allocator's ghost block
/// opens the scheduler invariant, so the two must differ).
pub spec const SCHED_NS: int = 1;
pub spec const ALLOC_NS: int = 2;

/// A task slot's cell: the contexts and the slot's half of its ghost variable.
pub(crate) struct TaskSlotCell {
    pub(crate) map: HashMap<u64, TaskContext>,
    pub(crate) half: Tracked<GhostVar<Map<u64, CtxView>>>,
}

/// The contexts' views, by cid.
pub(crate) open spec fn slot_view(m: Map<u64, TaskContext>) -> Map<u64, CtxView> {
    m.map_values(|c: TaskContext| ctx_view(c))
}

/// The views' map reads the contexts' map: same keys, each context's view.
pub(crate) proof fn lemma_slot_view(m: Map<u64, TaskContext>)
    ensures
        slot_view(m).dom() == m.dom(),
        forall|k: u64| m.dom().contains(k) ==> #[trigger] slot_view(m)[k] == ctx_view(m[k]),
{
    assert(slot_view(m).dom() =~= m.dom());
}

/// The task slot's predicate: the half reads the contexts' views. (Closed: `ctx_view` projects crate-visible
/// fields; `lemma_task_slot_inv` unfolds it.)
pub(crate) struct TaskSlotPred { pub slot_id: Loc }

impl RwLockPredicate<TaskSlotCell> for TaskSlotPred {
    closed spec fn inv(self, c: TaskSlotCell) -> bool {
        &&& c.half@.id() == self.slot_id
        &&& c.half@@ == slot_view(c.map@)
    }
}

pub(crate) proof fn lemma_task_slot_inv(p: TaskSlotPred, c: TaskSlotCell)
    ensures p.inv(c) == (c.half@.id() == p.slot_id && c.half@@ == slot_view(c.map@)),
{
}

/// The pool's cell: the pool, its half, and the pooled tasks' tokens (flagged pooled).
pub(crate) struct PoolCell {
    pub(crate) pool: SchedPool,
    pub(crate) half: Tracked<GhostVar<Seq<Task>>>,
    pub(crate) toks: Tracked<Map<u64, CmdTok>>,
    /// [fix 2026-11-03] The error finishes handed to the pool: a woken command whose deadline passed (upstream
    /// `try_to_wake_up` spawns its `finish_with_err`, "to avoid stack overflow when many queuing tasks fail
    /// successively"), with the spawn's request source and priority. The host runs each from a fresh stack
    /// (`next_finish`). Run inline, a chain of expired waiters was one recursion as deep as the queue (perf.md §3.3).
    pub(crate) fin: VecDeque<(u64, String, CommandPri, StorageError)>,
    /// [fix 2026-11-03] the deferred commands' `Finishing` tokens, by cid
    pub(crate) ftoks: Tracked<Map<u64, CmdTok>>,
}

pub(crate) struct PoolPred { pub pool_id: Loc, pub cmd_id: Loc }

/// The pool's predicate, spelled out: the half reads the ready tasks; every ready task's token is in the cell,
/// pooled; the cell holds no other token.
pub(crate) open spec fn pool_cell_ok(p: PoolPred, c: PoolCell) -> bool {
    &&& c.half@.id() == p.pool_id
    &&& c.half@@ == c.pool.ready@
    &&& forall|i: int| 0 <= i < c.pool.ready@.len() ==> {
        let t = #[trigger] c.pool.ready@[i];
        &&& c.toks@.dom().contains(t.spec_cid())
        &&& c.toks@[t.spec_cid()].id() == p.cmd_id
        &&& c.toks@[t.spec_cid()]@ == (t.spec_cid(), CmdState::Taken(t, true, None))
    }
    &&& forall|cid: u64| #[trigger] c.toks@.dom().contains(cid) ==>
        exists|i: int| 0 <= i < c.pool.ready@.len() && (#[trigger] c.pool.ready@[i]).spec_cid() == cid
    // [fix 2026-11-03] every deferred finish's token is in the cell, `Finishing`; the cell holds no other; one entry
    // per command
    &&& forall|i: int| 0 <= i < c.fin@.len() ==> {
        let e = #[trigger] c.fin@[i];
        &&& c.ftoks@.dom().contains(e.0)
        &&& c.ftoks@[e.0].id() == p.cmd_id
        &&& c.ftoks@[e.0]@ == (e.0, CmdState::Finishing)
    }
    &&& forall|cid: u64| #[trigger] c.ftoks@.dom().contains(cid) ==>
        exists|i: int| 0 <= i < c.fin@.len() && (#[trigger] c.fin@[i]).0 == cid
    &&& forall|i: int, j: int| 0 <= i < j < c.fin@.len() ==> (#[trigger] c.fin@[i]).0 != (#[trigger] c.fin@[j]).0
}

impl RwLockPredicate<PoolCell> for PoolPred {
    closed spec fn inv(self, c: PoolCell) -> bool { pool_cell_ok(self, c) }
}

pub(crate) proof fn lemma_pool_inv(p: PoolPred, c: PoolCell)
    ensures p.inv(c) == pool_cell_ok(p, c),
{
}

/// The allocator's atomic (as vstd's `AtomicU64` with ghost state, spelled out so that its invariant has a
/// namespace of its own): the permission and the allocator's ghost half, the half reading the value.
pub(crate) struct AllocInvPred;

impl InvariantPredicate<(Loc, int), (PermissionU64, GhostVar<u64>)> for AllocInvPred {
    open spec fn inv(k: (Loc, int), v: (PermissionU64, GhostVar<u64>)) -> bool {
        &&& v.0.view().patomic == k.1
        &&& v.1.id() == k.0
        &&& v.1@ == v.0.view().value
    }
}

pub(crate) struct AllocAtomic {
    pub(crate) patomic: PAtomicU64,
    pub(crate) inv: Tracked<AtomicInvariant<(Loc, int), (PermissionU64, GhostVar<u64>), AllocInvPred>>,
}

impl AllocAtomic {
    pub(crate) open spec fn well_formed(&self) -> bool {
        &&& self.inv@.constant().1 == self.patomic.id()
        &&& self.inv@.namespace() == ALLOC_NS
    }
    /// The allocator's half's location.
    pub(crate) open spec fn constant(&self) -> Loc { self.inv@.constant().0 }

    pub(crate) fn new(Ghost(k): Ghost<Loc>, u: u64, Tracked(g): Tracked<GhostVar<u64>>) -> (t: Self)
        requires g.id() == k, g@ == u,
        ensures t.well_formed() && t.constant() == k,
    {
        let (patomic, Tracked(perm)) = PAtomicU64::new(u);
        let tracked pair = (perm, g);
        let tracked inv = AtomicInvariant::<(Loc, int), (PermissionU64, GhostVar<u64>), AllocInvPred>::new((k, patomic.id()), pair, ALLOC_NS);
        AllocAtomic { patomic, inv: Tracked(inv) }
    }
}

/// The concurrent parts (built verified by `cnew_parts`; the constructor wires them with the other fields).
pub(crate) struct CParts {
    pub(crate) task_slots: Vec<RwLock<TaskSlotCell, TaskSlotPred>>,
    pub(crate) id_alloc: AllocAtomic,
    pub(crate) latches: CLatches,
    pub(crate) sched_worker_pool: RwLock<PoolCell, PoolPred>,
    pub(crate) inv: Tracked<SchedInv>,
}

impl CParts {
    pub(crate) open spec fn k(&self) -> SchedK { self.inv@.constant() }

    /// The parts are the invariant's: every slot's predicate names its authority's location, the allocator's and
    /// the pool's too, the latches are the constant's.
    pub(crate) open spec fn wf(&self) -> bool {
        &&& self.inv@.namespace() == SCHED_NS
        &&& self.k().slot_ids.len() == TASKS_SLOTS_NUM
        &&& self.task_slots@.len() == TASKS_SLOTS_NUM
        &&& forall|s: int| 0 <= s < TASKS_SLOTS_NUM ==> (#[trigger] self.task_slots@[s]).pred() == (TaskSlotPred { slot_id: self.k().slot_ids[s] })
        &&& self.id_alloc.well_formed() && self.id_alloc.constant() == self.k().alloc_id
        &&& self.latches.wf() && k_matches(self.k(), &self.latches)
        &&& self.sched_worker_pool.pred() == (PoolPred { pool_id: self.k().pool_id, cmd_id: self.k().cmd_id })
    }
}

/// The concurrent parts, with the store's token map: every slot empty, the allocator at zero, the pool empty, the
/// authorities reading them and satisfying the fine invariant.
pub(crate) fn cnew_parts(latch_size: usize, Tracked(all): Tracked<Toks>, Ghost(st0): Ghost<StoreSt>)
    -> (r: (CParts, Tracked<GhostVar<StoreSt>>))
    requires latch_size > 0, all@.dom() == ISet::<u64>::full(), st_run_ok(st0), st0.toks_id == all.id(),
    ensures
        r.0.wf(), r.0.k().tok_id == all.id(),
        // [T2-4c] the store's half, for the engine's cell
        r.1@.id() == r.0.k().st_id, r.1@@ == st0,
{
    let (latches, Tracked(lat_auths)) = CLatches::new(latch_size, Tracked(all));
    let ghost lat_v = latches.abs(lat_auths);
    // the task slots
    let tracked mut slot_auths: Map<int, GhostVarAuth<Map<u64, CtxView>>> = Map::tracked_empty();
    let ghost mut slot_ids: Seq<Loc> = Seq::empty();
    let mut task_slots: Vec<RwLock<TaskSlotCell, TaskSlotPred>> = Vec::with_capacity(TASKS_SLOTS_NUM);
    let mut i: usize = 0;
    while i < TASKS_SLOTS_NUM
        invariant
            i <= TASKS_SLOTS_NUM, task_slots@.len() == i, slot_ids.len() == i,
            forall|s: int| 0 <= s < i ==> (#[trigger] task_slots@[s]).pred() == (TaskSlotPred { slot_id: slot_ids[s] }),
            forall|s: int| 0 <= s < i ==> #[trigger] slot_auths.dom().contains(s),
            forall|s: int| 0 <= s < i ==> (#[trigger] slot_auths[s]).id() == slot_ids[s],
            forall|s: int| 0 <= s < i ==> (#[trigger] slot_auths[s])@ == Map::<u64, CtxView>::empty(),
        decreases TASKS_SLOTS_NUM - i,
    {
        let tracked (auth, var) = GhostVarAuth::<Map<u64, CtxView>>::new(Map::empty());
        let ghost pred = TaskSlotPred { slot_id: var.id() };
        let map: HashMap<u64, TaskContext> = HashMap::new();
        let ghost auths0 = slot_auths;
        let ghost ids0 = slot_ids;
        let ghost auth_v = auth;
        proof {
            slot_auths.tracked_insert(i as int, auth);
            slot_ids = slot_ids.push(var.id());
            assert(slot_view(map@) =~= Map::<u64, CtxView>::empty());
            assert forall|s: int| 0 <= s < i + 1 implies #[trigger] slot_auths.dom().contains(s) by {
                if s != i { assert(auths0.dom().contains(s)); }
            }
            assert forall|s: int| 0 <= s < i + 1 implies (#[trigger] slot_auths[s]).id() == slot_ids[s] by {
                if s == i { assert(slot_auths[s] == auth_v); assert(slot_ids[s] == var.id()); } else { assert(slot_auths[s] == auths0[s]); assert(slot_ids[s] == ids0[s]); }
            }
            assert forall|s: int| 0 <= s < i + 1 implies (#[trigger] slot_auths[s])@ == Map::<u64, CtxView>::empty() by {
                if s == i { assert(slot_auths[s] == auth_v); } else { assert(slot_auths[s] == auths0[s]); }
            }
            lemma_task_slot_inv(pred, TaskSlotCell { map, half: Tracked(var) });
        }
        task_slots.push(RwLock::new(TaskSlotCell { map, half: Tracked(var) }, Ghost(pred)));
        i += 1;
    }
    // the allocator
    let tracked (alloc_auth, alloc_var) = GhostVarAuth::<u64>::new(0u64);
    let ghost alloc_id = alloc_var.id();
    let id_alloc = AllocAtomic::new(Ghost(alloc_id), 0, Tracked(alloc_var));
    // the pool
    let tracked (pool_auth, pool_var) = GhostVarAuth::<Seq<Task>>::new(Seq::empty());
    let ghost pool_id = pool_var.id();
    // the commands' states
    let tracked (cmd, _cs) = GhostIMapAuth::<u64, CmdState>::new(IMap::empty());
    // [T2-4c] the store's value, the transactions in use, the arrivals
    let tracked (st_auth, st_var) = GhostVarAuth::<StoreSt>::new(st0);
    let tracked (arr, _as) = GhostIMapAuth::<nat, Command>::new(IMap::empty());
    let tracked (pend, _ps) = GhostIMapAuth::<nat, crate::ports::tikv::surface::store::Reply>::new(IMap::empty()); // [TIO-4] the pending replies
    let tracked (srv, _ss) = GhostIMapAuth::<nat, (nat, Command)>::new(IMap::empty()); // [TIO-6] the served requests' tickets
    let ghost k = SchedK {
        size: latches.size, tok_id: latches.tok_id@, lat_ids: latches.var_ids@, slot_ids,
        alloc_id, pool_id, cmd_id: cmd.id(),
        st_id: st_var.id(), arr_id: arr.id(), pend_id: pend.id(), srv_id: srv.id(), wbase: st0.view, // [TCH-2]
    };
    let ghost ppred = PoolPred { pool_id, cmd_id: k.cmd_id };
    let pool = SchedPool::new_for_port();
    let tracked ptoks: Map<u64, CmdTok> = Map::tracked_empty();
    let fin: VecDeque<(u64, String, CommandPri, StorageError)> = VecDeque::new(); // [fix 2026-11-03]
    let tracked ftoks: Map<u64, CmdTok> = Map::tracked_empty();
    proof {
        assert(pool.ready@ =~= Seq::<Task>::empty());
        assert(fin@ =~= Seq::<(u64, String, CommandPri, StorageError)>::empty());
        lemma_pool_inv(ppred, PoolCell { pool, half: Tracked(pool_var), toks: Tracked(ptoks), fin, ftoks: Tracked(ftoks) });
    }
    let sched_worker_pool = RwLock::new(PoolCell { pool, half: Tracked(pool_var), toks: Tracked(ptoks), fin, ftoks: Tracked(ftoks) }, Ghost(ppred));
    // the invariant
    let tracked parked: Map<u64, CmdTok> = Map::tracked_empty();
    // [TG-1] the store's history so far, taken behind the library's handle (it is a legal closed log: `st_run_ok`)
    let tracked glog = super::sched_store::glog_start(st0);
    let tracked g = SchedGhost { lat: lat_auths, slots: slot_auths, alloc: alloc_auth, pool: pool_auth, cmd, parked, store: st_auth, arr, arr_next: 0nat, ins: crate::protocol::ghost_log_io::IoRec::new(), outs: crate::protocol::ghost_log_io::IoRec::new(), pend, pend_next: 0nat, glog, hist: seq![super::sched_store::Bound { log: st0.log.len(), ins: 0, outs: 0, served: None, sl: false, env: st0.env }], srv, srv_next: 0nat, writes: crate::protocol::ghost_log_io::IoRec::new(), refusals: crate::protocol::ghost_log_io::IoRec::new(), cached: crate::protocol::ghost_log_io::IoRec::new() }; // [TIO-4] fresh records; [TIO-6] the run starts
    proof {
        lemma_slots_num();
        super::sched_store::lemma_run_start(st0.cfg, st0.log, st0.env); // [TIO-6]
        assert(g.wf(k));
        let v = g.view(k);
        assert(v.lat =~= lat_v);
        assert(v.lat.wf());
        assert forall|s: int| 0 <= s < TASKS_SLOTS_NUM implies (#[trigger] v.slots[s]).dom().finite() by {
            assert(v.slots[s] == Map::<u64, CtxView>::empty());
        }
        assert forall|s: int, cid: u64| 0 <= s < TASKS_SLOTS_NUM && #[trigger] v.slots[s].contains_key(cid) implies false by {
            assert(v.slots[s] == Map::<u64, CtxView>::empty());
        }
        assert forall|h: u64, c: u64| !(#[trigger] v.lat.queued(h, c)) by {
            v.lat.lemma_slot_of(h);
            assert(v.lat.queue(h) == lat_auths[v.lat.slot_of(h)]@@);
        }
        assert(v.slots_ok());
        assert(v.inv());
        // [T2-4c] the store layer: no live command, no arrival
        assert forall|c: u64| !((#[trigger] live_cmd(v, c)) is Some) by { assert(!v.cmd.dom().contains(c)); }
        assert forall|a: nat| !(#[trigger] g.sview().arr.dom().contains(a)) by {}
        assert(store_ok(k.tok_id, v, g.sview()));
    }
    let tracked inv = AtomicInvariant::<SchedK, SchedGhost, FinePred>::new(k, g, SCHED_NS);
    (CParts { task_slots, id_alloc, latches, sched_worker_pool, inv: Tracked(inv) }, Tracked(st_var))
}


} // verus!

// [port, T2-4c (3), T9-sync] The cells behind the task-slot and pool locks hold callbacks and futures that are
// `Send` but not `Sync` (upstream keeps them in `parking_lot::Mutex`, which is `Sync` for `Send` contents; vstd's
// `RwLock` asks `Sync` of its contents because it hands out shared references to readers). The proof takes these
// two locks with `acquire_write` only — a cell is never shared by reference across threads — so the markers claim
// nothing the code does not already guarantee. Trusted (Rust-level) markers, listed in `surface/trusted.txt`.
unsafe impl Sync for TaskSlotCell {}
unsafe impl Sync for PoolCell {}


// ---------------------------------------------------------------------------------------------------
// [T2-4b (b3)] The concurrent scheduler's inner struct and its synchronous parts, `&self` as upstream
// ---------------------------------------------------------------------------------------------------
verus! {

/// `TxnSchedulerInner` with the shared parts concurrent (`CParts`' fields) and the rest as it is.
#[verifier::reject_recursive_types(L)]
pub(crate) struct CTxnSchedulerInner<L: LockManager> {
    pub(crate) task_slots: Vec<RwLock<TaskSlotCell, TaskSlotPred>>,
    pub(crate) id_alloc: AllocAtomic,
    pub(crate) latches: CLatches,
    pub(crate) sched_pending_write_threshold: usize,
    pub(crate) sched_worker_pool: RwLock<PoolCell, PoolPred>,
    pub(crate) inv: Tracked<SchedInv>,
    pub(crate) resource_manager: Option<Arc<ResourceGroupManager>>,
    pub(crate) running_write_bytes: Arc<AtomicUsize>,
    pub(crate) flow_controller: Arc<FlowController>,
    pub(crate) causal_ts_provider: Option<Arc<CausalTsProviderImpl>>,
    pub(crate) control_mutex: Arc<crate::ports::tikv::shims::tokio::sync::Mutex<bool>>,
    pub(crate) lock_mgr: L,
    pub(crate) concurrency_manager: ConcurrencyManager,
    pub(crate) pipelined_pessimistic_lock: Arc<AtomicBool>,
    pub(crate) in_memory_pessimistic_lock: Arc<AtomicBool>,
    pub(crate) enable_async_apply_prewrite: bool,
    pub(crate) pessimistic_lock_wake_up_delay_duration_ms: Arc<AtomicU64>,
    pub(crate) resource_tag_factory: ResourceTagFactory,
    pub(crate) lock_wait_queues: LockWaitQueues<L>,
    pub(crate) quota_limiter: Arc<QuotaLimiter>,
    pub(crate) feature_gate: FeatureGate,
    pub(crate) txn_status_cache: Arc<TxnStatusCache>,
    pub(crate) memory_quota: Arc<MemoryQuota>,
    pub(crate) in_memory_peer_size_limit: Arc<AtomicU64>,
    pub(crate) in_memory_instance_size_limit: Arc<AtomicU64>,
}

impl<L: LockManager> CTxnSchedulerInner<L> {
    pub(crate) open spec fn k(&self) -> SchedK { self.inv@.constant() }

    /// As `CParts::wf`.
    pub(crate) open spec fn wf(&self) -> bool {
        &&& self.inv@.namespace() == SCHED_NS
        &&& self.k().slot_ids.len() == TASKS_SLOTS_NUM
        &&& self.task_slots@.len() == TASKS_SLOTS_NUM
        &&& forall|s: int| 0 <= s < TASKS_SLOTS_NUM ==> (#[trigger] self.task_slots@[s]).pred() == (TaskSlotPred { slot_id: self.k().slot_ids[s] })
        &&& self.id_alloc.well_formed() && self.id_alloc.constant() == self.k().alloc_id
        &&& self.latches.wf() && k_matches(self.k(), &self.latches)
        &&& self.sched_worker_pool.pred() == (PoolPred { pool_id: self.k().pool_id, cmd_id: self.k().cmd_id })
    }

    /// [port, T2-4b, T9-call] `running_write_bytes.fetch_add` and the gauges (`new_task_context`'s metrics)
    #[verifier::external_body]
    fn add_running_write_bytes(&self, n: usize) {
        let running_write_bytes = self.running_write_bytes.fetch_add(n, Ordering::SeqCst) as i64;
        SCHED_WRITING_BYTES_GAUGE.set(running_write_bytes.wrapping_add(n as i64));
        SCHED_CONTEX_GAUGE.inc();
    }

    /// [port, T2-4b, T9-call] `running_write_bytes.fetch_sub` and the gauges (`dequeue_task_context`'s metrics)
    #[verifier::external_body]
    fn sub_running_write_bytes(&self, n: usize) {
        let running_write_bytes = self.running_write_bytes.fetch_sub(n, Ordering::SeqCst) as i64;
        SCHED_WRITING_BYTES_GAUGE.set(running_write_bytes.wrapping_sub(n as i64));
        SCHED_CONTEX_GAUGE.dec();
    }

    /// Generates the next command ID (`fetch_add(1) + 1`, the atomic's), with the cid's issued token.
    /// [port, T2-4b, T9-ghost] the issued token out beside the cid
    /// [port, T2-4b, T9-assume] the allocator does not reach `u64::MAX` within a run (upstream wraps silently, which
    /// would reuse cids): assumed in the atomic's ghost block
    pub(crate) fn gen_id(&self) -> (r: (u64, Tracked<CmdTok>))
        requires self.wf(),
        ensures tok_is(r.1@, self.k(), r.0, CmdState::Issued),
    {
        let tracked cred = create_open_invariant_credit();
        let tracked mut out: Map<u64, CmdTok> = Map::tracked_empty();
        let ghost mut newv: u64 = 0;
        let prev;
        open_atomic_invariant!(self.id_alloc.inv.borrow() => pair => {
            let tracked (mut perm, mut g) = pair;
            proof { assume(perm.view().value < 0xFFFF_FFFF_FFFF_FFFEu64); } // [T9-assume] the allocator does not reach `u64::MAX`
            prev = self.id_alloc.patomic.fetch_add(Tracked(&mut perm), 1);
            proof {
                let tracked t = ghost_gen_id(self.inv.borrow(), &mut g, cred);
                newv = g@;
                out.tracked_insert(newv, t);
                pair = (perm, g);
            }
        });
        let tracked t = out.tracked_remove(newv);
        proof { assert(newv == prev + 1); }
        (prev + 1, Tracked(t))
    }

    fn new_task_context(
        &self,
        task: Task,
        callback: SchedulerTaskCallback,
        prepared_latches: Option<Lock>,
    ) -> (r: TaskContext)
        requires self.wf(), task.has_cmd(), prepared_latches is None,
        ensures
            r.lock.wf(), r.lock.owned_count == 0, r.task == Some(task), r.cb is Some, r.pr is None, !r.owned, !r.parked@,
            r.woken_up_resumable_lock_requests.0@.len() == 0,
            r.toks@.id() == self.k().tok_id, r.toks@@ == IMap::<u64, HashSlice>::empty(),
            cmd_covers(task.spec_cmd(), r.lock),
    {
        // [port, T2-3b, T9-ghost] a fresh context holds no tokens
        let toks = self.latches.empty_toks();
        let tctx = TaskContext::new(task, callback, prepared_latches, toks);
        self.add_running_write_bytes(tctx.write_bytes);
        tctx
    }

    /// `execute` (the port's hook: the task queued on the pool for the host's step), with the task's token.
    fn execute(&self, task: Task, Tracked(tok): Tracked<CmdTok>)
        requires self.wf(), tok_is(tok, self.k(), task.spec_cid(), CmdState::Taken(task, false, None)),
    {
        let (cell, handle) = self.sched_worker_pool.acquire_write();
        proof { lemma_pool_inv(self.sched_worker_pool.pred(), cell); }
        let PoolCell { pool: mut pool, half: Tracked(mut half), toks: Tracked(mut toks), fin, ftoks } = cell;
        let tracked cred = create_open_invariant_credit();
        let tracked mut tok = tok;
        let ghost p0 = pool.ready@;
        proof {
            ghost_pool_push(self.inv.borrow(), &mut half, &mut tok, task, cred);
            // the cell holds no token for it: its tokens are the pooled tasks'
            if toks.dom().contains(task.spec_cid()) {
                let i = choose|i: int| 0 <= i < p0.len() && (#[trigger] p0[i]).spec_cid() == task.spec_cid();
                assert(false);
            }
            toks.tracked_insert(task.spec_cid(), tok);
        }
        pool.enqueue(task);
        proof {
            let ghost p1 = pool.ready@;
            let ppred = self.sched_worker_pool.pred();
            assert forall|i: int| 0 <= i < p1.len() implies {
                let t = #[trigger] p1[i];
                &&& toks.dom().contains(t.spec_cid())
                &&& toks[t.spec_cid()].id() == ppred.cmd_id
                &&& toks[t.spec_cid()]@ == (t.spec_cid(), CmdState::Taken(t, true, None))
            } by {
                if i < p0.len() { assert(p1[i] == p0[i]); assert(p0[i].spec_cid() != task.spec_cid()); } else { assert(p1[i] == task); }
            }
            assert forall|cid: u64| #[trigger] toks.dom().contains(cid) implies
                exists|i: int| 0 <= i < p1.len() && (#[trigger] p1[i]).spec_cid() == cid by {
                if cid == task.spec_cid() { assert(p1[p0.len() as int].spec_cid() == cid); }
                else {
                    let i = choose|i: int| 0 <= i < p0.len() && (#[trigger] p0[i]).spec_cid() == cid;
                    assert(p1[i].spec_cid() == cid);
                }
            }
            lemma_pool_inv(ppred, PoolCell { pool, half: Tracked(half), toks: Tracked(toks), fin, ftoks });
        }
        handle.release_write(PoolCell { pool, half: Tracked(half), toks: Tracked(toks), fin, ftoks });
    }

    /// The pre-check hook: a parked command noted for the host's deadline event (under the pool's lock; the parked
    /// list is not in the view).
    fn fail_fast_or_check_deadline(&self, cid: u64, deadline: Deadline)
        requires self.wf(),
    {
        let (cell, handle) = self.sched_worker_pool.acquire_write();
        proof { lemma_pool_inv(self.sched_worker_pool.pred(), cell); }
        let PoolCell { pool: mut pool, half: Tracked(half), toks: Tracked(toks), fin, ftoks } = cell;
        pool.note_parked(cid, deadline);
        proof { lemma_pool_inv(self.sched_worker_pool.pred(), PoolCell { pool, half: Tracked(half), toks: Tracked(toks), fin, ftoks }); }
        handle.release_write(PoolCell { pool, half: Tracked(half), toks: Tracked(toks), fin, ftoks });
    }

    /// `schedule_command` (upstream's `&self`): the context built and inserted under its task slot, the latches
    /// acquired through the acquire client, the task executed (its token to the pool) or parked.
    /// [port, T2-4b, T9-ghost] the cid's issued token in (from `gen_id`)
    pub(crate) fn schedule_command(
        &self,
        task: Task,
        callback: SchedulerTaskCallback,
        prepared_latches: Option<Lock>,
        Tracked(issued): Tracked<CmdTok>,
        Tracked(arr): Tracked<GhostIPointsTo<nat, Command>>, // [port, T2-4c, T9-ghost] the request's arrival token
    )
        requires
            self.wf(), task.has_cmd(), prepared_latches is None,
            arr.id() == self.k().arr_id, arr.value() == task.spec_cmd(),
            tok_is(issued, self.k(), task.spec_cid(), CmdState::Issued),
    {
        let now = Instant::now();
        let cid = task.cid();
        let tracker_token = task.tracker_token();
        let cmd = task.cmd();
        debug!("received new command"; "cid" => cid, "cmd" => ?cmd, "tracker" => ?tracker_token);

        let tag = cmd.tag();
        let priority_tag = get_priority_tag(cmd.priority());
        let cmd_type = cmd.request_type();
        cmd.incr_cmd_metric();
        SCHED_STAGE_COUNTER_VEC.get(tag).new.inc();
        SCHED_COMMANDS_PRI_COUNTER_VEC_STATIC
            .get(priority_tag)
            .inc();

        proof { lemma_slots_num(); }
        let new_tctx = self.new_task_context(task, callback, prepared_latches);
        let idx = id_index(cid);
        // [port, T2-4b, T9-syntax] the slot's `lock()` as the cell taken out and put back (`acquire_write` / `release_write`)
        let (cell, handle) = self.task_slots[idx].acquire_write();
        let ghost spred = self.task_slots@[idx as int].pred();
        proof { lemma_task_slot_inv(spred, cell); }
        let TaskSlotCell { map: mut slot, half: Tracked(mut half) } = cell;
        let tracked cred1 = create_open_invariant_credit();
        let tracked mut tok = issued;
        proof { ghost_issued_unslotted(self.inv.borrow(), &half, &tok, cid, cred1); }
        // [port, T2-3b, T3] `task_slot.entry(cid).or_insert_with(|| new_task_context(..))`: the cid is fresh (issued)
        if !slot.contains_key(&cid) {
            let ghost c1 = ctx_view(new_tctx);
            slot.insert(cid, new_tctx);
            let tracked cred2 = create_open_invariant_credit();
            proof {
                ghost_ctx_insert(self.inv.borrow(), &mut half, &mut tok, arr, cid, c1, cred2);
                assert(half@ =~= slot_view(slot@));
            }
        }
        // [port, T2-3b, T3] `task_slot.get_mut(&cid).unwrap()` as the context taken out of the slot and put back
        let ghost m0 = slot@;
        proof { lemma_slot_view(m0); }
        let mut tctx = slot.remove(&cid).unwrap();
        GLOBAL_TRACKERS.with_tracker(tracker_token, |tracker: &mut Tracker| {
            tracker.metrics.grpc_process_nanos = now.saturating_elapsed_nanos();
            tracker.req_info.request_type = cmd_type;
            tracker.req_info.cid = cid;
        });
        let ghost c0 = ctx_view(tctx);
        let n = tctx.lock.required_hashes.len();
        let ghost l0 = tctx.lock;
        proof {
            // a fresh context: no tokens, no owned hashes
            assert(l0.owned() =~= Seq::<u64>::empty());
            assert(tctx.toks@@.dom() =~= hash_set(l0.owned()));
        }
        // [port, T2-4b, T9-ghost] the acquire with the client: the slot's half and the context travel with it
        proof { assert(half@[cid] == c0); }
        let tracked mut c: AcqClient<'_> = AcqClient::new(self.inv.borrow(), half, tok, cid, l0, PreKind::Acq);
        let ghost cinit = c;
        let acquired = self.latches.acquire::<AcqClient<'_>>(&mut tctx.lock, cid, Tracked(tctx.toks.borrow_mut()), Tracked(&mut c));
        tctx.parked = Ghost(!acquired);
        let ghost cfin = c;
        let tracked (half, mut tokmap) = c.into_parts();
        proof {
            // the client's identity survived the call: its invariant's constant and the initial context
            assert(cfin.frozen() == cinit.frozen());
            assert(cfin.k() == self.k() && cfin.c_init == c0);
            assert(cfin.wf());
            // the view's context is the exec one
            lemma_acq_ctx_exec(c0, cfin.steps_, l0, tctx.lock, tctx.toks@@, cid, acquired);
            assert(cfin.ctx() == ctx_after_steps(c0, cfin.steps_));
            assert(half@[cid] == ctx_view(tctx));
            // the slot's other contexts as they were (the call touched this command's entry alone)
            assert(half@.remove(cid) == slot_view(m0).remove(cid));
            assert forall|k: u64| k != cid implies #[trigger] half@.dom().contains(k) == m0.dom().contains(k)
                && (m0.dom().contains(k) ==> half@[k] == ctx_view(m0[k])) by {
                assert(half@.remove(cid).dom().contains(k) == slot_view(m0).remove(cid).dom().contains(k));
                if m0.dom().contains(k) { assert(half@.remove(cid)[k] == slot_view(m0).remove(cid)[k]); }
            }
        }
        let tracked mut half = half;
        if acquired {
            fail_point!("txn_scheduler_acquire_success");
            tctx.on_schedule();
            let task = tctx.task.take().unwrap();
            let tracked cred3 = create_open_invariant_credit();
            // the token is still held (acquiring: the last step owned its hash); the task taken, it says `Taken`
            proof { assert(cfin.holding() && cfin.state() is Acquiring); }
            let tracked mut taken_tok = tokmap.tracked_remove(cid);
            proof { ghost_ctx_take_task(self.inv.borrow(), &mut half, &mut taken_tok, cid, ctx_view(tctx), cred3); }
            slot.insert(cid, tctx);
            proof {
                lemma_slot_view(slot@);
                assert forall|k: u64| #[trigger] half@.dom().contains(k) == slot_view(slot@).dom().contains(k) by {
                    if k != cid { assert(half@.dom().contains(k) == m0.dom().contains(k)); }
                }
                assert forall|k: u64| half@.dom().contains(k) implies #[trigger] half@[k] == slot_view(slot@)[k] by {
                    if k != cid { assert(slot@[k] == m0[k]); assert(half@[k] == ctx_view(m0[k])); }
                }
                assert(half@ =~= slot_view(slot@));
                lemma_task_slot_inv(spred, TaskSlotCell { map: slot, half: Tracked(half) });
            }
            handle.release_write(TaskSlotCell { map: slot, half: Tracked(half) });
            self.execute(task, Tracked(taken_tok));
            return;
        }
        // [port, T2-3b, T3] `tctx.task.as_ref().unwrap().cmd()` as a match on the field; what the pre-check hook reads
        // of the command (its deadline) is copied out first
        let cmd = match &tctx.task { Some(t) => t.cmd(), None => unreachable_no_task() };
        let deadline = cmd.deadline();
        slot.insert(cid, tctx);
        proof {
            lemma_slot_view(slot@);
            assert forall|k: u64| #[trigger] half@.dom().contains(k) == slot_view(slot@).dom().contains(k) by {
                if k != cid { assert(half@.dom().contains(k) == m0.dom().contains(k)); }
            }
            assert forall|k: u64| half@.dom().contains(k) implies #[trigger] half@[k] == slot_view(slot@)[k] by {
                if k != cid { assert(slot@[k] == m0[k]); assert(half@[k] == ctx_view(m0[k])); }
            }
            assert(half@ =~= slot_view(slot@));
            lemma_task_slot_inv(spred, TaskSlotCell { map: slot, half: Tracked(half) });
        }
        handle.release_write(TaskSlotCell { map: slot, half: Tracked(half) });
        self.fail_fast_or_check_deadline(cid, deadline);
        fail_point!("txn_scheduler_acquire_fail");
    }
}

} // verus!

// ---------------------------------------------------------------------------------------------------
// [T2-4b (b3)] The wake-up / release group, `&self` as upstream
// ---------------------------------------------------------------------------------------------------
verus! {

impl<L: LockManager> CTxnSchedulerInner<L> {
    /// [port, T2-4b, T9-call] as `TxnScheduler::put_back_lock_wait_entries` (`requires false`: the pessimistic
    /// lock-wait lists are empty under the gate, which every call site proves), `&self`
    #[verifier::external_body]
    fn put_back_lock_wait_entries(&self, entries: SVec<Box<LockWaitEntry>>)
        requires false,
    {
        for entry in entries.into_iter() {
            self.lock_wait_queues.push_lock_wait(entry, Default::default());
        }
    }

    /// `dequeue_task_context` by the thread finishing `cid`, holding its token (`Taken`, not pooled: after the
    /// execution; `Finishing`: the woken command whose deadline passed): the context out of its slot, the token
    /// `Releasing`.
    /// [port, T2-4b, T9-ghost] the token in and out
    fn dequeue_task_context(&self, cid: u64, Tracked(tok): Tracked<CmdTok>) -> (r: (TaskContext, Tracked<CmdTok>))
        requires
            self.wf(), tok.id() == self.k().cmd_id, tok.key() == cid,
            (tok.value() is Taken && !tok.value()->Taken_1) || tok.value() is Done || tok.value() is Finishing,
        ensures
            tok_is(r.1@, self.k(), cid, CmdState::Releasing(r.0.lock, 0int)),
            r.0.lock.wf(), !r.0.parked@, r.0.woken_up_resumable_lock_requests.0@.len() == 0,
            r.0.toks@.id() == self.k().tok_id, r.0.toks@@.dom() == hash_set(r.0.lock.owned()),
            tok.value() is Taken || tok.value() is Done ==> r.0.task is None,
            tok.value() is Taken && tok.value()->Taken_2 is Some ==> r.0.cb is Some,
            tok.value() is Done ==> (r.0.cb is Some) == !tok.value()->Done_1, // [PL-7] an early reply took it
            tok.value() is Finishing ==> r.0.task is Some,
    {
        proof { lemma_slots_num(); }
        // [port, T2-4b, T9-syntax] the slot's `lock()` as the cell taken out and put back
        let idx = id_index(cid);
        let (cell, handle) = self.task_slots[idx].acquire_write();
        let ghost spred = self.task_slots@[idx as int].pred();
        proof { lemma_task_slot_inv(spred, cell); }
        let TaskSlotCell { map: mut slot, half: Tracked(mut half) } = cell;
        let tracked mut tok = tok;
        let tracked cred = create_open_invariant_credit();
        let ghost m0 = slot@;
        let ghost h0 = half@;
        proof {
            lemma_slot_view(m0);
            ghost_ctx_remove(self.inv.borrow(), &mut half, &mut tok, cid, cred);
            assert(m0.dom().contains(cid));
        }
        let tctx = slot.remove(&cid).unwrap();
        proof {
            assert(ctx_view(tctx) == h0[cid]);
            lemma_slot_view(slot@);
            assert forall|k: u64| #[trigger] half@.dom().contains(k) == slot_view(slot@).dom().contains(k) by {}
            assert forall|k: u64| half@.dom().contains(k) implies #[trigger] half@[k] == slot_view(slot@)[k] by {
                assert(half@[k] == h0[k]);
                assert(slot@[k] == m0[k]);
            }
            assert(half@ =~= slot_view(slot@));
            lemma_task_slot_inv(spred, TaskSlotCell { map: slot, half: Tracked(half) });
        }
        handle.release_write(TaskSlotCell { map: slot, half: Tracked(half) });
        self.sub_running_write_bytes(tctx.write_bytes);
        (tctx, Tracked(tok))
    }

    /// [PL-7] `take_task_cb` by the executing thread of a pipelined acquire, after its effect (its `Done` token in hand):
    /// the callback out of the context, for the early reply; the token records it.
    /// [port, PL-7, T9-ghost] the token in and out; [port, PL-7, T3] `get_mut(&cid).unwrap().cb.take()` as remove / insert
    fn take_task_cb(&self, cid: u64, Tracked(tok): Tracked<&mut CmdTok>) -> (r: Option<SchedulerTaskCallback>)
        requires
            self.wf(), old(tok).id() == self.k().cmd_id, old(tok).key() == cid,
            old(tok).value() is Done, !old(tok).value()->Done_1,
        ensures
            r is Some,
            tok_is(*tok, self.k(), cid, CmdState::Done(old(tok).value()->Done_0, true)),
    {
        proof { lemma_slots_num(); }
        let idx = id_index(cid);
        let (cell, handle) = self.task_slots[idx].acquire_write();
        let ghost spred = self.task_slots@[idx as int].pred();
        proof { lemma_task_slot_inv(spred, cell); }
        let TaskSlotCell { map: mut slot, half: Tracked(mut half) } = cell;
        let tracked cred = create_open_invariant_credit();
        let ghost m0 = slot@;
        let ghost h0 = half@;
        proof {
            lemma_slot_view(m0);
            ghost_ctx_reply(self.inv.borrow(), &mut half, tok, cid, cred);
            assert(m0.dom().contains(cid));
        }
        let mut tctx = slot.remove(&cid).unwrap();
        proof { assert(ctx_view(tctx) == h0[cid]); }
        let r = tctx.cb.take();
        slot.insert(cid, tctx);
        proof {
            lemma_slot_view(slot@);
            assert(slot@ =~= m0.insert(cid, tctx));
            assert forall|k: u64| half@.dom().contains(k) implies #[trigger] half@[k] == slot_view(slot@)[k] by {
                if k != cid { assert(half@[k] == h0[k]); assert(slot@[k] == m0[k]); }
                else { assert(slot_view(slot@)[k] == ctx_view(tctx)); }
            }
            assert(half@ =~= slot_view(slot@));
            lemma_task_slot_inv(spred, TaskSlotCell { map: slot, half: Tracked(half) });
        }
        handle.release_write(TaskSlotCell { map: slot, half: Tracked(half) });
        r
    }

    /// [port, PL-7, T9-call] upstream's `task.cmd().can_be_pipelined() && self.pessimistic_lock_mode() == PessimisticLockMode::Pipelined`
    /// (`process_write`), forwarded: the command's property and the dynamic switches (atomics the verifier does not read).
    /// [PL-8] the mode, not the pipelined switch alone: in `InMemory` mode an acquire is not pipelined.
    #[verifier::external_body]
    fn pipelined_for(&self, cmd: &Command) -> bool {
        cmd.can_be_pipelined() && self.pessimistic_lock_mode() == PessimisticLockMode::Pipelined
    }

    /// [port, PL-8, T9-call] upstream's `handle_non_persistent_write_result` check before `try_write_in_memory_pessimistic_locks`:
    /// an acquire (or a resumed one) in `InMemory` mode, no shared lock involved (`is_shared_lock_cmd`, `update_shared_lock`:
    /// never under the gate), forwarded.
    #[verifier::external_body]
    fn in_memory_for(&self, tag: CommandKind) -> bool {
        (tag == CommandKind::acquire_pessimistic_lock || tag == CommandKind::acquire_pessimistic_lock_resumed)
            && self.pessimistic_lock_mode() == PessimisticLockMode::InMemory
    }

    /// `acquire_lock_on_wakeup` (the woken command `cid`, its `Woken` token in hand): its deadline checked first
    /// — passed, the pending hash is collected into the owned prefix and the token comes back `Finishing` with the
    /// error; else the latches are acquired through the acquire client: the task and its `Taken` token out on
    /// success, nothing on a park (the token is deposited).
    /// [port, T2-4b, T9-ghost] the tokens in and out beside upstream's results
    fn acquire_lock_on_wakeup(&self, cid: u64, Tracked(wtok): Tracked<CmdTok>)
        -> (r: Result<Option<(Task, Tracked<CmdTok>)>, (String, TaskMetadata<'_>, CommandPri, StorageError, Tracked<CmdTok>)>)
        requires self.wf(), tok_is(wtok, self.k(), cid, CmdState::Woken),
        ensures
            match r {
                Ok(Some((task, tok))) => tok_is(tok@, self.k(), task.spec_cid(), CmdState::Taken(task, false, None)) && task.spec_cid() == cid,
                Ok(None) => true,
                Err((_, _, _, _, tok)) => tok_is(tok@, self.k(), cid, CmdState::Finishing),
            },
    {
        proof { lemma_slots_num(); }
        let idx = id_index(cid);
        let (cell, handle) = self.task_slots[idx].acquire_write();
        let ghost spred = self.task_slots@[idx as int].pred();
        proof { lemma_task_slot_inv(spred, cell); }
        let TaskSlotCell { map: mut slot, half: Tracked(mut half) } = cell;
        let tracked cred0 = create_open_invariant_credit();
        proof { ghost_woken_facts(self.inv.borrow(), &half, &wtok, cid, cred0); }
        let ghost m0 = slot@;
        proof { lemma_slot_view(m0); }
        // [port, T2-3b, T3] `task_slot.get_mut(&cid).unwrap()` as the context taken out of the slot and put back
        let mut tctx = slot.remove(&cid).unwrap();
        let ghost c0 = ctx_view(tctx);
        let ghost l0 = tctx.lock;
        let n = tctx.lock.required_hashes.len();
        proof { assert(half@[cid] == c0); }
        // Check deadline early during acquiring latches to avoid expired requests
        // blocking other requests.
        // [port, T2-3b, T3] `tctx.task.as_ref().unwrap().cmd()` as a match on the field
        let cmd = match &tctx.task { Some(t) => t.cmd(), None => unreachable_no_task() };
        if let Err(e) = cmd.deadline().check() {
            // `acquire_lock_on_wakeup` is called when another command releases its locks
            // and wakes up command `cid`. This command inserted its lock before
            // and now the lock is at the front of the queue. The actual
            // acquired count is one more than the `owned_count` recorded in the
            // lock, so we increase one to make `release` work.
            let request_source = cmd.ctx().request_source.clone();
            let metadata = TaskMetadata::from_ctx(cmd.resource_control_ctx());
            let priority = cmd.priority();
            let err = StorageError::from(e);
            // [port, T2-4b, T9-ghost] the pending hash's token comes with the count; the client in `Collect` mode
            let tracked mut c: AcqClient<'_> = AcqClient::new(self.inv.borrow(), half, wtok, cid, l0, PreKind::Collect);
            let ghost cinit = c;
            self.latches.collect_pending::<AcqClient<'_>>(&tctx.lock, cid, Tracked(tctx.toks.borrow_mut()), Tracked(&mut c));
            tctx.lock.owned_count += 1;
            tctx.parked = Ghost(false);
            let ghost cfin = c;
            let tracked (half, mut tokmap) = c.into_parts();
            proof {
                assert(cfin.frozen() == cinit.frozen());
                assert(cfin.k() == self.k() && cfin.c_init == c0);
                assert(cfin.wf());
                // the view's context is the exec one: the one collect step
                assert(cfin.steps_ =~= seq![cfin.steps_.last()]);
                lemma_collect_ctx_exec(c0, cfin.steps_.last(), tctx.lock, tctx.toks@@);
                assert(half@[cid] == ctx_view(tctx));
                // the token is held, `Finishing`
                assert(cfin.holding() && cfin.state() is Finishing);
                assert(half@.remove(cid) == slot_view(m0).remove(cid));
            }
            let tracked ftok = tokmap.tracked_remove(cid);
            slot.insert(cid, tctx);
            proof {
                lemma_slot_view(slot@);
                assert forall|k: u64| #[trigger] half@.dom().contains(k) == slot_view(slot@).dom().contains(k) by {
                    if k != cid { assert(half@.remove(cid).dom().contains(k) == slot_view(m0).remove(cid).dom().contains(k)); }
                }
                assert forall|k: u64| half@.dom().contains(k) implies #[trigger] half@[k] == slot_view(slot@)[k] by {
                    if k != cid { assert(half@.remove(cid)[k] == slot_view(m0).remove(cid)[k]); assert(slot@[k] == m0[k]); }
                }
                assert(half@ =~= slot_view(slot@));
                lemma_task_slot_inv(spred, TaskSlotCell { map: slot, half: Tracked(half) });
            }
            handle.release_write(TaskSlotCell { map: slot, half: Tracked(half) });
            return Err((request_source, metadata, priority, err, Tracked(ftok)));
        }
        // [port, T2-3b, T9-ghost] the context's tokens go with the lock; the client in `Acq` mode with the woken token
        let tracked mut c: AcqClient<'_> = AcqClient::new(self.inv.borrow(), half, wtok, cid, l0, PreKind::Acq);
        let ghost cinit = c;
        let acquired = self.latches.acquire::<AcqClient<'_>>(&mut tctx.lock, cid, Tracked(tctx.toks.borrow_mut()), Tracked(&mut c));
        tctx.parked = Ghost(!acquired);
        let ghost cfin = c;
        let tracked (mut half, mut tokmap) = c.into_parts();
        proof {
            assert(cfin.frozen() == cinit.frozen());
            assert(cfin.k() == self.k() && cfin.c_init == c0);
            assert(cfin.wf());
            // at least one step: the pending hash was there
            assert(cfin.steps_.len() > 0);
            lemma_acq_ctx_exec(c0, cfin.steps_, l0, tctx.lock, tctx.toks@@, cid, acquired);
            assert(half@[cid] == ctx_view(tctx));
            assert(half@.remove(cid) == slot_view(m0).remove(cid));
        }
        if acquired {
            tctx.on_schedule();
            let task = tctx.task.take().unwrap();
            let tracked cred3 = create_open_invariant_credit();
            proof { assert(cfin.holding() && cfin.state() is Acquiring); }
            let tracked mut ttok = tokmap.tracked_remove(cid);
            proof { ghost_ctx_take_task(self.inv.borrow(), &mut half, &mut ttok, cid, ctx_view(tctx), cred3); }
            slot.insert(cid, tctx);
            proof {
                lemma_slot_view(slot@);
                assert forall|k: u64| #[trigger] half@.dom().contains(k) == slot_view(slot@).dom().contains(k) by {
                    if k != cid { assert(half@.remove(cid).dom().contains(k) == slot_view(m0).remove(cid).dom().contains(k)); }
                }
                assert forall|k: u64| half@.dom().contains(k) implies #[trigger] half@[k] == slot_view(slot@)[k] by {
                    if k != cid { assert(half@.remove(cid)[k] == slot_view(m0).remove(cid)[k]); assert(slot@[k] == m0[k]); }
                }
                assert(half@ =~= slot_view(slot@));
                lemma_task_slot_inv(spred, TaskSlotCell { map: slot, half: Tracked(half) });
            }
            handle.release_write(TaskSlotCell { map: slot, half: Tracked(half) });
            return Ok(Some((task, Tracked(ttok))));
        }
        slot.insert(cid, tctx);
        proof {
            lemma_slot_view(slot@);
            assert forall|k: u64| #[trigger] half@.dom().contains(k) == slot_view(slot@).dom().contains(k) by {
                if k != cid { assert(half@.remove(cid).dom().contains(k) == slot_view(m0).remove(cid).dom().contains(k)); }
            }
            assert forall|k: u64| half@.dom().contains(k) implies #[trigger] half@[k] == slot_view(slot@)[k] by {
                if k != cid { assert(half@.remove(cid)[k] == slot_view(m0).remove(cid)[k]); assert(slot@[k] == m0[k]); }
            }
            assert(half@ =~= slot_view(slot@));
            lemma_task_slot_inv(spred, TaskSlotCell { map: slot, half: Tracked(half) });
        }
        handle.release_write(TaskSlotCell { map: slot, half: Tracked(half) });
        Ok(None)
    }

    /// `release_latches` (no latch kept) with the command's `Releasing` token: the latches released slot by slot
    /// through the release client, then every woken command's wake-up with its `Woken` token.
    /// [port, T2-4b, T9-ghost] the token in; the woken tokens from the client to the wake-ups
    /// [T2-4b] the release / wake-up / finish recursion has no measure in the concurrent model (a wake-up chain is
    /// bounded by the arrivals, not by the thread's knowledge): verified for partial correctness (roadmap §5 (b3))
    #[verifier::exec_allows_no_decreases_clause]
    fn release_latches(
        &self,
        lock: Lock,
        cid: u64,
        keep_latches_for_next_cmd: Option<(u64, &Lock)>,
        toks: Tracked<Toks>,
        Tracked(rel): Tracked<CmdTok>,
    )
        requires
            self.wf(), keep_latches_for_next_cmd is None, lock.wf(),
            toks@.id() == self.k().tok_id, toks@@.dom() == hash_set(lock.owned()),
            tok_is(rel, self.k(), cid, CmdState::Releasing(lock, 0int)),
    {
        let tracked mut c: RelClient<'_> = RelClient::new(self.inv.borrow(), rel, cid, lock);
        let wakeup_list = self.latches.release::<RelClient<'_>>(&lock, cid, keep_latches_for_next_cmd, toks, Tracked(&mut c));
        let tracked cred = create_open_invariant_credit();
        let ghost steps = c.steps_;
        let ghost cfin = c;
        let tracked mut wakes = c.finish(cred);
        proof {
            assert(steps.len() == lock.owned_count as int);
            assert(wakeup_list@ == wakes_of(steps, 0, steps.len() as int));
            lemma_wakes_of_members(steps, steps.len() as int);
        }
        // [port, T-slice, T3] `for wcid in wakeup_list` as an index loop
        let mut i: usize = 0;
        while i < wakeup_list.len()
            invariant
                self.wf(), i <= wakeup_list@.len(),
                forall|k: int| i <= k < wakeup_list@.len() ==>
                    wakes.dom().contains(#[trigger] wakeup_list@[k]) && tok_is(wakes[wakeup_list@[k]], self.k(), wakeup_list@[k], CmdState::Woken),
                forall|k1: int, k2: int| 0 <= k1 < k2 < wakeup_list@.len() ==> #[trigger] wakeup_list@[k1] != #[trigger] wakeup_list@[k2],
        {
            let wcid = wakeup_list[i];
            let tracked wtok = wakes.tracked_remove(wcid);
            self.try_to_wake_up(wcid, Tracked(wtok));
            i += 1;
        }
    }

    /// [fix 2026-11-03] The error finish of a woken command whose deadline passed, handed to the pool (upstream
    /// `try_to_wake_up` spawns it, "to avoid stack overflow when many queuing tasks fail successively"): queued in
    /// the pool cell with its `Finishing` token, for the host to run from a fresh stack (`next_finish`). The token
    /// is the command's only one, so the cell holds no other entry for it.
    fn defer_finish(&self, cid: u64, request_source: String, pri: CommandPri, err: StorageError, Tracked(ftok): Tracked<CmdTok>)
        requires self.wf(), tok_is(ftok, self.k(), cid, CmdState::Finishing),
    {
        let (cell, handle) = self.sched_worker_pool.acquire_write();
        let ghost ppred = self.sched_worker_pool.pred();
        proof { lemma_pool_inv(ppred, cell); }
        let PoolCell { pool, half, toks, fin: mut fin, ftoks: Tracked(mut ftoks) } = cell;
        let ghost f0 = fin@;
        let ghost d0 = ftoks.dom();
        let tracked mut ftok = ftok;
        proof {
            if ftoks.dom().contains(cid) {
                let i = choose|i: int| 0 <= i < f0.len() && (#[trigger] f0[i]).0 == cid;
                assert(ftoks[cid].id() == ppred.cmd_id && ftoks[cid]@ == (cid, CmdState::Finishing));
                ftok.disjoint(ftoks.tracked_borrow(cid));
                assert(false);
            }
            ftoks.tracked_insert(cid, ftok);
        }
        fin.push_back((cid, request_source, pri, err));
        proof {
            let f1 = fin@;
            assert(f1.len() == f0.len() + 1 && f1[f0.len() as int].0 == cid);
            assert forall|i: int| 0 <= i < f1.len() implies {
                let e = #[trigger] f1[i];
                &&& ftoks.dom().contains(e.0)
                &&& ftoks[e.0].id() == ppred.cmd_id
                &&& ftoks[e.0]@ == (e.0, CmdState::Finishing)
            } by {
                if i < f0.len() { assert(f1[i] == f0[i]); assert(f0[i].0 != cid); }
            }
            assert forall|c: u64| #[trigger] ftoks.dom().contains(c) implies
                exists|i: int| 0 <= i < f1.len() && (#[trigger] f1[i]).0 == c by {
                if c == cid {
                    assert(f1[f0.len() as int].0 == c);
                } else {
                    assert(d0.contains(c));
                    let i = choose|i: int| 0 <= i < f0.len() && (#[trigger] f0[i]).0 == c;
                    assert(f1[i] == f0[i]);
                }
            }
            assert forall|i: int, j: int| 0 <= i < j < f1.len() implies (#[trigger] f1[i]).0 != (#[trigger] f1[j]).0 by {
                assert(f1[i] == f0[i]);
                if j < f0.len() { assert(f1[j] == f0[j]); } else { assert(d0.contains(f0[i].0)); }
            }
            lemma_pool_inv(ppred, PoolCell { pool, half, toks, fin, ftoks: Tracked(ftoks) });
        }
        handle.release_write(PoolCell { pool, half, toks, fin, ftoks: Tracked(ftoks) });
    }

    /// `try_to_wake_up` with the woken command's token: it re-acquires and runs (its task to the pool), parks again,
    /// or — its deadline passed — is finished with the error.
    #[verifier::exec_allows_no_decreases_clause] // [T2-4b] the release / wake-up / finish recursion (see `release_latches`)
    fn try_to_wake_up(&self, cid: u64, Tracked(wtok): Tracked<CmdTok>)
        requires self.wf(), tok_is(wtok, self.k(), cid, CmdState::Woken),
    {
        match self.acquire_lock_on_wakeup(cid, Tracked(wtok)) {
            Ok(Some(ran)) => {
                fail_point!("txn_scheduler_try_to_wake_up");
                // [port, T2-4b, T3] the task and its token (the `Tracked` wrapper has no pattern in a match arm)
                let (task, tok) = ran;
                self.execute(task, tok);
            }
            Ok(None) => {}
            Err(failed) => {
                // [fix 2026-11-03] upstream: "Spawn the finish task to the pool to avoid stack overflow when many
                // queuing tasks fail successively" -- handed to the pool cell (`defer_finish`), not run inline (the
                // spawn's resource metadata is not carried: its lifetime is the command's)
                let (request_source, _metadata, pri, err, ftok) = failed;
                self.defer_finish(cid, request_source, pri, err, ftok);
            }
        }
    }

    /// `finish_with_err` for the woken command whose deadline passed (its `Finishing` token): dequeued, its callback
    /// answered, its latches released.
    #[verifier::exec_allows_no_decreases_clause] // [T2-4b] the release / wake-up / finish recursion (see `release_latches`)
    pub(crate) fn finish_with_err(&self, cid: u64, err: StorageError, sched_details: Option<&SchedulerDetails>, Tracked(ftok): Tracked<CmdTok>)
        requires
            self.wf(), ftok.id() == self.k().cmd_id, ftok.key() == cid,
            // [T2-4c] the woken command whose deadline passed (`Finishing`), or the popped / executing one (`Taken`, not pooled)
            ftok.value() is Finishing || (ftok.value() is Taken && !ftok.value()->Taken_1),
    {
        debug!("write command finished with error"; "cid" => cid);
        let (tctx, Tracked(rel)) = self.dequeue_task_context(cid, Tracked(ftok));
        let TaskContext { lock, cb, woken_up_resumable_lock_requests, toks, tag, .. } = tctx;

        SCHED_STAGE_COUNTER_VEC.get(tag).error.inc();

        let pr = ProcessResult::Failed {
            err, // [port, T2-3b, T3] `StorageError::from(err)` is the identity here
        };
        if let Some(details) = sched_details {
            let req_info = GLOBAL_TRACKERS.with_tracker(details.tracker, |tracker: &mut Tracker| {
                let now = Instant::now();
                tracker.metrics.scheduler_process_nanos = now
                    .saturating_nanos_since(details.start_instant)
                    .saturating_sub(details.async_snapshot_nanos);
                tracker.metrics.scheduler_throttle_nanos =
                    details.flow_control_nanos.saturating_add(details.quota_limit_delay_nanos);
                tracker.req_info.cid // [port, T2-3b, T3] the request info's cid in place of its clone (the value feeds a debug line only)
            });
            debug!("write command finished with error"; "cid" => cid, "pr" => ?&pr, "req_info" => ?req_info);
        }
        if let Some(cb) = cb {
            cb.execute_recorded_c(pr, Ghost(None), Tracked(self.inv.borrow()), Tracked(None)); // [port, SR] `execute`: an error, no reply recorded
        }

        if !woken_up_resumable_lock_requests.is_empty() {
            self.put_back_lock_wait_entries(woken_up_resumable_lock_requests);
        }
        self.release_latches(lock, cid, None, toks, Tracked(rel));
    }
}

} // verus!

// ---------------------------------------------------------------------------------------------------
// [T2-4b (b3)] The finish handlers and the pool's pop, `&self` as upstream
// ---------------------------------------------------------------------------------------------------
verus! {

impl<L: LockManager> CTxnSchedulerInner<L> {
    /// The next task the host runs (the port's hook `next_ready`), with its token (`Taken`, not pooled any more).
    /// [port, T2-4b, T9-ghost] the token out of the pool's cell beside the task
    pub(crate) fn next_ready(&self) -> (r: Option<(Task, Tracked<CmdTok>)>)
        requires self.wf(),
        ensures r is Some ==> tok_is(r.unwrap().1@, self.k(), r.unwrap().0.spec_cid(), CmdState::Taken(r.unwrap().0, false, None)) && r.unwrap().0.has_cmd(),
    {
        let (cell, handle) = self.sched_worker_pool.acquire_write();
        let ghost ppred = self.sched_worker_pool.pred();
        proof { lemma_pool_inv(ppred, cell); }
        let PoolCell { pool: mut pool, half: Tracked(mut half), toks: Tracked(mut toks), fin, ftoks } = cell;
        let ghost p0 = pool.ready@;
        let r = pool.next_ready();
        let mut out: Option<(Task, Tracked<CmdTok>)> = None;
        if let Some(task) = r {
            let tracked cred = create_open_invariant_credit();
            let tracked mut tok = toks.tracked_remove(task.spec_cid());
            proof {
                ghost_pool_pop(self.inv.borrow(), &mut half, &mut tok, cred);
                // the cell's tokens are the remaining tasks'
                let ghost p1 = pool.ready@;
                assert forall|i: int| 0 <= i < p1.len() implies {
                    let t = #[trigger] p1[i];
                    &&& toks.dom().contains(t.spec_cid())
                    &&& toks[t.spec_cid()].id() == ppred.cmd_id
                    &&& toks[t.spec_cid()]@ == (t.spec_cid(), CmdState::Taken(t, true, None))
                } by {
                    assert(p1[i] == p0[i + 1]);
                    assert(p0[i + 1].spec_cid() != p0[0].spec_cid());
                }
                assert forall|cid: u64| #[trigger] toks.dom().contains(cid) implies
                    exists|i: int| 0 <= i < p1.len() && (#[trigger] p1[i]).spec_cid() == cid by {
                    let i = choose|i: int| 0 <= i < p0.len() && (#[trigger] p0[i]).spec_cid() == cid;
                    assert(i != 0);
                    assert(p1[i - 1].spec_cid() == cid);
                }
                lemma_pool_inv(ppred, PoolCell { pool, half: Tracked(half), toks: Tracked(toks), fin, ftoks });
            }
            out = Some((task, Tracked(tok)));
        } else {
            proof { lemma_pool_inv(ppred, PoolCell { pool, half: Tracked(half), toks: Tracked(toks), fin, ftoks }); }
        }
        handle.release_write(PoolCell { pool, half: Tracked(half), toks: Tracked(toks), fin, ftoks });
        out
    }

    /// [fix 2026-11-03] The next deferred error finish (`defer_finish`), with its `Finishing` token: the host runs
    /// `finish_with_err` on it from a fresh stack (upstream: the spawned finish task).
    pub(crate) fn next_finish(&self) -> (r: Option<(u64, String, CommandPri, StorageError, Tracked<CmdTok>)>)
        requires self.wf(),
        ensures r is Some ==> tok_is(r.unwrap().4@, self.k(), r.unwrap().0, CmdState::Finishing),
    {
        let (cell, handle) = self.sched_worker_pool.acquire_write();
        let ghost ppred = self.sched_worker_pool.pred();
        proof { lemma_pool_inv(ppred, cell); }
        let PoolCell { pool, half, toks, fin: mut fin, ftoks: Tracked(mut ftoks) } = cell;
        let ghost f0 = fin@;
        let r = fin.pop_front();
        let mut out: Option<(u64, String, CommandPri, StorageError, Tracked<CmdTok>)> = None;
        match r {
            Some(e) => {
                let (cid, request_source, pri, err) = e;
                proof { assert(f0.len() > 0 && f0[0].0 == cid); }
                let tracked ftok = ftoks.tracked_remove(cid);
                proof {
                    let f1 = fin@;
                    assert(f1 =~= f0.drop_first());
                    assert forall|i: int| 0 <= i < f1.len() implies {
                        let e = #[trigger] f1[i];
                        &&& ftoks.dom().contains(e.0)
                        &&& ftoks[e.0].id() == ppred.cmd_id
                        &&& ftoks[e.0]@ == (e.0, CmdState::Finishing)
                    } by {
                        assert(f1[i] == f0[i + 1]);
                        assert(f0[0].0 != f0[i + 1].0);
                    }
                    assert forall|c: u64| #[trigger] ftoks.dom().contains(c) implies
                        exists|i: int| 0 <= i < f1.len() && (#[trigger] f1[i]).0 == c by {
                        let i = choose|i: int| 0 <= i < f0.len() && (#[trigger] f0[i]).0 == c;
                        assert(i != 0);
                        assert(f1[i - 1] == f0[i]);
                    }
                    assert forall|i: int, j: int| 0 <= i < j < f1.len() implies (#[trigger] f1[i]).0 != (#[trigger] f1[j]).0 by {
                        assert(f1[i] == f0[i + 1] && f1[j] == f0[j + 1]);
                    }
                    lemma_pool_inv(ppred, PoolCell { pool, half, toks, fin, ftoks: Tracked(ftoks) });
                }
                out = Some((cid, request_source, pri, err, Tracked(ftok)));
            }
            None => {
                proof { lemma_pool_inv(ppred, PoolCell { pool, half, toks, fin, ftoks: Tracked(ftoks) }); }
            }
        }
        handle.release_write(PoolCell { pool, half, toks, fin, ftoks: Tracked(ftoks) });
        out
    }

    /// Event handler for the success of read (the executing thread, holding the task's token): the context dequeued,
    /// the next command scheduled or the callback answered, the latches released.
    /// [port, T2-4b, T9-ghost] the task's token in
    #[verifier::exec_allows_no_decreases_clause] // [T2-4b] reaches the release / wake-up / finish group
    pub(crate) fn on_read_finished(&self, cid: u64, pr: ProcessResult, tag: CommandKind, Tracked(tok): Tracked<CmdTok>)
        requires
            // [T2-4c] no chained command under the gate
            !(pr is NextCommand),
            self.wf(), tok.id() == self.k().cmd_id, tok.key() == cid,
            (tok.value() is Taken && !tok.value()->Taken_1 && tok.value()->Taken_2 is Some) || tok.value() is Done,
            tok.value() is Done ==> !tok.value()->Done_1, // [PL-7] a read replies at its finish
    {
        SCHED_STAGE_COUNTER_VEC.get(tag).read_finish.inc();
        debug!("read command finished"; "cid" => cid);
        let (tctx, Tracked(rel)) = self.dequeue_task_context(cid, Tracked(tok));
        let TaskContext { lock, cb, toks, .. } = tctx;
        if let ProcessResult::NextCommand { cmd } = pr {
            SCHED_STAGE_COUNTER_VEC.get(tag).next_cmd.inc();
            // [port, T2-4b, T3] `Task::force_create(self.inner.gen_id(), cmd)`: the id and its token first
            let (ncid, Tracked(itok)) = self.gen_id();
            let task = Task::force_create(ncid, cmd);
            // [T2-4c] no gated kind chains a command (`cmd_ready`: a resolve within the bound scans nothing): dead
            proof { assert(false); }
            let tracked arr = proof_from_false::<GhostIPointsTo<nat, Command>>();
            self.schedule_command(task, cb.unwrap(), None, Tracked(itok), Tracked(arr));
        } else {
            cb.unwrap().execute_recorded_c(pr, Ghost(None), Tracked(self.inv.borrow()), Tracked(None)); // [port, SR] `execute`: a read command's result, no reply recorded here
        }
        self.release_latches(lock, cid, None, toks, Tracked(rel));
    }

    /// Event handler for the success of write (the executing thread, holding the task's token).
    /// [port, T2-4b, T9-ghost] the task's token in
    #[verifier::exec_allows_no_decreases_clause] // [T2-4b] reaches the release / wake-up / finish group
    pub(crate) fn on_write_finished(
        &self,
        cid: u64,
        pr: Option<ProcessResult>,
        result: EngineResult<()>,
        lock_guards: Vec<KeyHandleGuard>,
        pipelined: bool,
        async_apply_prewrite: bool,
        new_acquired_locks: Vec<kvrpcpb::LockInfo>,
        known_txn_status: Vec<(TimeStamp, TimeStamp)>,
        tag: CommandKind,
        request_source: &str,
        metadata: TaskMetadata<'_>,
        sched_details: &SchedulerDetails,
        Tracked(tok): Tracked<CmdTok>,
        Ghost(rep): Ghost<Option<crate::ports::tikv::surface::store::Reply>>, // [port, SR] the reply the step recorded, if any
        Tracked(tk): Tracked<Option<vstd::resource::imap::GhostIPointsTo<nat, crate::ports::tikv::surface::store::Reply>>>, // [TIO-4] its ticket, if it is still to be handed out
    )
        requires
            // [SR] a recorded reply goes with a successful write; its result, if given here, says what the reply says
            rep is Some ==> (result is Ok && (pr is Some ==> crate::ports::tikv::surface::store::reply_says(pr.unwrap(), rep))),
            // [TIO-4] a result still to be handed out goes with its reply's ticket
            pr is Some ==> (rep is Some) == (tk is Some),
            tk is Some ==> rep is Some && tk->Some_0.id() == self.k().pend_id && tk->Some_0.value() == rep->Some_0,
            self.wf(), tok.id() == self.k().cmd_id, tok.key() == cid,
            (tok.value() is Taken && !tok.value()->Taken_1 && tok.value()->Taken_2 is Some) || tok.value() is Done,
            result is Err ==> !undetermined(result->Err_0),
            // [T2-3c] no reply is parked in the context under the gate: a successful write brings its result, [PL-7] or
            // it went out early (a pipelined acquire: the callback taken, the result with it)
            result is Ok ==> pr is Some || (tok.value() is Done && tok.value()->Done_1),
            tok.value() is Done && tok.value()->Done_1 ==> pipelined, // [PL-7] only a pipelined command replies early
            // [T2-4c] no chained command (`effect_ok`): a chained request would need its arrival token
            pr is Some ==> !(pr.unwrap() is NextCommand),
    {
        if pipelined {
            SCHED_STAGE_COUNTER_VEC
                .get(tag)
                .pipelined_write_finish
                .inc();
        } else if async_apply_prewrite {
            SCHED_STAGE_COUNTER_VEC
                .get(tag)
                .async_apply_prewrite_finish
                .inc();
        } else {
            SCHED_STAGE_COUNTER_VEC.get(tag).write_finish.inc();
        }
        debug!("write_command_finished";
            "req_info" => TrackerTokenArray::new(&[sched_details.tracker]),
            "cid" => ?cid,
            "pipelined" => ?pipelined,
            "async_apply_prewrite" => ?async_apply_prewrite
        );
        drop(lock_guards);
        if result.is_ok() && !known_txn_status.is_empty() {
            let now = std::time::SystemTime::now();
            let mut k: usize = 0;
            while k < known_txn_status.len()
                invariant self.wf(),
                decreases known_txn_status@.len() - k,
            {
                let (start_ts, commit_ts) = known_txn_status[k];
                self.txn_status_cache
                    .insert_committed(start_ts, commit_ts, now);
                let tracked cred_c = create_open_invariant_credit();
                proof { super::sched_ghost::ghost_cache_cross(self.inv.borrow(), (start_ts, commit_ts), cred_c); } // [TCH-5] the status crosses to the cache
                k += 1;
            }
        }
        let ghost tv = tok.value(); // [PL-7] the token as handed in (an early reply recorded in it)
        let (tctx, Tracked(rel)) = self.dequeue_task_context(cid, Tracked(tok));
        let TaskContext { lock, cb, pr: tctx_pr, woken_up_resumable_lock_requests, toks, .. } = tctx;
        let mut do_wake_up = !woken_up_resumable_lock_requests.is_empty();
        if let Some(cb) = cb {
            let pr = match result {
                Ok(()) => match pr { Some(p) => p, None => tctx_pr.unwrap() },
                Err(e) => {
                    if !Self::is_undetermined_error(&e) {
                        do_wake_up = false;
                    } else {
                        panic_undetermined();
                    }
                    ProcessResult::Failed {
                        err: StorageError::from(e),
                    }
                }
            };
            if let ProcessResult::NextCommand { cmd } = pr {
                SCHED_STAGE_COUNTER_VEC.get(tag).next_cmd.inc();
                // [port, T2-4b, T3] `Task::force_create(self.inner.gen_id(), cmd)`: the id and its token first
                let (ncid, Tracked(itok)) = self.gen_id();
                let task = Task::force_create(ncid, cmd);
                // [T2-4c] no gated kind chains a command (`effect_ok`: the reply is not `NextCommand`): dead
                proof { assert(false); }
                let tracked arr = proof_from_false::<GhostIPointsTo<nat, Command>>();
                self.schedule_command(task, cb, None, Tracked(itok), Tracked(arr));
            } else {
                GLOBAL_TRACKERS.with_tracker(sched_details.tracker, |tracker: &mut Tracker| {
                    let now = Instant::now();
                    tracker.metrics.scheduler_process_nanos = now
                        .saturating_nanos_since(sched_details.start_instant)
                        .saturating_sub(sched_details.async_snapshot_nanos);
                    tracker.metrics.scheduler_throttle_nanos =
                        sched_details.flow_control_nanos.saturating_add(sched_details.quota_limit_delay_nanos);
                });
                cb.execute_recorded_c(pr, Ghost(rep), Tracked(self.inv.borrow()), Tracked(tk)); // [port, SR] `execute`: the result is what the recorded reply says
            }
        } else {
            assert_cb_taken_early(pipelined, async_apply_prewrite); // [port, PL-7, T9-call] upstream's `assert!`
        }
        self.on_acquired_locks_finished(request_source, metadata, new_acquired_locks);
        if do_wake_up {
            self.wake_pessimistic_port(lock, cid, toks, woken_up_resumable_lock_requests, Tracked(rel));
        } else {
            if !woken_up_resumable_lock_requests.is_empty() {
                self.put_back_lock_wait_entries(woken_up_resumable_lock_requests);
            }
            self.release_latches(lock, cid, None, toks, Tracked(rel));
        }
    }

    /// [T2-3b] The engine's error kind, read off the opaque error (`undetermined`: the host contract's name for it).
    #[verifier::external_body] // [port, T2-4b, T9-call] as `TxnScheduler::is_undetermined_error`
    fn is_undetermined_error(e: &crate::ports::tikv::storage::kv::Error) -> (r: bool)
        ensures r == undetermined(*e),
    {
        if let crate::ports::tikv::storage::kv::ErrorInner::Undetermined(err_msg) = &*(e.0) {
            error!(
                "undetermined error is encountered, exit the tikv-server msg={:?}",
                err_msg
            );
            true
        } else {
            false
        }
    }

    /// [port, T2-4b, T9-call] as `TxnScheduler::on_acquired_locks_finished` (the pessimistic path: with no lock
    /// acquired, upstream returns at once; the body's later part — the lock-wait queues' update, a spawn on the
    /// high-priority pool — is outside the gate), `&self`
    #[verifier::external_body]
    fn on_acquired_locks_finished(&self, request_source: &str, metadata: TaskMetadata<'_>, new_acquired_locks: Vec<kvrpcpb::LockInfo>)
    {
        if new_acquired_locks.is_empty() || self.lock_wait_queues.is_empty() {
            return;
        }
        let _ = (request_source, metadata);
        unreachable!("outside the gate: a write that acquired pessimistic locks");
    }

    /// [port, T2-4b, T9-call] as `TxnScheduler::wake_pessimistic_port` (`requires false`: the pessimistic wake-up
    /// lists are empty under the gate), `&self`
    #[verifier::external_body]
    fn wake_pessimistic_port(&self, lock: Lock, cid: u64, toks: Tracked<Toks>, woken_up_resumable_lock_requests: SVec<Box<LockWaitEntry>>, Tracked(rel): Tracked<CmdTok>)
        requires false,
    {
        let _ = (lock, cid, toks, woken_up_resumable_lock_requests);
    }
}

} // verus!

// ---------------------------------------------------------------------------------------------------
// [T2-4b (b3), step 5] The concurrent scheduler's constructor, the executor's ownership, the host's deadline event
// ---------------------------------------------------------------------------------------------------
verus! {

/// The fields of `CTxnSchedulerInner` outside the concurrent parts: the shims' values, as `new_for_port` sets them.
#[verifier::reject_recursive_types(L)]
pub(crate) struct CMisc<L: LockManager> {
    pub(crate) sched_pending_write_threshold: usize,
    pub(crate) resource_manager: Option<Arc<ResourceGroupManager>>,
    pub(crate) running_write_bytes: Arc<AtomicUsize>,
    pub(crate) flow_controller: Arc<FlowController>,
    pub(crate) causal_ts_provider: Option<Arc<CausalTsProviderImpl>>,
    pub(crate) control_mutex: Arc<crate::ports::tikv::shims::tokio::sync::Mutex<bool>>,
    pub(crate) lock_mgr: L,
    pub(crate) concurrency_manager: ConcurrencyManager,
    pub(crate) pipelined_pessimistic_lock: Arc<AtomicBool>,
    pub(crate) in_memory_pessimistic_lock: Arc<AtomicBool>,
    pub(crate) enable_async_apply_prewrite: bool,
    pub(crate) pessimistic_lock_wake_up_delay_duration_ms: Arc<AtomicU64>,
    pub(crate) resource_tag_factory: ResourceTagFactory,
    pub(crate) lock_wait_queues: LockWaitQueues<L>,
    pub(crate) quota_limiter: Arc<QuotaLimiter>,
    pub(crate) feature_gate: FeatureGate,
    pub(crate) txn_status_cache: Arc<TxnStatusCache>,
    pub(crate) memory_quota: Arc<MemoryQuota>,
    pub(crate) in_memory_peer_size_limit: Arc<AtomicU64>,
    pub(crate) in_memory_instance_size_limit: Arc<AtomicU64>,
}

/// [port, T2-4b, T9-ctor] the shims' constructors (atomics, mutexes) are outside the verifier's view; the values
/// are `new_for_port`'s (the concurrent parts are built verified by `cnew_parts`, so nothing the proofs read is here)
#[verifier::external_body]
fn cmisc_fields<L: LockManager>(lock_mgr: L, concurrency_manager: ConcurrencyManager, txn_status_cache: Arc<TxnStatusCache>) -> CMisc<L> {
    CMisc {
        sched_pending_write_threshold: usize::MAX,
        resource_manager: None,
        running_write_bytes: Arc::new(AtomicUsize::new(0)),
        flow_controller: Arc::new(FlowController),
        causal_ts_provider: None,
        control_mutex: Arc::new(crate::ports::tikv::shims::tokio::sync::Mutex::new(false)),
        lock_mgr,
        concurrency_manager,
        pipelined_pessimistic_lock: Arc::new(AtomicBool::new(false)),
        in_memory_pessimistic_lock: Arc::new(AtomicBool::new(false)),
        enable_async_apply_prewrite: false,
        pessimistic_lock_wake_up_delay_duration_ms: Arc::new(AtomicU64::new(0)),
        resource_tag_factory: ResourceTagFactory::default(),
        lock_wait_queues: LockWaitQueues::new_for_port(),
        quota_limiter: Arc::new(QuotaLimiter::default()),
        feature_gate: FeatureGate::default(),
        txn_status_cache,
        memory_quota: Arc::new(MemoryQuota::new(usize::MAX)),
        in_memory_peer_size_limit: Arc::new(AtomicU64::new(0)),
        in_memory_instance_size_limit: Arc::new(AtomicU64::new(0)),
    }
}

impl<L: LockManager> CTxnSchedulerInner<L> {
    /// The concurrent scheduler over the store's token map: the concurrent parts verified (`cnew_parts`: the fine
    /// invariant holds of the initial value), the rest the shims' values.
    pub(crate) fn cnew_for_port(latch_size: usize, Tracked(all): Tracked<Toks>, Ghost(st0): Ghost<StoreSt>, lock_mgr: L, concurrency_manager: ConcurrencyManager, txn_status_cache: Arc<TxnStatusCache>)
        -> (r: (Self, Tracked<GhostVar<StoreSt>>))
        requires latch_size > 0, all@.dom() == ISet::<u64>::full(), st_run_ok(st0), st0.toks_id == all.id(),
        ensures
            r.0.wf(), r.0.k().tok_id == all.id(),
            r.1@.id() == r.0.k().st_id, r.1@@ == st0,
    {
        let (parts, st_var) = cnew_parts(latch_size, Tracked(all), Ghost(st0));
        let CParts { task_slots, id_alloc, latches, sched_worker_pool, inv } = parts;
        let m = cmisc_fields::<L>(lock_mgr, concurrency_manager, txn_status_cache);
        let CMisc {
            sched_pending_write_threshold, resource_manager, running_write_bytes, flow_controller, causal_ts_provider,
            control_mutex, lock_mgr, concurrency_manager, pipelined_pessimistic_lock, in_memory_pessimistic_lock,
            enable_async_apply_prewrite, pessimistic_lock_wake_up_delay_duration_ms, resource_tag_factory, lock_wait_queues,
            quota_limiter, feature_gate, txn_status_cache, memory_quota, in_memory_peer_size_limit, in_memory_instance_size_limit,
        } = m;
        let r = CTxnSchedulerInner {
            task_slots, id_alloc, latches, sched_pending_write_threshold, sched_worker_pool, inv, resource_manager,
            running_write_bytes, flow_controller, causal_ts_provider, control_mutex, lock_mgr, concurrency_manager,
            pipelined_pessimistic_lock, in_memory_pessimistic_lock, enable_async_apply_prewrite,
            pessimistic_lock_wake_up_delay_duration_ms, resource_tag_factory, lock_wait_queues, quota_limiter, feature_gate,
            txn_status_cache, memory_quota, in_memory_peer_size_limit, in_memory_instance_size_limit,
        };
        proof { assert(r.k() == parts.k()); }
        (r, st_var)
    }

    /// `try_own` by the executing thread (upstream `process_write`, after the snapshot arrives), holding the task's
    /// token: the context owned unless the deadline event owned it first, the token's owned flag set with it.
    /// [port, T2-4b, T9-ghost] the token in hand
    pub(crate) fn try_own_c(&self, cid: u64, Tracked(tok): Tracked<&mut CmdTok>) -> (r: bool)
        requires
            self.wf(), old(tok).id() == self.k().cmd_id, old(tok).key() == cid,
            old(tok).value() is Taken, !old(tok).value()->Taken_1, old(tok).value()->Taken_2 is None,
        ensures
            r ==> tok.id() == self.k().cmd_id && tok.key() == cid && tok.value() is Taken && tok.value()->Taken_0 == old(tok).value()->Taken_0
                && !tok.value()->Taken_1 && tok.value()->Taken_2 is Some,
            !r ==> *tok == *old(tok),
    {
        proof { lemma_slots_num(); }
        let idx = id_index(cid);
        let (cell, handle) = self.task_slots[idx].acquire_write();
        let ghost spred = self.task_slots@[idx as int].pred();
        proof { lemma_task_slot_inv(spred, cell); }
        let TaskSlotCell { map: mut slot, half: Tracked(mut half) } = cell;
        let tracked cred = create_open_invariant_credit();
        let ghost m0 = slot@;
        let ghost h0 = half@;
        proof {
            lemma_slot_view(m0);
            ghost_ctx_own(self.inv.borrow(), &mut half, tok, cid, cred);
            assert(m0.dom().contains(cid));
        }
        // [port, T2-3b, T3] `get_mut(&cid)` as remove / insert on the slot
        let mut tctx = slot.remove(&cid).unwrap();
        proof { assert(ctx_view(tctx) == h0[cid]); }
        let r = tctx.try_own();
        slot.insert(cid, tctx);
        proof {
            lemma_slot_view(slot@);
            assert(slot@ =~= m0.insert(cid, tctx));
            assert(r == !h0[cid].owned);
            assert forall|k: u64| half@.dom().contains(k) implies #[trigger] half@[k] == slot_view(slot@)[k] by {
                if k != cid { assert(half@[k] == h0[k]); assert(slot@[k] == m0[k]); }
                else { assert(slot_view(slot@)[k] == ctx_view(tctx)); }
            }
            assert(half@ =~= slot_view(slot@));
            lemma_task_slot_inv(spred, TaskSlotCell { map: slot, half: Tracked(half) });
        }
        handle.release_write(TaskSlotCell { map: slot, half: Tracked(half) });
        r
    }

    /// The host's deadline event for `cid` (upstream: the spawned wait of `fail_fast_or_check_deadline` firing —
    /// `try_own_and_take_cb`, then the `DeadlineExceeded` reply): no token, the event races the executing thread's
    /// `try_own_c` for the context under the slot's lock; the view records which won (`ghost_ctx_deadline`).
    /// [port, T2-3b, T9-hook] the host's event as a method, `&self`
    pub(crate) fn host_deadline_exceeded(&self, cid: u64)
        requires self.wf(),
    {
        proof { lemma_slots_num(); }
        let idx = id_index(cid);
        let (cell, handle) = self.task_slots[idx].acquire_write();
        let ghost spred = self.task_slots@[idx as int].pred();
        proof { lemma_task_slot_inv(spred, cell); }
        let TaskSlotCell { map: mut slot, half: Tracked(mut half) } = cell;
        let tracked cred = create_open_invariant_credit();
        let ghost m0 = slot@;
        let ghost h0 = half@;
        proof { lemma_slot_view(m0); }
        // [port, T2-3b, T3] `get_mut(&cid).and_then(|tctx| ..)` as remove / insert on the slot
        let cb = match slot.remove(&cid) {
            Some(mut tctx) => {
                proof {
                    assert(ctx_view(tctx) == h0[cid]);
                    ghost_ctx_deadline(self.inv.borrow(), &mut half, cid, cred);
                }
                let r = if tctx.try_own() { tctx.cb.take() } else { None };
                slot.insert(cid, tctx);
                proof {
                    lemma_slot_view(slot@);
                    assert(slot@ =~= m0.insert(cid, tctx));
                    assert forall|k: u64| half@.dom().contains(k) implies #[trigger] half@[k] == slot_view(slot@)[k] by {
                        if k != cid { assert(half@[k] == h0[k]); assert(slot@[k] == m0[k]); }
                        else { assert(slot_view(slot@)[k] == ctx_view(tctx)); }
                    }
                    assert(half@ =~= slot_view(slot@));
                }
                r
            }
            None => {
                proof { assert(slot@ =~= m0); }
                None
            }
        };
        proof { lemma_task_slot_inv(spred, TaskSlotCell { map: slot, half: Tracked(half) }); }
        handle.release_write(TaskSlotCell { map: slot, half: Tracked(half) });
        if let Some(cb) = cb {
            cb.execute_recorded_c(ProcessResult::Failed {   // [port, SR] `execute`: an error, no reply recorded
                err: StorageError::from(StorageErrorInner::DeadlineExceeded), // [port, T2-3b, T3] `.into()` as `from`
            }, Ghost(None), Tracked(self.inv.borrow()), Tracked(None))
        }
    }
}

} // verus!

// ---------------------------------------------------------------------------------------------------
// [T2-4c] The executing thread's calls on the concurrent scheduler under the engine's lock
// ---------------------------------------------------------------------------------------------------
verus! {

impl<L: LockManager> CTxnSchedulerInner<L> {
    /// `check_task_deadline_exceeded` on the popped task, its token in hand: the token back when the deadline has
    /// not passed; else the command finished with the error (the token consumed).
    /// [port, T2-4b, T9-ghost] the token in and out
    pub(crate) fn check_task_deadline_exceeded(&self, task: &Task, sched_details: Option<&SchedulerDetails>, Tracked(tok): Tracked<CmdTok>) -> (r: Option<Tracked<CmdTok>>)
        requires
            self.wf(), task.has_cmd(), tok_is(tok, self.k(), task.spec_cid(), CmdState::Taken(*task, false, None)),
        ensures r is Some ==> r.unwrap()@ == tok,
    {
        if let Err(e) = task.cmd().deadline().check() {
            self.finish_with_err(task.cid(), StorageError::from(e), sched_details, Tracked(tok)); // [port, T2-3b, T3] the conversion at the caller
            None
        } else {
            Some(Tracked(tok))
        }
    }

    /// `try_own` by the executing thread after its snapshot (`try_own_c`), with the store's agreement under the
    /// engine's lock: owned, the recorded token map reads the engine's view's slices (the snapshot's).
    /// [T2-4c] `agree` under both locks: the tokens' values are the view's slices at the snapshot
    pub(crate) fn try_own_agree<E: Engine>(&self, cid: u64, Tracked(tok): Tracked<&mut CmdTok>, e: &E, Tracked(st_half): Tracked<&GhostVar<StoreSt>>) -> (r: (bool, Ghost<Lock>))
        requires
            self.wf(), old(tok).id() == self.k().cmd_id, old(tok).key() == cid,
            old(tok).value() is Taken, !old(tok).value()->Taken_1, old(tok).value()->Taken_2 is None,
            st_half.id() == self.k().st_id, st_half@ == st_of(e),
        ensures
            r.0 ==> tok.id() == self.k().cmd_id && tok.key() == cid && tok.value() is Taken && tok.value()->Taken_0 == old(tok).value()->Taken_0
                && !tok.value()->Taken_1 && tok.value()->Taken_2 is Some
                && forall|h: u64| tok.value()->Taken_2.unwrap().dom().contains(h) ==> #[trigger] tok.value()->Taken_2.unwrap()[h] == slice_of(e.view(), h),
            // [T2-4f] owned: the context's lock (full, covering the command's keys; the recorded tokens are its hashes') and the
            // command's stable readiness at the store — what the gate at the snapshot is derived from
            r.0 ==> ({
                let t = old(tok).value()->Taken_0;
                let toks = tok.value()->Taken_2.unwrap();
                &&& r.1@.wf() && r.1@.owned_count == r.1@.hashes().len() && toks.dom() == hash_set(r.1@.owned())
                &&& t.spec_cid() == cid && t.has_cmd() && cmd_covers(t.spec_cmd(), r.1@)
                &&& cmd_stable(e.cfg(), e.id(), e.log(), e.env(), e.others(), t.spec_cmd())
            }),
            !r.0 ==> *tok == *old(tok),
            st_run_ok(st_half@),
    {
        proof { lemma_slots_num(); }
        let tracked cred0 = create_open_invariant_credit();
        proof { ghost_store_facts(self.inv.borrow(), st_half, cred0); }
        let idx = id_index(cid);
        let (cell, handle) = self.task_slots[idx].acquire_write();
        let ghost spred = self.task_slots@[idx as int].pred();
        proof { lemma_task_slot_inv(spred, cell); }
        let TaskSlotCell { map: mut slot, half: Tracked(mut half) } = cell;
        let tracked cred = create_open_invariant_credit();
        let ghost m0 = slot@;
        let ghost h0 = half@;
        proof {
            lemma_slot_view(m0);
            ghost_ctx_own(self.inv.borrow(), &mut half, tok, cid, cred);
            assert(m0.dom().contains(cid));
        }
        // [port, T2-3b, T3] `get_mut(&cid)` as remove / insert on the slot
        let mut tctx = slot.remove(&cid).unwrap();
        proof { assert(ctx_view(tctx) == h0[cid]); }
        let r = tctx.try_own();
        if r {
            e.agree(Tracked(tctx.toks.borrow()));
        }
        let ghost lock = tctx.lock;
        slot.insert(cid, tctx);
        let tracked cred1 = create_open_invariant_credit();
        proof {
            lemma_slot_view(slot@);
            assert(slot@ =~= m0.insert(cid, tctx));
            assert(r == !h0[cid].owned);
            assert forall|k: u64| half@.dom().contains(k) implies #[trigger] half@[k] == slot_view(slot@)[k] by {
                if k != cid { assert(half@[k] == h0[k]); assert(slot@[k] == m0[k]); }
                else { assert(slot_view(slot@)[k] == ctx_view(tctx)); }
            }
            assert(half@ =~= slot_view(slot@));
            lemma_task_slot_inv(spred, TaskSlotCell { map: slot, half: Tracked(half) });
            // [T2-4f] owned: the context's facts and the command's stable readiness, read through the invariant
            if r {
                ghost_exec_facts(self.inv.borrow(), &half, tok, st_half, cid, cred1);
                assert(half@[cid] == ctx_view(tctx));
            }
        }
        handle.release_write(TaskSlotCell { map: slot, half: Tracked(half) });
        (r, Ghost(lock))
    }

    /// Before the effect, under the engine's lock: the executing command's context read (`agree_hook`): its lock
    /// (full, covering its keys), its tokens the recorded ones, valued at the engine's current view; the command
    /// ready at the store.
    pub(crate) fn agree_c<E: Engine>(&self, e: &E, cid: u64, Tracked(tok): Tracked<&CmdTok>, Tracked(st_half): Tracked<&GhostVar<StoreSt>>) -> (lock: Ghost<Lock>)
        requires
            self.wf(), tok.id() == self.k().cmd_id, tok.key() == cid,
            tok.value() is Taken, !tok.value()->Taken_1, tok.value()->Taken_2 is Some,
            st_half.id() == self.k().st_id, st_half@ == st_of(e),
        ensures
            ({
                let t = tok.value()->Taken_0;
                let toks = tok.value()->Taken_2.unwrap();
                &&& lock@.wf() && lock@.owned_count == lock@.hashes().len() && toks.dom() == hash_set(lock@.owned())
                &&& t.spec_cid() == cid && t.has_cmd() && cmd_covers(t.spec_cmd(), lock@)
                &&& forall|h: u64| toks.dom().contains(h) ==> #[trigger] toks[h] == slice_of(e.view(), h)
                &&& super::sched_store::fine_stable(e.cfg(), e.id(), e.log(), e.env(), e.others(), t.spec_cmd()) // [T4c-H3j] no acquire
            }),
            st_run_ok(st_half@), e.toks_id() == self.k().tok_id,
    {
        proof { lemma_slots_num(); }
        let idx = id_index(cid);
        let (cell, handle) = self.task_slots[idx].acquire_write();
        let ghost spred = self.task_slots@[idx as int].pred();
        proof { lemma_task_slot_inv(spred, cell); }
        let TaskSlotCell { map: slot, half: Tracked(half) } = cell;
        let tracked cred = create_open_invariant_credit();
        proof {
            lemma_slot_view(slot@);
            ghost_exec_facts(self.inv.borrow(), &half, tok, st_half, cid, cred);
        }
        let ghost lock: Lock = arbitrary();
        let lock = match slot.get(&cid) {
            Some(tctx) => {
                proof { assert(ctx_view(*tctx) == half@[cid]); }
                e.agree(Tracked(tctx.toks.borrow()));
                Ghost(tctx.lock)
            }
            None => { proof { assert(false); } Ghost(lock) }
        };
        handle.release_write(TaskSlotCell { map: slot, half: Tracked(half) });
        lock
    }

    /// The effect under the latches and the engine's lock (`effect_hook`): `write_held` with the context's tokens,
    /// which come back valued at the new view; the token `Done`; the store's half moved to the engine's new state.
    pub(crate) fn effect_c<E: Engine>(&self, e: &mut E, cid: u64, Tracked(tok): Tracked<&mut CmdTok>, Tracked(st_half): Tracked<&mut GhostVar<StoreSt>>,
        batch: WriteData, Ghost(log1): Ghost<Seq<Entry>>, Ghost(sch1): Ghost<Seq<int>>) -> (r: Ghost<Receipt>)
        requires
            self.wf(), old(tok).id() == self.k().cmd_id, old(tok).key() == cid,
            old(tok).value() is Taken, !old(tok).value()->Taken_1, old(tok).value()->Taken_2 is Some,
            old(st_half).id() == self.k().st_id, old(st_half)@ == st_of(old(e)),
            batch_held(batch.modifies@, old(tok).value()->Taken_2.unwrap().dom()),
            extends(old(e).log(), log1),
            store_inv(old(e).cfg(), old(e).id(), log1, view_after(old(e).view(), batch.modifies@)),
            store_composed(old(e).cfg(), old(e).id(), log1, old(e).env(), old(e).others(), sch1),
            log_frame(replay(old(e).log()), replay(log1), old(tok).value()->Taken_0.spec_cmd()),
            crate::ports::tikv::surface::onepc::onepc_prims_ok(old(e).cfg(), replay(log1)), // [1PC-4c]
            // [TIO-6] the receive half: a first-slice effect's segments claim only the facts its command carries
            crate::ports::tikv::surface::run_model::slice_eff(old(e).env(), old(tok).value()->Taken_0.spec_cmd()) ==>
                crate::ports::tikv::surface::run_model::segs_claim(old(e).cfg(), old(e).log(), log1, old(tok).value()->Taken_0.spec_cmd()),
            crate::ports::tikv::surface::asks::segs_ask(old(e).cfg(), old(e).log(), log1, old(tok).value()->Taken_0.spec_cmd()), // [DS-W3] per request
        ensures
            e.log() == log1, e.view() == view_after(old(e).view(), batch.modifies@),
            e.cfg() == old(e).cfg(), e.id() == old(e).id(), e.env() == old(e).env(), e.others() == old(e).others(), e.sched() == sch1, e.toks_id() == old(e).toks_id(),
            r@.log == log1, r@.view == e.view(),
            tok_is(*tok, self.k(), cid, CmdState::Done(old(tok).value()->Taken_0, false)),
            st_half.id() == old(st_half).id(), st_half@ == st_of(e),
    {
        proof { lemma_slots_num(); }
        let idx = id_index(cid);
        let (cell, handle) = self.task_slots[idx].acquire_write();
        let ghost spred = self.task_slots@[idx as int].pred();
        proof { lemma_task_slot_inv(spred, cell); }
        let TaskSlotCell { map: mut slot, half: Tracked(mut half) } = cell;
        let tracked cred0 = create_open_invariant_credit();
        let tracked cred = create_open_invariant_credit();
        let ghost m0 = slot@;
        let ghost h0 = half@;
        proof {
            lemma_slot_view(m0);
            ghost_exec_facts(self.inv.borrow(), &half, tok, st_half, cid, cred0);
            assert(m0.dom().contains(cid));
        }
        // [port, T2-3c, T3] `get_mut(&cid)` as remove / insert on the slot
        let mut tctx = slot.remove(&cid).unwrap();
        proof { assert(ctx_view(tctx) == h0[cid]); }
        let ghost gbatch = batch.modifies@; // [TCH-2]
        let r = e.write_held(batch, Ghost(log1), Ghost(sch1), Tracked(tctx.toks.borrow_mut()));
        let ghost c1 = ctx_view(tctx);
        proof {
            assert(c1 == (CtxView { toks: c1.toks, ..h0[cid] }));
            ghost_ctx_effect(self.inv.borrow(), &mut half, tok, st_half, cid, c1, st_of(e), super::sched_ghost::Eff::Wrote(gbatch), cred); // [TCH-2] the batch crosses
        }
        slot.insert(cid, tctx);
        proof {
            lemma_slot_view(slot@);
            assert(slot@ =~= m0.insert(cid, tctx));
            assert forall|k: u64| half@.dom().contains(k) implies #[trigger] half@[k] == slot_view(slot@)[k] by {
                if k != cid { assert(half@[k] == h0[k]); assert(slot@[k] == m0[k]); }
                else { assert(slot_view(slot@)[k] == ctx_view(tctx)); }
            }
            assert(half@ =~= slot_view(slot@));
            lemma_task_slot_inv(spred, TaskSlotCell { map: slot, half: Tracked(half) });
        }
        handle.release_write(TaskSlotCell { map: slot, half: Tracked(half) });
        r
    }

    /// [PL-8] The effect through the peer's in-memory table (`effect_c` with `try_write_in_memory`): when the table takes
    /// the batch, as `effect_c`; otherwise nothing changed and the caller writes through Raft.
    pub(crate) fn effect_mem_c<E: Engine>(&self, e: &mut E, cid: u64, Tracked(tok): Tracked<&mut CmdTok>, Tracked(st_half): Tracked<&mut GhostVar<StoreSt>>,
        batch: &WriteData, Ghost(log1): Ghost<Seq<Entry>>, Ghost(sch1): Ghost<Seq<int>>) -> (r: bool)
        requires
            self.wf(), old(tok).id() == self.k().cmd_id, old(tok).key() == cid,
            old(tok).value() is Taken, !old(tok).value()->Taken_1, old(tok).value()->Taken_2 is Some,
            old(st_half).id() == self.k().st_id, old(st_half)@ == st_of(old(e)),
            batch_held(batch.modifies@, old(tok).value()->Taken_2.unwrap().dom()),
            extends(old(e).log(), log1),
            store_inv(old(e).cfg(), old(e).id(), log1, view_after(old(e).view(), batch.modifies@)),
            store_composed(old(e).cfg(), old(e).id(), log1, old(e).env(), old(e).others(), sch1),
            log_frame(replay(old(e).log()), replay(log1), old(tok).value()->Taken_0.spec_cmd()),
            crate::ports::tikv::surface::onepc::onepc_prims_ok(old(e).cfg(), replay(log1)), // [1PC-4c]
            // [TIO-6] the receive half: a first-slice effect's segments claim only the facts its command carries
            crate::ports::tikv::surface::run_model::slice_eff(old(e).env(), old(tok).value()->Taken_0.spec_cmd()) ==>
                crate::ports::tikv::surface::run_model::segs_claim(old(e).cfg(), old(e).log(), log1, old(tok).value()->Taken_0.spec_cmd()),
            crate::ports::tikv::surface::asks::segs_ask(old(e).cfg(), old(e).log(), log1, old(tok).value()->Taken_0.spec_cmd()), // [DS-W3] per request
        ensures
            r ==> e.log() == log1 && e.view() == view_after(old(e).view(), batch.modifies@)
                && e.cfg() == old(e).cfg() && e.id() == old(e).id() && e.env() == old(e).env() && e.others() == old(e).others() && e.sched() == sch1 && e.toks_id() == old(e).toks_id()
                && tok_is(*tok, self.k(), cid, CmdState::Done(old(tok).value()->Taken_0, false))
                && st_half.id() == old(st_half).id() && st_half@ == st_of(e),
            !r ==> *e == *old(e) && *tok == *old(tok) && *st_half == *old(st_half),
    {
        proof { lemma_slots_num(); }
        let idx = id_index(cid);
        let (cell, handle) = self.task_slots[idx].acquire_write();
        let ghost spred = self.task_slots@[idx as int].pred();
        proof { lemma_task_slot_inv(spred, cell); }
        let TaskSlotCell { map: mut slot, half: Tracked(mut half) } = cell;
        let tracked cred0 = create_open_invariant_credit();
        let tracked cred = create_open_invariant_credit();
        let ghost m0 = slot@;
        let ghost h0 = half@;
        proof {
            lemma_slot_view(m0);
            ghost_exec_facts(self.inv.borrow(), &half, tok, st_half, cid, cred0);
            assert(m0.dom().contains(cid));
        }
        // [port, T2-3c, T3] `get_mut(&cid)` as remove / insert on the slot
        let mut tctx = slot.remove(&cid).unwrap();
        proof { assert(ctx_view(tctx) == h0[cid]); }
        // [PL-8] the table's write (`try_write_in_memory`): the effect when it takes the batch, nothing otherwise
        let ghost gbatch = batch.modifies@; // [TCH-2]
        let r = e.try_write_in_memory(batch, Ghost(log1), Ghost(sch1), Tracked(tctx.toks.borrow_mut()));
        let ghost c1 = ctx_view(tctx);
        proof {
            if r {
                assert(c1 == (CtxView { toks: c1.toks, ..h0[cid] }));
                ghost_ctx_effect(self.inv.borrow(), &mut half, tok, st_half, cid, c1, st_of(e), super::sched_ghost::Eff::Wrote(gbatch), cred); // [TCH-2] the batch crosses
            } else {
                assert(c1 == h0[cid]);
            }
        }
        slot.insert(cid, tctx);
        proof {
            lemma_slot_view(slot@);
            assert(slot@ =~= m0.insert(cid, tctx));
            assert forall|k: u64| half@.dom().contains(k) implies #[trigger] half@[k] == slot_view(slot@)[k] by {
                if k != cid { assert(half@[k] == h0[k]); assert(slot@[k] == m0[k]); }
                else { assert(slot_view(slot@)[k] == ctx_view(tctx)); }
            }
            assert(half@ =~= slot_view(slot@));
            lemma_task_slot_inv(spred, TaskSlotCell { map: slot, half: Tracked(half) });
        }
        handle.release_write(TaskSlotCell { map: slot, half: Tracked(half) });
        r
    }

    /// [PL-7] A refused proposal (`Engine::proposal_refused`: nothing written): the token `Done` as after an effect, the
    /// store's value and the context unchanged — the command leaves the live set with no segment.
    pub(crate) fn refused_c<E: Engine>(&self, e: &E, cid: u64, Tracked(tok): Tracked<&mut CmdTok>, Tracked(st_half): Tracked<&mut GhostVar<StoreSt>>,
        Ghost(err): Ghost<crate::ports::tikv::storage::kv::Error>, Ghost(proposed): Ghost<bool>) // [TCH-3] the refusal as the engine reported it
        requires
            !crate::ports::tikv::surface::host_types::undetermined(err),
            self.wf(), old(tok).id() == self.k().cmd_id, old(tok).key() == cid,
            old(tok).value() is Taken, !old(tok).value()->Taken_1, old(tok).value()->Taken_2 is Some,
            old(st_half).id() == self.k().st_id, old(st_half)@ == st_of(e),
        ensures
            tok_is(*tok, self.k(), cid, CmdState::Done(old(tok).value()->Taken_0, false)),
            st_half.id() == old(st_half).id(), st_half@ == old(st_half)@,
    {
        proof { lemma_slots_num(); }
        let idx = id_index(cid);
        let (cell, handle) = self.task_slots[idx].acquire_write();
        let ghost spred = self.task_slots@[idx as int].pred();
        proof { lemma_task_slot_inv(spred, cell); }
        let TaskSlotCell { map: slot, half: Tracked(mut half) } = cell;
        let tracked cred0 = create_open_invariant_credit();
        let tracked cred = create_open_invariant_credit();
        let ghost m0 = slot@;
        let ghost h0 = half@;
        proof {
            lemma_slot_view(m0);
            ghost_exec_facts(self.inv.borrow(), &half, tok, st_half, cid, cred0);
            let ghost st0 = st_half@;
            let ghost s0 = replay(st0.log);
            crate::ports::tikv::surface::segments::lemma_extends_refl(st0.log);
            assert forall|t: int| !(#[trigger] crate::ports::tikv::surface::ready::cmd_has_txn(tok.value()->Taken_0.spec_cmd(), t))
                implies crate::ports::tikv::surface::ready::txn_kept(s0, s0, t) by {}
            assert(log_frame(s0, s0, tok.value()->Taken_0.spec_cmd()));
            crate::ports::tikv::surface::run_model::lemma_segs_claim_refl(st0.cfg, st0.log, tok.value()->Taken_0.spec_cmd()); // [TIO-6] no segment
            crate::ports::tikv::surface::asks::lemma_segs_ask_refl(st0.cfg, st0.log, tok.value()->Taken_0.spec_cmd()); // [DS-W3]
            ghost_ctx_effect(self.inv.borrow(), &mut half, tok, st_half, cid, h0[cid], st0, super::sched_ghost::Eff::Refused(err, proposed), cred); // [TCH-3] the refusal comes in, nothing written
            assert(half@ =~= h0);
            lemma_task_slot_inv(spred, TaskSlotCell { map: slot, half: Tracked(half) });
        }
        handle.release_write(TaskSlotCell { map: slot, half: Tracked(half) });
    }
}

} // verus!

// ---------------------------------------------------------------------------------------------------
// [T2-4c] The concurrent host (coupling.md §4.14): the engine behind a lock with the store's ghost halves in its
// cell, the concurrent scheduler, and the host's steps with `&self` — any thread may run any step at any time. The
// invariant is the atomic invariant's predicate (`sched_ghost.rs`: `SchedView::inv` and the store layer `store_ok`),
// held at every instant; the environment's events are calls made under the engine's lock, where their premises are
// preconditions on the locked engine and the cell's halves. (Here, not in a module of its own: a struct naming
// `InFlight` in a foreign module's signature makes the verifier panic, vir/context.rs:233 — as `TaskContext`.)
// ---------------------------------------------------------------------------------------------------
verus! {

/// The engine's cell: the engine, the store's half (reading the engine), the transactions-in-use half.
#[verifier::reject_recursive_types(E)]
pub struct ECell<E: Engine> {
    pub e: E,
    pub st_half: Tracked<GhostVar<StoreSt>>,
    // [TIO-4] the replies' half is gone: the send record is the atomic invariant's (`SchedGhost::outs`), crossed at the
    // hand-over, with no lock held
}

/// The cell's predicate: the halves are the invariant's, the store's half reads the engine.
pub struct EPred { pub st_id: Loc }

impl<E: Engine> RwLockPredicate<ECell<E>> for EPred {
    open spec fn inv(self, c: ECell<E>) -> bool {
        &&& c.st_half@.id() == self.st_id && c.st_half@@ == st_of(&c.e)
    }
}

/// The concurrent host: the engine behind its lock, the concurrent scheduler.
#[verifier::reject_recursive_types(E)]
#[verifier::reject_recursive_types(L)]
pub struct CHost<E: Engine, L: LockManager> {
    pub(crate) e: RwLock<ECell<E>, EPred>,
    pub(crate) sched: CTxnSchedulerInner<L>,
}

/// What the executing thread holds of its command between `run_next` and `effect`: its `Taken`, owned token
/// (the task, the recorded token map), the in-flight record and the snapshot's view, which the recorded tokens read.
pub open spec fn exec_ok(k: SchedK, f: InFlight, vsnap: MvccView, tok: CmdTok) -> bool {
    &&& tok.id() == k.cmd_id && tok.key() == f.cid
    &&& tok.value() is Taken && !tok.value()->Taken_1 && tok.value()->Taken_2 is Some
    &&& tok.value()->Taken_0.spec_cid() == f.cid && tok.value()->Taken_0.has_cmd() && tok.value()->Taken_0.spec_cmd() == f.cmd
    &&& f.v@ == vsnap && view_ok(vsnap)
    &&& forall|h: u64| tok.value()->Taken_2.unwrap().dom().contains(h) ==> #[trigger] tok.value()->Taken_2.unwrap()[h] == slice_of(vsnap, h)
    // [T2-4f] the gate at the snapshot (derived under the engine's read lock at the snapshot): the decision core runs off the lock
    &&& cmd_gate(f.cmd, vsnap)
    // [T3b-5] the overlapped-rollback premise at the snapshot (`cmd_view_ok`: a host premise until T3b-5 step 3)
    &&& cmd_overlap_free(f.cmd, vsnap)
    // [fix T-4] a pessimistic request's own locks below the maximum `for_update_ts` at the snapshot (`cmd_view_ok`'s; was P-3)
    &&& f.cmd is PrewritePessimistic ==> crate::ports::tikv::surface::ready::pp_futs(f.cmd->PrewritePessimistic_0, vsnap)
}

impl<E: Engine, L: LockManager> CHost<E, L> {
    pub(crate) open spec fn k(&self) -> SchedK { self.sched.k() }

    pub(crate) open spec fn wf(&self) -> bool {
        &&& self.sched.wf()
        &&& self.e.pred() == (EPred { st_id: self.k().st_id })
    }

    /// The host over a store with the invariant: the latches hold the store's fresh token map; the store's value
    /// is the engine's; nothing is live, nothing pending, no transaction in use.
    pub(crate) fn new(e: E, latch_size: usize, lock_mgr: L, concurrency_manager: ConcurrencyManager, txn_status_cache: Arc<TxnStatusCache>) -> (r: Self)
        requires run_ok(&e), latch_size > 0,
            crate::ports::tikv::surface::onepc::onepc_prims_ok(e.cfg(), replay(e.log())), // [1PC-4c]
        ensures r.wf(),
    {
        let mut e1 = e;
        let toks = e1.fresh_tokens();
        let ghost st0 = st_of(&e1);
        let (sched, st_half) = CTxnSchedulerInner::<L>::cnew_for_port(latch_size, toks, Ghost(st0), lock_mgr, concurrency_manager, txn_status_cache);
        let ghost pred = EPred { st_id: sched.k().st_id };
        let cell = ECell { e: e1, st_half };
        CHost { e: RwLock::new(cell, Ghost(pred)), sched }
    }

    // -----------------------------------------------------------------------------------------------
    // The environment's events: under the engine's lock, the cell in the caller's hands
    // -----------------------------------------------------------------------------------------------

    /// A request is delivered: the stable part of its readiness holds at the store (its static premises and its
    /// evidence; the freshness is the effect's to check). Its arrival token out. [T2-4e] No premise about the other
    /// commands' transactions: two commands of one transaction may be in flight together. [T4c-H3j] No acquire (its P-1
    /// is not kept here: `fine_stable`).
    pub(crate) fn env_arrive(&self, cell: &mut ECell<E>, Ghost(cmd): Ghost<Command>) -> (r: Tracked<GhostIPointsTo<nat, Command>>)
        requires
            self.wf(), self.e.pred().inv(*old(cell)),
            super::sched_store::fine_stable(old(cell).e.cfg(), old(cell).e.id(), old(cell).e.log(), old(cell).e.env(), old(cell).e.others(), cmd), // [T4c-H3j]
        ensures
            self.e.pred().inv(*cell), cell.e == old(cell).e, cell.st_half == old(cell).st_half,
            r@.id() == self.k().arr_id, r@.value() == cmd,
    {
        let tracked cred = create_open_invariant_credit();
        let tracked arr = ghost_store_arrive(self.sched.inv.borrow(), cell.st_half.borrow(), cmd, cred);
        Tracked(arr)
    }

    /// The TSO begins transaction `t` (`Engine::begin` under the lock; the store's half follows).
    pub(crate) fn env_begin(&self, cell: &mut ECell<E>, Ghost(t): Ghost<int>)
        requires
            self.wf(), self.e.pred().inv(*old(cell)),
            old(cell).e.cfg().c.dom().contains(t), t > replay(old(cell).e.env()).clock, t > replay(old(cell).e.env()).safe_point, // [GC]
        ensures
            self.e.pred().inv(*cell),
            cell.e.env() == action_seg(old(cell).e.cfg(), old(cell).e.env(), begin_label(t)),
            cell.e.log() == old(cell).e.log(), cell.e.view() == old(cell).e.view(), cell.e.cfg() == old(cell).e.cfg(),
            cell.e.toks_id() == old(cell).e.toks_id(),
    {
        let tracked cred0 = create_open_invariant_credit();
        let tracked cred = create_open_invariant_credit();
        let ghost st0 = st_of(&cell.e);
        proof { ghost_store_facts(self.sched.inv.borrow(), cell.st_half.borrow(), cred0); }
        cell.e.begin(Ghost(t));
        proof {
            lemma_env_begin(st0.cfg, st0.id, st0.log, st0.env, st0.others, st0.sched, t);
            assert(replay(cell.e.env()).initial_floor.dom() == replay(st0.env).initial_floor.dom().insert(t)); // [GC] `begun` says more now
            assert(env_grows(st0.env, cell.e.env()));
            ghost_store_env(self.sched.inv.borrow(), cell.st_half.borrow_mut(), st_of(&cell.e), cred);
        }
    }

    /// The TSO issues a read timestamp.
    pub(crate) fn env_snapshot_ts(&self, cell: &mut ECell<E>, Ghost(ts): Ghost<int>)
        requires self.wf(), self.e.pred().inv(*old(cell)), ts > replay(old(cell).e.env()).clock, ts > replay(old(cell).e.env()).safe_point, // [GC] P-GC2
        ensures
            self.e.pred().inv(*cell),
            cell.e.env() == action_seg(old(cell).e.cfg(), old(cell).e.env(), snapshot_label(ts)),
            cell.e.log() == old(cell).e.log(), cell.e.view() == old(cell).e.view(), cell.e.cfg() == old(cell).e.cfg(),
            cell.e.toks_id() == old(cell).e.toks_id(),
    {
        let tracked cred0 = create_open_invariant_credit();
        let tracked cred = create_open_invariant_credit();
        let ghost st0 = st_of(&cell.e);
        proof { ghost_store_facts(self.sched.inv.borrow(), cell.st_half.borrow(), cred0); }
        cell.e.snapshot_ts(Ghost(ts));
        proof {
            lemma_env_snapshot(st0.cfg, st0.id, st0.log, st0.env, st0.others, st0.sched, ts);
            assert(env_grows(st0.env, cell.e.env()));
            ghost_store_env(self.sched.inv.borrow(), cell.st_half.borrow_mut(), st_of(&cell.e), cred);
        }
    }

    /// The TSO issues `t`'s commit timestamp (`Engine::issue_commit`'s premises on the locked engine).
    pub(crate) fn env_issue_commit(&self, cell: &mut ECell<E>, Ghost(t): Ghost<int>, Ghost(ts): Ghost<int>)
        requires
            self.wf(), self.e.pred().inv(*old(cell)),
            old(cell).e.cfg().c.dom().contains(t), ts > replay(old(cell).e.env()).clock,
            begun(old(cell).e.env(), t), ts >= replay(old(cell).e.env()).initial_floor[t],
            !replay(old(cell).e.env()).tickets.dom().contains(t), !replay(old(cell).e.env()).cancelled.contains(t),
            // [MS-1b] the client's claims at the stores, by home (a host premise, host-contract.md; `Engine::issue_commit`)
            crate::ports::tikv::surface::compose_bridge::issue_premises(old(cell).e.cfg(), old(cell).e.id(), old(cell).e.log(), old(cell).e.env(), old(cell).e.others(), t, ts),
        ensures
            self.e.pred().inv(*cell),
            cell.e.env() == action_seg(old(cell).e.cfg(), old(cell).e.env(),
                crate::ports::tikv::surface::compose_bridge::issue_label_c(old(cell).e.cfg(), t, ts)), // [T4c-H3h] by the kind
            cell.e.log() == old(cell).e.log(), cell.e.view() == old(cell).e.view(), cell.e.cfg() == old(cell).e.cfg(),
            cell.e.toks_id() == old(cell).e.toks_id(),
    {
        let tracked cred0 = create_open_invariant_credit();
        let tracked cred = create_open_invariant_credit();
        let ghost st0 = st_of(&cell.e);
        proof { ghost_store_facts(self.sched.inv.borrow(), cell.st_half.borrow(), cred0); }
        cell.e.issue_commit(Ghost(t), Ghost(ts));
        proof {
            lemma_env_issue_commit(st0.cfg, st0.id, st0.log, st0.env, st0.others, st0.sched, t, ts);
            assert forall|u: int| #[trigger] replay(st0.env).tickets.dom().contains(u) implies
                replay(cell.e.env()).tickets.dom().contains(u) && replay(cell.e.env()).tickets[u] == replay(st0.env).tickets[u] by {
                assert(ticketed(st0.env, u, replay(st0.env).tickets[u]));
            }
            assert(env_grows(st0.env, cell.e.env()));
            ghost_store_env(self.sched.inv.borrow(), cell.st_half.borrow_mut(), st_of(&cell.e), cred);
        }
    }

    /// [T3b-4 step 2] The async commit's decision (`Engine::decide_async`'s premises on the locked engine): the
    /// client's (or the resolver's) aggregate of the prewrite replies — every key of `t` locked by `t` with a
    /// minimum at most `ts`, one equal to it — and the floor (host-contract.md).
    /// [step 2b] Idempotent: a transaction already decided at `ts` gets no segment (a second decider — the resolver
    /// with the client alive — computes the same maximum). Either way the decision at `ts` and its authority hold after.
    /// [DS-W7] The decision is a step of the store on a request: it comes with the commit command that carries the
    /// decided timestamp to the primary's store. The command crosses the receive record first (`ghost_store_cross`),
    /// the decision's segment is recorded as served by it (`ghost_store_decide_for`: the segment answers
    /// `Req::Decide`, which a commit asks for), and the command is then admitted on the evidence the decision made
    /// (`ghost_store_admit`). No history update of this host is left without the hand-in it served but a read's.
    pub(crate) fn env_arrive_decided(&self, cell: &mut ECell<E>, Ghost(c): Ghost<crate::ports::tikv::storage::txn::commands::Commit>)
        -> (r: Tracked<GhostIPointsTo<nat, Command>>)
        requires
            self.wf(), self.e.pred().inv(*old(cell)),
            crate::protocol::TiKV::compose::tx_known(old(cell).e.cfg(), c.lock_ts.0 as int),
            crate::protocol::TiKV::ghost_log::primary_home(old(cell).e.cfg(), c.lock_ts.0 as int) == old(cell).e.id(),
            begun(old(cell).e.env(), c.lock_ts.0 as int),
            crate::ports::tikv::surface::couple::decided_at(replay(old(cell).e.log()), c.lock_ts.0 as int, c.commit_ts.0 as int)
                || decide_fresh(old(cell).e.cfg(), old(cell).e.log(), old(cell).e.env(), c.lock_ts.0 as int, c.commit_ts.0 as int),
            // the command's stable readiness once the decision stands
            super::sched_store::fine_stable(old(cell).e.cfg(), old(cell).e.id(),
                decide_segs(old(cell).e.cfg(), old(cell).e.log(), c.lock_ts.0 as int, c.commit_ts.0 as int),
                old(cell).e.env(), old(cell).e.others(), Command::Commit(c)),
        ensures
            self.e.pred().inv(*cell),
            cell.e.log() == decide_segs(old(cell).e.cfg(), old(cell).e.log(), c.lock_ts.0 as int, c.commit_ts.0 as int),
            crate::ports::tikv::surface::couple::decided_at(replay(cell.e.log()), c.lock_ts.0 as int, c.commit_ts.0 as int),
            crate::ports::tikv::surface::compose_bridge::authorized(cell.e.log(), c.lock_ts.0 as int, c.commit_ts.0 as int),
            cell.e.env() == old(cell).e.env(), cell.e.view() == old(cell).e.view(), cell.e.cfg() == old(cell).e.cfg(),
            cell.e.toks_id() == old(cell).e.toks_id(),
            r@.id() == self.k().arr_id, r@.value() == Command::Commit(c),
    {
        let ghost t = c.lock_ts.0 as int;
        let ghost ts = c.commit_ts.0 as int;
        let ghost cmd = Command::Commit(c);
        let tracked cred0 = create_open_invariant_credit();
        let tracked cred1 = create_open_invariant_credit();
        let tracked cred = create_open_invariant_credit();
        let tracked cred3 = create_open_invariant_credit();
        let ghost st0 = st_of(&cell.e);
        proof { ghost_store_facts(self.sched.inv.borrow(), cell.st_half.borrow(), cred0); }
        let tracked srv_t = super::sched_ghost::ghost_store_cross(self.sched.inv.borrow(), cell.st_half.borrow(), cmd, cred1); // the request crossed
        cell.e.decide_async(Ghost(t), Ghost(ts));
        proof {
            // the decision's segment answers `Req::Decide`, one of the commit's requests
            crate::ports::tikv::surface::asks::lemma_labels_asked();
            assert(crate::ports::tikv::surface::asks::cmd_asks(st0.cfg, cmd, crate::protocol::TiKV::msg_spec::Req::Decide { txn: t, ts }));
            crate::ports::tikv::surface::asks::lemma_segs_ask_refl(st0.cfg, st0.log, cmd);
            crate::ports::tikv::surface::run_model::lemma_segs_claim_refl(st0.cfg, st0.log, cmd);
            if crate::ports::tikv::surface::couple::decided_at(replay(st0.log), t, ts) {
                // already decided: nothing recorded; the authority is the decision's (`store_facts`)
                assert(cell.e.log() == st0.log);
                assert(crate::ports::tikv::surface::compose_bridge::authorized(st0.log, t, ts));
                assert forall|u: int, c2: int| #[trigger] crate::ports::tikv::surface::compose_bridge::authorized(st0.log, u, c2) implies
                    crate::ports::tikv::surface::compose_bridge::authorized(cell.e.log(), u, c2) by {}
                assert forall|u: int, c2: int| #[trigger] crate::ports::tikv::surface::couple::decided_at(replay(st0.log), u, c2) implies
                    crate::ports::tikv::surface::couple::decided_at(replay(cell.e.log()), u, c2) by {}
                crate::ports::tikv::surface::segments::lemma_extends_refl(st0.log); // [CS-3]
            } else {
                lemma_decide_composed(st0.cfg, st0.id, st0.log, st0.env, st0.others, st0.sched, st0.view, t, ts);
                // [T3b-4 step 2b] the evidence only grows: the authority gains `t` alone (none of an uncommitted
                // transaction's), the decisions gain `t`
                assert forall|u: int, c2: int| #[trigger] crate::ports::tikv::surface::compose_bridge::authorized(st0.log, u, c2) implies
                    crate::ports::tikv::surface::compose_bridge::authorized(cell.e.log(), u, c2) by {}
                assert forall|u: int, c2: int| #[trigger] crate::ports::tikv::surface::couple::decided_at(replay(st0.log), u, c2) implies
                    crate::ports::tikv::surface::couple::decided_at(replay(cell.e.log()), u, c2) by {}
                // [T3b-4 step 2b-3] the decision keeps the fences, the minima and the locks
                assert(replay(cell.e.log()).fence == replay(st0.log).fence && replay(cell.e.log()).mins == replay(st0.log).mins && replay(cell.e.log()).locks == replay(st0.log).locks);
                crate::ports::tikv::surface::segments::lemma_action_seg_extends(st0.cfg, st0.log, crate::ports::tikv::surface::compose_bridge::decide_label(t, ts)); // [CS-3]
                crate::ports::tikv::surface::asks::lemma_segs_ask_push(st0.cfg, st0.log, st0.log, crate::ports::tikv::surface::compose_bridge::decide_label(t, ts), cmd);
                // a decided transaction holds no ticket of the TSO (`run_wf`): the commit is not a first-slice effect
                crate::ports::tikv::surface::compose_bridge::lemma_run_wf(st0.cfg, st0.id, cell.e.log(), st0.env, st0.others, cell.e.sched());
                assert(replay(cell.e.log()).decided.dom().contains(t));
                assert(!crate::ports::tikv::surface::run_model::slice_eff(st0.env, cmd));
            }
            ghost_store_decide_for(self.sched.inv.borrow(), cell.st_half.borrow_mut(), st_of(&cell.e), &srv_t, cred);
        }
        let tracked arr = super::sched_ghost::ghost_store_admit(self.sched.inv.borrow(), cell.st_half.borrow(), &srv_t, cred3);
        Tracked(arr)
    }

    /// [MS-3] Another store's step, relayed by the cluster (`Engine::other_step`'s premise on the locked engine): the
    /// other stores' logs gain it, this store's history, view and environment untouched; the live commands' stable
    /// readiness is kept (the other stores' evidence only grows: `lemma_other_grow`).
    fn env_other_step(&self, cell: &mut ECell<E>, Ghost(j): Ghost<int>, Ghost(label): Ghost<crate::protocol::TiKV::ghost_log::TLabel>)
        requires
            self.wf(), self.e.pred().inv(*old(cell)),
            crate::ports::tikv::surface::compose_bridge::other_step_ok(old(cell).e.cfg(), old(cell).e.id(), old(cell).e.log(), old(cell).e.env(), old(cell).e.others(), old(cell).e.sched(), j, label),
        ensures
            self.e.pred().inv(*cell),
            cell.e.others() == crate::ports::tikv::surface::compose_bridge::others_after(old(cell).e.cfg(), old(cell).e.id(), old(cell).e.others(), j, label),
            cell.e.log() == old(cell).e.log(), cell.e.view() == old(cell).e.view(), cell.e.env() == old(cell).e.env(), cell.e.cfg() == old(cell).e.cfg(),
            cell.e.toks_id() == old(cell).e.toks_id(),
    {
        let tracked cred0 = create_open_invariant_credit();
        let tracked cred = create_open_invariant_credit();
        let ghost st0 = st_of(&cell.e);
        proof { ghost_store_facts(self.sched.inv.borrow(), cell.st_half.borrow(), cred0); }
        cell.e.other_step(Ghost(j), Ghost(label));
        proof {
            crate::ports::tikv::surface::compose_bridge::lemma_other_segment(st0.cfg, st0.id, st0.log, st0.env, st0.others, st0.sched, j, label);
            crate::ports::tikv::surface::compose_bridge::lemma_other_grow(st0.cfg, st0.id, st0.log, st0.env, st0.others, st0.sched, j, label);
            ghost_store_other(self.sched.inv.borrow(), cell.st_half.borrow_mut(), st_of(&cell.e), cred);
        }
    }

    // -----------------------------------------------------------------------------------------------
    // [T3b-6c] The reads: through the manager, the snapshot with the read's segment under the engine's lock
    // -----------------------------------------------------------------------------------------------

    /// A read's snapshot through the concurrent host, under the engine's lock (the cell in the caller's hands, as the
    /// environment's events): the manager first (`max_ts` pushed to `ts`, the memory lock found checked as the record in
    /// CF_LOCK is: `KeyIsLocked` when it blocks), then the store's `read_snapshot` with the fence token — the read's
    /// segment on the history, which keeps every live command's stable facts (the store's half follows: a read touches
    /// the recorded reads alone). The getter runs off the lock (`read_get`). The read's timestamp is the TSO's
    /// (`snapshotted`) and its key hosted: the caller's premises (the environment's).
    pub(crate) fn read_snap(&self, cell: &mut ECell<E>, cm: &ConcurrencyManager, key: &crate::ports::tikv::txn_types::Key, ts: TimeStamp,
        Tracked(tk_out): Tracked<&mut super::sched_ghost::ReplyTicket>) // [TIO-4] the read reply's ticket
        -> (r: crate::ports::tikv::storage::txn::Result<E::Snap>)
        requires
            self.wf(), self.e.pred().inv(*old(cell)),
            crate::ports::tikv::surface::codec::is_encoded(key.0@), crate::ports::tikv::surface::couple::mine(old(cell).e.cfg(), old(cell).e.id(), kid(key.0@)),
            ts.0 < 0xffff_ffff_ffff_ffffu64, // `u64::MAX` (this module's `u64` is the legacy module: the literal)
            crate::ports::tikv::surface::compose_bridge::snapshotted(old(cell).e.env(), ts.0 as int),
        ensures
            self.e.pred().inv(*cell),
            cell.e.view() == old(cell).e.view(), cell.e.env() == old(cell).e.env(), cell.e.cfg() == old(cell).e.cfg(),
            cell.e.toks_id() == old(cell).e.toks_id(),
            r is Ok ==> r.unwrap().mvcc_view() == old(cell).e.view() && crate::ports::tikv::surface::views::view_ok(r.unwrap().mvcc_view())
                && crate::ports::tikv::surface::views::mem_ok(r.unwrap().mvcc_view(), r.unwrap().mem_keys()) // [PL-8]
                && cell.e.log() == crate::ports::tikv::surface::store::read_log(old(cell).e.cfg(), old(cell).e.log(), old(cell).e.view(), *key, ts),
            r is Err ==> cell.e.log() == old(cell).e.log(),
            // [TCH-6] the reader's snapshot is a projection of the replay of the history (the read's segment included)
            r is Ok ==> crate::ports::tikv::surface::store::snap_of(cell.e.cfg(), cell.e.id(), cell.e.log(), r.unwrap().mvcc_view()),
            // [TIO-4] an admitted read's reply is recorded: its ticket, for the getter's hand-over (`read_get`)
            r is Ok && crate::ports::tikv::surface::store::read_admitted(old(cell).e.view(), *key, ts) ==> (tk_out.tk is Some
                && tk_out.tk->Some_0.id() == self.k().pend_id
                && tk_out.tk->Some_0.value() == (crate::ports::tikv::surface::store::Reply::Read { key: *key, ts, view: old(cell).e.view(), at: cell.e.log().len() as int })),
    {
        let tracked cred0 = create_open_invariant_credit();
        let tracked cred = create_open_invariant_credit();
        let tracked cred2 = create_open_invariant_credit(); // [CS-3] the reply's
        let ghost st0 = st_of(&cell.e);
        proof { ghost_store_facts(self.sched.inv.borrow(), cell.st_half.borrow(), cred0); }
        // the manager: `max_ts` pushed, the memory lock found checked (`check_ts_conflict`, the read entry points' check)
        let (seen, fence) = crate::ports::tikv::shims::concurrency_manager::cm_peek_key(cm, key, ts);
        let ghost seen0 = seen;
        let bypass0 = crate::ports::tikv::txn_types::TsSet::default();
        if let Some(l) = seen {
            let chk = crate::ports::tikv::txn_types::check_ts_conflict(std::borrow::Cow::Owned(crate::ports::tikv::shims::tikv_util::Either::Left(l)), key, ts, &bypass0,
                crate::ports::tikv::shims::kvproto::kvrpcpb::IsolationLevel::Si);
            if let Err(err) = chk {
                return Err(crate::ports::tikv::storage::txn::Error::from(crate::ports::tikv::storage::mvcc::Error::from(err))); // `KeyIsLocked`
            }
            proof { crate::ports::tikv::surface::store::lemma_lets_through_unbypassed(l, *key, ts, bypass0); }
        }
        proof { assert(seen0 is Some ==> crate::ports::tikv::surface::store::lets_through_unbypassed(seen0.unwrap(), *key, ts)); }
        let s = cell.e.read_snapshot(key, ts, fence);
        proof {
            // the read's segment keeps the store's invariant and the run composed; the store's half follows (the frames a
            // read keeps are the decision's and more: the read touches the recorded reads alone)
            crate::ports::tikv::surface::store::lemma_read_log_inv(st0.cfg, st0.id, st0.log, st0.view, *key, ts, bypass0);
            crate::ports::tikv::surface::compose_bridge::lemma_read_log_composed(st0.cfg, st0.id, st0.log, st0.env, st0.others, st0.sched, st0.view, *key, ts, bypass0);
            let l1 = cell.e.log();
            if crate::ports::tikv::surface::store::read_admitted(st0.view, *key, ts) {
                let label = crate::ports::tikv::surface::couple::read_label(st0.view, key.0@, ts.0 as int);
                assert(l1 == action_seg(st0.cfg, st0.log, label));
                // the read's certificate (as `lemma_read_log_inv` takes it): the local guard, then the segment's replay
                if crate::ports::tikv::surface::views::lock_at(st0.view, key.0@) is Some {
                    crate::ports::tikv::surface::store::lemma_lets_through_unbypassed(crate::ports::tikv::surface::views::lock_at(st0.view, key.0@).unwrap(), *key, ts, bypass0);
                }
                crate::ports::tikv::surface::couple::lemma_read_cert(st0.cfg, st0.id, st0.view, replay(st0.log), *key, ts, bypass0);
                crate::protocol::TiKV::ghost_log::lemma_action_seg(st0.cfg, st0.id, st0.log, label);
                assert(replay(l1) == crate::protocol::TiKV::ghost_log::local_apply(st0.cfg, replay(st0.log), label.ev, label.action));
                crate::ports::tikv::surface::segments::lemma_action_seg_extends(st0.cfg, st0.log, label); // [CS-3]
                // [DS-W9] the read's segment is the one this update adds
                crate::ports::tikv::surface::asks::lemma_label_read(label);
                crate::ports::tikv::surface::asks::lemma_segs_read_push(st0.cfg, st0.log, st0.log, label);
            } else {
                assert(l1 == st0.log);
                crate::ports::tikv::surface::segments::lemma_extends_refl(st0.log); // [CS-3]
            }
            assert(crate::ports::tikv::surface::asks::segs_read(st0.log, l1)); // [DS-W9]
            assert(replay(l1).abort_auth == replay(st0.log).abort_auth && replay(l1).commit_auth == replay(st0.log).commit_auth
                && replay(l1).decided == replay(st0.log).decided && replay(l1).fence == replay(st0.log).fence
                && replay(l1).mins == replay(st0.log).mins && replay(l1).locks == replay(st0.log).locks);
            assert forall|u: int, c2: int| #[trigger] crate::ports::tikv::surface::compose_bridge::authorized(st0.log, u, c2) implies
                crate::ports::tikv::surface::compose_bridge::authorized(l1, u, c2) by {}
            assert forall|u: int, c2: int| #[trigger] crate::ports::tikv::surface::couple::decided_at(replay(st0.log), u, c2) implies
                crate::ports::tikv::surface::couple::decided_at(replay(l1), u, c2) by {}
            ghost_store_decide(self.sched.inv.borrow(), cell.st_half.borrow_mut(), st_of(&cell.e), cred);
            // [CS-3] the read's reply leaves with its record: the `ReadKey` segment closing the history (the value the getter
            // reads off this snapshot is `read_out`'s at its view, `read_get`)
            if crate::ports::tikv::surface::store::read_admitted(st0.view, *key, ts) {
                let label = crate::ports::tikv::surface::couple::read_label(st0.view, key.0@, ts.0 as int);
                assert(l1[l1.len() - 1] == crate::protocol::TiKV::ghost_log::Entry::Close(label));
                let r = crate::ports::tikv::surface::store::Reply::Read { key: *key, ts, view: st0.view, at: l1.len() as int };
                assert(crate::ports::tikv::surface::store::reply_matched(l1, r));
                let tracked t = ghost_store_reply(self.sched.inv.borrow(), cell.st_half.borrow(), r, cred2);
                tk_out.tk = Some(t); // [TIO-4] the ticket out
            }
        }
        Ok(s)
    }

    /// The getter on a read's snapshot, off the lock: the value at the newest data version at or below `ts`, or
    /// `KeyIsLocked` when the record in CF_LOCK blocks the read (`PointGetter::get`).
    /// [TIO-4, A24] The read's send wrapper: the value (or the error) is handed to the client by
    /// the return, and the reply crosses the send record (`ghost_store_hand_over`) before it, with its reading: the
    /// admitted read's `Read` reply, whose ticket `read_snap` gave, or `None` for an error.
    pub(crate) fn read_get(snap: E::Snap, key: &crate::ports::tikv::txn_types::Key, ts: TimeStamp,
        Tracked(inv): Tracked<&super::sched_ghost::SchedInv>, Tracked(rt): Tracked<super::sched_ghost::ReplyTicket>) // [TIO-4]
        -> (r: crate::ports::tikv::storage::txn::Result<Option<crate::ports::tikv::txn_types::Value>>)
        requires crate::ports::tikv::surface::views::view_ok(snap.mvcc_view()), crate::ports::tikv::surface::codec::is_encoded(key.0@), ts.0 < 0xffff_ffff_ffff_ffffu64, // `u64::MAX` (this module's `u64` is the legacy module: the literal)
            crate::ports::tikv::surface::views::mem_ok(snap.mvcc_view(), snap.mem_keys()), // [PL-8] the snapshot's in-memory table holds pessimistic locks
            // [TIO-4] the read's ticket, from `read_snap` at this snapshot
            crate::ports::tikv::surface::store::read_admitted(snap.mvcc_view(), *key, ts) ==> rt.tk is Some,
            rt.tk is Some ==> (rt.tk->Some_0.id() == inv.constant().pend_id
                && (rt.tk->Some_0.value() matches crate::ports::tikv::surface::store::Reply::Read { key: k2, ts: t2, view: v2, .. }
                    && k2 == *key && t2 == ts && v2 == snap.mvcc_view())),
        ensures r is Ok ==> crate::ports::tikv::surface::store::read_out(snap.mvcc_view(), *key, ts, r.unwrap()), // [CS-2] IOMatch's output half
    {
        let ghost v0 = snap.mvcc_view();
        let builder = crate::ports::tikv::storage::mvcc::reader::PointGetterBuilder::new(snap, ts);
        // [port, T3] the two `?` spelled out: the error reply crosses the send record before it leaves (TIO-4)
        let mut getter = match builder.build() {
            Ok(g) => g,
            Err(e) => {
                let tracked cred = create_open_invariant_credit();
                proof { super::sched_ghost::ghost_store_hand_over(inv, crate::ports::tikv::surface::store::Out { handed: crate::ports::tikv::surface::store::Handed::Value { v: None }, rep: None }, None, cred); }
                return Err(From::from(e));
            }
        };
        let val = match getter.get(key) {
            Ok(v) => v,
            Err(e) => {
                let tracked cred = create_open_invariant_credit();
                proof { super::sched_ghost::ghost_store_hand_over(inv, crate::ports::tikv::surface::store::Out { handed: crate::ports::tikv::surface::store::Handed::Value { v: None }, rep: None }, None, cred); }
                return Err(From::from(e));
            }
        };
        proof {
            if crate::ports::tikv::surface::views::lock_at(v0, key.0@) is Some {
                crate::ports::tikv::surface::store::lemma_lets_through_unbypassed(crate::ports::tikv::surface::views::lock_at(v0, key.0@).unwrap(), *key, ts, getter.bypass_locks);
            }
            assert(crate::ports::tikv::surface::store::read_admitted(v0, *key, ts));
        }
        let tracked cred = create_open_invariant_credit();
        proof {
            let tracked super::sched_ghost::ReplyTicket { tk } = rt;
            assert(crate::ports::tikv::surface::store::read_out(v0, *key, ts, val));
            let x = crate::ports::tikv::surface::store::Out { handed: crate::ports::tikv::surface::store::Handed::Value { v: Some(val) }, rep: Some(tk->Some_0.value()) }; // [TIO-4c]
            super::sched_ghost::ghost_store_hand_over(inv, x, tk, cred); // [TIO-4] the read's reply crossed
        }
        Ok(val)
    }

    // -----------------------------------------------------------------------------------------------
    // The host's steps
    // -----------------------------------------------------------------------------------------------

    /// A request arrives at the scheduler with its arrival token: scheduled (its latches acquired and the task
    /// pooled, or the command parked).
    pub(crate) fn arrive(&self, c: Command, cb: StorageCallback, Tracked(arr): Tracked<GhostIPointsTo<nat, Command>>)
        requires self.wf(), arr.id() == self.k().arr_id, arr.value() == c,
    {
        let (cid, Tracked(itok)) = self.sched.gen_id();
        let task = Task::force_create(cid, c);
        self.sched.schedule_command(task, SchedulerTaskCallback::NormalRequestCallback(cb), None, Tracked(itok), Tracked(arr));
    }

    /// The next ready task is run by this thread: the deadline check, the snapshot (under the engine's read lock,
    /// with the store's agreement), the ownership; the command is in flight from then on, in this thread's hands
    /// (or finished with `DeadlineExceeded`).
    pub(crate) fn run_next(&self) -> (r: Option<(InFlight, E::Snap, Tracked<CmdTok>)>)
        requires self.wf(),
        ensures r is Some ==> exec_ok(self.k(), r.unwrap().0, r.unwrap().1.mvcc_view(), r.unwrap().2@) && cmd_view_ok(r.unwrap().0.cmd, r.unwrap().1.mvcc_view()),
    {
        let r = self.sched.next_ready();
        match r {
            None => None,
            Some(pair) => {
                // [port, T2-4c, T9-syntax] `Tracked(..)` patterns are not allowed in match arms: bound, then destructured
                let (task, tok_pair) = pair;
                let Tracked(tok0) = tok_pair;
                let cid = task.cid();
                let ghost tg = task;
                let r2 = self.sched.check_task_deadline_exceeded(&task, None, Tracked(tok0));
                if r2.is_none() { return None; }
                let Tracked(tok_in) = r2.unwrap();
                let tracked mut tok = tok_in;
                let tag = task.cmd().tag();
                let tracker = task.tracker_token();
                let metadata = TaskMetadata::from_ctx(task.cmd().resource_control_ctx());
                let cmd = task.into_cmd();
                // the snapshot and the ownership under the engine's read lock: the tokens read the snapshot's slices
                let rh = self.e.acquire_read();
                let cell = rh.borrow();
                let snap = cell.e.snapshot();
                let ghost v = cell.e.view();
                let (owned, Ghost(lock)) = self.sched.try_own_agree(cid, Tracked(&mut tok), &cell.e, Tracked(cell.st_half.borrow()));
                let ghost cfg = cell.e.cfg();
                let ghost si = cell.e.id(); // [MS-2]
                let ghost h = cell.e.log();
                let ghost env0 = cell.e.env();
                let ghost oth = cell.e.others();
                let ghost sch0 = cell.e.sched();
                rh.release_read();
                if !owned {
                    // [port, T2-3c] upstream `process_write`: the deadline event owned the context first
                    self.sched.finish_with_err(cid, StorageError::from(StorageErrorInner::DeadlineExceeded), None, Tracked(tok));
                    return None;
                }
                // [T9-premise] the check's byte bound at its snapshot (host-contract.md §3: the request fits the byte
                // counter at the view it snapshots; the sequential host's `run_next` precondition, which no caller
                // can state of the shared view); [PL-9] narrowed: a ticketed commit's overlap freedom is proved
                proof {
                    assume(crate::ports::tikv::surface::ready::view_premise(env0, cmd, v));
                    crate::ports::tikv::surface::ready::lemma_view_ok_of_premise(cfg, si, h, v, env0, oth, sch0, cmd);
                }
                // [T2-4f] the gate at the snapshot, from the store's facts at it (the decision core will run off the lock)
                proof {
                    let toks0 = tok.value()->Taken_2.unwrap();
                    assert(lock.owned() =~= lock.hashes());
                    assert forall|j: int| 0 <= j < cmd_keys(cmd).len() implies
                        key_same(v, v, (#[trigger] cmd_keys(cmd)[j]).0@) && toks0.dom().contains(key_hash(cmd_keys(cmd)[j].0@)) by {
                        let hh = key_hash(cmd_keys(cmd)[j].0@);
                        assert(lock.hashes().contains(hh));
                    }
                    assert(keys_carried(cmd, v, v, toks0.dom()));
                    lemma_cmd_gate(cfg, si, h, v, env0, oth, sch0, cmd, v, toks0.dom());
                }
                Some((InFlight { cid, tracker, tag, metadata, cmd, v: Ghost(v) }, snap, Tracked(tok)))
            }
        }
    }

    /// The command in this thread's hands takes effect: under the engine's write lock, its certificate at its
    /// snapshot carried to the current view by its tokens (`agree_c`, `lemma_slice_frame`), the segments folded into
    /// the history (`run_effect`), the write under its latches (`effect_c`); then the finish with its wake-ups
    /// (`on_write_finished`). Or, the certificate failing, the error reply and the release (`finish_with_err`).
    #[verifier::rlimit(60)]
    pub(crate) fn effect(&self, f: InFlight, snap: E::Snap, Tracked(tok): Tracked<CmdTok>, ctx: WriteContext<'_, L>)
        requires self.wf(), exec_ok(self.k(), f, snap.mvcc_view(), tok), ctx.facts().extra_op == ExtraOp::Noop, // [T2-4g]
    {
        let InFlight { cid, tracker, tag, metadata, cmd, v: Ghost(v0) } = f;
        let ghost cmdg = cmd;
        // [CS-3] a commit's status reply: its transaction, when the request names keys (the reply is sent at the write)
        let obs: Option<u64> = match &cmd {
            Command::Commit(c) => if c.keys.len() > 0 { Some(c.lock_ts.into_inner()) } else { None },
            // [DS-W6] a status check: the status segment after it is what tells a rollback (`Aborted`)
            Command::CheckTxnStatus(c) => Some(c.lock_ts.into_inner()),
            _ => None,
        };
        let tracked mut tok = tok;
        let ghost toks0 = tok.value()->Taken_2.unwrap();
        let ghost toks_dom = toks0.dom();
        // [PL-7] upstream's `let pipelined = task.cmd().can_be_pipelined() && self.inner.pipelined_pessimistic_lock.load(..)`
        let pipelined = self.sched.pipelined_for(&cmd);
        // [T2-4f] the decision core on the snapshot, off the engine's lock (as TiKV's `process_write`): its certificate at the snapshot's view
        let rc = run_effect_exec::<E::Snap, L>(cmd, snap, ctx);
        match rc {
            Err(err) => {
                self.sched.finish_with_err(cid, StorageError::from(err), None, Tracked(tok)); // [port, T2-3c, T3] the conversion at the caller
            }
            Ok(wr) => {
                let ghost wrg = wr;
                // the write under the engine's lock: the certificate re-based onto the then-current history (the held keys
                // look as at the snapshot — the latches), then `write_held` with the context's tokens
                let (cell, wh) = self.e.acquire_write();
                let ECell { e: mut e, st_half: Tracked(mut st_half) } = cell;
                let ghost cfg = e.cfg();
                let ghost si = e.id(); // [MS-2]
                let ghost h = e.log();
                let ghost vn = e.view();
                let ghost env0 = e.env();
                let ghost oth = e.others();
                let ghost sch0 = e.sched();
                let Ghost(lock) = self.sched.agree_c(&e, cid, Tracked(&tok), Tracked(&st_half));
                let ghost mut log1: Seq<Entry> = h;
                let ghost mut sch1: Seq<int> = sch0;
                proof {
                    // the lock is full: its tokens are those of all its hashes, which cover the keys
                    assert(lock.owned() =~= lock.hashes());
                    assert forall|j: int| 0 <= j < cmd_keys(cmdg).len() implies
                        key_same(v0, vn, (#[trigger] cmd_keys(cmdg)[j]).0@) && toks_dom.contains(key_hash(cmd_keys(cmdg)[j].0@)) by {
                        let kb = cmd_keys(cmdg)[j].0@;
                        let hh = key_hash(kb);
                        assert(lock.hashes().contains(hh));
                        assert(toks_dom.contains(hh));
                        assert(slice_of(v0, hh) == toks0[hh]);
                        assert(slice_of(vn, hh) == toks0[hh]);
                        lemma_slice_frame(v0, vn, kb);
                    }
                    assert(keys_carried(cmdg, v0, vn, toks_dom));
                    crate::ports::tikv::surface::effects::lemma_classic_of_gate(cmdg, v0); // [T3b-2] the classic premise from the gate
                    assert(cmd_overlap_free(cmdg, v0)); // [T3b-5] from `exec_ok`
                    // [T3b-6c-2] an async prewrite's premises: the store's fence for its key guards (`fenced`, off the engine
                    // under its lock: the guards are held until the write lands), the fallback's record (the premise)
                    assert forall|g: int, r: crate::protocol::TiKV::model::Read| 0 <= g < wrg.lock_guards@.len() && (#[trigger] wrg.lock_guards@[g]).published@ is Some
                        && crate::ports::tikv::surface::couple::is_data_lock(wrg.lock_guards@[g].published@.unwrap())
                        && #[trigger] replay(h).reads.contains(r) && r.key == kid(wrg.lock_guards@[g].key@)
                        implies r.ts < crate::ports::tikv::shims::concurrency_manager::lock_min(wrg.lock_guards@[g].published@.unwrap()) by {
                        let gg = wrg.lock_guards@[g];
                        e.fenced(&gg);
                    }
                    assert(crate::ports::tikv::surface::effects::guards_fenced(h, wrg.lock_guards@));
                    if cmdg is Prewrite {
                        crate::ports::tikv::surface::effects::lemma_fallback_wrote(cmdg->Prewrite_0.spec_prewriter(arbitrary()), v0, wrg);
                        crate::ports::tikv::surface::effects::lemma_1pc_fallback_wrote(cmdg->Prewrite_0.spec_prewriter(arbitrary()), v0, wrg); // [1PC-4c]
                    }
                    if cmdg is PrewritePessimistic { // [T4d-4b] the premises ([fix T-4] P-3 gone: the step's minimum is above the lock's)
                        crate::ports::tikv::surface::pess_async::lemma_pess_fallback_wrote(cmdg->PrewritePessimistic_0, v0, wrg);
                        crate::ports::tikv::surface::pess_async::premise_pess_async_rb(cmdg->PrewritePessimistic_0, v0, wrg);
                        crate::ports::tikv::surface::onepc_pess_host::lemma_pess_1pc_fallback_wrote(cmdg->PrewritePessimistic_0, v0, wrg); // [T4d-5e]
                        crate::ports::tikv::surface::onepc_pess_host::premise_pess_1pc_rb(cmdg->PrewritePessimistic_0, v0, wrg);
                        crate::ports::tikv::surface::onepc_pess_host::premise_pess_1pc_fresh(cmdg->PrewritePessimistic_0, v0, wrg);
                    }
                    assert(crate::ports::tikv::surface::onepc::onepc_prims_ok(cfg, replay(h))); // [1PC-4c] the store's invariant
                    // [PL-3] an acquire's readiness is its stable part (P-1 withdrawn at PL-2)
                    if cmdg is AcquirePessimisticLock || cmdg is AcquirePessimisticLockResumed { // [PL-6c] the resumed acquire's too
                        crate::ports::tikv::surface::compose_bridge::lemma_run_wf(cfg, si, h, env0, oth, sch0);
                        crate::ports::tikv::surface::ready::lemma_ready_of_stable(cfg, si, h, env0, oth, v0, cmdg);
                    }
                    crate::ports::tikv::surface::ready::premise_not_given_up(cmdg, replay(h)); // [PL-2] the client contract at the effect
                    let p = lemma_effect_certify(cfg, si, h, vn, env0, oth, sch0, toks_dom, cmdg, v0, wrg);
                    log1 = p.0;
                    sch1 = p.1;
                    assert(effect_ok(cfg, si, h, vn, env0, oth, sch0, toks_dom, cmdg, wrg, log1, sch1));
                }
                let WriteResult { to_be_write: batch, pr, lock_guards, new_acquired_locks, known_txn_status, ctx: wctx, response_policy, .. } = wr;
                // [PL-8] upstream's `handle_non_persistent_write_result`: an acquire's locks go into the peer's in-memory
                // table when it takes them (`try_write_in_memory_pessimistic_locks`), with no proposal; otherwise Raft
                // [TIO-6] the ticket of the request this command was handed, taken while the command is live (for the status
                // segment's update, after the effect)
                let tracked cred_s = create_open_invariant_credit();
                let tracked srv_t;
                proof { srv_t = ghost_store_served(self.sched.inv.borrow(), &tok, cred_s); }
                let in_mem = self.sched.in_memory_for(tag)
                    && self.sched.effect_mem_c(&mut e, cid, Tracked(&mut tok), Tracked(&mut st_half), &batch, Ghost(log1), Ghost(sch1));
                // [PL-7] the proposal may be refused (upstream's `async_write` finishing with an error): nothing written
                let refused = if in_mem { None } else { e.proposal_refused() };
                let proposed_first = match &refused { None => true, Some(r) => r.1 };
                let ghost refused_g = refused; // [TCH-3]
                let ghost mut rep_g: Option<crate::ports::tikv::surface::store::Reply> = None; // [SR] the reply recorded for this step, if any
                let tracked mut tk: Option<GhostIPointsTo<nat, crate::ports::tikv::surface::store::Reply>> = None; // [TIO-4] its ticket
                let result: crate::ports::tikv::storage::kv::Result<()> = match refused {
                    None => {
                if !in_mem {
                    let _receipt = self.sched.effect_c(&mut e, cid, Tracked(&mut tok), Tracked(&mut st_half), batch, Ghost(log1), Ghost(sch1));
                }
                // [CS-3] the commit's status reply, under the engine's lock with the write: at the transaction's primary's
                // store the `ObserveStatus` record joins the history, and the reply (the transaction committed at the
                // request's timestamp: `lemma_commit_reply`) joins the replies sent, matched (IOMatch's output half)
                if let Some(tu) = obs {
                    let tracked cred_o = create_open_invariant_credit();
                    let tracked cred_r = create_open_invariant_credit();
                    let ghost t = tu as int;
                    let ghost v1 = e.view();
                    proof {
                        match cmdg {
                            Command::Commit(cg) => {
                                assert(crate::ports::tikv::surface::ready::commit_static(cfg, si, cg));
                                assert(crate::ports::tikv::surface::drivers::commit_evidence(cfg, si, h, env0, oth, cg));
                            },
                            Command::CheckTxnStatus(cg) => { assert(crate::ports::tikv::surface::drivers::check_ready_log(cfg, si, h, env0, cg)); }, // [DS-W6]
                            _ => {},
                        }
                    }
                    e.observe(Ghost(t));
                    proof {
                        if crate::protocol::TiKV::ghost_log::primary_home(cfg, t) == si {
                            match cmdg {
                                Command::Commit(cg) => {
                                    crate::ports::tikv::surface::replies::lemma_commit_reply(cfg, si, h, vn, env0, oth, sch0, toks_dom, cg, v0, wrg, log1, sch1);
                                    crate::ports::tikv::surface::replies::lemma_commit_observe(cfg, si, log1, env0, oth, sch1, v1, t, cg.commit_ts.0 as int);
                                    // [TIO-6] the status segment claims the transaction begun, a fact the commit carries
                                    assert(t == cg.lock_ts.0 as int);
                                    crate::ports::tikv::surface::run_model::lemma_segs_claim_refl(cfg, log1, cmdg);
                                    crate::ports::tikv::surface::run_model::lemma_observe_label_of_cmd(cfg, cg);
                                    crate::ports::tikv::surface::run_model::lemma_segs_claim_push(cfg, log1, log1, crate::ports::tikv::surface::compose_bridge::observe_label(t), cmdg);
                                },
                                Command::CheckTxnStatus(cg) => {
                                    // [DS-W6] the status segment of the checked transaction (a rollback's `Aborted` is told by it)
                                    crate::ports::tikv::surface::replies::lemma_status_observe(cfg, si, log1, env0, oth, sch1, v1, t);
                                    assert(t == cg.lock_ts.0 as int);
                                    assert(!crate::ports::tikv::surface::run_model::slice_eff(env0, cmdg));
                                },
                                _ => {},
                            }
                            // [DS-W3] and it answers the status request, one the command asks for
                            crate::ports::tikv::surface::asks::lemma_cmd_covers(cfg, cmdg);
                            crate::ports::tikv::surface::asks::lemma_labels_asked();
                            crate::ports::tikv::surface::asks::lemma_segs_ask_refl(cfg, log1, cmdg);
                            crate::ports::tikv::surface::asks::lemma_segs_ask_push(cfg, log1, log1, crate::ports::tikv::surface::compose_bridge::observe_label(t), cmdg);
                            ghost_store_decide_for(self.sched.inv.borrow(), &mut st_half, st_of(&e), &srv_t, cred_o);
                            if let Command::Commit(cg) = cmdg {
                                let r = crate::ports::tikv::surface::store::Reply::Status { txn: t, cts: cg.commit_ts.0 as int, at: e.log().len() as int };
                                let tracked t = ghost_store_reply(self.sched.inv.borrow(), &st_half, r, cred_r);
                                tk = Some(t); // [TIO-4] the reply's ticket, for the hand-over
                                rep_g = Some(r); // [SR]
                            }
                        }
                    }
                }
                // [DS-W5] a command that recorded no status reply: what its segments told, recorded for the hand-over
                // (a prewrite's acknowledgements, a fence)
                let tracked cred_t = create_open_invariant_credit();
                proof {
                    if rep_g is None {
                        let r = crate::ports::tikv::surface::store::Reply::Told { reps: crate::ports::tikv::surface::store::told_since(h, e.log()), at: e.log().len() as int };
                        crate::ports::tikv::surface::store::lemma_told_since_matched(h, e.log());
                        let tracked t = ghost_store_reply(self.sched.inv.borrow(), &st_half, r, cred_t);
                        tk = Some(t);
                        rep_g = Some(r);
                    }
                }
                Ok(())
                    },
                    Some((err, _)) => {
                        self.sched.refused_c(&e, cid, Tracked(&mut tok), Tracked(&mut st_half), Ghost(refused_g.unwrap().0), Ghost(refused_g.unwrap().1));
                        Err(err)
                    },
                };
                wh.release_write(ECell { e, st_half: Tracked(st_half) });
                // [PL-7] upstream's `handle_async_write`: a pipelined command's `OnProposed` policy subscribes the proposal,
                // whose event replies at once (`early_response`); the context and the latches go at the write's finish
                // (`on_write_finished`, with no result left). [port, PL-7, T3] the event loop as the write's two stages
                // in order (the proposal's reply after the write, under the latches: the engine's write is one step)
                let mut final_pr = Some(pr);
                let proposed = match response_policy { ResponsePolicy::OnProposed => pipelined && proposed_first, _ => false };
                if proposed {
                    let cb = self.sched.take_task_cb(cid, Tracked(&mut tok));
                    let tracked mut tk_e: Option<GhostIPointsTo<nat, crate::ports::tikv::surface::store::Reply>> = None;
                    proof { vstd::modes::tracked_swap(&mut tk, &mut tk_e); } // [TIO-4] the ticket goes with the early reply
                    TxnScheduler::<E, L>::early_response_c(cid, cb.unwrap(), final_pr.take().unwrap(), tag, CommandStageKind::pipelined_write, Ghost(rep_g),
                        Tracked(self.sched.inv.borrow()), Tracked(tk_e));
                }
                let details = SchedulerDetails::new(tracker);
                self.sched.on_write_finished(cid, final_pr, result, lock_guards, pipelined, false, new_acquired_locks, known_txn_status,
                    tag, wctx.request_source.as_str(), metadata, &details, Tracked(tok), Ghost(rep_g), Tracked(tk));
            }
        }
    }

    /// The deadline event of a command fires: its callback is taken and answered (if not owned already).
    pub(crate) fn deadline(&self, cid: u64)
        requires self.wf(),
    {
        self.sched.host_deadline_exceeded(cid);
    }

    // -----------------------------------------------------------------------------------------------
    // [T2-4c (3)] Worker threads
    // -----------------------------------------------------------------------------------------------

    /// One round of a worker: the next ready task run to its effect, if there is one (the write context from the
    /// scheduler's lock manager, concurrency manager and status cache; the statistics the worker's own).
    pub(crate) fn work_once(&self, stats: &mut Statistics) -> (r: bool)
        requires self.wf(),
    {
        // [fix 2026-11-03] a deferred error finish first (upstream: the spawned finish task, run by a pool thread)
        let deferred = self.sched.next_finish();
        if deferred.is_some() {
            let (cid, _request_source, _pri, err, tok) = deferred.unwrap();
            self.sched.finish_with_err(cid, err, None, tok);
            return true;
        }
        match self.run_next() {
            None => false,
            Some(triple) => {
                let (f, snap, tok) = triple;
                let ctx = WriteContext {
                    lock_mgr: &self.sched.lock_mgr,
                    concurrency_manager: self.sched.concurrency_manager.clone(),
                    extra_op: ExtraOp::Noop,
                    statistics: stats,
                    async_apply_prewrite: false,
                    raw_ext: None,
                    txn_status_cache: self.sched.txn_status_cache.clone(),
                };
                self.effect(f, snap, tok, ctx);
                true
            }
        }
    }

    /// A worker's loop: `n` rounds.
    fn worker(&self, n: usize)
        requires self.wf(),
    {
        let mut stats = Statistics::default();
        let mut i: usize = 0;
        while i < n
            invariant self.wf(), i <= n,
            decreases n - i,
        {
            self.work_once(&mut stats);
            i += 1;
        }
    }
}

/// A worker thread over a shared host (`vstd::thread::spawn`): the closure's precondition is the host's
/// well-formedness, which every thread sharing the `Arc` has; the steps' contracts are the theorem over any
/// interleaving (the invariant is the atomic invariant's, held at every instant).
pub(crate) fn spawn_worker<E: Engine + Sync, L: LockManager>(host: Arc<CHost<E, L>>, n: usize) -> (h: vstd::thread::JoinHandle<()>)
    requires (*host).wf(),
{
    vstd::thread::spawn(move ||
        requires (*host).wf(),
    {
        host.worker(n);
    })
}

} // verus!

// [PL-8] carried: upstream's lock mode, the concurrent scheduler's (upstream reads `self.inner.<field>`: here `self.<field>`,
// the port's `CTxnSchedulerInner` carrying the fields itself)
#[derive(Debug, PartialEq)]
enum PessimisticLockMode {
    // Return success only if the pessimistic lock is persisted.
    Sync,
    // Return success after the pessimistic lock is proposed successfully.
    Pipelined,
    // Try to store pessimistic locks only in the memory.
    InMemory,
}

impl<L: LockManager> CTxnSchedulerInner<L> {
    fn pessimistic_lock_mode(&self) -> PessimisticLockMode {
        let pipelined = self
            .pipelined_pessimistic_lock
            .load(Ordering::Relaxed);
        let in_memory = self
            .in_memory_pessimistic_lock
            .load(Ordering::Relaxed)
            && self
                .feature_gate
                .can_enable(IN_MEMORY_PESSIMISTIC_LOCK);
        if pipelined && in_memory {
            PessimisticLockMode::InMemory
        } else if pipelined {
            PessimisticLockMode::Pipelined
        } else {
            PessimisticLockMode::Sync
        }
    }
}

// ---------------------------------------------------------------------------------------------------
// [TIO-5c] The sequential host's runs, as the run model reads them (docs/ghost-log/tikv/coupling.md §4.43): what one
// call of `Host` guarantees (`host_call`, in the ensures of each of its four steps), and that a run of such calls, from a
// fresh store, handed only the first slice's requests, records what the run model asks of a store
// (`run_model::run_shape`, `rx_seg`, `tx_ok`: `theorem_host_run`). Here, not in a module of its own: a function naming
// `Host` outside this file panics Verus (vir/context.rs:233).
// ---------------------------------------------------------------------------------------------------
use crate::ports::tikv::surface::run_model as rm;
use crate::protocol::ghost_log_exec as gx;
use crate::protocol::ghost_log_compose as gcmp;
use crate::protocol::ghost_log_core as gcore;
use crate::protocol::TiKV::run as trun;
use crate::protocol::TiKV::ghost_log as tgl;

verus! {


// ---------------------------------------------------------------------------------------------------
// One call
// ---------------------------------------------------------------------------------------------------

/// [TIO-5c] What one call of the sequential host guarantees, as the run model reads it: the invariant at both ends;
/// the configuration, the store's index and the environment's log as they were; the history, the receive record and
/// the send record only grown; and the segments the call added, if any, serve a request already handed in, a
/// TSO-ticketed one, claiming only the facts it carries when it is one of the first slice's effects.
pub(crate) closed spec fn host_call<E: Engine, L: LockManager>(h0: Host<E, L>, h1: Host<E, L>) -> bool {
    &&& h0.host_inv() && h1.host_inv()
    &&& h1.e.cfg() == h0.e.cfg() && h1.e.id() == h0.e.id() && h1.e.env() == h0.e.env()
    &&& extends(h0.e.log(), h1.e.log())
    &&& h0.ins@@.is_prefix_of(h1.ins@@)
    &&& h0.outs@@.is_prefix_of(h1.outs@@)
    // [§8.6] IOMatch at the step, the send half against the history, in the library's words: every reply the send record
    // gained is recorded in the history after the step (one the spec observes is matched there; `out_rec`)
    &&& crate::protocol::ghost_log_io::sent_among(h0.outs@@, h1.outs@@, crate::ports::tikv::surface::store::out_rec(h1.e.log()))
    // [§8.6] the receive half against the history, in the library's words: every segment the history gained reads a
    // request of the receive record (handed in by an earlier step: `recvd_within`, `seg_reads`). More, below: the
    // segments of one step all serve one request, handed in before the step
    &&& crate::protocol::ghost_log_io::recvd_within(h0.ins@@, h1.ins@@, h0.e.log().len() as int, h1.e.log(), rm::seg_reads(h0.e.cfg(), h0.e.env()))
    &&& (h1.e.log() == h0.e.log() || exists|cmd: Command| #[trigger] h0.ins@@.contains(cmd) && cmd_ticketed(h0.e.env(), cmd)
            && (rm::slice_eff(h0.e.env(), cmd) ==> rm::segs_claim(h0.e.cfg(), h0.e.log(), h1.e.log(), cmd))
            && crate::ports::tikv::surface::asks::segs_ask(h0.e.cfg(), h0.e.log(), h1.e.log(), cmd)) // [DS-W3] per request, every command
    // [TCH] IOMatch of the storage channel: the engine's applied view moved by exactly the batches the write record
    // gained (one at most), and stands otherwise
    &&& crate::ports::tikv::surface::store::wrote(h0.writes@@, h1.writes@@, h0.e.view(), h1.e.view())
    // [TCH-5] the status cache learns only at a call whose batch crossed to the engine
    &&& crate::ports::tikv::surface::store::cache_learns(h0.cached@@, h1.cached@@, h0.writes@@, h1.writes@@)
}

pub(crate) proof fn lemma_prefix_refl<A>(a: Seq<A>)
    ensures a.is_prefix_of(a),
{
    assert(a =~= a.subrange(0, a.len() as int));
}

pub(crate) proof fn lemma_prefix_trans<A>(a: Seq<A>, b: Seq<A>, c: Seq<A>)
    requires a.is_prefix_of(b), b.is_prefix_of(c),
    ensures a.is_prefix_of(c),
{
    assert forall|u: int| 0 <= u < a.len() implies #[trigger] c.subrange(0, a.len() as int)[u] == a[u] by {
        assert(a[u] == b.subrange(0, a.len() as int)[u]);
        assert(b[u] == c.subrange(0, b.len() as int)[u]);
    }
    assert(a =~= c.subrange(0, a.len() as int));
}

/// [TIO-5c] Replies handed out grow the send record.
pub(crate) proof fn lemma_replied_prefix(o0: Seq<crate::ports::tikv::surface::store::Out>, o1: Seq<crate::ports::tikv::surface::store::Out>,
    rep: Option<crate::ports::tikv::surface::store::Reply>)
    requires crate::ports::tikv::surface::store::replied(o0, o1, rep),
    ensures o0.is_prefix_of(o1),
{
    crate::protocol::ghost_log_io::lemma_crossed_grows(o0, o1, o1.subrange(o0.len() as int, o1.len() as int));
}

/// [TIO-5c] A call that leaves the store and the receive record alone, handing out replies: the run of the next task,
/// the deadline event.
proof fn lemma_call_quiet<E: Engine, L: LockManager>(h0: Host<E, L>, h1: Host<E, L>, rep: Option<crate::ports::tikv::surface::store::Reply>)
    requires
        h0.host_inv(), h1.host_inv(), h1.e == h0.e, h1.ins@@ == h0.ins@@,
        h1.writes@@ == h0.writes@@, // [TCH] nothing written
        h1.cached@@ == h0.cached@@, // [TCH-5]
        crate::ports::tikv::surface::store::replied(h0.outs@@, h1.outs@@, rep),
    ensures host_call(h0, h1),
{
    lemma_prefix_refl(h0.cached@@);
    lemma_extends_refl(h0.e.log());
    lemma_prefix_refl(h0.ins@@);
    lemma_replied_prefix(h0.outs@@, h1.outs@@, rep);
    crate::ports::tikv::surface::store::lemma_sent_among_io_out(h1.e.log(), h0.outs@@, h1.outs@@); // [§8.6]
    crate::protocol::ghost_log_io::lemma_recvd_within_none(h0.ins@@, h1.ins@@, h1.e.log(), rm::seg_reads(h0.e.cfg(), h0.e.env())); // [§8.6] no segment added
}

/// [TIO-5c] The arrival: the request crosses the receive record, the store as it was.
proof fn lemma_call_arrive<E: Engine, L: LockManager>(h0: Host<E, L>, h1: Host<E, L>, c: Command)
    requires
        h0.host_inv(), h1.host_inv(), h1.e == h0.e,
        h1.writes@@ == h0.writes@@, // [TCH] nothing written
        h1.cached@@ == h0.cached@@, // [TCH-5]
        crate::protocol::ghost_log_io::recvd_gains(h0.ins@@, h1.ins@@, seq![c]),
        crate::protocol::ghost_log_io::sent_same(h0.outs@@, h1.outs@@),
    ensures host_call(h0, h1),
{
    lemma_prefix_refl(h0.cached@@);
    lemma_extends_refl(h0.e.log());
    crate::protocol::ghost_log_io::lemma_crossed_grows(h0.ins@@, h1.ins@@, seq![c]);
    lemma_prefix_refl(h0.outs@@);
    crate::ports::tikv::surface::store::lemma_sent_among_io_out(h1.e.log(), h0.outs@@, h1.outs@@); // [§8.6]
    crate::protocol::ghost_log_io::lemma_recvd_within_none(h0.ins@@, h1.ins@@, h1.e.log(), rm::seg_reads(h0.e.cfg(), h0.e.env())); // [§8.6] no segment added
}

/// [TIO-5c] The effect of the command in flight at `idx`: the segments it added serve that command, which was handed in
/// (it is live: `rx_ok`) and is TSO-ticketed (`host_inv`).
proof fn lemma_call_effect<E: Engine, L: LockManager>(h0: Host<E, L>, h1: Host<E, L>, idx: int, rep: Option<crate::ports::tikv::surface::store::Reply>)
    requires
        h0.host_inv(), h1.host_inv(), 0 <= idx < h0.inflight.entries@.len(),
        h1.e.cfg() == h0.e.cfg(), h1.e.id() == h0.e.id(), h1.e.env() == h0.e.env(),
        extends(h0.e.log(), h1.e.log()),
        h1.ins@@ == h0.ins@@,
        crate::ports::tikv::surface::store::wrote(h0.writes@@, h1.writes@@, h0.e.view(), h1.e.view()), // [TCH]
        crate::ports::tikv::surface::store::cache_learns(h0.cached@@, h1.cached@@, h0.writes@@, h1.writes@@), // [TCH-5]
        crate::ports::tikv::surface::store::replied(h0.outs@@, h1.outs@@, rep),
        rm::slice_eff(h0.e.env(), h0.inflight.entries@[idx].cmd) ==>
            rm::segs_claim(h0.e.cfg(), h0.e.log(), h1.e.log(), h0.inflight.entries@[idx].cmd),
        crate::ports::tikv::surface::asks::segs_ask(h0.e.cfg(), h0.e.log(), h1.e.log(), h0.inflight.entries@[idx].cmd), // [DS-W3]
    ensures host_call(h0, h1),
{
    lemma_prefix_refl(h0.ins@@);
    lemma_replied_prefix(h0.outs@@, h1.outs@@, rep);
    crate::ports::tikv::surface::store::lemma_sent_among_io_out(h1.e.log(), h0.outs@@, h1.outs@@); // [§8.6]
    let f = h0.inflight.entries@[idx];
    let cmd = f.cmd;
    assert(h0.executing(f.cid));
    assert(h0.inflight_idx(f.cid) == idx) by {
        let i2 = h0.inflight_idx(f.cid);
        if i2 != idx { assert(h0.inflight.entries@[i2].cid != h0.inflight.entries@[idx].cid); }
    }
    assert(h0.live(f.cid) == Some(cmd));
    assert(h0.ins@@.contains(cmd));
    assert(cmd_ticketed(h0.e.env(), cmd));
    rm::lemma_segs_read(h0.e.cfg(), h0.e.env(), h0.e.log(), h1.e.log(), h0.ins@@, h1.ins@@, cmd); // [§8.6]
}

/// [TIO-5c] A status reply the host handed out is matched in its history (IOMatch's output half) and names a
/// transaction whose primary is this store: the reply's `ObserveStatus` segment is certified, and its local guard says so.
proof fn lemma_status_home<E: Engine, L: LockManager>(h: Host<E, L>, w: int)
    requires h.host_inv(), 0 <= w < h.outs@@.len(), rm::is_status(h.outs@@[w]),
    ensures
        crate::ports::tikv::surface::store::reply_matched(h.e.log(), h.outs@@[w].rep->Some_0),
        tgl::primary_home(h.e.cfg(), h.outs@@[w].rep->Some_0->Status_txn) == h.e.id(),
{
    let log = h.e.log();
    let cfg = h.e.cfg();
    let i = h.e.id();
    let rep = h.outs@@[w].rep->Some_0;
    assert(crate::ports::tikv::surface::store::io_out(log, h.outs@@));
    assert(crate::ports::tikv::surface::store::reply_matched(log, rep));
    let t = rep->Status_txn;
    let at = rep->Status_at;
    assert(log[at - 1] == crate::protocol::ghost_log_core::Entry::Close(crate::ports::tikv::surface::compose_bridge::observe_label(t)));
    let k = rm::lemma_close_is_seg_hi(log, at - 1);
    assert(run_ok(&h.e));
    assert(crate::ports::tikv::surface::store::log_refines(cfg, i, log));
    gcmp::lemma_seg_facts::<tgl::TikvP>(tgl::proj_init(), log, (cfg, i), k);
    assert(gcmp::seg_label::<tgl::TikvP>(log, k) == crate::ports::tikv::surface::compose_bridge::observe_label(t));
}

// ---------------------------------------------------------------------------------------------------
// A run of calls
// ---------------------------------------------------------------------------------------------------

/// [TIO-5c] The host's run as the run model reads it: the history at each call boundary, what it handed out (its replies,
/// with what crossed) and what it was handed (its requests), and the calls' real times.
spec fn host_trun<E: Engine, L: LockManager>(hs: Seq<Host<E, L>>, ts: Seq<int>, te: Seq<int>) -> rm::TRun {
    gx::NodeRun {
        logs: Seq::new(hs.len(), |c: int| hs[c].e.log()),
        sent: Seq::new(hs.len(), |c: int| Seq::new(hs[c].outs@@.len(), |w: int| rm::TWire::Rep(hs[c].outs@@[w]))),
        recvd: Seq::new(hs.len(), |c: int| Seq::new(hs[c].ins@@.len(), |u: int| rm::TWire::Req(hs[c].ins@@[u]))),
        ts: ts,
        te: te,
    }
}

/// [TIO-5c] Call `c` of the run.
spec fn host_step<E: Engine, L: LockManager>(hs: Seq<Host<E, L>>, c: int) -> bool {
    host_call(hs[c], hs[c + 1])
}

/// [TIO-5c] A run of the host: the states at the call boundaries, every call one of its steps (`host_call`).
spec fn host_run<E: Engine, L: LockManager>(hs: Seq<Host<E, L>>) -> bool {
    &&& hs.len() >= 2
    &&& forall|c: int| 0 <= c < hs.len() - 1 ==> #[trigger] host_step(hs, c)
}

/// [TIO-5c] A fresh store: no history, nothing handed in yet.
spec fn host_fresh<E: Engine, L: LockManager>(h: Host<E, L>) -> bool {
    h.e.log().len() == 0 && h.ins@@.len() == 0
}

/// [TIO-5c] The first slice's requests (the run premise, the client's): every request handed in is a classic commit or
/// prewrite (`slice_eff`; a commit is TSO-ticketed by the host contract already).
spec fn slice_reqs<E: Engine, L: LockManager>(h: Host<E, L>) -> bool {
    forall|u: int| 0 <= u < h.ins@@.len() ==> rm::slice_eff(h.e.env(), #[trigger] h.ins@@[u])
}

/// [TIO-5c] Along a run: the invariant, the configuration, the index and the environment kept, the history and both
/// records grown.
proof fn lemma_host_mono<E: Engine, L: LockManager>(hs: Seq<Host<E, L>>, c1: int, c2: int)
    requires host_run(hs), 0 <= c1 <= c2 < hs.len(),
    ensures
        hs[c2].host_inv(),
        hs[c2].e.cfg() == hs[c1].e.cfg(), hs[c2].e.id() == hs[c1].e.id(), hs[c2].e.env() == hs[c1].e.env(),
        extends(hs[c1].e.log(), hs[c2].e.log()),
        hs[c1].ins@@.is_prefix_of(hs[c2].ins@@),
        hs[c1].outs@@.is_prefix_of(hs[c2].outs@@),
    decreases c2 - c1,
{
    if c1 == c2 {
        lemma_extends_refl(hs[c1].e.log());
        lemma_prefix_refl(hs[c1].ins@@);
        lemma_prefix_refl(hs[c1].outs@@);
        if c2 < hs.len() - 1 { assert(host_step(hs, c2)); } else { assert(host_step(hs, c2 - 1)); }
    } else {
        lemma_host_mono(hs, c1, c2 - 1);
        assert(host_step(hs, c2 - 1));
        crate::ports::tikv::surface::segments::lemma_extends_trans(hs[c1].e.log(), hs[c2 - 1].e.log(), hs[c2].e.log());
        lemma_prefix_trans(hs[c1].ins@@, hs[c2 - 1].ins@@, hs[c2].ins@@);
        lemma_prefix_trans(hs[c1].outs@@, hs[c2 - 1].outs@@, hs[c2].outs@@);
    }
}

/// [TIO-5c] The run's shape (`run_shape`): every boundary's history a prefix of the last.
proof fn lemma_host_shape<E: Engine, L: LockManager>(hs: Seq<Host<E, L>>, ts: Seq<int>, te: Seq<int>)
    requires host_run(hs), ts.len() + 1 == hs.len(), te.len() == ts.len(), gx::timing_ok(host_trun(hs, ts, te)),
    ensures rm::run_shape(host_trun(hs, ts, te)), gx::final_log(host_trun(hs, ts, te)) == hs[hs.len() - 1].e.log(),
{
    let r = host_trun(hs, ts, te);
    let n = hs.len() - 1;
    assert(gx::ncalls(r) == n);
    assert(gx::final_log(r) == hs[n].e.log());
    assert forall|c: int| 0 <= c <= gx::ncalls(r) implies (#[trigger] r.logs[c]).is_prefix_of(gx::final_log(r)) by {
        lemma_host_mono(hs, c, n);
        assert(r.logs[c] == hs[c].e.log());
        assert(hs[c].e.log() =~= hs[n].e.log().subrange(0, hs[c].e.log().len() as int));
    }
}

/// [TIO-5c] Segment `k` of the run's last history serves a request handed in before the call that recorded it: that
/// call (the one that recorded the segment's first record) changed the history, so its step names a request it had been
/// handed (`host_call`), and the segment, whole in the history after the call (closed at every boundary), is one of
/// those the call added.
proof fn lemma_seg_served<E: Engine, L: LockManager>(hs: Seq<Host<E, L>>, ts: Seq<int>, te: Seq<int>, k: int)
    requires
        host_run(hs), host_fresh(hs[0]), slice_reqs(hs[hs.len() - 1]),
        ts.len() + 1 == hs.len(), te.len() == ts.len(), gx::timing_ok(host_trun(hs, ts, te)),
        0 <= k < gcmp::nsegs::<tgl::TikvP>(hs[hs.len() - 1].e.log()),
    ensures rm::seg_served(hs[0].e.cfg(), host_trun(hs, ts, te), k),
{
    let r = host_trun(hs, ts, te);
    let (x, u) = lemma_seg_who(hs, ts, te, k);
    let n = hs.len() - 1;
    lemma_host_mono(hs, 0, n);
    assert(r.recvd[x + 1][u]->Req_0 == hs[n].ins@@[u]);
    assert(rm::slice_eff(hs[n].e.env(), hs[n].ins@@[u]));
}

/// [DS-W3] The same segment, per request: the command it was recorded for asks for the request the segment answers
/// (every command, no premise on what the store is handed).
proof fn lemma_seg_asked<E: Engine, L: LockManager>(hs: Seq<Host<E, L>>, ts: Seq<int>, te: Seq<int>, k: int)
    requires
        host_run(hs), host_fresh(hs[0]),
        ts.len() + 1 == hs.len(), te.len() == ts.len(), gx::timing_ok(host_trun(hs, ts, te)),
        0 <= k < gcmp::nsegs::<tgl::TikvP>(hs[hs.len() - 1].e.log()),
        crate::protocol::TiKV::msg_spec::req_of(gcmp::seg_label::<tgl::TikvP>(hs[hs.len() - 1].e.log(), k)) is Some,
    ensures crate::ports::tikv::surface::wide_run::seg_asked(hs[0].e.cfg(), host_trun(hs, ts, te), k),
{
    let (x, u) = lemma_seg_who(hs, ts, te, k);
}

/// The call that recorded segment `k` and the hand-in it served (`x`, `u`): handed in before that call; the segment
/// claims only that command's facts when it is a first-slice effect, and answers a request the command asks for.
proof fn lemma_seg_who<E: Engine, L: LockManager>(hs: Seq<Host<E, L>>, ts: Seq<int>, te: Seq<int>, k: int) -> (xu: (int, int))
    requires
        host_run(hs), host_fresh(hs[0]),
        ts.len() + 1 == hs.len(), te.len() == ts.len(), gx::timing_ok(host_trun(hs, ts, te)),
        0 <= k < gcmp::nsegs::<tgl::TikvP>(hs[hs.len() - 1].e.log()),
    ensures
        gx::final_log(host_trun(hs, ts, te)) == hs[hs.len() - 1].e.log(),
        gx::handed_in(host_trun(hs, ts, te), xu.0, xu.1),
        xu.0 < gx::call_of(host_trun(hs, ts, te), gx::first_pos::<tgl::TikvP>(hs[hs.len() - 1].e.log(), k)),
        0 <= xu.1 < hs[hs.len() - 1].ins@@.len(),
        host_trun(hs, ts, te).recvd[xu.0 + 1][xu.1] == rm::TWire::Req(hs[hs.len() - 1].ins@@[xu.1]),
        rm::slice_eff(hs[0].e.env(), hs[hs.len() - 1].ins@@[xu.1]) ==>
            forall|f: trun::Fact| #[trigger] trun::claimed(gcmp::seg_label::<tgl::TikvP>(hs[hs.len() - 1].e.log(), k), f) ==>
                rm::cmd_facts(hs[0].e.cfg(), hs[hs.len() - 1].ins@@[xu.1], f),
        crate::ports::tikv::surface::asks::label_asked(hs[0].e.cfg(), gcmp::seg_label::<tgl::TikvP>(hs[hs.len() - 1].e.log(), k), hs[hs.len() - 1].ins@@[xu.1]),
{
    let r = host_trun(hs, ts, te);
    let n = hs.len() - 1;
    let cfg = hs[0].e.cfg();
    let fin = hs[n].e.log();
    lemma_host_shape(hs, ts, te);
    let lo = gcmp::seg_lo::<tgl::TikvP>(fin, k);
    let hi = gcmp::seg_hi::<tgl::TikvP>(fin, k);
    let p = gx::first_pos::<tgl::TikvP>(fin, k);
    gx::lemma_first_pos::<tgl::TikvP>(fin, k);
    gcmp::lemma_boundaries_adjacent::<tgl::TikvP>(fin, k);
    gx::lemma_first_from::<tgl::TikvP>(fin, lo, hi);
    rm::lemma_call_of_basic(r, p);
    let z = gx::call_of(r, p);
    let l0 = hs[z].e.log();
    let l1 = hs[z + 1].e.log();
    assert(r.logs[z + 1] == l1);
    // the call recorded the segment's first record: the history before it is no longer than that record's position
    if z > 0 && p < l0.len() {
        assert(r.logs[(z - 1) + 1] == l0);
        assert(p < r.logs[(z - 1) + 1].len());
    }
    assert(l0.len() <= p);
    assert(host_step(hs, z));
    lemma_host_mono(hs, 0, z);
    lemma_host_mono(hs, z + 1, n);
    lemma_host_mono(hs, z, n);
    // the history after the call is closed, so it holds the whole segment
    assert(run_ok(&hs[z + 1].e));
    assert(tgl::fully_closed(l1));
    assert(fin.take(l1.len() as int) =~= l1);
    assert(!gcore::is_mark::<tgl::TikvP>(fin[p])) by {
        if p + 1 >= hi { assert(p == hi - 1); assert(gcore::is_close::<tgl::TikvP>(fin[hi - 1])); }
    }
    gx::lemma_closed_cut::<tgl::TikvP>(fin, l1.len() as int, p, hi);
    rm::lemma_seg_in_prefix(fin, l1, k);
    rm::lemma_seg_past_prefix(fin, l0, k);
    // the request the call served
    assert(l1 != l0) by { assert(l0.len() < l1.len()); }
    let cmd = choose|cmd: Command| #[trigger] hs[z].ins@@.contains(cmd) && cmd_ticketed(hs[z].e.env(), cmd)
        && (rm::slice_eff(hs[z].e.env(), cmd) ==> rm::segs_claim(hs[z].e.cfg(), l0, l1, cmd))
        && crate::ports::tikv::surface::asks::segs_ask(hs[z].e.cfg(), l0, l1, cmd);
    let u = choose|u: int| 0 <= u < hs[z].ins@@.len() && hs[z].ins@@[u] == cmd;
    assert(hs[n].ins@@[u] == hs[n].ins@@.subrange(0, hs[z].ins@@.len() as int)[u]);
    assert(hs[n].ins@@[u] == cmd);
    // the call that was handed it: an earlier one (the store started with nothing handed in)
    let lens = gx::rcv_lens(r);
    gx::lemma_reach(lens, u, 0);
    let x = gx::reach_from(lens, u, 0);
    assert(z >= 1) by { if z == 0 { assert(hs[0].ins@@.len() == 0); } }
    assert(lens[(z - 1) + 1] == hs[z].ins@@.len());
    assert(x <= z - 1);
    assert(lens[lens.len() - 1] == hs[n].ins@@.len());
    assert(u < lens[x + 1]);
    assert(lens[x] <= u) by { if x == 0 { assert(lens[0] == hs[0].ins@@.len()); } }
    assert(lens[x] == r.recvd[x].len() && lens[x + 1] == r.recvd[x + 1].len());
    assert(gx::handed_in(r, x, u));
    lemma_host_mono(hs, x + 1, z);
    assert(hs[x + 1].ins@@[u] == hs[z].ins@@.subrange(0, hs[x + 1].ins@@.len() as int)[u]);
    assert(r.recvd[x + 1][u] == rm::TWire::Req(hs[x + 1].ins@@[u]));
    assert(gcmp::seg_label::<tgl::TikvP>(fin, k) == gcmp::seg_label::<tgl::TikvP>(l1, k));
    assert(crate::ports::tikv::surface::asks::label_asked(cfg, gcmp::seg_label::<tgl::TikvP>(l1, k), cmd)); // [DS-W3]
    lemma_host_mono(hs, 0, n);
    if rm::slice_eff(hs[0].e.env(), cmd) {
        assert forall|f: trun::Fact| #[trigger] trun::claimed(gcmp::seg_label::<tgl::TikvP>(fin, k), f) implies
            rm::cmd_facts(cfg, cmd, f) by {
            assert(trun::claimed(gcmp::seg_label::<tgl::TikvP>(l1, k), f));
        }
    }
    (x, u)
}

/// [DS-W3] THE HOST'S RECEIVE RECORD PER REQUEST (`wide_run::rx_req`), for a run handed any commands: every segment
/// that answers a request was recorded for a command, handed in at an earlier call, that asks for that request.
proof fn lemma_host_rx_req<E: Engine, L: LockManager>(hs: Seq<Host<E, L>>, ts: Seq<int>, te: Seq<int>)
    requires
        host_run(hs), host_fresh(hs[0]),
        ts.len() + 1 == hs.len(), te.len() == ts.len(), gx::timing_ok(host_trun(hs, ts, te)),
    ensures crate::ports::tikv::surface::wide_run::rx_req(hs[0].e.cfg(), host_trun(hs, ts, te)),
{
    let r = host_trun(hs, ts, te);
    lemma_host_shape(hs, ts, te);
    assert forall|k: int| 0 <= k < gcmp::nsegs::<tgl::TikvP>(gx::final_log(r))
        && crate::protocol::TiKV::msg_spec::req_of(gcmp::seg_label::<tgl::TikvP>(gx::final_log(r), k)) is Some implies
        #[trigger] crate::ports::tikv::surface::wide_run::seg_asked(hs[0].e.cfg(), r, k) by {
        lemma_seg_asked(hs, ts, te, k);
    }
}

/// [TIO-5c] THE HOST'S RUN: a run of the sequential host's calls (its four steps' contracts, `host_call`), from a fresh
/// store, handed only the first slice's requests (the client's premise), its calls not overlapping (P1), records what
/// the run model asks of a store: its shape, the receive half per segment (`rx_seg`) and the send half (`tx_ok`).
proof fn theorem_host_run<E: Engine, L: LockManager>(hs: Seq<Host<E, L>>, ts: Seq<int>, te: Seq<int>)
    requires
        host_run(hs), host_fresh(hs[0]), slice_reqs(hs[hs.len() - 1]),
        ts.len() + 1 == hs.len(), te.len() == ts.len(), gx::timing_ok(host_trun(hs, ts, te)),
    ensures
        rm::run_shape(host_trun(hs, ts, te)),
        gx::final_log(host_trun(hs, ts, te)) == hs[hs.len() - 1].e.log(),
        rm::rx_seg(hs[0].e.cfg(), host_trun(hs, ts, te)),
        rm::tx_ok(hs[0].e.cfg(), hs[0].e.id(), host_trun(hs, ts, te)),
        crate::ports::tikv::surface::wide_run::rx_req(hs[0].e.cfg(), host_trun(hs, ts, te)), // [DS-W3]
{
    let r = host_trun(hs, ts, te);
    let n = hs.len() - 1;
    let cfg = hs[0].e.cfg();
    lemma_host_shape(hs, ts, te);
    lemma_host_rx_req(hs, ts, te);
    assert forall|k: int| 0 <= k < gcmp::nsegs::<tgl::TikvP>(gx::final_log(r)) implies #[trigger] rm::seg_served(cfg, r, k) by {
        lemma_seg_served(hs, ts, te, k);
    }
    assert forall|c: int, w: int| 0 <= c <= gx::ncalls(r) && 0 <= w < r.sent[c].len() && (#[trigger] r.sent[c][w]) is Rep
        && rm::is_status(r.sent[c][w]->Rep_0) implies
        crate::ports::tikv::surface::store::reply_matched(r.logs[c], r.sent[c][w]->Rep_0.rep->Some_0)
        && tgl::primary_home(cfg, r.sent[c][w]->Rep_0.rep->Some_0->Status_txn) == hs[0].e.id() by {
        lemma_host_mono(hs, 0, c);
        assert(r.sent[c][w] == rm::TWire::Rep(hs[c].outs@@[w]));
        lemma_status_home(hs[c], w);
    }
}

/// [TIO-5c] The stores' host runs and the environment's run, as the run model's node runs (store `i` at position `i`,
/// the environment last).
spec fn host_runs<E: Engine, L: LockManager>(cfg: TCfg, hss: Seq<Seq<Host<E, L>>>, tss: Seq<Seq<int>>,
    tes: Seq<Seq<int>>, env: rm::TRun) -> Seq<rm::TRun>
{
    Seq::new((cfg.n + 1) as nat, |i: int| if i < cfg.n { host_trun(hss[i], tss[i], tes[i]) } else { env })
}

/// [TIO-5c] Store `i`'s run of the sequential host: from a fresh store, at index `i` of `cfg`, handed only the first
/// slice's requests, its calls not overlapping (P1).
spec fn store_run_ok<E: Engine, L: LockManager>(cfg: TCfg, i: int, hs: Seq<Host<E, L>>, ts: Seq<int>, te: Seq<int>) -> bool {
    &&& host_run(hs) && host_fresh(hs[0]) && slice_reqs(hs[hs.len() - 1])
    &&& hs[0].e.cfg() == cfg && hs[0].e.id() == i
    &&& ts.len() + 1 == hs.len() && te.len() == ts.len() && gx::timing_ok(host_trun(hs, ts, te))
}

/// [TIO-5c] One store's host run, as `theorem_exec_tikv` reads it: the three requirements (`theorem_host_run`) and its
/// certificate (the host invariant at the run's end: `log_refines` is `node_cert_from`).
proof fn lemma_store_run<E: Engine, L: LockManager>(cfg: TCfg, i: int, hs: Seq<Host<E, L>>, ts: Seq<int>, te: Seq<int>)
    requires store_run_ok(cfg, i, hs, ts, te),
    ensures
        rm::run_shape(host_trun(hs, ts, te)),
        rm::rx_seg(cfg, host_trun(hs, ts, te)),
        rm::tx_ok(cfg, i, host_trun(hs, ts, te)),
        gcmp::node_cert_from::<tgl::TikvP>(tgl::proj_init(), gx::final_log(host_trun(hs, ts, te)), (cfg, i)),
{
    theorem_host_run(hs, ts, te);
    lemma_host_mono(hs, 0, hs.len() - 1);
    assert(run_ok(&hs[hs.len() - 1].e));
    assert(crate::ports::tikv::surface::store::log_refines(cfg, i, hs[hs.len() - 1].e.log()));
}

/// [TIO-5c] The stores' host runs and the environment's, as `theorem_exec_tikv` reads them: every run's shape, the
/// stores' records, every certificate.
proof fn lemma_hosts_runs<E: Engine, L: LockManager>(cfg: TCfg, hss: Seq<Seq<Host<E, L>>>, tss: Seq<Seq<int>>,
    tes: Seq<Seq<int>>, env: rm::TRun)
    requires
        tgl::tcfg_ok(cfg),
        hss.len() == cfg.n, tss.len() == cfg.n, tes.len() == cfg.n,
        forall|i: int| 0 <= i < cfg.n ==> #[trigger] store_run_ok(cfg, i, hss[i], tss[i], tes[i]),
        rm::run_shape(env),
        gcmp::node_cert_from::<tgl::TikvP>(tgl::proj_init(), gx::final_log(env), (cfg, cfg.n)),
    ensures
        host_runs(cfg, hss, tss, tes, env).len() == cfg.n + 1,
        forall|i: int| 0 <= i < cfg.n + 1 ==> rm::run_shape(#[trigger] host_runs(cfg, hss, tss, tes, env)[i]),
        forall|i: int| 0 <= i < cfg.n ==> rm::rx_seg(cfg, #[trigger] host_runs(cfg, hss, tss, tes, env)[i]),
        forall|i: int| 0 <= i < cfg.n ==> rm::tx_ok(cfg, i, #[trigger] host_runs(cfg, hss, tss, tes, env)[i]),
        gcmp::certs_ok::<tgl::TikvP>(cfg, gx::finals(host_runs(cfg, hss, tss, tes, env))),
{
    let runs = host_runs(cfg, hss, tss, tes, env);
    let logs = gx::finals(runs);
    assert forall|i: int| 0 <= i < cfg.n + 1 implies
        rm::run_shape(#[trigger] runs[i]) && (i < cfg.n ==> rm::rx_seg(cfg, runs[i]) && rm::tx_ok(cfg, i, runs[i]))
        && gcmp::node_cert_from::<tgl::TikvP>(tgl::proj_init(), gx::final_log(runs[i]), (cfg, i)) by {
        if i < cfg.n {
            assert(store_run_ok(cfg, i, hss[i], tss[i], tes[i]));
            assert(runs[i] == host_trun(hss[i], tss[i], tes[i]));
            lemma_store_run(cfg, i, hss[i], tss[i], tes[i]);
        } else {
            assert(runs[i] == env);
        }
    }
    assert forall|i: int| 0 <= i < cfg.n + 1 implies
        gcmp::node_cert_from::<tgl::TikvP>(tgl::proj_init(), #[trigger] logs[i], (cfg, i)) by {
        assert(logs[i] == gx::final_log(runs[i]));
        assert(rm::run_shape(runs[i]));
    }
}

/// [TIO-5c] THE RUN THEOREM FOR THE SEQUENTIAL HOSTS (first slice): `n` stores each running the host's steps from a
/// fresh store (`store_run_ok`), and the environment's run (its certificate and shape, the environment contract);
/// requests carrying only facts that existed before they arrived (`req_ok`, the client and the network); every segment
/// of the first slice: the stores' final histories and the environment's, ordered by the stamps of the calls that
/// recorded them, form a composed run of the spec. What the stores record is no premise any more: `theorem_host_run`
/// gives it from the four steps' contracts.
proof fn theorem_hosts_tikv<E: Engine, L: LockManager>(cfg: TCfg, hss: Seq<Seq<Host<E, L>>>, tss: Seq<Seq<int>>,
    tes: Seq<Seq<int>>, env: rm::TRun) -> (sched: Seq<int>)
    requires
        tgl::tcfg_ok(cfg),
        hss.len() == cfg.n, tss.len() == cfg.n, tes.len() == cfg.n,
        forall|i: int| 0 <= i < cfg.n ==> #[trigger] store_run_ok(cfg, i, hss[i], tss[i], tes[i]),
        rm::run_shape(env),
        gcmp::node_cert_from::<tgl::TikvP>(tgl::proj_init(), gx::final_log(env), (cfg, cfg.n)),
        rm::req_ok(cfg, host_runs(cfg, hss, tss, tes, env)),
        trun::slice_run(cfg, gx::finals(host_runs(cfg, hss, tss, tes, env))),
        trun::env_admitted(cfg, gx::finals(host_runs(cfg, hss, tss, tes, env)),
            crate::protocol::ghost_log_run::stamp_sched(crate::protocol::ghost_log_run::nseg_seq::<tgl::TikvP>(cfg,
                gx::finals(host_runs(cfg, hss, tss, tes, env))), gx::exec_stamp(host_runs(cfg, hss, tss, tes, env)))),
    ensures
        gcmp::sched_ok::<tgl::TikvP>(cfg, gx::finals(host_runs(cfg, hss, tss, tes, env)), sched),
        gcmp::causal::<tgl::TikvP>(cfg, gx::finals(host_runs(cfg, hss, tss, tes, env)), sched),
        forall|i: int| 0 <= i < cfg.n + 1 ==> #[trigger] gcmp::count(sched, i, sched.len() as int)
            == gcmp::nsegs::<tgl::TikvP>(gx::finals(host_runs(cfg, hss, tss, tes, env))[i]),
{
    lemma_hosts_runs(cfg, hss, tss, tes, env);
    rm::theorem_exec_tikv(cfg, host_runs(cfg, hss, tss, tes, env))
}

// ---------------------------------------------------------------------------------------------------
// [DS-W8] The run theorem for every store action, for the sequential hosts
// ---------------------------------------------------------------------------------------------------

/// [DS-W8] THE HOST'S RUN, PAST THE FIRST SLICE: a run of the sequential host's calls from a fresh store, whatever the
/// commands handed in, records the receive half per request (`rx_req`) and the send half for every reply (`tx_wide`).
proof fn theorem_host_run_wide<E: Engine, L: LockManager>(hs: Seq<Host<E, L>>, ts: Seq<int>, te: Seq<int>)
    requires
        host_run(hs), host_fresh(hs[0]),
        ts.len() + 1 == hs.len(), te.len() == ts.len(), gx::timing_ok(host_trun(hs, ts, te)),
    ensures
        rm::run_shape(host_trun(hs, ts, te)),
        gx::final_log(host_trun(hs, ts, te)) == hs[hs.len() - 1].e.log(),
        crate::ports::tikv::surface::wide_run::rx_req(hs[0].e.cfg(), host_trun(hs, ts, te)),
        crate::ports::tikv::surface::wide_run::tx_wide(host_trun(hs, ts, te)),
{
    let r = host_trun(hs, ts, te);
    lemma_host_shape(hs, ts, te);
    lemma_host_rx_req(hs, ts, te);
    assert forall|c: int, w: int, p: crate::protocol::TiKV::msg_spec::Rep| 0 <= c <= gx::ncalls(r) && 0 <= w < r.sent[c].len() && r.sent[c][w] is Rep
        && #[trigger] crate::ports::tikv::surface::wide_run::out_says(r.sent[c][w]->Rep_0, p) implies
        exists|e: int| #[trigger] crate::ports::tikv::surface::store::seg_tells(r.logs[c], e, p) by {
        lemma_host_mono(hs, 0, c);
        assert(r.sent[c][w] == rm::TWire::Rep(hs[c].outs@@[w]));
        assert(crate::ports::tikv::surface::store::io_out(hs[c].e.log(), hs[c].outs@@));
        let l = hs[c].e.log();
        assert(r.logs[c] == l);
        assert(hs[c].outs@@[w].rep is Some ==> crate::ports::tikv::surface::store::reply_matched(l, hs[c].outs@@[w].rep->Some_0));
        crate::ports::tikv::surface::wide_run::lemma_matched_tells(l, hs[c].outs@@[w], p);
        let e = choose|e: int| #[trigger] crate::ports::tikv::surface::store::seg_tells(l, e, p);
        assert(crate::ports::tikv::surface::store::seg_tells(r.logs[c], e, p));
    }
}

/// [DS-W8] Store `i`'s run of the sequential host, whatever the commands: from a fresh store, at index `i` of `cfg`,
/// its calls not overlapping (P1).
spec fn store_run_wide_ok<E: Engine, L: LockManager>(cfg: TCfg, i: int, hs: Seq<Host<E, L>>, ts: Seq<int>, te: Seq<int>) -> bool {
    &&& host_run(hs) && host_fresh(hs[0])
    &&& hs[0].e.cfg() == cfg && hs[0].e.id() == i
    &&& ts.len() + 1 == hs.len() && te.len() == ts.len() && gx::timing_ok(host_trun(hs, ts, te))
}

/// [DS-W8] THE RUN THEOREM FOR THE SEQUENTIAL HOSTS, EVERY STORE ACTION: `n` stores each running the host's steps from
/// a fresh store, and the environment node's run. The premises left are the network's (`net_req`, `net_rep`), the
/// client's (`client_backs`: it could send every request a store answered) and the environment node's
/// (`env_admitted`, `sp_admitted`). The conclusion is `theorem_exec_tikv_wide`'s: a composed run of the specification,
/// the invariant of the specification with messages along it.
proof fn theorem_hosts_tikv_wide<E: Engine, L: LockManager>(cfg: TCfg, hss: Seq<Seq<Host<E, L>>>, tss: Seq<Seq<int>>,
    tes: Seq<Seq<int>>, env: rm::TRun) -> (sched: Seq<int>)
    requires
        tgl::tcfg_ok(cfg),
        hss.len() == cfg.n, tss.len() == cfg.n, tes.len() == cfg.n,
        forall|i: int| 0 <= i < cfg.n ==> #[trigger] store_run_wide_ok(cfg, i, hss[i], tss[i], tes[i]),
        rm::run_shape(env), env.logs[0].len() == 0,
        gcmp::node_cert_from::<tgl::TikvP>(tgl::proj_init(), gx::final_log(env), (cfg, cfg.n)),
        crate::ports::tikv::surface::msg_run::net_req(cfg, host_runs(cfg, hss, tss, tes, env)),
        crate::ports::tikv::surface::msg_run::net_rep(cfg, host_runs(cfg, hss, tss, tes, env)),
        crate::ports::tikv::surface::wide_run::client_backs(cfg, host_runs(cfg, hss, tss, tes, env)),
        crate::ports::tikv::surface::wide_run::client_reads(cfg, host_runs(cfg, hss, tss, tes, env)), // [DS-W9]
        trun::env_admitted(cfg, gx::finals(host_runs(cfg, hss, tss, tes, env)),
            crate::protocol::ghost_log_run::stamp_sched(crate::protocol::ghost_log_run::nseg_seq::<tgl::TikvP>(cfg,
                gx::finals(host_runs(cfg, hss, tss, tes, env))), gx::exec_stamp(host_runs(cfg, hss, tss, tes, env)))),
        crate::protocol::TiKV::msg_stamp::sp_admitted(cfg, gx::finals(host_runs(cfg, hss, tss, tes, env)),
            crate::protocol::ghost_log_run::stamp_sched(crate::protocol::ghost_log_run::nseg_seq::<tgl::TikvP>(cfg,
                gx::finals(host_runs(cfg, hss, tss, tes, env))), gx::exec_stamp(host_runs(cfg, hss, tss, tes, env)))),
    ensures
        gcmp::sched_ok::<tgl::TikvP>(cfg, gx::finals(host_runs(cfg, hss, tss, tes, env)), sched),
        gcmp::causal::<tgl::TikvP>(cfg, gx::finals(host_runs(cfg, hss, tss, tes, env)), sched),
        forall|i: int| 0 <= i < cfg.n + 1 ==> #[trigger] gcmp::count(sched, i, sched.len() as int)
            == gcmp::nsegs::<tgl::TikvP>(gx::finals(host_runs(cfg, hss, tss, tes, env))[i]),
        forall|k: int| 0 <= k <= sched.len() ==> crate::protocol::TiKV::msg_spec::msg_inv(cfg,
            #[trigger] crate::protocol::TiKV::msg_stamp::wstate(cfg, gx::finals(host_runs(cfg, hss, tss, tes, env)), gx::exec_stamp(host_runs(cfg, hss, tss, tes, env)),
                crate::ports::tikv::surface::wide_run::sends_upto(cfg, host_runs(cfg, hss, tss, tes, env), cfg.n), sched, k)),
{
    let runs = host_runs(cfg, hss, tss, tes, env);
    let logs = gx::finals(runs);
    assert forall|i: int| 0 <= i < cfg.n + 1 implies
        rm::run_shape(#[trigger] runs[i]) && (i < cfg.n ==> crate::ports::tikv::surface::wide_run::rx_req(cfg, runs[i]) && crate::ports::tikv::surface::wide_run::tx_wide(runs[i]))
        && gcmp::node_cert_from::<tgl::TikvP>(tgl::proj_init(), gx::final_log(runs[i]), (cfg, i)) by {
        if i < cfg.n {
            let hs = hss[i];
            assert(store_run_wide_ok(cfg, i, hss[i], tss[i], tes[i]));
            assert(runs[i] == host_trun(hss[i], tss[i], tes[i]));
            theorem_host_run_wide(hs, tss[i], tes[i]);
            lemma_host_mono(hs, 0, hs.len() - 1);
            assert(run_ok(&hs[hs.len() - 1].e));
            assert(crate::ports::tikv::surface::store::log_refines(cfg, i, hs[hs.len() - 1].e.log()));
        } else {
            assert(runs[i] == env);
        }
    }
    assert forall|i: int| 0 <= i < cfg.n + 1 implies
        gcmp::node_cert_from::<tgl::TikvP>(tgl::proj_init(), #[trigger] logs[i], (cfg, i)) by {
        assert(logs[i] == gx::final_log(runs[i]));
        assert(rm::run_shape(runs[i]));
    }
    assert(runs[cfg.n] == env);
    crate::ports::tikv::surface::wide_run::theorem_exec_tikv_records(cfg, runs)
}

} // verus!
