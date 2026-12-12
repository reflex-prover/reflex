//! Port of TiKV `src/storage/txn/commands/acquire_pessimistic_lock_resumed.rs` (pinned: third_party/tikv.lock, v8.5.8).
//! Seeded verbatim by scripts/port_seed_tikv.py (import re-anchoring, dropping the thiserror
//! derive and the declarations of unported modules only); every further edit is logged in
//! docs/ghost-log/tikv/port-audit.md.

// Copyright 2022 TiKV Project Authors. Licensed under Apache-2.0.

use std::{
    fmt::{Debug, Formatter},
    sync::Arc,
};

// #[PerformanceCriticalPath]
use vstd::prelude::*; // [port, PL-6b]
use crate::ports::tikv::surface::views::{MvccView, view_ok}; // [port, PL-6b]
use crate::ports::tikv::surface::codec::is_encoded; // [port, PL-6b]
use crate::ports::tikv::storage::mvcc::reader::rwf; // [port, PL-6b]
use crate::ports::tikv::storage::mvcc::Result as MvccResult; // [port, PL-6b]
use crate::ports::tikv::storage::txn::actions::acquire_pessimistic_lock::acquire_step; // [port, PL-6b]
use crate::ports::tikv::storage::txn::commands::ContextFacts; // [port, PL-6b]
use crate::ports::tikv::storage::kv::Modify; // [port, PL-6b]
use crate::ports::tikv::shims::kvproto::kvrpcpb::LockInfo; // [port, PL-6b]
use crate::ports::tikv::txn_types::{OldValue, SharedLocks, TimeStamp}; // [port, PL-6b]
use crate::ports::tikv::shims::kvproto::kvrpcpb::ExtraOp;
use crate::ports::tikv::txn_types::{Key, OldValues, insert_old_value_if_resolved};

use crate::ports::tikv::storage::{
    Error as StorageError, PessimisticLockKeyResult, ProcessResult, Result as StorageResult,
    Snapshot,
    lock_manager::{
        LockManager, LockWaitToken, lock_wait_context::LockWaitContextSharedState,
        lock_waiting_queue::LockWaitEntry,
    },
    mvcc::{Error as MvccError, ErrorInner as MvccErrorInner, MvccTxn, SnapshotReader},
    txn::{
        Error, Result, acquire_pessimistic_lock,
        commands::{
            Command, CommandExt, ReleasedLocks, ResponsePolicy, TypedCommand, WriteCommand,
            WriteContext, WriteResult, WriteResultLockInfo,
            acquire_pessimistic_lock::{make_write_data, old_values_default}, // [port, PL-6b] the forwarded default
            prewrite::snapshot_clone, // [port, PL-6b] the snapshot's clone (C3)
        },
    },
    types::{PessimisticLockParameters, PessimisticLockResults},
};

verus! { // [port, PL-6b] the item declared to the verifier (the certificate reads its key and parameters)
pub struct ResumedPessimisticLockItem {
    pub key: Key,
    pub should_not_exist: bool,
    pub params: PessimisticLockParameters,
    pub lock_wait_token: LockWaitToken,
    pub req_states: Arc<LockWaitContextSharedState>,
}
} // verus!

impl Debug for ResumedPessimisticLockItem {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("ResumedPessimisticLockItem")
            .field("key", &self.key)
            .field("should_not_exist", &self.should_not_exist)
            .field("params", &self.params)
            .field("lock_wait_token", &self.lock_wait_token)
            .finish()
    }
}

impl crate::ports::tikv::shims::tikv_util::memory::HeapSize for ResumedPessimisticLockItem {
    fn approximate_heap_size(&self) -> usize {
        // TODO: account heap size for params
        self.key.approximate_heap_size()
    }
}

command! {
    /// Acquire a Pessimistic lock on the keys.
    ///
    /// This can be rolled back with a [`PessimisticRollback`](Command::PessimisticRollback) command.
    AcquirePessimisticLockResumed:
        cmd_ty => StorageResult<PessimisticLockResults>,
        display => { "kv::command::acquirepessimisticlockresumed {:?}", (items), }
        content => {
            items: Vec<ResumedPessimisticLockItem>,
        }
        in_heap => {
            items,
        }
}

impl CommandExt for AcquirePessimisticLockResumed {
    ctx!();
    tag!(acquire_pessimistic_lock_resumed);
    request_type!(KvPessimisticLock);

    property!(can_be_pipelined);

    fn write_bytes(&self) -> usize {
        self.items
            .iter()
            .map(|item| item.key.as_encoded().len())
            .sum()
    }

    gen_lock!(items: multiple(|x| &x.key));
}

verus! { // [port, PL-6b] the resumed acquire, with its certificate (`surface/resumed.rs`: one `AcquirePessimistic` per lock)

/// [PL-6b] The batch so far: the finished transactions' entries, then the current transaction's buffer.
pub open spec fn buffered(modifies: Seq<Modify>, txn: Option<MvccTxn>) -> Seq<Modify> {
    match txn { Some(t) => modifies + t.modifies@, None => modifies }
}

/// [PL-6b] The `j`-th item's acquire: `acquire_step` at the snapshot's view with the item's own request, conflicts
/// allowed (a resumed request is a fair-locking one: the action is called with `allow_lock_with_conflict` set). The
/// action reads the snapshot, not the batch.
pub open spec fn res_at(v: MvccView, items: Seq<ResumedPessimisticLockItem>, states: Seq<Seq<Modify>>,
    outs: Seq<MvccResult<(PessimisticLockKeyResult, OldValue)>>, j: int) -> bool
{
    let p = items[j].params;
    acquire_step(v, items[j].key.0@, p.start_ts, p.primary@, p.lock_ttl, p.for_update_ts, p.min_commit_ts, true,
        states[j], states[j + 1], outs[j])
}

/// [PL-6b] The chain over every item, in order, from an empty batch (the transactions' buffers concatenated).
pub open spec fn res_chain(v: MvccView, items: Seq<ResumedPessimisticLockItem>, states: Seq<Seq<Modify>>,
    outs: Seq<MvccResult<(PessimisticLockKeyResult, OldValue)>>) -> bool
{
    &&& states.len() == items.len() + 1 && outs.len() == items.len()
    &&& states[0].len() == 0
    &&& forall|j: int| 0 <= j < items.len() ==> #[trigger] res_at(v, items, states, outs, j)
}

/// [PL-6b] The gate on a resumed acquire: the widened view; each item's key encoded and its `for_update_ts` at or above
/// its start (the client contract, as the action's); the keys distinct across the items (the wait queues wake one
/// waiter per released key: `host-contract.md`).
pub open spec fn res_gate(items: Seq<ResumedPessimisticLockItem>, v: MvccView) -> bool {
    &&& view_ok(v)
    &&& forall|j: int| 0 <= j < items.len() ==> is_encoded((#[trigger] items[j]).key.0@)
        && items[j].params.for_update_ts.0 >= items[j].params.start_ts.0
    &&& forall|j: int, j2: int| 0 <= j < j2 < items.len() ==> (#[trigger] items[j]).key.0@ != (#[trigger] items[j2]).key.0@
}

/// [PL-6b] An acquire's step is the same behind a prefix of the batch (the step appends one entry or none).
pub proof fn lemma_step_behind(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64, fut: TimeStamp,
    min_commit_ts: TimeStamp, allow: bool, pre: Seq<Modify>, old: Seq<Modify>, new: Seq<Modify>,
    r: MvccResult<(PessimisticLockKeyResult, OldValue)>)
    requires acquire_step(v, kb, start_ts, primary, ttl, fut, min_commit_ts, allow, old, new, r),
    ensures acquire_step(v, kb, start_ts, primary, ttl, fut, min_commit_ts, allow, pre + old, pre + new, r),
{
    if new != old {
        assert(new == old.push(new.last()));
        assert((pre + new).last() == new.last());
        assert(pre + new =~= (pre + old).push(new.last()));
    }
}

/// [port, PL-6b, T9-call] `v.extend(other)` with a vector (`Extend::extend`, which vstd does not specify), forwarded: the
/// elements appended in order.
#[verifier::external_body]
fn extend_vec<T>(v: &mut Vec<T>, other: Vec<T>)
    ensures v@ == old(v)@ + other@,
{
    v.extend(other)
}

/// [port, PL-6b, T9-call] The `KeyIsLocked` arm's body, forwarded whole (the waiter's record, `WriteResultLockInfo`, and
/// the reply list are opaque to the verifier): the item waits again.
#[verifier::external_body]
fn waiting_arm(lock_info: LockInfo, params: PessimisticLockParameters, key: Key, should_not_exist: bool,
    lock_wait_token: LockWaitToken, req_states: Arc<LockWaitContextSharedState>, res: &mut PessimisticLockResults,
    encountered_locks: &mut Vec<WriteResultLockInfo>)
{
    let mut lock_info =
        WriteResultLockInfo::new(lock_info, params, key, should_not_exist, false);
    lock_info.lock_wait_token = lock_wait_token;
    lock_info.req_states = Some(req_states);
    res.push(PessimisticLockKeyResult::Waiting);
    encountered_locks.push(lock_info);
}

/// [port, PL-6b, T9-call] The `NotInShrinkMode` arm's body, forwarded whole: dead under the gate (the action's error is
/// never that variant), kept for fidelity.
#[verifier::external_body]
fn shrink_arm(shared_locks: SharedLocks, params: PessimisticLockParameters, key: Key, should_not_exist: bool,
    lock_wait_token: LockWaitToken, req_states: Arc<LockWaitContextSharedState>, res: &mut PessimisticLockResults,
    encountered_locks: &mut Vec<WriteResultLockInfo>) -> Result<()>
{
    // TODO(slock): Currently we just let the resumed item wait without setting the
    // `shared_locks` to shrink-only. It may lead to starvation in some cases.
    let lock_info_pb = shared_locks.into_lock_info(key.to_raw()?);
    let mut lock_info = WriteResultLockInfo::new(
        lock_info_pb,
        params,
        key,
        should_not_exist,
        false,
    );
    lock_info.lock_wait_token = lock_wait_token;
    lock_info.req_states = Some(req_states);
    res.push(PessimisticLockKeyResult::Waiting);
    encountered_locks.push(lock_info);
    Ok(())
}

/// [port, PL-6b, T9-call] The error arm's body, forwarded (the error converted to the reply's shared error): the item
/// fails alone.
#[verifier::external_body]
fn failed_arm(e: MvccError, res: &mut PessimisticLockResults) {
    res.push(PessimisticLockKeyResult::Failed(
        StorageError::from(Error::from(e)).into(),
    ));
}

impl<S: Snapshot, L: LockManager> WriteCommand<S, L> for AcquirePessimisticLockResumed {
    open spec fn gate(&self, snapshot: S, ctx: ContextFacts) -> bool {
        res_gate(self.items@, snapshot.mvcc_view())
    }

    /// The certificate: the batch is the chain of every item's acquire, the transactions' buffers in order; the reply
    /// the items' results; no status learnt.
    open spec fn cert(&self, snapshot: S, r: Result<WriteResult>) -> bool {
        r is Ok ==> {
            let wr = r.unwrap();
            &&& exists|states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(PessimisticLockKeyResult, OldValue)>>|
                #[trigger] res_chain(snapshot.mvcc_view(), self.items@, states, outs) && wr.to_be_write.modifies@ == states.last()
            &&& wr.pr is PessimisticLockRes
            &&& wr.known_txn_status@.len() == 0
        }
    }

    fn process_write(self, snapshot: S, context: WriteContext<'_, L>) -> (r: Result<WriteResult>) {
        let ghost v = snapshot.mvcc_view();
        let ghost its = self.items@;
        fail_point!("acquire_pessimistic_lock_resumed_before_process_write");
        let mut modifies = vec![];
        let mut new_acquired_locks = vec![];
        let mut txn: Option<MvccTxn> = None; // [port, PL-6b, T3] the type written (upstream's came from the closure's annotation)
        let mut reader: Option<SnapshotReader<S>> = None;

        let total_keys = self.items.len();
        let mut res = PessimisticLockResults::with_capacity(total_keys);
        let mut encountered_locks = vec![];
        let need_old_value = context.extra_op == ExtraOp::ReadOldValue;
        let mut old_values = old_values_default(); // [port, PL-6b, T9-call] `OldValues::default()`

        let mut new_locked_keys = Vec::with_capacity(total_keys);

        let ghost mut states: Seq<Seq<Modify>> = seq![Seq::<Modify>::empty()];
        let ghost mut outs: Seq<MvccResult<(PessimisticLockKeyResult, OldValue)>> = Seq::empty();
        // [port, PL-6b] the loop's iterator named (`it`) for its invariant
        for item in it: self.items.into_iter()
            invariant
                it.seq() == its, res_gate(its, v), snapshot.mvcc_view() == v,
                states.len() == it.index() + 1, outs.len() == it.index(), states[0].len() == 0,
                states.last() == buffered(modifies@, txn),
                forall|j: int| 0 <= j < it.index() ==> #[trigger] res_at(v, its, states, outs, j),
                txn is Some ==> reader is Some && txn->Some_0.start_ts == reader->Some_0.start_ts
                    && rwf(reader->Some_0.reader) && reader->Some_0.reader.snapshot.mvcc_view() == v
                    && txn->Some_0.locks_for_1pc@.len() == 0,
        {
            let ghost j = it.index();
            proof { assert(item == its[j]); }
            let ResumedPessimisticLockItem {
                key,
                should_not_exist,
                params,
                lock_wait_token,
                req_states,
            } = item;

            // TODO: Refine the code for rebuilding txn state.
            // [port, PL-6b, T3] `txn.as_ref().is_none_or(|t: &MvccTxn| t.start_ts != params.start_ts)` as a match (a
            // closure's result is opaque to the verifier)
            let fresh = match &txn { None => true, Some(t) => t.start_ts != params.start_ts };
            if fresh {
                if let Some(mut prev_txn) = txn.replace(MvccTxn::new(
                    params.start_ts,
                    context.concurrency_manager.clone(),
                )) {
                    // [port, PL-6b, T9-call] `extend` forwarded (`extend_vec`)
                    extend_vec(&mut new_acquired_locks, prev_txn.take_new_locks());
                    extend_vec(&mut modifies, prev_txn.into_modifies());
                }
                // TODO: Is it possible to reuse the same reader but change the start_ts stored
                // in it?
                if let Some(mut prev_reader) = reader.replace(SnapshotReader::new_with_ctx(
                    params.start_ts,
                    snapshot_clone(&snapshot), // [port, PL-6b, T9-call] `snapshot.clone()` (C3)
                    &self.ctx,
                )) {
                    context.statistics.add(&prev_reader.take_statistics());
                }
            }
            // [port, PL-6b, T3] `let txn = txn.as_mut().unwrap(); let reader = reader.as_mut().unwrap();` (mutable
            // borrows into the options) as moves out of the options, put back after the key (`txn_cur`, `reader_cur`)
            let mut txn_cur = txn.take().unwrap();
            let mut reader_cur = reader.take().unwrap();
            let ghost before = txn_cur.modifies@;

            // [port, PL-6b, T3] the action's result bound to `r` before the `match`: the proof names it
            let r = acquire_pessimistic_lock(
                &mut txn_cur,
                &mut reader_cur,
                key.clone(),
                &params.primary,
                should_not_exist,
                params.lock_ttl,
                params.for_update_ts,
                params.return_values,
                params.check_existence,
                params.min_commit_ts,
                need_old_value,
                params.lock_only_if_exists,
                true,
                false,
            );
            proof {
                let ghost prev_s = states;
                let ghost prev_o = outs;
                lemma_step_behind(v, key.0@, params.start_ts, params.primary@, params.lock_ttl, params.for_update_ts,
                    params.min_commit_ts, true, modifies@, before, txn_cur.modifies@, r);
                outs = outs.push(r);
                states = states.push(modifies@ + txn_cur.modifies@);
                assert(res_at(v, its, states, outs, j));
                assert forall|j2: int| 0 <= j2 < j implies #[trigger] res_at(v, its, states, outs, j2) by {
                    assert(res_at(v, its, prev_s, prev_o, j2));
                    assert(states[j2] == prev_s[j2] && states[j2 + 1] == prev_s[j2 + 1] && outs[j2] == prev_o[j2]);
                }
            }
            match r {
                Ok((key_res, old_value)) => {
                    res.push(key_res);
                    new_locked_keys.push((params.start_ts, key.clone()));

                    insert_old_value_if_resolved(
                        &mut old_values,
                        key,
                        params.start_ts,
                        old_value,
                        None,
                    );
                }
                Err(MvccError(deref!(MvccErrorInner::KeyIsLocked(lock_info)))) => {
                    // [port, PL-6b, T9-call] the arm's body forwarded whole (`waiting_arm`)
                    waiting_arm(lock_info, params, key, should_not_exist, lock_wait_token, req_states, &mut res,
                        &mut encountered_locks);
                }
                Err(MvccError(deref!(MvccErrorInner::NotInShrinkMode(shared_locks)))) => {
                    // [PL-6b] dead: the action's error is never the shared-lock refusal (`not_shrink`)
                    proof { assert(false); }
                    // [port, PL-6b, T9-call] the arm's body forwarded whole (`shrink_arm`)
                    shrink_arm(shared_locks, params, key, should_not_exist, lock_wait_token, req_states, &mut res,
                        &mut encountered_locks)?;
                }
                Err(e) => {
                    // [port, PL-6b, T9-call] the arm's body forwarded (`failed_arm`)
                    failed_arm(e, &mut res);
                }
            };
            txn = Some(txn_cur); // [port, PL-6b, T3] see above
            reader = Some(reader_cur);
        }

        if let Some(mut txn) = txn {
            if !txn.is_empty() {
                extend_vec(&mut new_acquired_locks, txn.take_new_locks()); // [port, PL-6b, T9-call]
                extend_vec(&mut modifies, txn.into_modifies());
            }
        }
        if let Some(mut reader) = reader {
            context.statistics.add(&reader.take_statistics());
        }

        let pr = ProcessResult::PessimisticLockRes { res: Ok(res) };
        let to_be_write = make_write_data(modifies, old_values);
        proof {
            assert(res_chain(v, its, states, outs));
        }

        Ok(WriteResult {
            ctx: self.ctx,
            to_be_write,
            rows: total_keys,
            pr,
            lock_info: encountered_locks,
            released_locks: ReleasedLocks::new(),
            new_acquired_locks,
            lock_guards: vec![],
            response_policy: ResponsePolicy::OnProposed,
            known_txn_status: vec![],
        })
    }
}

} // verus!

impl AcquirePessimisticLockResumed {
    pub fn from_lock_wait_entries(
        lock_wait_entries: impl IntoIterator<Item = Box<LockWaitEntry>>,
    ) -> TypedCommand<StorageResult<PessimisticLockResults>> {
        let items: Vec<_> = lock_wait_entries
            .into_iter()
            .map(|item| {
                assert!(item.key_cb.is_none());
                ResumedPessimisticLockItem {
                    key: item.key,
                    should_not_exist: item.should_not_exist,
                    params: item.parameters,
                    lock_wait_token: item.lock_wait_token,
                    req_states: item.req_states,
                }
            })
            .collect();

        assert!(!items.is_empty());
        let ctx = items[0].params.pb_ctx.clone();
        // TODO: May it cause problem by using the first one as the pb_ctx of the
        // Command?
        Self::new(items, ctx)
    }
}

#[cfg(test)]
mod tests {
    use crate::ports::tikv::shims::concurrency_manager::ConcurrencyManager;
    use crate::ports::tikv::shims::kvproto::kvrpcpb::Context;
    use rand::random;
    use crate::ports::tikv::storage::kv::Engine;
    use crate::ports::tikv::txn_types::TimeStamp;

    use super::*;
    use crate::ports::tikv::storage::{
        TestEngineBuilder,
        lock_manager::{MockLockManager, WaitTimeout},
        mvcc::tests::{must_locked, write},
        txn::{
            commands::pessimistic_rollback::tests::must_success as must_pessimistic_rollback,
            tests::{must_commit, must_pessimistic_locked, must_prewrite_put, must_rollback},
            txn_status_cache::TxnStatusCache,
        },
    };

    #[allow(clippy::vec_box)]
    fn must_success<E: Engine>(
        engine: &mut E,
        lock_wait_entries: Vec<Box<LockWaitEntry>>,
    ) -> PessimisticLockResults {
        let ctx = Context::default();
        let snapshot = engine.snapshot(Default::default()).unwrap();
        let cm = ConcurrencyManager::new(TimeStamp::zero());

        let items_info: Vec<_> = lock_wait_entries
            .iter()
            .map(|item| {
                (
                    item.lock_wait_token,
                    item.key.clone(),
                    item.parameters.clone(),
                    item.should_not_exist,
                )
            })
            .collect();

        let command = AcquirePessimisticLockResumed::from_lock_wait_entries(lock_wait_entries).cmd;
        let result = command
            .process_write(
                snapshot,
                WriteContext {
                    lock_mgr: &MockLockManager::new(),
                    concurrency_manager: cm,
                    extra_op: Default::default(),
                    statistics: &mut Default::default(),
                    async_apply_prewrite: false,
                    raw_ext: None,
                    txn_status_cache: Arc::new(TxnStatusCache::new_for_test()),
                },
            )
            .unwrap();
        let res = if let ProcessResult::PessimisticLockRes { res } = result.pr {
            res.unwrap()
        } else {
            panic!("unexpected process result: {:?}", result.pr);
        };

        // Check correctness of returned lock info.
        let mut lock_info_index = 0;
        for (i, res) in res.0.iter().enumerate() {
            if let PessimisticLockKeyResult::Waiting = res {
                let (token, key, params, should_not_exist) = &items_info[i];
                let lock_info: &WriteResultLockInfo = &result.lock_info[lock_info_index];
                lock_info_index += 1;

                assert_eq!(lock_info.lock_wait_token, *token);
                assert_eq!(&lock_info.key, key);
                assert_eq!(&lock_info.parameters, params);
                assert_eq!(lock_info.should_not_exist, *should_not_exist);
            }
        }
        assert_eq!(lock_info_index, result.lock_info.len());

        write(engine, &ctx, result.to_be_write.modifies);
        res
    }

    fn make_lock_waiting(
        key: &[u8],
        start_ts: impl Into<TimeStamp>,
        for_update_ts: impl Into<TimeStamp>,
        return_values: bool,
        check_existence: bool,
    ) -> Box<LockWaitEntry> {
        let start_ts = start_ts.into();
        let for_update_ts = for_update_ts.into();
        assert!(for_update_ts >= start_ts);
        let parameters = PessimisticLockParameters {
            pb_ctx: Context::default(),
            primary: key.to_vec(),
            start_ts,
            lock_ttl: 1000,
            for_update_ts,
            wait_timeout: Some(WaitTimeout::Millis(1000)),
            return_values,
            min_commit_ts: for_update_ts.next(),
            check_existence,
            is_first_lock: false,
            lock_only_if_exists: false,
            allow_lock_with_conflict: true,
        };

        let key = Key::from_raw(key);
        let lock_hash = key.gen_hash();
        let token = LockWaitToken(Some(random()));
        // The tests in this file doesn't need a valid req_state. Set a dummy value
        // here.
        let req_states = Arc::new(LockWaitContextSharedState::new_dummy(token, key.clone()));
        let entry = LockWaitEntry {
            key,
            lock_hash,
            parameters,
            should_not_exist: false,
            is_shared_lock: false,
            lock_wait_token: token,
            legacy_wake_up_index: Some(0),
            req_states,
            key_cb: None,
        };
        Box::new(entry)
    }

    #[test]
    fn test_acquire_pessimistic_lock_resumed() {
        let mut engine = TestEngineBuilder::new().build().unwrap();

        let res = must_success(
            &mut engine,
            vec![make_lock_waiting(b"k1", 10, 15, false, false)],
        );
        assert_eq!(res.0.len(), 1);
        res.0[0].assert_empty();
        must_pessimistic_locked(&mut engine, b"k1", 10, 15);
        must_pessimistic_rollback(&mut engine, b"k1", 10, 15);

        let res = must_success(
            &mut engine,
            vec![
                make_lock_waiting(b"k1", 20, 25, false, false),
                make_lock_waiting(b"k2", 20, 25, false, false),
                make_lock_waiting(b"k3", 21, 26, false, false),
            ],
        );
        assert_eq!(res.0.len(), 3);
        res.0.iter().for_each(|x| x.assert_empty());
        must_pessimistic_locked(&mut engine, b"k1", 20, 25);
        must_pessimistic_locked(&mut engine, b"k2", 20, 25);
        must_pessimistic_locked(&mut engine, b"k3", 21, 26);

        must_pessimistic_rollback(&mut engine, b"k1", 20, 25);
        must_pessimistic_rollback(&mut engine, b"k2", 20, 25);
        must_pessimistic_rollback(&mut engine, b"k3", 21, 26);

        must_prewrite_put(&mut engine, b"k1", b"v1", b"k1", 30);
        must_commit(&mut engine, b"k1", 30, 35);
        must_prewrite_put(&mut engine, b"k2", b"v2", b"k1", 30);
        must_prewrite_put(&mut engine, b"k3", b"v3", b"k3", 28);
        must_commit(&mut engine, b"k3", 28, 29);
        let res = must_success(
            &mut engine,
            vec![
                make_lock_waiting(b"k1", 31, 31, false, false),
                make_lock_waiting(b"k2", 32, 32, false, false),
                make_lock_waiting(b"k3", 33, 33, true, false),
                make_lock_waiting(b"k4", 34, 34, false, true),
                make_lock_waiting(b"k5", 35, 35, false, false),
            ],
        );
        assert_eq!(res.0.len(), 5);
        res.0[0].assert_locked_with_conflict(Some(b"v1"), 35);
        res.0[1].assert_waiting();
        res.0[2].assert_value(Some(b"v3"));
        res.0[3].assert_existence(false);
        res.0[4].assert_empty();
        must_pessimistic_locked(&mut engine, b"k1", 31, 35);
        must_locked(&mut engine, b"k2", 30);
        must_pessimistic_locked(&mut engine, b"k3", 33, 33);
        must_pessimistic_locked(&mut engine, b"k4", 34, 34);
        must_pessimistic_locked(&mut engine, b"k5", 35, 35);

        must_pessimistic_rollback(&mut engine, b"k1", 31, 35);
        must_pessimistic_rollback(&mut engine, b"k3", 33, 33);
        must_pessimistic_rollback(&mut engine, b"k4", 34, 34);
        must_pessimistic_rollback(&mut engine, b"k5", 35, 35);

        must_prewrite_put(&mut engine, b"k4", b"v4", b"k4", 40);
        must_prewrite_put(&mut engine, b"k6", b"v6", b"k4", 40);
        let res = must_success(
            &mut engine,
            vec![
                make_lock_waiting(b"k1", 41, 41, false, false),
                make_lock_waiting(b"k2", 41, 41, false, false),
                make_lock_waiting(b"k3", 42, 42, false, false),
                make_lock_waiting(b"k4", 42, 42, false, false),
                make_lock_waiting(b"k5", 43, 43, false, false),
                make_lock_waiting(b"k6", 43, 43, false, false),
            ],
        );
        assert_eq!(res.0.len(), 6);
        for &i in &[0, 2, 4] {
            res.0[i].assert_empty();
        }
        for &i in &[1, 3, 5] {
            res.0[i].assert_waiting();
        }
        must_pessimistic_locked(&mut engine, b"k1", 41, 41);
        must_pessimistic_locked(&mut engine, b"k3", 42, 42);
        must_pessimistic_locked(&mut engine, b"k5", 43, 43);

        must_pessimistic_rollback(&mut engine, b"k1", 41, 41);
        must_rollback(&mut engine, b"k2", 30, false);
        must_pessimistic_rollback(&mut engine, b"k3", 43, 43);
        must_rollback(&mut engine, b"k2", 40, false);
        must_pessimistic_rollback(&mut engine, b"k5", 45, 45);
        must_rollback(&mut engine, b"k2", 40, false);
    }
}
