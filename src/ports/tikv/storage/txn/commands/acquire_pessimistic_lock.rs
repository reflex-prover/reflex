//! Port of TiKV `src/storage/txn/commands/acquire_pessimistic_lock.rs` (pinned: third_party/tikv.lock, v8.5.8).
//! Seeded verbatim by scripts/port_seed_tikv.py (import re-anchoring, dropping the thiserror
//! derive and the declarations of unported modules only); every further edit is logged in
//! docs/ghost-log/tikv/port-audit.md.

// Copyright 2020 TiKV Project Authors. Licensed under Apache-2.0.

// #[PerformanceCriticalPath]
use vstd::prelude::*; // [port, T4c-H3f]
use crate::ports::tikv::surface::views::{MvccView, view_ok};
use crate::ports::tikv::surface::codec::is_encoded;
use crate::ports::tikv::storage::mvcc::reader::rwf;
use crate::ports::tikv::storage::mvcc::Result as MvccResult;
use crate::ports::tikv::storage::txn::actions::acquire_pessimistic_lock::acquire_step;
use crate::ports::tikv::storage::txn::commands::ContextFacts;
use crate::ports::tikv::txn_types::{OldValue, SharedLocks};
use crate::ports::tikv::shims::kvproto::kvrpcpb::{Context, LockInfo};
use crate::ports::tikv::shims::kvproto::kvrpcpb::ExtraOp;
use crate::ports::tikv::shims::resource_metering::record_network_out_bytes;
use crate::ports::tikv::storage::kv::Modify;
use crate::ports::tikv::txn_types::{Key, OldValues, TimeStamp, TxnExtra, insert_old_value_if_resolved};

use crate::ports::tikv::storage::{
    Error as StorageError, PessimisticLockKeyResult, ProcessResult, Result as StorageResult,
    Snapshot,
    kv::WriteData,
    lock_manager::{LockManager, WaitTimeout},
    mvcc::{Error as MvccError, ErrorInner as MvccErrorInner, MvccTxn, SnapshotReader},
    txn::{
        Error, ErrorInner, Result, acquire_pessimistic_lock,
        commands::{
            Command, CommandExt, ReaderWithStats, ReleasedLocks, ResponsePolicy, TypedCommand,
            WriteCommand, WriteContext, WriteResult, WriteResultLockInfo,
        },
    },
    types::{PessimisticLockParameters, PessimisticLockResults},
};

command! {
    /// Acquire a Pessimistic lock on the keys.
    ///
    /// This can be rolled back with a [`PessimisticRollback`](Command::PessimisticRollback) command.
    AcquirePessimisticLock:
        cmd_ty => StorageResult<PessimisticLockResults>,
        display => {
            "kv::command::acquirepessimisticlock keys({:?}) @ {} {} {} {:?} {} {} {} | {:?}",
            (keys, start_ts, lock_ttl, for_update_ts, wait_timeout, min_commit_ts,
                check_existence, lock_only_if_exists, ctx),
        }
        content => {
            /// The set of keys to lock.
            /// (Key, bool, bool) means (key, should_not_exist, is_shared_lock)
            keys: Vec<(Key, bool, bool)>,
            /// The primary lock. Secondary locks (from `keys`) will refer to the primary lock.
            primary: Vec<u8>,
            /// The transaction timestamp.
            start_ts: TimeStamp,
            /// The Time To Live of the lock, in milliseconds
            lock_ttl: u64,
            is_first_lock: bool,
            for_update_ts: TimeStamp,
            /// Time to wait for lock released in milliseconds when encountering locks.
            wait_timeout: Option<WaitTimeout>,
            /// If it is true, TiKV will return values of the keys if no error, so TiDB can cache the values for
            /// later read in the same transaction.
            return_values: bool,
            min_commit_ts: TimeStamp,
            check_existence: bool,
            lock_only_if_exists: bool,
            allow_lock_with_conflict: bool,
        }
        in_heap => {
            primary,
            keys,
        }
}

impl CommandExt for AcquirePessimisticLock {
    ctx!();
    tag!(acquire_pessimistic_lock);
    request_type!(KvPessimisticLock);
    ts!(start_ts);
    property!(can_be_pipelined);

    fn write_bytes(&self) -> usize {
        self.keys
            .iter()
            .map(|(key, ..)| key.as_encoded().len())
            .sum()
    }

    gen_lock!(keys: multiple(|x| &x.0));
}

verus! { // [port, T4c-H3f] the acquire command, with its certificate (`surface/couple.rs`: `AcquirePessimistic`)

/// [T4c-H3f] The `j`-th key's acquire, named for the induction: `acquire_step` at the snapshot's view (the action reads
/// the snapshot, not the buffer).
pub open spec fn acq_at(v: MvccView, keys: Seq<(Key, bool, bool)>, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64,
    fut: TimeStamp, min_commit_ts: TimeStamp, allow: bool, states: Seq<Seq<Modify>>,
    outs: Seq<MvccResult<(PessimisticLockKeyResult, OldValue)>>, j: int) -> bool
{
    acquire_step(v, keys[j].0.0@, start_ts, primary, ttl, fut, min_commit_ts, allow, states[j], states[j + 1], outs[j])
}

/// [T4c-H3f] The chain over every key, in order, from an empty buffer.
pub open spec fn acq_chain(v: MvccView, keys: Seq<(Key, bool, bool)>, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64,
    fut: TimeStamp, min_commit_ts: TimeStamp, allow: bool, states: Seq<Seq<Modify>>,
    outs: Seq<MvccResult<(PessimisticLockKeyResult, OldValue)>>) -> bool
{
    &&& states.len() == keys.len() + 1 && outs.len() == keys.len()
    &&& states[0].len() == 0
    &&& forall|j: int| 0 <= j < keys.len() ==> #[trigger] acq_at(v, keys, start_ts, primary, ttl, fut, min_commit_ts, allow, states, outs, j)
}

/// [T4c-H3f] The gate on an acquire request: the widened view; the request's `for_update_ts` at or above its start (the
/// client contract, as the action's); encoded, distinct keys; no shared lock requested (shared locks are outside the gate).
pub open spec fn acq_gate(keys: Seq<(Key, bool, bool)>, start_ts: TimeStamp, fut: TimeStamp, v: MvccView) -> bool {
    &&& view_ok(v) && fut.0 >= start_ts.0
    &&& forall|j: int| 0 <= j < keys.len() ==> is_encoded((#[trigger] keys[j]).0.0@) && !keys[j].2
    &&& forall|j: int, j2: int| 0 <= j < j2 < keys.len() ==> (#[trigger] keys[j]).0.0@ != (#[trigger] keys[j2]).0.0@
}

/// [port, T4c-H3f, T9-call] The multi-key `allow_lock_with_conflict` refusal, forwarded (`box_err!`: the verifier has no
/// `format!`).
#[verifier::external_body]
fn multi_key_conflict_error() -> Error {
    Error::from(ErrorInner::Other(box_err!(
        "multiple keys in a single request with allowed_lock_with_conflict set is not allowed"
    )))
}

/// [port, T4c-H3f, T9-call] `OldValues::default()` (a `HashMap`'s), forwarded.
#[verifier::external_body]
pub(super) fn old_values_default() -> OldValues { // [PL-6b, T9-vis] shared with the resumed acquire
    OldValues::default()
}

/// [port, T4c-H3f, T9-call] The waiter's record of the `KeyIsLocked` arm (`PessimisticLockParameters`,
/// `WriteResultLockInfo::new`), forwarded: the lock-wait queues are the gate's shim.
#[verifier::external_body]
fn waiter_lock_info(pb_ctx: &Context, primary: &Vec<u8>, start_ts: TimeStamp, lock_ttl: u64, for_update_ts: TimeStamp,
    wait_timeout: Option<WaitTimeout>, return_values: bool, min_commit_ts: TimeStamp, check_existence: bool,
    is_first_lock: bool, lock_only_if_exists: bool, allow_lock_with_conflict: bool, lock_info: LockInfo, k: Key,
    should_not_exist: bool, is_shared_lock: bool) -> WriteResultLockInfo
{
    let request_parameters = PessimisticLockParameters {
        pb_ctx: pb_ctx.clone(),
        primary: primary.clone(),
        start_ts,
        lock_ttl,
        for_update_ts,
        wait_timeout,
        return_values,
        min_commit_ts,
        check_existence,
        is_first_lock,
        lock_only_if_exists,
        allow_lock_with_conflict,
    };
    WriteResultLockInfo::new(lock_info, request_parameters, k, should_not_exist, is_shared_lock)
}

/// [port, T4c-H3f, T9-call] `res.0.clear(); res.push(PessimisticLockKeyResult::Waiting);` (the reply list is opaque to
/// the verifier), forwarded.
#[verifier::external_body]
fn results_waiting(res: &mut PessimisticLockResults) {
    res.0.clear();
    res.push(PessimisticLockKeyResult::Waiting);
}

/// [port, T4c-H3f, T9-call] The shared-lock arm's body (`NotInShrinkMode`), forwarded whole, the same steps in the same
/// order: dead under the gate (the action's error is never that variant), kept for fidelity.
#[verifier::external_body]
fn shrink_arm(txn: &mut MvccTxn, k: Key, mut shared_locks: SharedLocks, old_values: &mut OldValues,
    res: &mut PessimisticLockResults) -> Result<Option<LockInfo>>
{
    let locked_raw_key = k.to_raw()?;
    shared_locks.set_shrink_only();
    txn.clear();
    txn.put_shared_locks(k, &shared_locks, false);
    old_values.clear();
    res.0.clear();
    Ok(Some(shared_locks.into_lock_info(locked_raw_key)))
}

/// [port, T4c-H3f, T9-call] The reply when a lock was met and the request does not wait (`drain(..)`,
/// `as_mut().unwrap()`), forwarded.
#[verifier::external_body]
fn no_wait_reply(res: &mut StorageResult<PessimisticLockResults>, encountered_locks: &mut Vec<WriteResultLockInfo>,
    allow_lock_with_conflict: bool)
{
    let lock_info = encountered_locks.drain(..).next().unwrap().lock_info_pb;
    let err = StorageError::from(Error::from(MvccError::from(
        MvccErrorInner::KeyIsLocked(lock_info),
    )));
    if allow_lock_with_conflict {
        res.as_mut().unwrap().0[0] = PessimisticLockKeyResult::Failed(err.into())
    } else {
        *res = Err(err)
    }
}

/// [port, T4c-H3f, T9-call] `record_network_out_bytes(res.as_ref().map_or(0, |v| v.estimate_resp_size()))`, forwarded
/// (a metric).
#[verifier::external_body]
fn record_reply_size(res: &StorageResult<PessimisticLockResults>) {
    record_network_out_bytes(res.as_ref().map_or(0, |v| v.estimate_resp_size()));
}

impl<S: Snapshot, L: LockManager> WriteCommand<S, L> for AcquirePessimisticLock {
    open spec fn gate(&self, snapshot: S, ctx: ContextFacts) -> bool {
        acq_gate(self.keys@, self.start_ts, self.for_update_ts, snapshot.mvcc_view())
    }

    /// The certificate: the batch is empty (a lock met: the buffer cleared, the request waits or fails) or the chain of
    /// every key's acquire; the reply the keys' results; no status learnt.
    open spec fn cert(&self, snapshot: S, r: Result<WriteResult>) -> bool {
        r is Ok ==> {
            let wr = r.unwrap();
            &&& wr.to_be_write.modifies@.len() == 0
                || exists|states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(PessimisticLockKeyResult, OldValue)>>|
                    #[trigger] acq_chain(snapshot.mvcc_view(), self.keys@, self.start_ts, self.primary@, self.lock_ttl,
                        self.for_update_ts, self.min_commit_ts, self.allow_lock_with_conflict, states, outs)
                    && wr.to_be_write.modifies@ == states.last()
            &&& wr.pr is PessimisticLockRes
            &&& wr.known_txn_status@.len() == 0
        }
    }

    fn process_write(self, snapshot: S, context: WriteContext<'_, L>) -> (r: Result<WriteResult>) {
        let ghost v = snapshot.mvcc_view();
        let ghost ks = self.keys@;
        let ghost primary = self.primary@;
        if self.allow_lock_with_conflict && self.keys.len() > 1 {
            // Currently multiple keys with `allow_lock_with_conflict` set is not supported.
            return Err(multi_key_conflict_error()); // [port, T4c-H3f, T9-call] see `multi_key_conflict_error`
        }

        let (start_ts, ctx, keys) = (self.start_ts, self.ctx, self.keys);
        let mut txn = MvccTxn::new(start_ts, context.concurrency_manager);
        let mut reader = ReaderWithStats::new(
            SnapshotReader::new_with_ctx(start_ts, snapshot, &ctx),
            context.statistics,
        );

        let total_keys = keys.len();
        let mut res = PessimisticLockResults::with_capacity(total_keys);
        let mut encountered_locks = vec![];
        let mut updated_shared_lock_info = None;
        let need_old_value = context.extra_op == ExtraOp::ReadOldValue;
        let mut old_values = old_values_default(); // [port, T4c-H3f, T9-call] `OldValues::default()`
        // [port, T4c-H3f, T3] `for (k, should_not_exist, is_shared_lock) in keys { .. }` as an index loop over the keys
        // (the verifier's loops carry invariants; each entry's fields read out of the vector, the key cloned); the reader
        // reached as a field (`&mut reader.reader`: the `DerefMut` coercion made explicit, T9-call)
        let ghost mut states: Seq<Seq<Modify>> = seq![txn.modifies@];
        let ghost mut outs: Seq<MvccResult<(PessimisticLockKeyResult, OldValue)>> = Seq::empty();
        let ghost mut cleared = false;
        let mut idx: usize = 0;
        while idx < keys.len()
            invariant_except_break
                idx <= keys@.len(), keys@ == ks, !cleared,
                states.len() == idx + 1, outs.len() == idx, states.last() == txn.modifies@,
                forall|j: int| 0 <= j < idx ==> #[trigger] acq_at(v, ks, start_ts, primary, self.lock_ttl, self.for_update_ts,
                    self.min_commit_ts, self.allow_lock_with_conflict, states, outs, j),
            invariant
                acq_gate(ks, start_ts, self.for_update_ts, v), self.start_ts == start_ts, self.primary@ == primary,
                rwf(reader.reader.reader), reader.reader.reader.snapshot.mvcc_view() == v, reader.reader.start_ts == start_ts,
                txn.start_ts == start_ts, txn.locks_for_1pc@.len() == 0, states[0].len() == 0,
                updated_shared_lock_info is None,
            ensures
                cleared ==> txn.modifies@.len() == 0,
                !cleared ==> idx == keys@.len() && states.len() == idx + 1 && outs.len() == idx && states.last() == txn.modifies@
                    && forall|j: int| 0 <= j < idx ==> #[trigger] acq_at(v, ks, start_ts, primary, self.lock_ttl, self.for_update_ts,
                        self.min_commit_ts, self.allow_lock_with_conflict, states, outs, j),
            decreases keys@.len() - idx,
        {
            let k = keys[idx].0.clone();
            let should_not_exist = keys[idx].1;
            let is_shared_lock = keys[idx].2;
            let ghost before = txn.modifies@;
            let r = acquire_pessimistic_lock(
                &mut txn,
                &mut reader.reader,
                k.clone(),
                &self.primary,
                should_not_exist,
                self.lock_ttl,
                self.for_update_ts,
                self.return_values,
                self.check_existence,
                self.min_commit_ts,
                need_old_value,
                self.lock_only_if_exists,
                self.allow_lock_with_conflict,
                is_shared_lock,
            );
            proof {
                let ghost prev_s = states;
                let ghost prev_o = outs;
                outs = outs.push(r);
                states = states.push(txn.modifies@);
                assert(acq_at(v, ks, start_ts, primary, self.lock_ttl, self.for_update_ts, self.min_commit_ts,
                    self.allow_lock_with_conflict, states, outs, idx as int));
                assert forall|j: int| 0 <= j < idx implies #[trigger] acq_at(v, ks, start_ts, primary, self.lock_ttl,
                    self.for_update_ts, self.min_commit_ts, self.allow_lock_with_conflict, states, outs, j) by {
                    assert(acq_at(v, ks, start_ts, primary, self.lock_ttl, self.for_update_ts, self.min_commit_ts,
                        self.allow_lock_with_conflict, prev_s, prev_o, j));
                    assert(states[j] == prev_s[j] && states[j + 1] == prev_s[j + 1] && outs[j] == prev_o[j]);
                }
            }
            match r {
                Ok((key_res, old_value)) => {
                    res.push(key_res);
                    // MutationType is unknown in AcquirePessimisticLock stage.
                    insert_old_value_if_resolved(&mut old_values, k, txn.start_ts, old_value, None);
                }
                Err(MvccError(deref!(MvccErrorInner::KeyIsLocked(lock_info)))) => {
                    // [port, T4c-H3f, T9-call] the request's parameters and the waiter's record built by a forwarded
                    // helper (`waiter_lock_info`)
                    let lock_info = waiter_lock_info(&ctx, &self.primary, start_ts, self.lock_ttl, self.for_update_ts,
                        self.wait_timeout, self.return_values, self.min_commit_ts, self.check_existence, self.is_first_lock,
                        self.lock_only_if_exists, self.allow_lock_with_conflict, lock_info, k, should_not_exist,
                        is_shared_lock);
                    encountered_locks.push(lock_info);
                    // Do not lock previously succeeded keys.
                    txn.clear();
                    results_waiting(&mut res); // [port, T4c-H3f, T9-call] `res.0.clear(); res.push(Waiting);`
                    proof { cleared = true; }
                    break;
                }
                Err(MvccError(deref!(MvccErrorInner::NotInShrinkMode(shared_locks)))) => {
                    // [T4c-H3f] dead: the action's error is never the shared-lock refusal (`not_shrink`)
                    proof { assert(false); }
                    // [port, T4c-H3f, T9-call] the arm's body forwarded whole (`shrink_arm`)
                    updated_shared_lock_info = shrink_arm(&mut txn, k, shared_locks, &mut old_values, &mut res)?;
                    break;
                }
                Err(e) => return Err(Error::from(e)),
            }
            idx += 1;
        }

        let new_acquired_locks = txn.take_new_locks();
        let modifies = txn.into_modifies();

        let mut res = Ok(res);

        // If encountered lock and `wait_timeout` is `None` (which means no wait),
        // return error directly here.
        if !encountered_locks.is_empty() && self.wait_timeout.is_none() {
            // Mind the difference of the protocols of legacy requests and resumable
            // requests. For resumable requests (allow_lock_with_conflict ==
            // true), key errors are considered key by key instead of for the
            // whole request.
            no_wait_reply(&mut res, &mut encountered_locks, self.allow_lock_with_conflict); // [port, T4c-H3f, T9-call]
        }
        // Return KeyIsLocked when xlock encounters slock and tries to convert it to
        // shrink-only.
        if let Some(lock_info) = updated_shared_lock_info {
            res = Err(StorageError::from(Error::from(MvccError::from(
                MvccErrorInner::KeyIsLocked(lock_info),
            ))));
        }

        let rows = if res.is_ok() { total_keys } else { 0 };

        record_reply_size(&res); // [port, T4c-H3f, T9-call] see `record_reply_size`
        let pr = ProcessResult::PessimisticLockRes { res };

        let to_be_write = make_write_data(modifies, old_values);
        proof {
            if !cleared {
                assert(acq_chain(v, ks, start_ts, primary, self.lock_ttl, self.for_update_ts, self.min_commit_ts,
                    self.allow_lock_with_conflict, states, outs));
            }
        }

        Ok(WriteResult {
            ctx,
            to_be_write,
            rows,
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

pub(super) fn make_write_data(modifies: Vec<Modify>, old_values: OldValues) -> (r: WriteData)
    ensures r.modifies@ == modifies@,
{
    if !modifies.is_empty() {
        let extra = TxnExtra {
            old_values,
            // One pc status is unknown in AcquirePessimisticLock stage.
            one_pc: false,
            allowed_in_flashback: false,
        };
        WriteData::new(modifies, extra)
    } else {
        WriteData::default()
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use crate::ports::tikv::shims::concurrency_manager::ConcurrencyManager;
    use crate::ports::tikv::shims::kvproto::kvrpcpb;
    use crate::ports::tikv::txn_types::LockInfoExt;

    use super::*;
    use crate::ports::tikv::storage::{
        Engine, Statistics, TestEngineBuilder,
        lock_manager::MockLockManager,
        mvcc::tests::must_load_shared_lock,
        txn::{
            actions::{
                acquire_pessimistic_lock::tests::must_pessimistic_locked,
                tests::{must_prewrite_delete, must_prewrite_lock, must_prewrite_put},
            },
            commands::test_util::pessimistic_lock,
            tests::{must_commit, must_rollback},
            txn_status_cache::TxnStatusCache,
        },
    };

    impl PartialEq for PessimisticLockKeyResult {
        fn eq(&self, other: &Self) -> bool {
            match (self, other) {
                (Self::Empty, Self::Empty) => true,
                (Self::Value(a), Self::Value(b)) => a == b,
                (Self::Existence(a), Self::Existence(b)) => a == b,
                (
                    Self::LockedWithConflict {
                        value: v1,
                        conflict_ts: ts1,
                    },
                    Self::LockedWithConflict {
                        value: v2,
                        conflict_ts: ts2,
                    },
                ) => v1 == v2 && ts1 == ts2,
                (Self::Waiting, Self::Waiting) => true,
                (Self::Failed(a), Self::Failed(b)) => format!("{:?}", a) == format!("{:?}", b),
                _ => false,
            }
        }
    }

    #[test]
    fn test_pessimistic_with_return_values() {
        let mut engine = TestEngineBuilder::new().build().unwrap();
        let mut statistics = Statistics::default();

        let k1 = b"k1";
        let k2 = b"k2";
        let k3 = b"k3";
        let k4 = b"k4";
        let k5 = b"k5";

        let v1 = b"v1";
        let v2 = b"v2";
        let v3 = b"v3";

        // MVCC Versions
        // commit_ts  writes
        // 20         k1: put(v1)  k2: put(v1) k3: put(v1)    k4: put(v1)
        // 40         k1: put(v2)  k2: put(v2) k3: delete     k4: delete
        // 50         k1: rollback             k3: rollback
        // 60                      k2: lock                   k4: lock
        // values:    k1: v2       k2: v2      k3: -          k4: -          k5: -

        // version 20
        for k in [k1, k2, k3, k4] {
            must_prewrite_put(&mut engine, k, v1, k1, 10);
        }
        for k in [k1, k2, k3, k4] {
            must_commit(&mut engine, k, 10, 20);
        }
        // version 40
        for k in [k1, k2] {
            must_prewrite_put(&mut engine, k, v2, k1, 30);
        }
        for k in [k3, k4] {
            must_prewrite_delete(&mut engine, k, k1, 30);
        }
        for k in [k1, k2, k3, k4] {
            must_commit(&mut engine, k, 30, 40);
        }
        // version 50
        for k in [k1, k3] {
            must_prewrite_put(&mut engine, k, v3, k1, 50);
        }
        for k in [k1, k3] {
            must_rollback(&mut engine, k, 50, false)
        }
        // version 60
        for k in [k2, k4] {
            must_prewrite_lock(&mut engine, k, v2, 51);
        }
        for k in [k2, k4] {
            must_commit(&mut engine, k, 51, 60);
        }

        for start_ts in [15, 25, 35, 45, 55, 65] {
            let for_update_ts = start_ts + 50;
            let pk = k1.to_vec();
            let keys = vec![k1, k2, k3, k4, k5];
            let expects: Vec<PessimisticLockKeyResult> = [Some(v2), Some(v2), None, None, None]
                .iter()
                .map(|v| PessimisticLockKeyResult::Value(v.map(|b| b.to_vec())))
                .collect();
            let res = pessimistic_lock(
                &mut engine,
                &mut statistics,
                keys.clone()
                    .into_iter()
                    .map(|k| (k.as_ref(), false))
                    .collect(),
                pk,
                start_ts,
                for_update_ts,
                true,
            );
            assert_eq!(res.0, expects);
            for key in keys.clone() {
                must_pessimistic_locked(&mut engine, key, start_ts, for_update_ts);
            }
            for key in keys.clone() {
                must_rollback(&mut engine, key, start_ts, false)
            }

            // single key lock test
            let start_ts = start_ts + 1;
            let for_update_ts = start_ts + 50;
            for (i, key) in keys.clone().into_iter().enumerate() {
                let pk = key.to_vec();
                let keys = vec![(key.as_ref(), false)];
                let expect = &expects[i];
                let res = pessimistic_lock(
                    &mut engine,
                    &mut statistics,
                    keys,
                    pk,
                    start_ts,
                    for_update_ts,
                    true,
                );
                assert_eq!(res.0.len(), 1);
                assert_eq!(&res.0[0], expect);
                must_pessimistic_locked(&mut engine, key, start_ts, for_update_ts);
            }
            for key in keys {
                must_rollback(&mut engine, key, start_ts, false);
            }
        }
    }

    #[test]
    fn test_shared_locks() {
        let mut engine = TestEngineBuilder::new().build().unwrap();
        let mut statistics = Statistics::default();
        let pk = b"shared-lock-pk";
        let key = b"shared-lock";
        let ctx = kvrpcpb::Context::default();

        // Acquire slock and write to engine.
        let res = must_process_acquire_pessimistic_cmd(
            &mut engine,
            &mut statistics,
            ctx.clone(),
            5,
            5,
            pk,
            key,
            true,
        );
        engine.write(&ctx, res.to_be_write).unwrap();

        // Acquire another slock on the same key, which should succeed since the slock
        // is not shrink-only.
        let res = must_process_acquire_pessimistic_cmd(
            &mut engine,
            &mut statistics,
            ctx.clone(),
            7,
            7,
            pk,
            key,
            true,
        );
        engine.write(&ctx, res.to_be_write).unwrap();

        // Acquire xlock on the same key, which should persist updated slock and return
        // KeyIsLocked.
        let res = must_process_acquire_pessimistic_cmd(
            &mut engine,
            &mut statistics,
            ctx.clone(),
            10,
            10,
            pk,
            key,
            false,
        );
        assert!(res.lock_info.is_empty());
        assert!(!res.to_be_write.modifies.is_empty());
        let lock_info = res
            .pr
            .get_key_lock_info()
            .expect("expected shared lock info");
        assert!(lock_info.is_shared_lock());

        // Write updated slock back to engine.
        engine.write(&ctx, res.to_be_write).unwrap();
        let shared_locks = must_load_shared_lock(&mut engine, key);
        assert!(shared_locks.is_shrink_only());

        // Acquire xlock again on the same key, which should trigger lock waiting.
        let res = must_process_acquire_pessimistic_cmd(
            &mut engine,
            &mut statistics,
            ctx.clone(),
            12,
            12,
            pk,
            key,
            false,
        );
        assert!(!res.lock_info.is_empty());
        assert!(res.to_be_write.modifies.is_empty());
        match &res.pr {
            ProcessResult::PessimisticLockRes { res } => {
                let res = res.as_ref().unwrap();
                assert_eq!(res.0.len(), 1);
                assert_eq!(res.0[0], PessimisticLockKeyResult::Waiting);
            }
            _ => panic!("unexpected process result"),
        }

        // Acquire slock on the same key, which should also trigger lock waiting.
        let res = must_process_acquire_pessimistic_cmd(
            &mut engine,
            &mut statistics,
            ctx.clone(),
            15,
            15,
            pk,
            key,
            true,
        );
        assert!(!res.lock_info.is_empty());
        assert!(res.to_be_write.modifies.is_empty());
        match &res.pr {
            ProcessResult::PessimisticLockRes { res } => {
                let res = res.as_ref().unwrap();
                assert_eq!(res.0.len(), 1);
                assert_eq!(res.0[0], PessimisticLockKeyResult::Waiting);
            }
            _ => panic!("unexpected process result"),
        }
    }

    fn must_process_acquire_pessimistic_cmd<E: Engine>(
        engine: &mut E,
        statistics: &mut Statistics,
        ctx: kvrpcpb::Context,
        start_ts: u64,
        for_update_ts: u64,
        pk: &[u8],
        key: &[u8],
        shared: bool,
    ) -> WriteResult {
        let snap = engine.snapshot(Default::default()).unwrap();
        let concurrency_manager = ConcurrencyManager::new(start_ts.into());
        let cmd = AcquirePessimisticLock::new(
            vec![(Key::from_raw(key), false, shared)],
            pk.to_vec(),
            start_ts.into(),
            3000,
            false,
            for_update_ts.into(),
            Some(WaitTimeout::Default),
            false,
            TimeStamp::zero(),
            false,
            false,
            false,
            ctx,
        );
        let context = WriteContext {
            lock_mgr: &MockLockManager::new(),
            concurrency_manager,
            extra_op: ExtraOp::Noop,
            statistics,
            async_apply_prewrite: false,
            raw_ext: None,
            txn_status_cache: Arc::new(TxnStatusCache::new_for_test()),
        };
        cmd.cmd.process_write(snap, context).unwrap()
    }
}
