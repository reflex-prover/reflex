//! Port of TiKV `src/storage/txn/actions/prewrite.rs` (pinned: third_party/tikv.lock, v8.5.8).
//! Seeded verbatim by scripts/port_seed_tikv.py (import re-anchoring, dropping the thiserror
//! derive and the declarations of unported modules only); every further edit is logged in
//! docs/ghost-log/tikv/port-audit.md.

// Copyright 2020 TiKV Project Authors. Licensed under Apache-2.0.

// #[PerformanceCriticalPath]
use std::cmp;
use vstd::prelude::*;
use crate::ports::tikv::surface::codec::{is_encoded, dec_key, with_ts, lock_of, axiom_with_ts, axiom_lock_bytes_len, short_len, LOCK_BYTES_OVERHEAD, sec_bytes, lemma_sec_bytes_nonneg};
use crate::ports::tikv::shims::concurrency_manager::{cm_lock_key, cm_lock_slot, slot_max_ts, slot_set, cm_unlock_slot}; // [T3b-2]
use crate::ports::tikv::surface::views::{MvccView, view_ok, lock_at, write_at, has_version, write_matches};
use crate::ports::tikv::surface::couple::rolls_back;
use crate::ports::tikv::surface::host_types::features_enabled;
use crate::ports::tikv::storage::mvcc::reader::{rwf, load_lock_result, seek_write_result};
use crate::ports::tikv::storage::mvcc::{buffer_frame, appended_put};
use crate::ports::tikv::storage::kv::{Modify, cf_size};
use crate::ports::tikv::shims::engine_traits::{CF_LOCK, CF_DEFAULT};
use crate::ports::tikv::shims::kvproto::kvrpcpb::{
    self, Assertion, AssertionLevel,
    PrewriteRequestPessimisticAction::{self, *},
    WriteConflictReason,
};
use crate::ports::tikv::shims::tikv_util::Either;
use crate::ports::tikv::txn_types::{
    Key, LastChange, Mutation, MutationType, OldValue, SharedLocks, TimeStamp, Value, Write,
    WriteType, is_short_value,
};

use crate::ports::tikv::storage::{
    Snapshot,
    mvcc::{
        Error, ErrorInner, Lock, LockType, MvccTxn, PessimisticLockNotFoundReason, Result,
        SnapshotReader,
        metrics::{
            MVCC_CONFLICT_COUNTER, MVCC_DUPLICATE_CMD_COUNTER_VEC,
            MVCC_PREWRITE_ASSERTION_PERF_COUNTER_VEC,
        },
    },
    txn::{
        LockInfo,
        actions::{check_data_constraint::check_data_constraint, common::next_last_change_info},
        sched_pool::tls_can_enable,
        scheduler::LAST_CHANGE_TS,
    },
};

verus! { // [port, T-slice] the prewrite of one mutation, with its certificate (`surface/couple.rs`)

broadcast use axiom_with_ts, axiom_lock_bytes_len, crate::ports::tikv::storage::mvcc::group_error_not_shrink; // [F-WR] the error kinds

/// [T-slice] The gate on a prewrite call (`gate.md` G1, G3): an optimistic two-phase transaction without old values
/// or assertions; no shared lock; the host's feature switch off (H1). [T4c-5b] Or a pessimistic transaction's
/// two-phase prewrite of a key it checks (`DoPessimisticCheck`), at a `for_update_ts` at or above its start (the client
/// contract); its async and one-phase prewrites and the unchecked keys (`SkipPessimisticCheck`) stay outside.
pub open spec fn prewrite_gate(props: TransactionProperties<'_>, m: Mutation, secondary_keys: Option<Vec<Vec<u8>>>,
    action: PrewriteRequestPessimisticAction, expected_for_update_ts: Option<TimeStamp>, generation: u64) -> bool
{
    &&& !props.need_old_value
    &&& props.assertion_level == AssertionLevel::Off
    // [T3b-2] classic (no secondaries, two-phase) or async commit (secondaries, `CommitKind::Async`); [1PC-1] or one-phase
    // commit (no secondaries, `CommitKind::OnePc`)
    &&& ((secondary_keys is None && props.commit_kind is TwoPc) || (secondary_keys is Some && props.commit_kind is Async)
        || (secondary_keys is None && props.commit_kind is OnePc))
    &&& ((props.kind is Optimistic && action == PrewriteRequestPessimisticAction::SkipPessimisticCheck && expected_for_update_ts is None)
        || (props.kind is Pessimistic && action == PrewriteRequestPessimisticAction::DoPessimisticCheck // [T4c-5b]
            // [T4d-1] two-phase or async commit; [T4d-5a] or one-phase commit
            && ((secondary_keys is None && props.commit_kind is TwoPc) || (secondary_keys is Some && props.commit_kind is Async)
                || (secondary_keys is None && props.commit_kind is OnePc))
            && props.kind->Pessimistic_0.0 >= props.start_ts.0 && props.kind->Pessimistic_0.0 < u64::MAX))
    &&& generation == 0
    &&& !(m is SharedLock)
    &&& props.start_ts.0 > 0 && props.start_ts.0 < u64::MAX // a TSO timestamp ([T3b-2] below the maximum: `.next()`)
    &&& !features_enabled()
}

/// [T3b-2] The secondaries a prewrite carries, as sequences (`None`: a classic prewrite).
pub open spec fn secs(sk: Option<Vec<Vec<u8>>>) -> Option<Seq<Seq<u8>>> {
    match sk { None => None, Some(v) => Some(v@.map(|i: int, x: Vec<u8>| x@)) }
}

/// [T3b-2] The bytes the secondaries add to a lock record (an upper bound: 0 without them).
pub open spec fn sec_bytes_opt(sk: Option<Vec<Vec<u8>>>) -> int {
    match sk { None => 0, Some(v) => sec_bytes(v@) }
}

/// [T3b-2] The secondaries' sequence (empty without them), for the size bound.
pub open spec fn sec_bytes_arg(sk: Option<Vec<Vec<u8>>>) -> Seq<Vec<u8>> {
    match sk { None => Seq::empty(), Some(v) => v@ }
}

/// [T3b-2] `r` is the fallback error of the async path (`CommitTsTooLarge`).
pub open spec fn too_large<T>(r: Result<T>) -> bool {
    r is Err && (*r->Err_0.0) is CommitTsTooLarge
}

/// The lock kind a mutation takes (`LockType::from_mutation`).
pub open spec fn lock_type_of(m: Mutation) -> Option<LockType> {
    match m {
        Mutation::Put(..) | Mutation::Insert(..) => Some(LockType::Put),
        Mutation::Delete(..) => Some(LockType::Delete),
        Mutation::Lock(..) | Mutation::SharedLock(..) => Some(LockType::Lock),
        Mutation::CheckNotExists(..) => None,
    }
}

/// A long value: not inlined in the lock, written to the default CF at `(key, start_ts)`.
pub open spec fn long_value(value: Option<Value>) -> bool { value is Some && value.unwrap()@.len() > 255 }

/// [1PC-2] The bytes a long value charges the batch (nothing for a short one): what a pending one-phase step costs.
pub open spec fn value_cost(kb: Seq<u8>, value: Option<Value>) -> int {
    if long_value(value) { cf_size(CF_DEFAULT) + kb.len() + 8 + value.unwrap()@.len() } else { 0 }
}

/// The lock record a prewrite writes (`write_lock`): the mutation's kind, the primary, the start timestamp, the
/// TTL, a short value inline, the size, the minimum and the source; none of the excluded features.
pub open spec fn lock_shape(l: Lock, lock_type: LockType, primary: Seq<u8>, start_ts: TimeStamp, ttl: u64, value: Option<Value>,
    txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64) -> bool
{
    &&& l.lock_type == lock_type && l.primary@ == primary && l.ts == start_ts && l.ttl == ttl
    &&& (l.short_value is Some <==> (value is Some && !long_value(value)))
    &&& (l.short_value is Some ==> l.short_value.unwrap()@ == value.unwrap()@)
    &&& l.for_update_ts.0 == 0 && l.txn_size == txn_size && l.min_commit_ts == min_commit_ts
    &&& !l.use_async_commit && !l.use_one_pc && l.secondaries@.len() == 0 && l.rollback_ts@.len() == 0
    &&& l.last_change == LastChange::Unknown && l.txn_source == txn_source && l.generation == 0
}

/// The batch gained a prewrite's entries for `kb`: the long value (if any), then the lock, of the given shape.
pub open spec fn lock_batch(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, lock_type: LockType, primary: Seq<u8>,
    start_ts: TimeStamp, ttl: u64, value: Option<Value>, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64) -> bool
{
    let n = old.len() as int;
    let lk = if long_value(value) { n + 1 } else { n };
    &&& new.len() == lk + 1
    &&& (if long_value(value) {
            &&& new == old.push(new[n]).push(new[n + 1])
            &&& new[n] is Put && new[n]->Put_0@ == CF_DEFAULT@ && new[n]->Put_1.0@ == with_ts(kb, start_ts.0 as int)
            &&& new[n]->Put_2@ == value.unwrap()@
        } else {
            new == old.push(new[n])
        })
    &&& new[lk] is Put && new[lk]->Put_0@ == CF_LOCK@ && new[lk]->Put_1.0@ == kb
    &&& lock_of(new[lk]->Put_2@) is Some
    &&& lock_shape(lock_of(new[lk]->Put_2@).unwrap(), lock_type, primary, start_ts, ttl, value, txn_size, min_commit_ts, txn_source)
}

/// [T4c-5b] A pessimistic transaction's prewrite record: `lock_shape`'s clauses but the TTL, the minimum and the
/// `for_update_ts`, which the conversion takes from the request and the lock it converts (stated by the caller).
pub open spec fn lock_shape_pfree(l: Lock, lock_type: LockType, primary: Seq<u8>, start_ts: TimeStamp, value: Option<Value>,
    txn_size: u64, txn_source: u64) -> bool
{
    &&& l.lock_type == lock_type && l.primary@ == primary && l.ts == start_ts
    &&& (l.short_value is Some <==> (value is Some && !long_value(value)))
    &&& (l.short_value is Some ==> l.short_value.unwrap()@ == value.unwrap()@)
    &&& l.txn_size == txn_size
    &&& !l.use_async_commit && !l.use_one_pc && l.secondaries@.len() == 0 && l.rollback_ts@.len() == 0
    &&& l.last_change == LastChange::Unknown && l.txn_source == txn_source && l.generation == 0
}

/// [T4c-5b] The index of the lock entry a prewrite batch ends with (after the long value, if any).
pub open spec fn lock_idx(old: Seq<Modify>, value: Option<Value>) -> int {
    if long_value(value) { old.len() + 1int } else { old.len() as int }
}

/// [T4c-5b] The lock record a pessimistic prewrite's batch carries.
pub open spec fn batch_lock(old: Seq<Modify>, new: Seq<Modify>, value: Option<Value>) -> Lock {
    lock_of(new[lock_idx(old, value)]->Put_2@).unwrap()
}

/// [T4c-5b] The batch gained a pessimistic prewrite's entries for `kb`: as `lock_batch`, the record of `lock_shape_pfree`.
pub open spec fn lock_batch_p(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, lock_type: LockType, primary: Seq<u8>,
    start_ts: TimeStamp, value: Option<Value>, txn_size: u64, txn_source: u64) -> bool
{
    let n = old.len() as int;
    let lk = lock_idx(old, value);
    &&& new.len() == lk + 1
    &&& (if long_value(value) {
            &&& new == old.push(new[n]).push(new[n + 1])
            &&& new[n] is Put && new[n]->Put_0@ == CF_DEFAULT@ && new[n]->Put_1.0@ == with_ts(kb, start_ts.0 as int)
            &&& new[n]->Put_2@ == value.unwrap()@
        } else {
            new == old.push(new[n])
        })
    &&& new[lk] is Put && new[lk]->Put_0@ == CF_LOCK@ && new[lk]->Put_1.0@ == kb
    &&& lock_of(new[lk]->Put_2@) is Some
    &&& lock_shape_pfree(lock_of(new[lk]->Put_2@).unwrap(), lock_type, primary, start_ts, value, txn_size, txn_source)
}

/// [T4d-1] A pessimistic transaction's async-commit record: `lock_shape_pfree`'s fields with the async flag and the
/// secondaries (the TTL, the minimum and the `for_update_ts` stated by the step).
pub open spec fn lock_shape_apfree(l: Lock, lock_type: LockType, primary: Seq<u8>, start_ts: TimeStamp, value: Option<Value>,
    txn_size: u64, txn_source: u64, secondaries: Seq<Seq<u8>>) -> bool
{
    &&& l.lock_type == lock_type && l.primary@ == primary && l.ts == start_ts
    &&& (l.short_value is Some <==> (value is Some && !long_value(value)))
    &&& (l.short_value is Some ==> l.short_value.unwrap()@ == value.unwrap()@)
    &&& l.txn_size == txn_size
    &&& l.use_async_commit && !l.use_one_pc && l.secondaries@.map(|i: int, x: Vec<u8>| x@) == secondaries && l.rollback_ts@.len() == 0
    &&& l.last_change == LastChange::Unknown && l.txn_source == txn_source && l.generation == 0
}

/// [T4d-1] `lock_batch_p` for a pessimistic transaction's async-commit record.
pub open spec fn lock_batch_ap(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, lock_type: LockType, primary: Seq<u8>,
    start_ts: TimeStamp, value: Option<Value>, txn_size: u64, txn_source: u64, secondaries: Seq<Seq<u8>>) -> bool
{
    let n = old.len() as int;
    let lk = lock_idx(old, value);
    &&& new.len() == lk + 1
    &&& (if long_value(value) {
            &&& new == old.push(new[n]).push(new[n + 1])
            &&& new[n] is Put && new[n]->Put_0@ == CF_DEFAULT@ && new[n]->Put_1.0@ == with_ts(kb, start_ts.0 as int)
            &&& new[n]->Put_2@ == value.unwrap()@
        } else {
            new == old.push(new[n])
        })
    &&& new[lk] is Put && new[lk]->Put_0@ == CF_LOCK@ && new[lk]->Put_1.0@ == kb
    &&& lock_of(new[lk]->Put_2@) is Some
    &&& lock_shape_apfree(lock_of(new[lk]->Put_2@).unwrap(), lock_type, primary, start_ts, value, txn_size, txn_source, secondaries)
}

/// [T4c-5b] What the amend found (`amend_pessimistic_lock`): every version of the key below the start.
pub open spec fn amend_facts(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp) -> bool {
    forall|c: int| #[trigger] has_version(v, kb, c) ==> c < start_ts.0
}

/// [T4c-5b] What a pessimistic transaction's prewrite of `kb` reports (`DoPessimisticCheck`, two-phase): its own prewrite
/// lock there — a duplicate, nothing written; its own pessimistic lock — converted: the record at the larger TTL,
/// minimum and `for_update_ts` of the request's and the lock's (one of the two for the TTL and the `for_update_ts`, the
/// larger for the minimum); no lock — amended (every version below the start), the record at the request's. An error
/// writes nothing. [T4d-1] `sec`: the secondaries of an async-commit request (`None`: two-phase); the async record
/// carries the computed minimum, above the start, the request's `for_update_ts` and the two-phase minimum; the fallback
/// (`CommitTsTooLarge`) writes the two-phase record and reports the error. [F-WR] Any other error is not `CommitTsTooLarge`.
pub open spec fn prewrite_step_pess(v: MvccView, kb: Seq<u8>, m: Mutation, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64,
    txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fut: TimeStamp, sec: Option<Seq<Seq<u8>>>, old: Seq<Modify>, new: Seq<Modify>,
    r: Result<(TimeStamp, OldValue)>) -> bool
{
    let l0 = lock_at(v, kb).unwrap();
    let own = lock_at(v, kb) is Some && l0.ts == start_ts;
    let rec = batch_lock(old, new, m.spec_value());
    &&& (r is Ok ==> {
        if own && l0.lock_type != LockType::Pessimistic {
            &&& new == old
            &&& r.unwrap().0 == (if l0.use_async_commit { l0.min_commit_ts } else { TimeStamp(0) })
        } else if sec is None {
            &&& r.unwrap().0.0 == 0
            &&& pess_rec_2pc(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, old, new)
        } else {
            &&& !(m is CheckNotExists)
            &&& (!own ==> lock_at(v, kb) is None && amend_facts(v, kb, start_ts))
            &&& lock_batch_ap(old, new, kb, lock_type_of(m).unwrap(), primary, start_ts, m.spec_value(), txn_size, txn_source, sec.unwrap())
            &&& r.unwrap().0.0 > start_ts.0 && r.unwrap().0.0 > fut.0 && r.unwrap().0.0 >= pess_min(v, kb, start_ts, min_commit_ts)
            &&& (own ==> r.unwrap().0.0 > l0.for_update_ts.0) // [fix T-4] above the converted lock's `for_update_ts`
            &&& rec.min_commit_ts == r.unwrap().0
            &&& (own ==> (rec.ttl == ttl || rec.ttl == l0.ttl) && (rec.for_update_ts == fut || rec.for_update_ts == l0.for_update_ts))
            &&& (!own ==> rec.ttl == ttl && rec.for_update_ts == fut)
        }
    })
    &&& (r is Err ==> (new == old && !too_large(r)) // [F-WR] an error that wrote nothing is not the fallback's
        || (sec is Some && too_large(r) && !(own && l0.lock_type != LockType::Pessimistic)
            && pess_rec_2pc(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, old, new)))
}

/// [T4d-1] The two-phase minimum of a converted or amended record: the larger of the request's and the lock's (the
/// request's for an amended one).
pub open spec fn pess_min(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, min_commit_ts: TimeStamp) -> int {
    let l0 = lock_at(v, kb).unwrap();
    if lock_at(v, kb) is Some && l0.ts == start_ts && min_commit_ts.0 < l0.min_commit_ts.0 { l0.min_commit_ts.0 as int } else { min_commit_ts.0 as int }
}

/// [T4d-1] The two-phase record a pessimistic prewrite writes (converted or amended), as `prewrite_step_pess` stated it
/// before T4d: also the async request's fallback.
pub open spec fn pess_rec_2pc(v: MvccView, kb: Seq<u8>, m: Mutation, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64,
    txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fut: TimeStamp, old: Seq<Modify>, new: Seq<Modify>) -> bool
{
    let l0 = lock_at(v, kb).unwrap();
    let own = lock_at(v, kb) is Some && l0.ts == start_ts;
    let rec = batch_lock(old, new, m.spec_value());
    &&& !(m is CheckNotExists)
    &&& (!own ==> lock_at(v, kb) is None && amend_facts(v, kb, start_ts))
    &&& lock_batch_p(old, new, kb, lock_type_of(m).unwrap(), primary, start_ts, m.spec_value(), txn_size, txn_source)
    &&& (own ==> (rec.ttl == ttl || rec.ttl == l0.ttl)
        && rec.min_commit_ts.0 == (if min_commit_ts.0 >= l0.min_commit_ts.0 { min_commit_ts.0 } else { l0.min_commit_ts.0 })
        && (rec.for_update_ts == fut || rec.for_update_ts == l0.for_update_ts))
    &&& (!own ==> rec.ttl == ttl && rec.min_commit_ts == min_commit_ts && rec.for_update_ts == fut)
}

/// [T4d-5a] A pessimistic transaction's one-phase lock as `write_lock` keeps it pending: `lock_shape_1pc`'s clauses but the
/// TTL and the `for_update_ts` (the conversion's, stated apart as `lock_shape_pfree`'s).
pub open spec fn lock_shape_1pc_p(l: Lock, lock_type: LockType, primary: Seq<u8>, start_ts: TimeStamp, value: Option<Value>,
    txn_size: u64, min: TimeStamp, txn_source: u64) -> bool
{
    &&& l.lock_type == lock_type && l.primary@ == primary && l.ts == start_ts
    &&& (l.short_value is Some <==> (value is Some && !long_value(value)))
    &&& (l.short_value is Some ==> l.short_value.unwrap()@ == value.unwrap()@)
    &&& l.txn_size == txn_size && l.min_commit_ts == min
    &&& !l.use_async_commit && l.use_one_pc && l.secondaries@.len() == 0 && l.rollback_ts@.len() == 0
    &&& l.last_change == LastChange::Unknown && l.txn_source == txn_source && l.generation == 0
}

/// [T4d-5a] The pending locks gained `kb`'s, of the pessimistic one-phase shape with the minimum `min`; its flag (`rm`):
/// the transaction's pessimistic lock to remove at the commit (a conversion; an amend has none).
pub open spec fn pending_1pc_p(old: Seq<(Key, Lock, bool)>, new: Seq<(Key, Lock, bool)>, kb: Seq<u8>, lock_type: LockType, primary: Seq<u8>,
    start_ts: TimeStamp, value: Option<Value>, txn_size: u64, min: TimeStamp, txn_source: u64, rm: bool) -> bool
{
    &&& new.len() == old.len() + 1 && new == old.push(new.last())
    &&& new.last().0.0@ == kb && new.last().2 == rm
    &&& lock_shape_1pc_p(new.last().1, lock_type, primary, start_ts, value, txn_size, min, txn_source)
}

/// [T4d-5a] What a pessimistic transaction's one-phase prewrite of `kb` reports (`DoPessimisticCheck`, `CommitKind::OnePc`):
/// as `prewrite_step_pess`'s async step, but the lock is kept pending (`pending_1pc_p`, flagged when it converts the
/// transaction's pessimistic lock) and the batch gains the long value alone; a duplicate as there (its record's minimum, 0
/// for a two-phase one: the command reads it as a fallback); the fallback (`CommitTsTooLarge`) writes the two-phase record
/// and keeps nothing pending.
pub open spec fn prewrite_step_pess_1pc(v: MvccView, kb: Seq<u8>, m: Mutation, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64,
    txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fut: TimeStamp, old: Seq<Modify>, new: Seq<Modify>,
    oldp: Seq<(Key, Lock, bool)>, newp: Seq<(Key, Lock, bool)>, r: Result<(TimeStamp, OldValue)>) -> bool
{
    let l0 = lock_at(v, kb).unwrap();
    let own = lock_at(v, kb) is Some && l0.ts == start_ts;
    let pl = newp.last().1;
    &&& (r is Ok ==> {
        if own && l0.lock_type != LockType::Pessimistic {
            &&& new == old && newp == oldp
            &&& r.unwrap().0 == (if l0.use_async_commit { l0.min_commit_ts } else { TimeStamp(0) })
        } else {
            &&& !(m is CheckNotExists)
            &&& (!own ==> lock_at(v, kb) is None && amend_facts(v, kb, start_ts))
            &&& value_batch(old, new, kb, start_ts, m.spec_value())
            &&& pending_1pc_p(oldp, newp, kb, lock_type_of(m).unwrap(), primary, start_ts, m.spec_value(), txn_size, r.unwrap().0, txn_source, own)
            &&& r.unwrap().0.0 > start_ts.0 && r.unwrap().0.0 > fut.0 && r.unwrap().0.0 >= pess_min(v, kb, start_ts, min_commit_ts)
            &&& (own ==> r.unwrap().0.0 > l0.for_update_ts.0) // [fix T-4] above the converted lock's `for_update_ts`
            &&& (own ==> (pl.ttl == ttl || pl.ttl == l0.ttl) && (pl.for_update_ts == fut || pl.for_update_ts == l0.for_update_ts))
            &&& (!own ==> pl.ttl == ttl && pl.for_update_ts == fut)
        }
    })
    &&& (r is Err ==> newp == oldp && ((new == old && !too_large(r)) // [F-WR]
        || (too_large(r) && !(own && l0.lock_type != LockType::Pessimistic)
            && pess_rec_2pc(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, old, new))))
}

/// [T3b-2] An async-commit lock record: `lock_shape` with the flag, the secondaries and the computed minimum.
pub open spec fn lock_shape_async(l: Lock, lock_type: LockType, primary: Seq<u8>, start_ts: TimeStamp, ttl: u64, value: Option<Value>,
    txn_size: u64, min: TimeStamp, txn_source: u64, secondaries: Seq<Seq<u8>>) -> bool
{
    &&& l.lock_type == lock_type && l.primary@ == primary && l.ts == start_ts && l.ttl == ttl
    &&& (l.short_value is Some <==> (value is Some && !long_value(value)))
    &&& (l.short_value is Some ==> l.short_value.unwrap()@ == value.unwrap()@)
    &&& l.for_update_ts.0 == 0 && l.txn_size == txn_size && l.min_commit_ts == min
    &&& l.use_async_commit && !l.use_one_pc && l.secondaries@.map(|i: int, x: Vec<u8>| x@) == secondaries && l.rollback_ts@.len() == 0
    &&& l.last_change == LastChange::Unknown && l.txn_source == txn_source && l.generation == 0
}

/// [1PC-1] A one-phase-commit lock as `write_lock` keeps it pending (`txn.locks_for_1pc`, never in the batch): `lock_shape`
/// with `use_one_pc` and the computed minimum.
pub open spec fn lock_shape_1pc(l: Lock, lock_type: LockType, primary: Seq<u8>, start_ts: TimeStamp, ttl: u64, value: Option<Value>,
    txn_size: u64, min: TimeStamp, txn_source: u64) -> bool
{
    &&& l.lock_type == lock_type && l.primary@ == primary && l.ts == start_ts && l.ttl == ttl
    &&& (l.short_value is Some <==> (value is Some && !long_value(value)))
    &&& (l.short_value is Some ==> l.short_value.unwrap()@ == value.unwrap()@)
    &&& l.for_update_ts.0 == 0 && l.txn_size == txn_size && l.min_commit_ts == min
    &&& !l.use_async_commit && l.use_one_pc && l.secondaries@.len() == 0 && l.rollback_ts@.len() == 0
    &&& l.last_change == LastChange::Unknown && l.txn_source == txn_source && l.generation == 0
}

/// [1PC-1] The batch gained a 1PC prewrite's entries for `kb`: the long value alone (the lock stays pending).
pub open spec fn value_batch(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, start_ts: TimeStamp, value: Option<Value>) -> bool {
    let n = old.len() as int;
    if long_value(value) {
        &&& new.len() == n + 1 && new == old.push(new[n])
        &&& new[n] is Put && new[n]->Put_0@ == CF_DEFAULT@ && new[n]->Put_1.0@ == with_ts(kb, start_ts.0 as int)
        &&& new[n]->Put_2@ == value.unwrap()@
    } else {
        new == old
    }
}

/// [1PC-1] The pending locks gained one: `kb`'s, of the 1PC shape with the minimum `min`, no pessimistic lock to remove.
pub open spec fn pending_1pc(old: Seq<(Key, Lock, bool)>, new: Seq<(Key, Lock, bool)>, kb: Seq<u8>, lock_type: LockType, primary: Seq<u8>,
    start_ts: TimeStamp, ttl: u64, value: Option<Value>, txn_size: u64, min: TimeStamp, txn_source: u64) -> bool
{
    &&& new.len() == old.len() + 1 && new == old.push(new.last())
    &&& new.last().0.0@ == kb && !new.last().2
    &&& lock_shape_1pc(new.last().1, lock_type, primary, start_ts, ttl, value, txn_size, min, txn_source)
}

/// [1PC-1] What `prewrite` reports of key `kb` under one-phase commit (`CommitKind::OnePc`): as `prewrite_step` with the
/// request's minimum computed as for async commit, but the lock is kept pending (`pending_1pc`) and the batch gains the long
/// value alone; the fallback (`CommitTsTooLarge`) writes the classic record, as the async one does, and keeps nothing
/// pending. A duplicate (the key locked by the transaction already: a retry after a fallback) reports its record's
/// minimum (0 for a classic one), which the command reads as a fallback; a `CheckNotExists` reports a minimum above the
/// start and writes nothing.
pub open spec fn prewrite_step_1pc(v: MvccView, kb: Seq<u8>, m: Mutation, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64,
    txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, old: Seq<Modify>, new: Seq<Modify>,
    oldp: Seq<(Key, Lock, bool)>, newp: Seq<(Key, Lock, bool)>, r: Result<(TimeStamp, OldValue)>) -> bool
{
    let own = lock_at(v, kb) is Some && lock_at(v, kb).unwrap().ts == start_ts;
    &&& (r is Ok ==> {
        if own || m is CheckNotExists {
            &&& new == old && newp == oldp
            &&& (own ==> r.unwrap().0 == (if lock_at(v, kb).unwrap().use_async_commit { lock_at(v, kb).unwrap().min_commit_ts } else { TimeStamp(0) }))
            &&& (!own ==> r.unwrap().0.0 > start_ts.0)
        } else {
            &&& prewrite_facts(v, kb, start_ts)
            &&& r.unwrap().0.0 > start_ts.0 && r.unwrap().0.0 >= min_commit_ts.0
            &&& value_batch(old, new, kb, start_ts, m.spec_value())
            &&& pending_1pc(oldp, newp, kb, lock_type_of(m).unwrap(), primary, start_ts, ttl, m.spec_value(), txn_size, r.unwrap().0, txn_source)
        }
    })
    &&& (r is Err ==> newp == oldp && ((new == old && !too_large(r)) // [F-WR]
        || ((*r->Err_0.0) is CommitTsTooLarge && !own && !(m is CheckNotExists) && prewrite_facts(v, kb, start_ts)
            && lock_batch(old, new, kb, lock_type_of(m).unwrap(), primary, start_ts, ttl, m.spec_value(), txn_size, min_commit_ts, txn_source))))
}

/// [T3b-2] `lock_batch` for an async-commit record.
pub open spec fn lock_batch_async(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, lock_type: LockType, primary: Seq<u8>,
    start_ts: TimeStamp, ttl: u64, value: Option<Value>, txn_size: u64, min: TimeStamp, txn_source: u64, secondaries: Seq<Seq<u8>>) -> bool
{
    let n = old.len() as int;
    let lk = if long_value(value) { n + 1 } else { n };
    &&& new.len() == lk + 1
    &&& (if long_value(value) {
            &&& new == old.push(new[n]).push(new[n + 1])
            &&& new[n] is Put && new[n]->Put_0@ == CF_DEFAULT@ && new[n]->Put_1.0@ == with_ts(kb, start_ts.0 as int)
            &&& new[n]->Put_2@ == value.unwrap()@
        } else {
            new == old.push(new[n])
        })
    &&& new[lk] is Put && new[lk]->Put_0@ == CF_LOCK@ && new[lk]->Put_1.0@ == kb
    &&& lock_of(new[lk]->Put_2@) is Some
    &&& lock_shape_async(lock_of(new[lk]->Put_2@).unwrap(), lock_type, primary, start_ts, ttl, value, txn_size, min, txn_source, secondaries)
}

/// The batch gained the prewrite of mutation `m` under `props`.
pub open spec fn prewrite_batch(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, props: TransactionProperties<'_>, m: Mutation) -> bool {
    lock_batch(old, new, kb, lock_type_of(m).unwrap(), props.primary@, props.start_ts, props.lock_ttl, m.spec_value(),
        props.txn_size, props.min_commit_ts, props.txn_source)
}

/// What `prewrite` reports of key `kb` (`coupling.md` §3): a duplicate (the lock on the key is the transaction's
/// own) or a constraint check (`CheckNotExists`) writes nothing; otherwise the key was unlocked, no version of it is
/// committed after the start timestamp, the transaction has no rollback record on it, and the batch gained the
/// lock (and a long value).
/// [T3b-2] The facts a prewrite of `kb` read: the key unlocked, no version committed after the start timestamp,
/// no rollback of the transaction on it.
pub open spec fn prewrite_facts(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp) -> bool {
    &&& lock_at(v, kb) is None
    &&& forall|c: int| #[trigger] has_version(v, kb, c) ==> c <= start_ts.0
    &&& !rolls_back(v, kb, start_ts.0 as int)
}

/// [fix T-4] The transaction's own lock on `kb`, if any, sits at a `for_update_ts` below the maximum (a TSO timestamp): the
/// conversion computes its async / one-phase minimum above it (`.next()`).
pub open spec fn own_fut_ok(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp) -> bool {
    lock_at(v, kb) is Some && lock_at(v, kb).unwrap().ts == start_ts ==> lock_at(v, kb).unwrap().for_update_ts.0 < u64::MAX
}

/// [fix T-4] `own_fut_ok` at every key: the transaction's own locks in the view. Opaque: the gate carries it as an atom
/// (its quantifier is read only where a prewrite meets its own lock).
#[verifier::opaque]
pub open spec fn own_futs_ok(v: MvccView, start_ts: TimeStamp) -> bool {
    forall|kb: Seq<u8>| #[trigger] own_fut_ok(v, kb, start_ts)
}

/// [T3b-2] `sec`: the secondaries the prewrite carried (`None`: classic). A classic prewrite writes the record
/// with the request's minimum and reports 0; an async one writes the async record with the computed minimum it
/// reports (above the start, at least the request's); the fallback (`CommitTsTooLarge`) writes the classic record
/// and reports the error. Any other error writes nothing and [F-WR] is not `CommitTsTooLarge`.
pub open spec fn prewrite_step(v: MvccView, kb: Seq<u8>, m: Mutation, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64,
    txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, sec: Option<Seq<Seq<u8>>>, old: Seq<Modify>, new: Seq<Modify>,
    r: Result<(TimeStamp, OldValue)>) -> bool
{
    let own = lock_at(v, kb) is Some && lock_at(v, kb).unwrap().ts == start_ts;
    &&& (r is Ok ==> {
        if own || m is CheckNotExists {
            &&& new == old
            // [T3b-2 C2] a duplicate reports the existing record's minimum when it is async, 0 otherwise (`check_lock`)
            &&& (own ==> r.unwrap().0 == (if lock_at(v, kb).unwrap().use_async_commit { lock_at(v, kb).unwrap().min_commit_ts } else { TimeStamp(0) }))
            // [T4c] over a prewrite lock: the transaction's pessimistic lock fails an optimistic prewrite (`LockTypeNotMatch`)
            &&& (own ==> lock_at(v, kb).unwrap().lock_type != LockType::Pessimistic)
            // [T3b-2 C2] a `CheckNotExists` under async commit reports `max(request's, start + 1)` (`should_not_write`)
            &&& (!own && sec is Some ==> r.unwrap().0.0 > start_ts.0)
        } else {
            &&& prewrite_facts(v, kb, start_ts)
            &&& (sec is None ==> r.unwrap().0.0 == 0
                && lock_batch(old, new, kb, lock_type_of(m).unwrap(), primary, start_ts, ttl, m.spec_value(), txn_size, min_commit_ts, txn_source))
            &&& (sec is Some ==> r.unwrap().0.0 > start_ts.0 && r.unwrap().0.0 >= min_commit_ts.0
                && lock_batch_async(old, new, kb, lock_type_of(m).unwrap(), primary, start_ts, ttl, m.spec_value(), txn_size, r.unwrap().0, txn_source, sec.unwrap()))
        }
    })
    &&& (r is Err ==> (new == old && !too_large(r)) // [F-WR] an error that wrote nothing is not the fallback's
        || (sec is Some && (*r->Err_0.0) is CommitTsTooLarge && !own && !(m is CheckNotExists) && prewrite_facts(v, kb, start_ts)
            && lock_batch(old, new, kb, lock_type_of(m).unwrap(), primary, start_ts, ttl, m.spec_value(), txn_size, min_commit_ts, txn_source)))
}

/// `prewrite_step` with the properties' fields, over the buffers' batches.
pub open spec fn prewrite_outcome(v: MvccView, kb: Seq<u8>, props: TransactionProperties<'_>, m: Mutation, sk: Option<Vec<Vec<u8>>>,
    old: MvccTxn, new: MvccTxn, r: Result<(TimeStamp, OldValue)>) -> bool
{
    if props.kind is Pessimistic && props.commit_kind is OnePc {
        // [T4d-5a] a pessimistic transaction's one-phase prewrite: the lock pending, the batch's long value
        prewrite_step_pess_1pc(v, kb, m, props.start_ts, props.primary@, props.lock_ttl, props.txn_size, props.min_commit_ts, props.txn_source,
            props.kind->Pessimistic_0, old.modifies@, new.modifies@, old.locks_for_1pc@, new.locks_for_1pc@, r)
    } else if props.kind is Pessimistic {
        // [T4c-5b] a pessimistic transaction's two-phase prewrite
        prewrite_step_pess(v, kb, m, props.start_ts, props.primary@, props.lock_ttl, props.txn_size, props.min_commit_ts, props.txn_source,
            props.kind->Pessimistic_0, secs(sk), old.modifies@, new.modifies@, r) // [T4d-1] with the secondaries
    } else if props.commit_kind is OnePc {
        // [1PC-1] the one-phase step: the lock pending, the batch's long value
        prewrite_step_1pc(v, kb, m, props.start_ts, props.primary@, props.lock_ttl, props.txn_size, props.min_commit_ts, props.txn_source,
            old.modifies@, new.modifies@, old.locks_for_1pc@, new.locks_for_1pc@, r)
    } else {
        prewrite_step(v, kb, m, props.start_ts, props.primary@, props.lock_ttl, props.txn_size, props.min_commit_ts, props.txn_source, secs(sk),
            old.modifies@, new.modifies@, r)
    }
}

/// [T3b-2] The write buffer's frame across a prewrite: as `buffer_frame`, but an async prewrite pushes its key guard.
pub open spec fn buffer_frame_g(old: MvccTxn, new: MvccTxn) -> bool {
    &&& new.start_ts == old.start_ts
    &&& (new.locks_for_1pc == old.locks_for_1pc || new.locks_for_1pc@ == old.locks_for_1pc@.push(new.locks_for_1pc@.last())) // [1PC-1] a pending lock
    &&& new.concurrency_manager == old.concurrency_manager
    &&& (new.guards == old.guards || new.guards@ == old.guards@.push(new.guards@.last()))
}

/// The bytes a prewrite charges the batch at most: the lock record (`LOCK_BYTES_OVERHEAD` plus the primary and a
/// short value, `codec.rs`) and, for a long value, the default-CF entry.
pub open spec fn lock_cost(kb: Seq<u8>, primary: Seq<u8>, value: Option<Value>, sb: int) -> int {
    cf_size(CF_LOCK) + kb.len() + LOCK_BYTES_OVERHEAD + primary.len() + 255 + sb
        + if long_value(value) { cf_size(CF_DEFAULT) + kb.len() + 8 + value.unwrap()@.len() } else { 0 }
}

/// [T3b-2] `sk`: the request's secondaries (their bytes join the primary's record; counted for every key: a bound).
pub open spec fn prewrite_cost(kb: Seq<u8>, props: TransactionProperties<'_>, m: Mutation, sk: Option<Vec<Vec<u8>>>) -> int {
    lock_cost(kb, props.primary@, m.spec_value(), sec_bytes_opt(sk))
}

/// [T-slice] The batch's byte counter can take the prewrite (a resource bound, `gate.md`).
pub open spec fn prewrite_fits(txn: MvccTxn, kb: Seq<u8>, props: TransactionProperties<'_>, m: Mutation, sk: Option<Vec<Vec<u8>>>) -> bool {
    txn.write_size + prewrite_cost(kb, props, m, sk) <= usize::MAX
}

/// [port, T-slice, T9-call] `txn.concurrency_manager.update_max_ts(ts, || format!("prewrite-{}", ts))`: the
/// concurrency manager's `max_ts` is bumped (never read for a decision under the gate, `roadmap.md` §2); the
/// closure builds the diagnostic source label. Forwarded: the verifier has no `format!`.
#[verifier::external_body]
fn update_max_ts_prewrite(cm: &crate::ports::tikv::shims::concurrency_manager::ConcurrencyManager, ts: TimeStamp)
    -> (r: Result<()>)
    ensures r is Err ==> crate::ports::tikv::storage::mvcc::ordinary_err(r->Err_0), // [F-WR] the manager's `InvalidMaxTsUpdate`
{
    cm.update_max_ts(ts, || format!("prewrite-{}", ts))?;
    Ok(())
}

/// [port, T-slice, T9-call] `self.txn_props.primary.to_vec()`: a copy of the primary's bytes (vstd has no spec for
/// `[T]::to_vec`).
#[verifier::external_body]
fn primary_to_vec(primary: &[u8]) -> (r: Vec<u8>)
    ensures r@ == primary@
{
    primary.to_vec()
}

/// [port, T-slice, T9-call] `tls_can_enable(LAST_CHANGE_TS)`: the host's feature switch (`gate.md` H1); the feature
/// constant lives outside `verus!`.
#[verifier::external_body]
fn last_change_ts_enabled() -> (r: bool)
    ensures r == features_enabled()
{
    tls_can_enable(LAST_CHANGE_TS)
}

/// [port, T-slice, T9-call] `box_err!(msg)` as an `Error` (the macro formats the location; the verifier has no `format!`).
#[verifier::external_body]
fn box_error(msg: &'static str) -> (r: Error)
    ensures crate::ports::tikv::storage::mvcc::ordinary_err(r), // [F-WR] an `Other`
{
    box_err!(msg)
}

/// [port, T-slice, T9-call] `ErrorInner::Other(box_err!(msg)).into()`.
#[verifier::external_body]
fn other_error(msg: &'static str) -> (r: Error)
    ensures crate::ports::tikv::storage::mvcc::ordinary_err(r), // [F-WR] an `Other`
{
    ErrorInner::Other(box_err!(msg)).into()
}

/// [port, T-slice, T9-call] `ErrorInner::Other(box_err!("shared lock prewrite does not support non-zero generation, generation: {}", generation)).into()`.
#[verifier::external_body]
fn other_error_generation(generation: u64) -> Error {
    ErrorInner::Other(box_err!("shared lock prewrite does not support non-zero generation, generation: {}", generation)).into()
}

/// Prewrite a single mutation by creating and storing a lock and value.
pub fn prewrite<S: Snapshot>(
    txn: &mut MvccTxn,
    reader: &mut SnapshotReader<S>,
    txn_props: &TransactionProperties<'_>,
    mutation: Mutation,
    secondary_keys: &Option<Vec<Vec<u8>>>,
    pessimistic_action: PrewriteRequestPessimisticAction,
    expected_for_update_ts: Option<TimeStamp>,
) -> (r: Result<(TimeStamp, OldValue)>)
    requires
        rwf(old(reader).reader), view_ok(old(reader).reader.snapshot.mvcc_view()), is_encoded(mutation.spec_key().0@), // [T4c] the widened view
        prewrite_gate(*txn_props, mutation, *secondary_keys, pessimistic_action, expected_for_update_ts, 0),
        old(txn).start_ts == txn_props.start_ts, old(reader).start_ts == txn_props.start_ts,
        txn_props.kind is Pessimistic ==> own_fut_ok(old(reader).reader.snapshot.mvcc_view(), mutation.spec_key().0@, txn_props.start_ts), // [fix T-4]
        txn_props.kind == TransactionKind::Optimistic(true) ==>
            forall|c: int| !(#[trigger] has_version(old(reader).reader.snapshot.mvcc_view(), mutation.spec_key().0@, c)),
        prewrite_fits(*old(txn), mutation.spec_key().0@, *txn_props, mutation, *secondary_keys),
    ensures
        rwf(reader.reader), reader.reader.snapshot == old(reader).reader.snapshot, reader.start_ts == old(reader).start_ts,
        buffer_frame_g(*old(txn), *txn),
        txn.write_size <= old(txn).write_size + prewrite_cost(mutation.spec_key().0@, *txn_props, mutation, *secondary_keys),
        txn_props.commit_kind is OnePc && r is Ok ==> txn.write_size <= old(txn).write_size + value_cost(mutation.spec_key().0@, mutation.spec_value()), // [1PC-2]
        prewrite_outcome(old(reader).reader.snapshot.mvcc_view(), mutation.spec_key().0@, *txn_props, mutation, *secondary_keys, *old(txn), *txn, r),
        // [T3b-2] the guards: pushed only by an async record that went through, with the record published
        *secondary_keys is None && !(txn_props.commit_kind is OnePc) ==> txn.guards == old(txn).guards,
        r is Err ==> txn.guards == old(txn).guards,
        !(txn_props.commit_kind is OnePc) && txn.modifies@ == old(txn).modifies@ ==> txn.guards == old(txn).guards,
        *secondary_keys is Some && r is Ok && txn.modifies@ != old(txn).modifies@ ==>
            txn.guards@ == old(txn).guards@.push(txn.guards@.last())
            && txn.guards@.last().key@ == mutation.spec_key().0@
            && txn.guards@.last().published@ == lock_of(txn.modifies@.last()->Put_2@),
        // [1PC-1] the pending locks: untouched but by a one-phase step that went through, whose guard is pushed with the
        // pending lock published
        !(txn_props.commit_kind is OnePc) ==> txn.locks_for_1pc == old(txn).locks_for_1pc,
        txn.locks_for_1pc == old(txn).locks_for_1pc ==> txn.guards == old(txn).guards || (*secondary_keys is Some && r is Ok),
        txn_props.commit_kind is OnePc && r is Ok && txn.locks_for_1pc@ != old(txn).locks_for_1pc@ ==>
            txn.guards@ == old(txn).guards@.push(txn.guards@.last())
            && txn.guards@.last().key@ == mutation.spec_key().0@
            && txn.guards@.last().published@ == Some(txn.locks_for_1pc@.last().1),
{
    prewrite_with_generation(
        txn,
        reader,
        txn_props,
        mutation,
        secondary_keys,
        pessimistic_action,
        expected_for_update_ts,
        0,
    )
}

pub fn prewrite_with_generation<S: Snapshot>(
    txn: &mut MvccTxn,
    reader: &mut SnapshotReader<S>,
    txn_props: &TransactionProperties<'_>,
    mutation: Mutation,
    secondary_keys: &Option<Vec<Vec<u8>>>,
    pessimistic_action: PrewriteRequestPessimisticAction,
    expected_for_update_ts: Option<TimeStamp>,
    generation: u64,
) -> (r: Result<(TimeStamp, OldValue)>)
    requires
        rwf(old(reader).reader), view_ok(old(reader).reader.snapshot.mvcc_view()), is_encoded(mutation.spec_key().0@), // [T4c] the widened view
        prewrite_gate(*txn_props, mutation, *secondary_keys, pessimistic_action, expected_for_update_ts, generation),
        old(txn).start_ts == txn_props.start_ts, old(reader).start_ts == txn_props.start_ts,
        txn_props.kind is Pessimistic ==> own_fut_ok(old(reader).reader.snapshot.mvcc_view(), mutation.spec_key().0@, txn_props.start_ts), // [fix T-4]
        // the command skipped the constraint check only over a key range it found empty (`can_skip_constraint_check`)
        txn_props.kind == TransactionKind::Optimistic(true) ==>
            forall|c: int| !(#[trigger] has_version(old(reader).reader.snapshot.mvcc_view(), mutation.spec_key().0@, c)),
        // [T-slice] the batch's byte counter does not overflow (a resource bound, `gate.md`)
        prewrite_fits(*old(txn), mutation.spec_key().0@, *txn_props, mutation, *secondary_keys),
    ensures
        rwf(reader.reader), reader.reader.snapshot == old(reader).reader.snapshot, reader.start_ts == old(reader).start_ts,
        buffer_frame_g(*old(txn), *txn),
        txn.write_size <= old(txn).write_size + prewrite_cost(mutation.spec_key().0@, *txn_props, mutation, *secondary_keys),
        txn_props.commit_kind is OnePc && r is Ok ==> txn.write_size <= old(txn).write_size + value_cost(mutation.spec_key().0@, mutation.spec_value()), // [1PC-2]
        prewrite_outcome(old(reader).reader.snapshot.mvcc_view(), mutation.spec_key().0@, *txn_props, mutation, *secondary_keys, *old(txn), *txn, r),
        // [T3b-2] the guards: pushed only by an async record that went through, with the record published
        *secondary_keys is None && !(txn_props.commit_kind is OnePc) ==> txn.guards == old(txn).guards,
        r is Err ==> txn.guards == old(txn).guards,
        !(txn_props.commit_kind is OnePc) && txn.modifies@ == old(txn).modifies@ ==> txn.guards == old(txn).guards,
        *secondary_keys is Some && r is Ok && txn.modifies@ != old(txn).modifies@ ==>
            txn.guards@ == old(txn).guards@.push(txn.guards@.last())
            && txn.guards@.last().key@ == mutation.spec_key().0@
            && txn.guards@.last().published@ == lock_of(txn.modifies@.last()->Put_2@),
        // [1PC-1] the pending locks: untouched but by a one-phase step that went through, whose guard is pushed with the
        // pending lock published
        !(txn_props.commit_kind is OnePc) ==> txn.locks_for_1pc == old(txn).locks_for_1pc,
        txn.locks_for_1pc == old(txn).locks_for_1pc ==> txn.guards == old(txn).guards || (*secondary_keys is Some && r is Ok),
        txn_props.commit_kind is OnePc && r is Ok && txn.locks_for_1pc@ != old(txn).locks_for_1pc@ ==>
            txn.guards@ == old(txn).guards@.push(txn.guards@.last())
            && txn.guards@.last().key@ == mutation.spec_key().0@
            && txn.guards@.last().published@ == Some(txn.locks_for_1pc@.last().1),
{
    let ghost v = reader.reader.snapshot.mvcc_view();
    let ghost m0 = mutation;
    let ghost kb = mutation.spec_key().0@;
    proof { lemma_sec_bytes_nonneg(sec_bytes_arg(*secondary_keys)); } // [T3b-2] the cost bound is nonnegative
    let mut mutation =
        PrewriteMutation::from_mutation(mutation, secondary_keys, pessimistic_action, txn_props)?;

    // Update max_ts for Insert operation to guarantee linearizability and snapshot
    // isolation
    if mutation.should_not_exist {
        update_max_ts_prewrite(&txn.concurrency_manager, txn_props.start_ts)?; // [port, T-slice, T9-call] see `update_max_ts_prewrite`
    }

    fail_point!(
        if txn_props.is_pessimistic() {
            "pessimistic_prewrite"
        } else {
            "prewrite"
        },
        |err| Err(crate::ports::tikv::storage::mvcc::txn::make_txn_error(
            err,
            &mutation.key,
            mutation.txn_props.start_ts
        )
        .into())
    );

    let mut lock_amended = false;

    let (shared_locks, lock_status) = match reader.load_lock(&mutation.key)? {
        Some(lock_or_shared) => match lock_or_shared {
            Either::Left(lock) => {
                if mutation.is_shared_lock {
                    // Shared lock prewrite on existing exclusive lock
                    return Err(ErrorInner::KeyIsLocked(
                        lock.into_lock_info(mutation.key.to_raw()?),
                    )
                    .into());
                }
                let lock_status = mutation.check_lock(
                    lock,
                    pessimistic_action,
                    expected_for_update_ts,
                    generation,
                )?;
                (None, lock_status)
            }
            Either::Right(mut shared_locks) => {
                // Check if our transaction has a lock in the shared locks
                if shared_locks.contains_start_ts(reader.start_ts) {
                    // Our transaction has a lock in the shared locks
                    if !mutation.is_shared_lock {
                        // Wrong mutation type for shared lock prewrite
                        return Err(other_error("use Op::SharedLock to prewrite on a shared lock")); // [port, T-slice, T9-call] `ErrorInner::Other(box_err!(..)).into()`
                    }
                    // Remove our lock and proceed
                    match shared_locks.get_lock(&reader.start_ts)? {
                        Some(lock) => {
                            let lock_status = mutation.check_lock(
                                lock.clone(),
                                pessimistic_action,
                                expected_for_update_ts,
                                generation,
                            )?;
                            (Some(shared_locks), lock_status)
                        }
                        None => {
                            // Should not happen since we checked contains_start_ts
                            return Err(ErrorInner::PessimisticLockNotFound {
                                start_ts: reader.start_ts,
                                key: mutation.key.into_raw()?,
                                reason: PessimisticLockNotFoundReason::LockMissingAmendFail,
                            }
                            .into());
                        }
                    }
                } else {
                    // Our transaction doesn't have a lock in the shared locks
                    if mutation.is_shared_lock {
                        // Trying to prewrite shared lock but no pessimistic lock to upgrade
                        return Err(ErrorInner::PessimisticLockNotFound {
                            start_ts: reader.start_ts,
                            key: mutation.key.into_raw()?,
                            reason: PessimisticLockNotFoundReason::LockMissingAmendFail,
                        }
                        .into());
                    }
                    // Non-shared prewrite blocked by existing shared locks
                    let lock_info = shared_locks.into_lock_info(mutation.key.to_raw()?);
                    return Err(ErrorInner::KeyIsLocked(lock_info).into());
                }
            }
        },
        None if matches!(pessimistic_action, DoPessimisticCheck) => {
            if mutation.is_shared_lock {
                // Shared lock prewrite must have an existing shared pessimistic lock
                return Err(ErrorInner::PessimisticLockNotFound {
                    start_ts: reader.start_ts,
                    key: mutation.key.into_raw()?,
                    reason: PessimisticLockNotFoundReason::LockMissingAmendFail,
                }
                .into());
            }
            // pipelined DML can't go into this. Otherwise, assertions may need to be
            // skipped for non-first flushes.
            assert!(generation == 0); // [port, T-slice, T3] `assert_eq!(generation, 0)`
            amend_pessimistic_lock(&mut mutation, reader)?;
            lock_amended = true;
            (None, LockStatus::None)
        }
        None => (None, LockStatus::None),
    };

    // a key can be flushed multiple times. We cannot skip the prewrite if it is
    // already locked.
    if generation == 0 {
        if let LockStatus::Locked(ts) = lock_status {
            return Ok((ts, OldValue::Unspecified));
        }
    }

    // Note that the `prev_write` may have invalid GC fence.
    let (mut prev_write, mut prev_write_loaded) = if !mutation.skip_constraint_check() {
        (mutation.check_for_newer_version(reader)?, true)
    } else {
        (None, false)
    };

    // Check assertion if necessary. There are couple of different cases:
    // * If the write is already loaded, then assertion can be checked without
    //   introducing too much performance overhead. So do assertion in this case.
    // * If `amend_pessimistic_lock` has happened, assertion can be done during
    //   amending. Skip it.
    // * If constraint check is skipped thus `prev_write` is not loaded, doing
    //   assertion here introduces too much overhead. However, we'll do it anyway if
    //   `assertion_level` is set to `Strict` level.
    // Assertion level will be checked within the `check_assertion` function.
    //
    // By design, each key can be asserted only once in a transaction. For
    // pipelined-DML, a key may be flushed multiple times. Once a mutation with an
    // assertion is flushed and dropped from client buffer, the following execution
    // can set a different assertion for the same key. We only check the first
    // assertion here, ignoring the rest.
    let is_subsequent_flush = generation > 0 && matches!(lock_status, LockStatus::Locked(_));
    if !lock_amended && !is_subsequent_flush {
        let (reloaded_prev_write, reloaded) =
            mutation.check_assertion(reader, &prev_write, prev_write_loaded)?;
        if reloaded {
            prev_write = reloaded_prev_write;
            prev_write_loaded = true;
        }
    }

    // [port, T-slice, T3] `prev_write.map(|(w, _)| w)` as a match (no closure)
    let prev_write = match prev_write { Some((w, _)) => Some(w), None => None };

    if mutation.should_not_write {
        // `checkNotExists` is equivalent to a get operation, so it should update the
        // max_ts.
        update_max_ts_prewrite(&txn.concurrency_manager, txn_props.start_ts)?; // [port, T-slice, T9-call] see `update_max_ts_prewrite`
        let min_commit_ts = if mutation.need_min_commit_ts() {
            // Don't calculate the min_commit_ts according to the concurrency manager's
            // max_ts for a should_not_write mutation because it's not persisted and doesn't
            // change data.
            ts_max(txn_props.min_commit_ts, txn_props.start_ts.next()) // [port, T3b-2, T9-call] `cmp::max(..)` (see `ts_max`)
        } else {
            TimeStamp::zero()
        };
        proof {
            // [T3b-2 C2] under async commit (the secondaries given: `prewrite_gate`) the minimum reported is above the start;
            // [1PC-1] under one-phase commit too
            if *secondary_keys is Some { assert(txn_props.commit_kind is Async); assert(min_commit_ts.0 > txn_props.start_ts.0); }
            if txn_props.commit_kind is OnePc { assert(min_commit_ts.0 > txn_props.start_ts.0); }
        }
        return Ok((min_commit_ts, OldValue::Unspecified));
    }

    let old_value = if txn_props.need_old_value
        && matches!(
            mutation.mutation_type,
            // Only Put, Delete and Insert may have old value.
            MutationType::Put | MutationType::Delete | MutationType::Insert
        ) {
        if mutation.mutation_type == MutationType::Insert {
            // The previous write of an Insert is guaranteed to be None.
            OldValue::None
        } else if mutation.skip_constraint_check() {
            if mutation.txn_props.is_pessimistic() {
                // Pessimistic transaction always skip constraint check in
                // "prewrite" stage, as it checks constraint in
                // "acquire pessimistic lock" stage.
                OldValue::Unspecified
            } else {
                // In optimistic transaction, caller ensures that there is no
                // previous write for the mutation, so there is no old value.
                //
                // FIXME: This may not hold when prewrite request set
                // skip_constraint_check explicitly. For now, no one sets it.
                OldValue::None
            }
        } else {
            // The mutation reads and get a previous write.
            let ts = match txn_props.kind {
                TransactionKind::Optimistic(_) => txn_props.start_ts,
                TransactionKind::Pessimistic(for_update_ts) => for_update_ts,
            };
            reader.get_old_value(&mutation.key, ts, prev_write_loaded, prev_write)?
        }
    } else {
        OldValue::Unspecified
    };

    let is_new_lock = !matches!(pessimistic_action, DoPessimisticCheck) || lock_amended;
    proof {
        if txn_props.kind is Optimistic { assert(lock_at(v, kb) is None); } // [T4c-5b] a pessimistic one may convert its lock
        assert(mutation.key.0@ == kb);
        assert(mutation.value == m0.spec_value());
        assert(mutation.lock_type == lock_type_of(m0));
        assert(lock_cost(kb, mutation.txn_props.primary@, mutation.value, sec_bytes_opt(*secondary_keys)) == prewrite_cost(kb, *txn_props, m0, *secondary_keys));
    }
    // [port, T3b-2, T9-syntax] `mutation.write_lock(..)?` as a `let` and a `?`: the outcome is read before it propagates
    let final_min_commit_ts =
        mutation.write_lock(lock_status, txn, is_new_lock, generation, shared_locks);
    proof {
        assert(mutation.secondary_keys == secondary_keys);
        if txn_props.kind is Pessimistic && txn_props.commit_kind is OnePc {
            // [T4d-5a] the pessimistic one-phase step: pending with its guard and flag, or the fallback's two-phase record
            assert((lock_status is Pessimistic) == (lock_at(v, kb) is Some && lock_at(v, kb).unwrap().ts == txn_props.start_ts));
            if final_min_commit_ts is Ok {
                assert(value_batch(old(txn).modifies@, txn.modifies@, kb, txn_props.start_ts, m0.spec_value()));
                assert(pending_1pc_p(old(txn).locks_for_1pc@, txn.locks_for_1pc@, kb, lock_type_of(m0).unwrap(), txn_props.primary@,
                    txn_props.start_ts, m0.spec_value(), txn_props.txn_size, final_min_commit_ts.unwrap(), txn_props.txn_source,
                    lock_status is Pessimistic));
            } else {
                assert(too_large(final_min_commit_ts));
                assert(lock_batch_p(old(txn).modifies@, txn.modifies@, kb, lock_type_of(m0).unwrap(), txn_props.primary@, txn_props.start_ts,
                    m0.spec_value(), txn_props.txn_size, txn_props.txn_source));
            }
        } else if txn_props.kind is Pessimistic && secondary_keys.is_none() {
            // [T4c-5b] the pessimistic record: converted (the lock's) or amended (the request's)
            assert(lock_batch_p(old(txn).modifies@, txn.modifies@, kb, lock_type_of(m0).unwrap(), txn_props.primary@, txn_props.start_ts,
                m0.spec_value(), txn_props.txn_size, txn_props.txn_source));
        } else if txn_props.kind is Pessimistic {
            // [T4d-1] the pessimistic async record with the computed minimum and its guard, or the fallback's two-phase record
            if final_min_commit_ts is Ok {
                assert(lock_batch_ap(old(txn).modifies@, txn.modifies@, kb, lock_type_of(m0).unwrap(), txn_props.primary@, txn_props.start_ts,
                    m0.spec_value(), txn_props.txn_size, txn_props.txn_source, secs(*secondary_keys).unwrap()));
                assert(txn.modifies@ != old(txn).modifies@);
            } else {
                assert(too_large(final_min_commit_ts));
                assert(lock_batch_p(old(txn).modifies@, txn.modifies@, kb, lock_type_of(m0).unwrap(), txn_props.primary@, txn_props.start_ts,
                    m0.spec_value(), txn_props.txn_size, txn_props.txn_source));
            }
        } else if txn_props.commit_kind is OnePc {
            // [1PC-1] the one-phase step: pending with its guard, or the fallback's classic record with the error
            if final_min_commit_ts is Ok {
                assert(value_batch(old(txn).modifies@, txn.modifies@, kb, txn_props.start_ts, m0.spec_value()));
                assert(pending_1pc(old(txn).locks_for_1pc@, txn.locks_for_1pc@, kb, lock_type_of(m0).unwrap(), txn_props.primary@,
                    txn_props.start_ts, txn_props.lock_ttl, m0.spec_value(), txn_props.txn_size, final_min_commit_ts.unwrap(), txn_props.txn_source));
            } else {
                assert(too_large(final_min_commit_ts));
                assert(prewrite_batch(old(txn).modifies@, txn.modifies@, kb, *txn_props, m0));
            }
        } else if secondary_keys.is_none() {
            assert(prewrite_batch(old(txn).modifies@, txn.modifies@, kb, *txn_props, m0));
        } else if final_min_commit_ts is Ok {
            // [T3b-2] the async record with the computed minimum, its guard pushed
            assert(lock_batch_async(old(txn).modifies@, txn.modifies@, kb, lock_type_of(m0).unwrap(), txn_props.primary@,
                txn_props.start_ts, txn_props.lock_ttl, m0.spec_value(), txn_props.txn_size, final_min_commit_ts.unwrap(),
                txn_props.txn_source, secs(*secondary_keys).unwrap()));
            assert(txn.modifies@ != old(txn).modifies@);
            assert(txn.guards@ == old(txn).guards@.push(txn.guards@.last()) && txn.guards@.last().key@ == kb
                && txn.guards@.last().published@ == lock_of(txn.modifies@.last()->Put_2@));
        } else {
            // [T3b-2] the fallback: the classic record, the error
            assert(too_large(final_min_commit_ts));
            assert(prewrite_batch(old(txn).modifies@, txn.modifies@, kb, *txn_props, m0));
        }
    }
    let final_min_commit_ts = final_min_commit_ts?;

    fail_point!("after_prewrite_one_key");

    Ok((final_min_commit_ts, old_value))
}

#[derive(Clone, Debug)]
pub struct TransactionProperties<'a> {
    pub start_ts: TimeStamp,
    pub kind: TransactionKind,
    pub commit_kind: CommitKind,
    pub primary: &'a [u8],
    pub txn_size: u64,
    pub lock_ttl: u64,
    pub min_commit_ts: TimeStamp,
    pub need_old_value: bool,
    pub is_retry_request: bool,
    pub assertion_level: AssertionLevel,
    pub txn_source: u64,
}

impl TransactionProperties<'_> {
    fn max_commit_ts(&self) -> (r: TimeStamp)
        requires !(self.commit_kind is TwoPc), // the original's `unreachable!()`
        ensures r == match self.commit_kind { CommitKind::OnePc(ts) => ts, CommitKind::Async(ts) => ts, CommitKind::TwoPc => TimeStamp(0) },
    {
        match &self.commit_kind {
            CommitKind::TwoPc => unreachable!(),
            CommitKind::OnePc(ts) => *ts,
            CommitKind::Async(ts) => *ts,
        }
    }

    fn is_pessimistic(&self) -> (r: bool)
        ensures r == (self.kind is Pessimistic)
    {
        match &self.kind {
            TransactionKind::Optimistic(_) => false,
            TransactionKind::Pessimistic(_) => true,
        }
    }

    fn for_update_ts(&self) -> (r: TimeStamp)
        ensures r == match self.kind { TransactionKind::Optimistic(_) => TimeStamp(0), TransactionKind::Pessimistic(ts) => ts },
    {
        match &self.kind {
            TransactionKind::Optimistic(_) => TimeStamp::zero(),
            TransactionKind::Pessimistic(ts) => *ts,
        }
    }
}

#[derive(Clone, Debug)]
#[verifier::allow(autoderive_clone_without_spec)] // [port, T-slice] the clone is not on the slice's paths
pub enum CommitKind {
    TwoPc,
    /// max_commit_ts
    OnePc(TimeStamp),
    /// max_commit_ts
    Async(TimeStamp),
}

#[derive(Clone, Debug)]
#[verifier::allow(autoderive_clone_without_spec)] // [port, T-slice] the clone is not on the slice's paths
pub enum TransactionKind {
    // bool is skip_constraint_check
    Optimistic(bool),
    // for_update_ts
    Pessimistic(TimeStamp),
}

#[derive(Clone, Copy)]
enum LockStatus {
    // Lock has already been locked; min_commit_ts of lock.
    Locked(TimeStamp),
    // Key is pessimistic-locked; for_update_ts of lock.
    Pessimistic(TimeStamp),
    None,
}

impl LockStatus {
    fn has_pessimistic_lock(&self) -> (r: bool)
        ensures r == (self is Pessimistic)
    {
        matches!(self, LockStatus::Pessimistic(_))
    }
}

/// A single mutation to be prewritten.
#[derive(Debug)]
struct PrewriteMutation<'a> {
    key: Key,
    value: Option<Value>,
    mutation_type: MutationType,
    secondary_keys: &'a Option<Vec<Vec<u8>>>,
    min_commit_ts: TimeStamp,
    pessimistic_action: PrewriteRequestPessimisticAction,
    is_shared_lock: bool,

    lock_type: Option<LockType>,
    lock_ttl: u64,
    last_change: LastChange,

    should_not_exist: bool,
    should_not_write: bool,
    assertion: Assertion,
    txn_props: &'a TransactionProperties<'a>,
}

impl<'a> PrewriteMutation<'a> {
    fn from_mutation(
        mutation: Mutation,
        secondary_keys: &'a Option<Vec<Vec<u8>>>,
        pessimistic_action: PrewriteRequestPessimisticAction,
        txn_props: &'a TransactionProperties<'a>,
    ) -> (r: Result<PrewriteMutation<'a>>)
        ensures
            txn_props.kind is Optimistic ==> r is Ok,
            r is Err ==> crate::ports::tikv::storage::mvcc::ordinary_err(r->Err_0), // [F-WR]
            r is Ok && txn_props.kind is Pessimistic ==> !(mutation is CheckNotExists), // [T4c-5b] "cannot handle checkNotExists in pessimistic prewrite"
            r is Ok ==> {
                let pm = r.unwrap();
                &&& pm.key == mutation.spec_key() && pm.value == mutation.spec_value() && pm.mutation_type == mutation.spec_type()
                &&& pm.lock_type == lock_type_of(mutation)
                &&& pm.min_commit_ts == txn_props.min_commit_ts && pm.lock_ttl == txn_props.lock_ttl
                &&& pm.should_not_exist == (mutation is Insert || mutation is CheckNotExists)
                &&& pm.should_not_write == (mutation is CheckNotExists)
                &&& pm.is_shared_lock == (mutation is SharedLock) && pm.pessimistic_action == pessimistic_action
                &&& pm.txn_props == txn_props && pm.secondary_keys == secondary_keys
                &&& pm.last_change == LastChange::Unknown
            },
    {
        let should_not_write = mutation.should_not_write();
        if txn_props.is_pessimistic() && should_not_write {
            // [port, T-slice, T9-call] `box_err!("cannot handle checkNotExists in pessimistic prewrite")`
            return Err(box_error("cannot handle checkNotExists in pessimistic prewrite"));
        }

        let should_not_exist = mutation.should_not_exists();
        let is_shared_lock = matches!(mutation, Mutation::SharedLock(..));
        let mutation_type = mutation.mutation_type();
        let lock_type = LockType::from_mutation(&mutation);
        let assertion = mutation.get_assertion();
        let (key, value) = mutation.into_key_value();
        Ok(PrewriteMutation {
            key,
            value,
            mutation_type,
            secondary_keys,
            min_commit_ts: txn_props.min_commit_ts,
            pessimistic_action,
            is_shared_lock,

            lock_type,
            lock_ttl: txn_props.lock_ttl,
            last_change: LastChange::default(),

            should_not_exist,
            should_not_write,
            assertion,
            txn_props,
        })
    }

    // Pessimistic transactions only acquire pessimistic locks on row keys and
    // unique index keys. The corresponding secondary index keys are not locked
    // until pessimistic prewrite. It's possible that lock conflict occurs on
    // them, but the isolation is guaranteed by pessimistic locks, so let TiDB
    // resolves these locks immediately.
    #[verifier::external_body] // [port, T-slice] builds the protobuf `LockInfo` for the error reply (host type)
    fn lock_info(&self, lock: Lock) -> (r: Result<LockInfo>)
        ensures r is Err ==> crate::ports::tikv::storage::mvcc::ordinary_err(r->Err_0), // [F-WR] the key's decoding error (`Codec`)
    {
        let mut info = lock.into_lock_info(self.key.to_raw()?);
        if self.txn_props.is_pessimistic() {
            info.set_lock_ttl(0);
        }
        Ok(info)
    }

    /// Check whether the current key is locked at any timestamp.
    fn check_lock(
        &mut self,
        lock: Lock,
        pessimistic_action: PrewriteRequestPessimisticAction,
        expected_for_update_ts: Option<TimeStamp>,
        generation_to_write: u64,
    ) -> (r: Result<LockStatus>)
        requires
            generation_to_write == 0,
            (self.txn_props.kind is Optimistic && pessimistic_action == PrewriteRequestPessimisticAction::SkipPessimisticCheck)
                || (self.txn_props.kind is Pessimistic && pessimistic_action == PrewriteRequestPessimisticAction::DoPessimisticCheck), // [T4c-5b]
        ensures
            *self == (PrewriteMutation { last_change: self.last_change, lock_ttl: self.lock_ttl, min_commit_ts: self.min_commit_ts, ..*old(self) }),
            r is Ok ==> lock.ts == self.txn_props.start_ts,
            r is Err ==> crate::ports::tikv::storage::mvcc::ordinary_err(r->Err_0), // [F-WR]
            // a prewrite lock: a duplicate, which reports the record's minimum when it is an async-commit one, 0 otherwise
            r is Ok && lock.lock_type != LockType::Pessimistic ==> r.unwrap() is Locked
                && r.unwrap()->Locked_0 == (if lock.use_async_commit { lock.min_commit_ts } else { TimeStamp(0) })
                && self.lock_ttl == old(self).lock_ttl && self.min_commit_ts == old(self).min_commit_ts,
            // [T4c] the transaction's pessimistic lock: an optimistic prewrite fails (`LockTypeNotMatch`); [T4c-5b] a pessimistic
            // one converts it, at the larger TTL (one of the two) and the larger minimum
            r is Ok && lock.lock_type == LockType::Pessimistic ==> self.txn_props.kind is Pessimistic
                && r.unwrap() == LockStatus::Pessimistic(lock.for_update_ts)
                && (self.lock_ttl == old(self).lock_ttl || self.lock_ttl == lock.ttl)
                && self.min_commit_ts.0 == (if old(self).min_commit_ts.0 >= lock.min_commit_ts.0 { old(self).min_commit_ts.0 } else { lock.min_commit_ts.0 }),
    {
        if lock.ts != self.txn_props.start_ts {
            // Abort on lock belonging to other transaction if
            // prewrites a pessimistic lock.
            if matches!(pessimistic_action, DoPessimisticCheck) {
                warn!(
                    "prewrite failed (pessimistic lock not found)";
                    "start_ts" => self.txn_props.start_ts,
                    "key" => %self.key,
                    "lock_ts" => lock.ts
                );
                return Err(ErrorInner::PessimisticLockNotFound {
                    start_ts: self.txn_props.start_ts,
                    key: self.key.to_raw()?,
                    reason: PessimisticLockNotFoundReason::LockTsMismatch,
                }
                .into());
            }

            return Err(ErrorInner::KeyIsLocked(self.lock_info(lock)?).into());
        }

        self.last_change = lock.last_change.clone();

        if lock.is_pessimistic_lock() {
            // TODO: remove it in future
            if !self.txn_props.is_pessimistic() {
                return Err(ErrorInner::LockTypeNotMatch {
                    start_ts: self.txn_props.start_ts,
                    key: self.key.to_raw()?,
                    pessimistic: true,
                }
                .into());
            }

            if let Some(ts) = expected_for_update_ts {
                if lock.for_update_ts != ts {
                    // The constraint on for_update_ts of the pessimistic lock is violated.
                    // Consider the following case:
                    //
                    // 1. A pessimistic lock of transaction `T1` succeeded with`WakeUpModeForceLock`
                    //    enabled, then it returns to the client and the client continues its
                    //    execution.
                    // 2. The lock is lost for some reason such as pipelined locking or in-memory
                    //    pessimistic lock.
                    // 3. Another transaction `T2` writes the key and committed.
                    // 4. The key then receives a stale pessimistic lock request of `T1` that has
                    //    been received in step 1 (maybe because of retrying due to network issue in
                    //    step 1). Since it allows locking with conflict, though there's a newer
                    //    version that's later than the request's `for_update_ts`, the request can
                    //    still acquire the lock. However no one will check the response, which
                    //    tells the latest commit_ts it met.
                    // 5. The transaction `T1` commits. When it prewrites it checks if each key is
                    //    pessimistic-locked.
                    //
                    // Transaction `T1` won't notice anything wrong without this check since it
                    // does have a pessimistic lock of the same transaction. However, actually
                    // one of the key is locked in a larger version than that the client would
                    // expect. As a result, the conflict between transaction `T1` and `T2` is
                    // missed.
                    // To avoid this problem, we check the for_update_ts written on the
                    // pessimistic locks that's acquired in force-locking mode. If it doesn't match
                    // the one known by the client, the lock that we expected to have will be
                    // regarded as missing.
                    //
                    // It's actually theoretically safe to allow `lock.for_update_ts` <
                    // `expected_for_update_ts`, but the possibility to encounter this case is very
                    // low. For simplicity, we don't consider that case and only allow
                    // `lock.for_update_ts` to exactly match that we expect.
                    warn!("pessimistic lock have different for_update_ts than expected. the expected lock must have been lost";
                        "key" => %self.key,
                        "start_ts" => self.txn_props.start_ts,
                        "expected_for_update_ts" => ts,
                        "lock" => ?lock);

                    return Err(ErrorInner::PessimisticLockNotFound {
                        start_ts: self.txn_props.start_ts,
                        key: self.key.to_raw()?,
                        reason: PessimisticLockNotFoundReason::LockForUpdateTsMismatch,
                    }
                    .into());
                }
            }

            // The lock is pessimistic and owned by this txn, go through to overwrite it.
            // The ttl and min_commit_ts of the lock may have been pushed forward.
            self.lock_ttl = std::cmp::max(self.lock_ttl, lock.ttl);
            self.min_commit_ts = ts_max(self.min_commit_ts, lock.min_commit_ts); // [port, T4c-5b, T9-call] `std::cmp::max(..)` (see `ts_max`: the certificate needs the larger)

            return Ok(LockStatus::Pessimistic(lock.for_update_ts));
        }

        if generation_to_write > 0 && lock.generation >= generation_to_write {
            return Err(ErrorInner::GenerationOutOfOrder(
                generation_to_write,
                self.key.clone(),
                lock,
            )
            .into());
        }

        // A key can be flushed multiple times for a Pipelined-DML transaction.
        // A latter flush with `should_not_exist` should return error if a previous
        // flush of the key writes a value
        if lock.generation > 0 && self.should_not_exist && matches!(lock.lock_type, LockType::Put) {
            return Err(ErrorInner::AlreadyExist {
                key: self.key.to_raw()?,
                existing_start_ts: lock.ts,
            }
            .into());
        }

        // Duplicated command. No need to overwrite the lock and data.
        MVCC_DUPLICATE_CMD_COUNTER_VEC.prewrite.inc();
        let min_commit_ts = if lock.use_async_commit {
            lock.min_commit_ts
        } else {
            TimeStamp::zero()
        };
        Ok(LockStatus::Locked(min_commit_ts))
    }

    fn check_for_newer_version<S: Snapshot>(
        &mut self,
        reader: &mut SnapshotReader<S>,
    ) -> (r: Result<Option<(Write, TimeStamp)>>)
        requires
            rwf(old(reader).reader), view_ok(old(reader).reader.snapshot.mvcc_view()), is_encoded(old(self).key.0@),
            old(self).txn_props.kind is Optimistic,
        ensures
            rwf(reader.reader), reader.reader.snapshot == old(reader).reader.snapshot, reader.start_ts == old(reader).start_ts,
            *self == (PrewriteMutation { last_change: self.last_change, ..*old(self) }),
            r is Err ==> crate::ports::tikv::storage::mvcc::ordinary_err(r->Err_0), // [F-WR]
            r is Ok ==> {
                let v = reader.reader.snapshot.mvcc_view();
                let kb = self.key.0@;
                let start_ts = self.txn_props.start_ts;
                // no version of the key is committed after the start timestamp, and the transaction has no rollback on it
                &&& forall|c: int| #[trigger] has_version(v, kb, c) ==> c <= start_ts.0
                &&& !rolls_back(v, kb, start_ts.0 as int)
                &&& match r.unwrap() {
                    Some((w, c)) => has_version(v, kb, c.0 as int) && write_matches(w, write_at(v, kb, c.0 as int).unwrap())
                        && forall|t: int| #[trigger] has_version(v, kb, t) ==> t <= c.0,
                    None => forall|c: int| !(#[trigger] has_version(v, kb, c)),
                }
            },
    {
        let ghost v = reader.reader.snapshot.mvcc_view();
        let ghost kb = self.key.0@;
        let ghost start_ts = self.txn_props.start_ts;
        let mut seek_ts = TimeStamp::max();
        // [port, T-slice, T3] `while let Some((commit_ts, write)) = reader.seek_write(&self.key, seek_ts)? { .. }` as a
        // loop with a match (the verifier's loops carry invariants); the optimistic kind leaves the loop in its first
        // round
        loop
            invariant
                rwf(reader.reader), reader.reader.snapshot == old(reader).reader.snapshot, reader.start_ts == old(reader).start_ts,
                view_ok(v), v == reader.reader.snapshot.mvcc_view(), is_encoded(kb), kb == self.key.0@,
                start_ts == self.txn_props.start_ts, self.txn_props.kind is Optimistic,
                *self == (PrewriteMutation { last_change: self.last_change, ..*old(self) }),
                seek_ts.0 == u64::MAX,
            ensures
                // (at the `break`: no version at all)
                forall|c: int| !(#[trigger] has_version(v, kb, c)),
            decreases seek_ts.0,
        {
            let seek_res = reader.seek_write(&self.key, seek_ts)?;
            let (commit_ts, write) = match seek_res {
                Some(found) => found,
                None => {
                    proof {
                        assert forall|c: int| !(#[trigger] has_version(v, kb, c)) by {
                            if has_version(v, kb, c) { assert(v.write.dom().contains(with_ts(kb, c))); }
                        }
                    }
                    break;
                }
            };
            proof { assert(v.write.dom().contains(with_ts(kb, commit_ts.0 as int))); }
            if commit_ts == self.txn_props.start_ts
                && (write.write_type == WriteType::Rollback || write.has_overlapped_rollback)
            {
                MVCC_CONFLICT_COUNTER.rolled_back.inc();
                self.write_conflict_error(&write, commit_ts, WriteConflictReason::SelfRolledBack)?;
            }
            if seek_ts == TimeStamp::max() {
                self.last_change =
                    next_last_change_info(&self.key, &write, reader.start_ts, reader, commit_ts)?;
            }
            match self.txn_props.kind {
                TransactionKind::Optimistic(_) => {
                    if commit_ts > self.txn_props.start_ts {
                        MVCC_CONFLICT_COUNTER.prewrite_write_conflict.inc();
                        self.write_conflict_error(
                            &write,
                            commit_ts,
                            WriteConflictReason::Optimistic,
                        )?;
                    }
                }
                // Note: PessimisticLockNotFound can happen on a non-pessimistically locked key,
                // if it is a retrying prewrite request.
                TransactionKind::Pessimistic(for_update_ts) => {
                    if let DoConstraintCheck = self.pessimistic_action {
                        // Do the same as optimistic transactions if constraint checks are needed.
                        if commit_ts > self.txn_props.start_ts {
                            MVCC_CONFLICT_COUNTER.prewrite_write_conflict.inc();
                            self.write_conflict_error(
                                &write,
                                commit_ts,
                                WriteConflictReason::LazyUniquenessCheck,
                            )?;
                        }
                    }
                    if commit_ts > for_update_ts {
                        // Don't treat newer Rollback records as write conflicts. They can cause
                        // false positive errors because they can be written even if the pessimistic
                        // lock of the corresponding row key exists.
                        // Rollback records are only used to prevent retried prewrite from
                        // succeeding. Even if the Rollback record of the current transaction is
                        // collapsed by a newer record, it is safe to prewrite this non-pessimistic
                        // key because either the primary key is rolled back or it's protected
                        // because it's written by CheckSecondaryLocks.
                        if write.write_type == WriteType::Rollback {
                            seek_ts = commit_ts.prev();
                            continue;
                        }

                        warn!("conflicting write was found, pessimistic lock must be lost for the corresponding row key";
                            "key" => %self.key,
                            "start_ts" => self.txn_props.start_ts,
                            "for_update_ts" => for_update_ts,
                            "conflicting_start_ts" => write.start_ts,
                            "conflicting_commit_ts" => commit_ts);
                        return Err(ErrorInner::PessimisticLockNotFound {
                            start_ts: self.txn_props.start_ts,
                            key: self.key.clone().into_raw()?,
                            reason: PessimisticLockNotFoundReason::NonLockKeyConflict,
                        }
                        .into());
                    }
                }
            }
            // Should check it when no lock exists, otherwise it can report error when there
            // is a lock belonging to a committed transaction which deletes the key.
            check_data_constraint(reader, self.should_not_exist, &write, commit_ts, &self.key)?;
            proof {
                assert(commit_ts.0 <= start_ts.0);
                assert forall|c: int| #[trigger] has_version(v, kb, c) implies c <= start_ts.0 by {}
                assert(!rolls_back(v, kb, start_ts.0 as int));
            }
            return Ok(Some((write, commit_ts)));
        }
        if seek_ts == TimeStamp::max() {
            self.last_change = LastChange::NotExist;
        }
        Ok(None)
    }

    fn write_lock(
        self,
        lock_status: LockStatus,
        txn: &mut MvccTxn,
        is_new_lock: bool,
        generation: u64,
        shared_locks: Option<SharedLocks>,
    ) -> (r: Result<TimeStamp>)
        requires
            self.lock_type is Some, self.lock_type.unwrap() != LockType::Shared,
            // an optimistic transaction's new lock, or [T4c-5b] a pessimistic one's two-phase record (amended or converted)
            (self.txn_props.kind is Optimistic && is_new_lock && lock_status is None)
                || (self.txn_props.kind is Pessimistic
                    && ((*self.secondary_keys is None && self.txn_props.commit_kind is TwoPc) // [T4d-1] or async commit
                        || (*self.secondary_keys is Some && self.txn_props.commit_kind is Async)
                        || (*self.secondary_keys is None && self.txn_props.commit_kind is OnePc)) // [T4d-5a] or one-phase
                    && (lock_status is None || lock_status is Pessimistic)),
            self.txn_props.kind is Pessimistic ==> self.txn_props.kind->Pessimistic_0.0 < u64::MAX, // [T4d-1]
            // [fix T-4] the converted lock's `for_update_ts` is below the maximum too (a TSO timestamp: `.next()`)
            lock_status is Pessimistic ==> lock_status->Pessimistic_0.0 < u64::MAX,
            // [T3b-2] classic or async commit (the gate); [1PC-1] or one-phase commit
            (*self.secondary_keys is None && self.txn_props.commit_kind is TwoPc)
                || (*self.secondary_keys is Some && self.txn_props.commit_kind is Async)
                || (*self.secondary_keys is None && self.txn_props.commit_kind is OnePc),
            self.txn_props.start_ts.0 < u64::MAX, self.min_commit_ts.0 <= u64::MAX,
            shared_locks is None, generation == 0,
            !features_enabled(), is_encoded(self.key.0@),
            old(txn).write_size + lock_cost(self.key.0@, self.txn_props.primary@, self.value, sec_bytes_opt(*self.secondary_keys)) <= usize::MAX,
        ensures
            buffer_frame_g(*old(txn), *txn),
            txn.write_size <= old(txn).write_size + lock_cost(self.key.0@, self.txn_props.primary@, self.value, sec_bytes_opt(*self.secondary_keys)),
            // the classic record: `Ok(0)`, the request's minimum, no guard (every error path a dead arm)
            *self.secondary_keys is None && self.txn_props.commit_kind is TwoPc && self.txn_props.kind is Optimistic ==> r is Ok && r.unwrap().0 == 0 && txn.guards == old(txn).guards
                && lock_batch(old(txn).modifies@, txn.modifies@, self.key.0@, self.lock_type.unwrap(),
                    self.txn_props.primary@, self.txn_props.start_ts, self.lock_ttl, self.value, self.txn_props.txn_size,
                    self.min_commit_ts, self.txn_props.txn_source),
            // [T4c-5b] a pessimistic transaction's record: at the mutation's TTL and minimum, at the request's `for_update_ts`
            // or (a conversion) the lock's
            self.txn_props.kind is Pessimistic && *self.secondary_keys is None && self.txn_props.commit_kind is TwoPc ==> r is Ok && r.unwrap().0 == 0 && txn.guards == old(txn).guards
                && lock_batch_p(old(txn).modifies@, txn.modifies@, self.key.0@, self.lock_type.unwrap(),
                    self.txn_props.primary@, self.txn_props.start_ts, self.value, self.txn_props.txn_size, self.txn_props.txn_source)
                && batch_lock(old(txn).modifies@, txn.modifies@, self.value).ttl == self.lock_ttl
                && batch_lock(old(txn).modifies@, txn.modifies@, self.value).min_commit_ts == self.min_commit_ts
                && (batch_lock(old(txn).modifies@, txn.modifies@, self.value).for_update_ts == self.txn_props.kind->Pessimistic_0
                    || (lock_status is Pessimistic && batch_lock(old(txn).modifies@, txn.modifies@, self.value).for_update_ts == lock_status->Pessimistic_0))
                && (lock_status is None ==> batch_lock(old(txn).modifies@, txn.modifies@, self.value).for_update_ts == self.txn_props.kind->Pessimistic_0),
            !(self.txn_props.commit_kind is OnePc) ==> txn.locks_for_1pc == old(txn).locks_for_1pc,
            self.txn_props.commit_kind is OnePc && r is Ok ==> txn.write_size <= old(txn).write_size + value_cost(self.key.0@, self.value), // [1PC-2]
            // [1PC-1] one-phase commit: the lock pending with the computed minimum, its guard pushed with it published, the
            // batch's long value; or the fallback: the classic record, the error, no guard, nothing pending
            self.txn_props.kind is Optimistic && self.txn_props.commit_kind is OnePc ==> {
                ||| (r is Ok && r.unwrap().0 > self.txn_props.start_ts.0 && r.unwrap().0 >= self.min_commit_ts.0
                    && value_batch(old(txn).modifies@, txn.modifies@, self.key.0@, self.txn_props.start_ts, self.value)
                    && pending_1pc(old(txn).locks_for_1pc@, txn.locks_for_1pc@, self.key.0@, self.lock_type.unwrap(),
                        self.txn_props.primary@, self.txn_props.start_ts, self.lock_ttl, self.value, self.txn_props.txn_size,
                        r.unwrap(), self.txn_props.txn_source)
                    && txn.guards@ == old(txn).guards@.push(txn.guards@.last())
                    && txn.guards@.last().key@ == self.key.0@
                    && txn.guards@.last().published@ == Some(txn.locks_for_1pc@.last().1))
                ||| (too_large(r) && txn.guards == old(txn).guards && txn.locks_for_1pc == old(txn).locks_for_1pc
                    && lock_batch(old(txn).modifies@, txn.modifies@, self.key.0@, self.lock_type.unwrap(),
                        self.txn_props.primary@, self.txn_props.start_ts, self.lock_ttl, self.value, self.txn_props.txn_size,
                        self.min_commit_ts, self.txn_props.txn_source))
            },
            // [T4d-5a] a pessimistic transaction's one-phase lock: pending with the computed minimum (above the request's
            // `for_update_ts`), flagged when it converts the pessimistic lock, at the conversion's `for_update_ts`, its guard
            // pushed with it published, the batch's long value; or the fallback: the two-phase record, the error, no guard,
            // nothing pending
            self.txn_props.kind is Pessimistic && self.txn_props.commit_kind is OnePc ==> {
                ||| (r is Ok && r.unwrap().0 > self.txn_props.start_ts.0 && r.unwrap().0 >= self.min_commit_ts.0
                    && r.unwrap().0 > self.txn_props.kind->Pessimistic_0.0
                    && (lock_status is Pessimistic ==> r.unwrap().0 > lock_status->Pessimistic_0.0) // [fix T-4] above the converted lock's
                    && value_batch(old(txn).modifies@, txn.modifies@, self.key.0@, self.txn_props.start_ts, self.value)
                    && pending_1pc_p(old(txn).locks_for_1pc@, txn.locks_for_1pc@, self.key.0@, self.lock_type.unwrap(),
                        self.txn_props.primary@, self.txn_props.start_ts, self.value, self.txn_props.txn_size,
                        r.unwrap(), self.txn_props.txn_source, lock_status is Pessimistic)
                    && txn.locks_for_1pc@.last().1.ttl == self.lock_ttl
                    && (txn.locks_for_1pc@.last().1.for_update_ts == self.txn_props.kind->Pessimistic_0
                        || (lock_status is Pessimistic && txn.locks_for_1pc@.last().1.for_update_ts == lock_status->Pessimistic_0))
                    && (lock_status is None ==> txn.locks_for_1pc@.last().1.for_update_ts == self.txn_props.kind->Pessimistic_0)
                    && txn.guards@ == old(txn).guards@.push(txn.guards@.last())
                    && txn.guards@.last().key@ == self.key.0@
                    && txn.guards@.last().published@ == Some(txn.locks_for_1pc@.last().1))
                ||| (too_large(r) && txn.guards == old(txn).guards && txn.locks_for_1pc == old(txn).locks_for_1pc
                    && batch_lock(old(txn).modifies@, txn.modifies@, self.value).ttl == self.lock_ttl
                    && batch_lock(old(txn).modifies@, txn.modifies@, self.value).min_commit_ts == self.min_commit_ts
                    && (batch_lock(old(txn).modifies@, txn.modifies@, self.value).for_update_ts == self.txn_props.kind->Pessimistic_0
                        || (lock_status is Pessimistic && batch_lock(old(txn).modifies@, txn.modifies@, self.value).for_update_ts == lock_status->Pessimistic_0))
                    && (lock_status is None ==> batch_lock(old(txn).modifies@, txn.modifies@, self.value).for_update_ts == self.txn_props.kind->Pessimistic_0)
                    && lock_batch_p(old(txn).modifies@, txn.modifies@, self.key.0@, self.lock_type.unwrap(),
                        self.txn_props.primary@, self.txn_props.start_ts, self.value, self.txn_props.txn_size, self.txn_props.txn_source))
            },
            // [T3b-2] the async record with the computed minimum, its guard pushed with the record published; or the
            // fallback: the classic record, the error, no guard
            // [T4d-1] a pessimistic transaction's: the async record at the conversion's `for_update_ts` with the computed
            // minimum (above the request's `for_update_ts`), its guard pushed with the record published; or the
            // fallback: the two-phase record, the error, no guard
            self.txn_props.kind is Pessimistic && *self.secondary_keys is Some ==> {
                &&& batch_lock(old(txn).modifies@, txn.modifies@, self.value).ttl == self.lock_ttl
                &&& (batch_lock(old(txn).modifies@, txn.modifies@, self.value).for_update_ts == self.txn_props.kind->Pessimistic_0
                    || (lock_status is Pessimistic && batch_lock(old(txn).modifies@, txn.modifies@, self.value).for_update_ts == lock_status->Pessimistic_0))
                &&& (lock_status is None ==> batch_lock(old(txn).modifies@, txn.modifies@, self.value).for_update_ts == self.txn_props.kind->Pessimistic_0)
                &&& {
                    ||| (r is Ok && r.unwrap().0 > self.txn_props.start_ts.0 && r.unwrap().0 >= self.min_commit_ts.0
                        && r.unwrap().0 > self.txn_props.kind->Pessimistic_0.0
                        && (lock_status is Pessimistic ==> r.unwrap().0 > lock_status->Pessimistic_0.0) // [fix T-4] above the converted lock's
                        && batch_lock(old(txn).modifies@, txn.modifies@, self.value).min_commit_ts == r.unwrap()
                        && lock_batch_ap(old(txn).modifies@, txn.modifies@, self.key.0@, self.lock_type.unwrap(),
                            self.txn_props.primary@, self.txn_props.start_ts, self.value, self.txn_props.txn_size, self.txn_props.txn_source,
                            secs(*self.secondary_keys).unwrap())
                        && txn.guards@ == old(txn).guards@.push(txn.guards@.last())
                        && txn.guards@.last().key@ == self.key.0@
                        && txn.guards@.last().published@ == lock_of(txn.modifies@.last()->Put_2@))
                    ||| (too_large(r) && txn.guards == old(txn).guards
                        && batch_lock(old(txn).modifies@, txn.modifies@, self.value).min_commit_ts == self.min_commit_ts
                        && lock_batch_p(old(txn).modifies@, txn.modifies@, self.key.0@, self.lock_type.unwrap(),
                            self.txn_props.primary@, self.txn_props.start_ts, self.value, self.txn_props.txn_size, self.txn_props.txn_source))
                }
            },
            *self.secondary_keys is Some && self.txn_props.kind is Optimistic ==> {
                ||| (r is Ok && r.unwrap().0 > self.txn_props.start_ts.0 && r.unwrap().0 >= self.min_commit_ts.0
                    && lock_batch_async(old(txn).modifies@, txn.modifies@, self.key.0@, self.lock_type.unwrap(),
                        self.txn_props.primary@, self.txn_props.start_ts, self.lock_ttl, self.value, self.txn_props.txn_size,
                        r.unwrap(), self.txn_props.txn_source, secs(*self.secondary_keys).unwrap())
                    && txn.guards@ == old(txn).guards@.push(txn.guards@.last())
                    && txn.guards@.last().key@ == self.key.0@
                    && txn.guards@.last().published@ == lock_of(txn.modifies@.last()->Put_2@))
                ||| (too_large(r) && txn.guards == old(txn).guards
                    && lock_batch(old(txn).modifies@, txn.modifies@, self.key.0@, self.lock_type.unwrap(),
                        self.txn_props.primary@, self.txn_props.start_ts, self.lock_ttl, self.value, self.txn_props.txn_size,
                        self.min_commit_ts, self.txn_props.txn_source))
            },
    {
        let ghost kb = self.key.0@;
        let ghost value0 = self.value;
        proof { lemma_sec_bytes_nonneg(sec_bytes_arg(*self.secondary_keys)); } // [T3b-2]
        let mut try_one_pc = self.try_one_pc();

        let for_update_ts_to_write = match (self.txn_props.for_update_ts(), lock_status) {
            (from_prewrite_req, LockStatus::Pessimistic(from_pessimistic_lock)) => {
                ts_max(from_prewrite_req, from_pessimistic_lock) // [port, fix T-4, T9-call] `std::cmp::max(..)` (the port's `cmp::max` is "one of the two")
            }
            (for_update_ts_from_req, _) => for_update_ts_from_req,
        };

        let mut lock = Lock::new(
            self.lock_type.unwrap(),
            primary_to_vec(self.txn_props.primary), // [port, T-slice, T9-call] `self.txn_props.primary.to_vec()`
            self.txn_props.start_ts,
            self.lock_ttl,
            None,
            for_update_ts_to_write,
            self.txn_props.txn_size,
            self.min_commit_ts,
            false,
        )
        .set_txn_source(self.txn_props.txn_source)
        .with_generation(generation);
        // Only Lock needs to record `last_change_ts` in its write record, Put or Delete
        // records themselves are effective changes.
        if last_change_ts_enabled() && self.lock_type == Some(LockType::Lock) { // [port, T-slice, T9-call] `tls_can_enable(LAST_CHANGE_TS)`
            lock = lock.set_last_change(self.last_change.clone());
        }

        if let Some(value) = self.value {
            if is_short_value(&value) {
                // If the value is short, embed it in Lock.
                lock.short_value = Some(value);
            } else {
                // value is long
                txn.put_value(self.key.clone(), self.txn_props.start_ts, value);
                proof { axiom_with_ts(kb, self.txn_props.start_ts.0 as int); }
            }
        }

        if let Some(secondary_keys) = self.secondary_keys {
            lock.use_async_commit = true;
            lock.secondaries = clone_secondaries(secondary_keys); // [port, T3b-2, T9-call] `secondary_keys.to_owned()`
        } else if try_one_pc {
            // Set `use_one_pc` to true to prevent the in-memory lock from being skipped
            // when reading with max-ts.
            lock.use_one_pc = true;
        }

        let ghost lock_before = lock;
        let ghost guards_before = txn.guards@;
        let final_min_commit_ts = if lock.use_async_commit || try_one_pc {
            let res = async_commit_timestamps(
                &self.key,
                &mut lock,
                self.txn_props.start_ts,
                for_update_ts_to_write, // [fix T-4] the original passes `self.txn_props.for_update_ts()`, the request's alone
                self.txn_props.max_commit_ts(),
                txn,
            );
            fail_point!("after_calculate_min_commit_ts");
            if let Err(Error(deref!(ErrorInner::CommitTsTooLarge { .. }))) = &res {
                try_one_pc = false;
                lock.use_one_pc = false;
                lock.use_async_commit = false;
                lock.secondaries = Vec::new();
            }
            res
        } else {
            Ok(TimeStamp::zero())
        };
        proof {
            // [T3b-2] the async path: the published record is the lock as it is written below (`Ok`), or the lock
            // is back to its classic shape (the fallback)
            if self.secondary_keys.is_some() {
                if final_min_commit_ts is Ok {
                    assert(txn.guards@.last().published@ == Some(lock));
                } else {
                    assert(lock == (Lock { use_async_commit: false, secondaries: lock.secondaries, ..lock_before }));
                    assert(lock.secondaries@.len() == 0);
                }
            }
        }

        // safety check for shared lock.
        if let Some(mut shared) = shared_locks {
            if generation > 0 {
                return Err(other_error_generation(generation)); // [port, T-slice, T9-call] `ErrorInner::Other(box_err!(.., generation)).into()`
            }
            if try_one_pc {
                return Err(other_error("shared lock prewrite is incompatible with one-phase commit")); // [port, T-slice, T9-call]
            }
            if lock.use_async_commit {
                return Err(other_error("shared lock prewrite cannot use async-commit, falling back to 2PC")); // [port, T-slice, T9-call]
            }

            shared.update_lock(lock)?;
            #[cfg(all(debug_assertions, not(verus_keep_ghost)))] // [port, T-slice] a debug assertion with a closure, out of the verifier's view
            {
                let sub_lock_type = shared
                    .get_lock(&self.txn_props.start_ts)?
                    .map(|l| l.lock_type);
                debug_assert!(
                    matches!(sub_lock_type, Some(LockType::Lock)),
                    "shared lock sub lock stored as {:?}",
                    sub_lock_type
                );
            }
            txn.put_shared_locks(self.key, &shared, false);
        } else if try_one_pc {
            proof {
                // [1PC-1] the minimum computed: the lock is the one built above with it (`async_commit_timestamps`), of the
                // one-phase shape; its guard pushed with it published
                assert(final_min_commit_ts is Ok);
                assert(lock == (Lock { min_commit_ts: final_min_commit_ts.unwrap(), ..lock_before }));
                assert(lock.use_one_pc && !lock.use_async_commit && lock.secondaries@.len() == 0);
                assert(txn.guards@.last().published@ == Some(lock));
            }
            txn.put_locks_for_1pc(self.key, lock, lock_status.has_pessimistic_lock());
            proof {
                assert(txn.locks_for_1pc@.last().0.0@ == kb);
                if self.txn_props.kind is Optimistic {
                    assert(lock_shape_1pc(txn.locks_for_1pc@.last().1, self.lock_type.unwrap(), self.txn_props.primary@, self.txn_props.start_ts,
                        self.lock_ttl, value0, self.txn_props.txn_size, final_min_commit_ts.unwrap(), self.txn_props.txn_source));
                } else {
                    // [T4d-5a] a pessimistic transaction's: at the conversion's `for_update_ts`, flagged when it converts
                    assert(lock_shape_1pc_p(txn.locks_for_1pc@.last().1, self.lock_type.unwrap(), self.txn_props.primary@, self.txn_props.start_ts,
                        value0, self.txn_props.txn_size, final_min_commit_ts.unwrap(), self.txn_props.txn_source));
                    assert(txn.locks_for_1pc@.last().2 == (lock_status is Pessimistic));
                }
            }
        } else {
            proof {
                // the lock record's size (`codec.rs`): the overhead, the primary, a short value, [T3b-2] the secondaries
                axiom_lock_bytes_len(lock);
                assert(short_len(lock.short_value) <= 255);
                assert(lock.primary@ == self.txn_props.primary@);
                assert(sec_bytes(lock.secondaries@) <= sec_bytes_opt(*self.secondary_keys)) by {
                    if lock.secondaries@.len() == 0 { assert(sec_bytes(lock.secondaries@) == 0); lemma_sec_bytes_nonneg(sec_bytes_arg(*self.secondary_keys)); }
                }
            }
            txn.put_lock(self.key, &lock, is_new_lock);
        }

        final_min_commit_ts
    }

    #[verifier::external_body] // [port, T-slice] builds the conflict error (the reply); `primary.to_vec()`
    fn write_conflict_error(
        &self,
        write: &Write,
        commit_ts: TimeStamp,
        reason: kvrpcpb::WriteConflictReason,
    ) -> (r: Result<()>)
        ensures r is Err, crate::ports::tikv::storage::mvcc::ordinary_err(r->Err_0), // [F-WR] a `WriteConflict` (or the key's decoding error)
    {
        Err(ErrorInner::WriteConflict {
            start_ts: self.txn_props.start_ts,
            conflict_start_ts: write.start_ts,
            conflict_commit_ts: commit_ts,
            key: self.key.to_raw()?,
            primary: self.txn_props.primary.to_vec(),
            reason,
        }
        .into())
    }

    /// [port, T-slice] The data assertions (`Assertion::Exist` / `NotExist`): outside the gate (`assertion_level =
    /// Off` returns at once). Trusted at the signature with what the `Off` level does; the body's closures and
    /// `matches!` guards wait for T1b.
    #[verifier::external_body]
    fn check_assertion<S: Snapshot>(
        &mut self,
        reader: &mut SnapshotReader<S>,
        write: &Option<(Write, TimeStamp)>,
        write_loaded: bool,
    ) -> (r: Result<(Option<(Write, TimeStamp)>, bool)>)
        ensures
            *self == *old(self),
            rwf(old(reader).reader) ==> rwf(reader.reader),
            reader.reader.snapshot == old(reader).reader.snapshot, reader.start_ts == old(reader).start_ts,
            self.txn_props.assertion_level == AssertionLevel::Off ==> r is Ok && r.unwrap().0 is None && !r.unwrap().1,
    {
        if self.assertion == Assertion::None
            || self.txn_props.assertion_level == AssertionLevel::Off
        {
            MVCC_PREWRITE_ASSERTION_PERF_COUNTER_VEC.none.inc();
            return Ok((None, false));
        }

        if self.txn_props.assertion_level != AssertionLevel::Strict && !write_loaded {
            MVCC_PREWRITE_ASSERTION_PERF_COUNTER_VEC
                .write_not_loaded_skip
                .inc();
            return Ok((None, false));
        }

        let mut reloaded_write = None;
        let mut reloaded = false;

        // To pass the compiler's lifetime check.
        let mut write = write;

        if write_loaded
            && write.as_ref().map_or(
                false,
                |(w, _)| matches!(w.gc_fence, Some(gc_fence_ts) if !gc_fence_ts.is_zero()),
            )
        {
            // The previously-loaded write record has an invalid gc_fence. Regard it as
            // none.
            write = &None;
        }

        // Load the most recent version if prev write is not loaded yet, or the prev
        // write is not a data version (`Put` or `Delete`)
        let need_reload = !write_loaded
            || write.as_ref().map_or(false, |(w, _)| {
                w.write_type != WriteType::Put && w.write_type != WriteType::Delete
            });
        if need_reload {
            if write_loaded {
                MVCC_PREWRITE_ASSERTION_PERF_COUNTER_VEC
                    .non_data_version_reload
                    .inc();
            } else {
                MVCC_PREWRITE_ASSERTION_PERF_COUNTER_VEC
                    .write_not_loaded_reload
                    .inc();
            }

            let reload_ts = write.as_ref().map_or(TimeStamp::max(), |(_, ts)| *ts);
            reloaded_write = reader.get_write_with_commit_ts(&self.key, reload_ts)?;
            write = &reloaded_write;
            reloaded = true;
        } else {
            MVCC_PREWRITE_ASSERTION_PERF_COUNTER_VEC.write_loaded.inc();
        }

        let assertion_err = match (self.assertion, write) {
            (Assertion::Exist, None) => {
                self.assertion_failed_error(TimeStamp::zero(), TimeStamp::zero())
            }
            (Assertion::Exist, Some((w, commit_ts))) if w.write_type == WriteType::Delete => {
                self.assertion_failed_error(w.start_ts, *commit_ts)
            }
            (Assertion::NotExist, Some((w, commit_ts))) if w.write_type == WriteType::Put => {
                self.assertion_failed_error(w.start_ts, *commit_ts)
            }
            _ => Ok(()),
        };

        // Assertion error can be caused by a rollback. So make up a constraint check if
        // the check was skipped before.
        if assertion_err.is_err() {
            if self.skip_constraint_check() {
                self.check_for_newer_version(reader)?;
            }
            let (write, commit_ts) = write
                .as_ref()
                .map(|(w, ts)| (Some(w), Some(ts)))
                .unwrap_or((None, None));
            error!("assertion failure"; "assertion" => ?self.assertion, "write" => ?write,
            "commit_ts" => commit_ts, "mutation" => ?self);
            assertion_err?;
        }

        Ok((reloaded_write, reloaded))
    }

    #[verifier::external_body] // [port, T-slice] builds the assertion error (the reply)
    fn assertion_failed_error(
        &self,
        existing_start_ts: TimeStamp,
        existing_commit_ts: TimeStamp,
    ) -> (r: Result<()>)
        ensures r is Err,
    {
        Err(ErrorInner::AssertionFailed {
            start_ts: self.txn_props.start_ts,
            key: self.key.to_raw()?,
            assertion: self.assertion,
            existing_start_ts,
            existing_commit_ts,
        }
        .into())
    }

    fn skip_constraint_check(&self) -> (r: bool)
        ensures
            self.txn_props.kind is Optimistic ==> r == self.txn_props.kind->Optimistic_0,
            self.txn_props.kind is Pessimistic && self.pessimistic_action == PrewriteRequestPessimisticAction::DoPessimisticCheck ==> r, // [T4c-5b]
    {
        match &self.txn_props.kind {
            TransactionKind::Optimistic(s) => *s,
            TransactionKind::Pessimistic(_) => {
                match self.pessimistic_action {
                    DoPessimisticCheck => true,
                    // For non-pessimistic-locked keys, do not skip constraint check when retrying.
                    // This intents to protect idempotency.
                    // Ref: https://github.com/tikv/tikv/issues/11187
                    SkipPessimisticCheck => !self.txn_props.is_retry_request,
                    // For keys that postpones constraint check to prewrite, do not skip constraint
                    // check.
                    PrewriteRequestPessimisticAction::DoConstraintCheck => false,
                }
            }
        }
    }

    fn need_min_commit_ts(&self) -> (r: bool)
        ensures r == (self.txn_props.commit_kind is Async || self.txn_props.commit_kind is OnePc)
    {
        matches!(
            &self.txn_props.commit_kind,
            CommitKind::Async(_) | CommitKind::OnePc(_)
        )
    }

    fn try_one_pc(&self) -> (r: bool)
        ensures r == (self.txn_props.commit_kind is OnePc)
    {
        matches!(&self.txn_props.commit_kind, CommitKind::OnePc(_))
    }
}

// The final_min_commit_ts will be calculated if either async commit or 1PC is
// enabled. It's allowed to enable 1PC without enabling async commit.
/// [T3b-2] Verified. The closure `key_guard.with_lock(|l| { .. })` is opened into the slot operations
/// (`cm_lock_slot` .. `cm_unlock_slot`): the same critical section as one guard object (Verus closures cannot take
/// `&mut` parameters), with `max_ts` read through the slot (what the fence argument rests on); `cmp::max` on
/// timestamps as `ts_max` (the port's `cmp::max` specification says only "one of the two"); the closure's
/// `return Err(..)` releases the slot explicitly. `[port, T3b-2, T9-closure]`, docs/ghost-log/tikv/port-audit.md §4.45.
fn async_commit_timestamps(
    key: &Key,
    lock: &mut Lock,
    start_ts: TimeStamp,
    for_update_ts: TimeStamp,
    max_commit_ts: TimeStamp,
    txn: &mut MvccTxn,
) -> (r: Result<TimeStamp>)
    requires start_ts.0 < u64::MAX, for_update_ts.0 < u64::MAX, // [T4d-1] a pessimistic request's `for_update_ts` too
    ensures
        txn.start_ts == old(txn).start_ts, txn.write_size == old(txn).write_size, txn.modifies == old(txn).modifies,
        txn.locks_for_1pc == old(txn).locks_for_1pc, txn.new_locks == old(txn).new_locks,
        txn.concurrency_manager == old(txn).concurrency_manager,
        r is Ok ==> *lock == (Lock { min_commit_ts: r.unwrap(), ..*old(lock) })
            && r.unwrap().0 > start_ts.0 && r.unwrap().0 >= old(lock).min_commit_ts.0
            && r.unwrap().0 > for_update_ts.0 // [T4d-1] above the request's `for_update_ts`
            && txn.guards@ == old(txn).guards@.push(txn.guards@.last())
            && txn.guards@.last().key@ == key.0@ && txn.guards@.last().published@ == Some(*lock),
        r is Err ==> *lock == *old(lock) && txn.guards == old(txn).guards && too_large(r),
{
    // This operation should not block because the latch makes sure only one thread
    // is operating on this key.
    let mut key_guard = cm_lock_key(&txn.concurrency_manager, key); // `block_on(txn.concurrency_manager.lock_key(key))`

    let mut slot = cm_lock_slot(&txn.concurrency_manager, &key_guard); // `key_guard.with_lock(|l| {`
    let max_ts = slot_max_ts(&mut slot); // `txn.concurrency_manager.max_ts()`
    fail_point!("before-set-lock-in-memory");
    let min_commit_ts = ts_max(ts_max(max_ts, start_ts), for_update_ts).next();
    let min_commit_ts = ts_max(lock.min_commit_ts, min_commit_ts);

    #[cfg(feature = "failpoints")]
    let injected_fallback = (|| {
        fail_point!("async_commit_1pc_force_fallback", |_| {
            info!("[failpoint] injected fallback for async commit/1pc transaction"; "start_ts" => start_ts);
            true
        });
        false
    })();
    #[cfg(not(feature = "failpoints"))]
    let injected_fallback = false;

    if (!max_commit_ts.is_zero() && min_commit_ts > max_commit_ts) || injected_fallback {
        warn!("commit_ts is too large, fallback to normal 2PC";
            "key" => crate::ports::tikv::shims::log_wrappers::Value::key(key.as_encoded()),
            "start_ts" => start_ts,
            "min_commit_ts" => min_commit_ts,
            "max_commit_ts" => max_commit_ts,
            "lock" => ?lock);
        cm_unlock_slot(&mut key_guard, slot); // the closure's early return leaves `with_lock`
        return Err(commit_ts_too_large(start_ts, min_commit_ts, max_commit_ts)); // `ErrorInner::CommitTsTooLarge { .. }` through `?`
    }

    lock.min_commit_ts = min_commit_ts;
    slot_set(&mut slot, Some(clone_lock(lock))); // `*l = Some(lock.clone())`
    let final_min_commit_ts = min_commit_ts; // `Ok(min_commit_ts)` out of the closure, `?`
    cm_unlock_slot(&mut key_guard, slot); // `})`

    txn.guards.push(key_guard);

    Ok(final_min_commit_ts)
}

/// [port, T3b-2, T9-call] `cmp::max` on two timestamps (the port's `core::cmp::max` specification is "one of the two").
fn ts_max(a: TimeStamp, b: TimeStamp) -> (r: TimeStamp)
    ensures r.0 == if a.0 >= b.0 { a.0 } else { b.0 },
{
    if a.0 >= b.0 { a } else { b }
}

/// [port, T3b-2, T9-call] `secondary_keys.to_owned()`: a copy of the secondaries (vstd has no spec for `to_owned`).
#[verifier::external_body]
fn clone_secondaries(s: &Vec<Vec<u8>>) -> (r: Vec<Vec<u8>>)
    ensures r@ == s@,
{
    s.to_owned()
}

/// [port, T3b-2, T9-call] `lock.clone()` (the derived clone has no specification).
#[verifier::external_body]
fn clone_lock(l: &Lock) -> (r: Lock)
    ensures r == *l,
{
    l.clone()
}

/// [port, T3b-2, T9-call] `ErrorInner::CommitTsTooLarge { start_ts, min_commit_ts, max_commit_ts }` as the error the
/// closure's `?` would make of it.
#[verifier::external_body]
fn commit_ts_too_large(start_ts: TimeStamp, min_commit_ts: TimeStamp, max_commit_ts: TimeStamp) -> (r: Error)
    ensures (*r.0) is CommitTsTooLarge,
{
    ErrorInner::CommitTsTooLarge { start_ts, min_commit_ts, max_commit_ts }.into()
}

// TiKV may fails to write pessimistic locks due to pipelined process.
// If the data is not changed after acquiring the lock, we can still prewrite
// the key.
fn amend_pessimistic_lock<S: Snapshot>( // [port, T4c-5b] in the gate (was `external_body`, T-slice)
    mutation: &mut PrewriteMutation<'_>,
    reader: &mut SnapshotReader<S>,
) -> (r: Result<()>)
    requires
        rwf(old(reader).reader), view_ok(old(reader).reader.snapshot.mvcc_view()), is_encoded(old(mutation).key.0@),
        old(mutation).txn_props.assertion_level == AssertionLevel::Off, // [F-WR] the gate's (`prewrite_gate`): the assertion passes
    ensures
        rwf(old(reader).reader) ==> rwf(reader.reader),
        reader.reader.snapshot == old(reader).reader.snapshot, reader.start_ts == old(reader).start_ts,
        *mutation == (PrewriteMutation { last_change: mutation.last_change, ..*old(mutation) }),
        r is Err ==> crate::ports::tikv::storage::mvcc::ordinary_err(r->Err_0), // [F-WR]
        // [T4c-5b] every version of the key below the start
        r is Ok ==> amend_facts(old(reader).reader.snapshot.mvcc_view(), old(mutation).key.0@, old(reader).start_ts),
{
    let ghost v = reader.reader.snapshot.mvcc_view();
    let ghost kb = mutation.key.0@;
    let write = reader.seek_write(&mutation.key, TimeStamp::max())?;
    if let Some((commit_ts, write)) = write.as_ref() {
        // The invariants of pessimistic locks are:
        //   1. lock's for_update_ts >= key's latest commit_ts
        //   2. lock's for_update_ts >= txn's start_ts
        //   3. If the data is changed after acquiring the pessimistic lock, key's new
        // commit_ts > lock's for_update_ts
        //
        // So, if the key's latest commit_ts is still less than or equal to lock's
        // for_update_ts, the data is not changed. However, we can't get lock's
        // for_update_ts in current implementation (txn's for_update_ts is updated for
        // each DML), we can only use txn's start_ts to check -- If the key's
        // commit_ts is less than txn's start_ts, it's less than
        // lock's for_update_ts too.
        if *commit_ts >= reader.start_ts {
            warn!(
                "prewrite failed (pessimistic lock not found)";
                "start_ts" => reader.start_ts,
                "commit_ts" => *commit_ts,
                "key" => %mutation.key
            );
            MVCC_CONFLICT_COUNTER
                .pipelined_acquire_pessimistic_lock_amend_fail
                .inc();
            return Err(ErrorInner::PessimisticLockNotFound {
                start_ts: reader.start_ts,
                key: mutation.key.clone().into_raw()?,
                reason: PessimisticLockNotFoundReason::LockMissingAmendFail,
            }
            .into());
        }
        proof { // [port, T4c-5b] every version at or below the newest, which is below the start
            assert forall|c: int| #[trigger] has_version(v, kb, c) implies c < reader.start_ts.0 by { axiom_with_ts(kb, c); }
        }
        mutation.last_change =
            next_last_change_info(&mutation.key, write, reader.start_ts, reader, *commit_ts)?;
    } else {
        proof { // [port, T4c-5b] no version at all
            assert forall|c: int| #[trigger] has_version(v, kb, c) implies c < reader.start_ts.0 by { axiom_with_ts(kb, c); }
        }
        mutation.last_change = LastChange::NotExist;
    }
    // Used pipelined pessimistic lock acquiring in this txn but failed
    // Luckily no other txn modified this lock, amend it by treat it as optimistic
    // txn.
    MVCC_CONFLICT_COUNTER
        .pipelined_acquire_pessimistic_lock_amend_success
        .inc();

    // Check assertion after amending.
    // [port, T4c-5b, T3] `write.map(|(w, ts)| (ts, w))` as a match (a closure's result is opaque to the verifier)
    mutation.check_assertion(reader, &match write { Some((c, w)) => Some((w, c)), None => None }, true)?;

    Ok(())
}

} // verus!

#[cfg(test)] // [port, T9-cfg] TiKV exposes its mvcc test helpers to other crates; here they compile only as tests
pub mod tests {
    #[cfg(test)]
    use std::borrow::Cow;
    #[cfg(test)]
    use std::sync::Arc;

    use crate::ports::tikv::shims::concurrency_manager::ConcurrencyManager;
    use crate::ports::tikv::shims::kvproto::kvrpcpb::Context;
    #[cfg(test)]
    use rand::{Rng, SeedableRng};
    #[cfg(test)]
    use crate::ports::tikv::storage::kv::RocksEngine;
    #[cfg(test)]
    use crate::ports::tikv::txn_types::{OldValue, PessimisticLock, TsSet};

    use super::*;
    use crate::ports::tikv::storage::{Engine, mvcc::tests::*};
    #[cfg(test)]
    use crate::ports::tikv::storage::{
        kv::RocksSnapshot,
        txn::{
            commands::pessimistic_rollback::tests::must_success as must_pessimistic_rollback,
            commands::prewrite::fallback_1pc_locks, tests::*,
        },
    };

    fn optimistic_txn_props(primary: &[u8], start_ts: TimeStamp) -> TransactionProperties<'_> {
        TransactionProperties {
            start_ts,
            kind: TransactionKind::Optimistic(false),
            commit_kind: CommitKind::TwoPc,
            primary,
            txn_size: 0,
            lock_ttl: 0,
            min_commit_ts: TimeStamp::default(),
            need_old_value: false,
            is_retry_request: false,
            assertion_level: AssertionLevel::Off,
            txn_source: 0,
        }
    }

    #[cfg(test)]
    fn optimistic_async_props(
        primary: &[u8],
        start_ts: TimeStamp,
        max_commit_ts: TimeStamp,
        txn_size: u64,
        one_pc: bool,
    ) -> TransactionProperties<'_> {
        TransactionProperties {
            start_ts,
            kind: TransactionKind::Optimistic(false),
            commit_kind: if one_pc {
                CommitKind::OnePc(max_commit_ts)
            } else {
                CommitKind::Async(max_commit_ts)
            },
            primary,
            txn_size,
            lock_ttl: 2000,
            min_commit_ts: 10.into(),
            need_old_value: true,
            is_retry_request: false,
            assertion_level: AssertionLevel::Off,
            txn_source: 0,
        }
    }

    #[cfg(test)]
    fn shared_pessimistic_props(
        primary: &[u8],
        start_ts: TimeStamp,
        for_update_ts: TimeStamp,
        lock_ttl: u64,
    ) -> TransactionProperties<'_> {
        TransactionProperties {
            start_ts,
            kind: TransactionKind::Pessimistic(for_update_ts),
            commit_kind: CommitKind::TwoPc,
            primary,
            txn_size: 0,
            lock_ttl,
            min_commit_ts: TimeStamp::zero(),
            need_old_value: false,
            is_retry_request: false,
            assertion_level: AssertionLevel::Off,
            txn_source: 0,
        }
    }

    #[cfg(test)]
    fn prepare_shared_pessimistic_lock<E: Engine>(
        engine: &mut E,
        key: &[u8],
        pk: &[u8],
        start_ts: TimeStamp,
        for_update_ts: TimeStamp,
    ) {
        let ctx = Context::default();
        let cm = ConcurrencyManager::new(for_update_ts);
        let mut txn = MvccTxn::new(start_ts, cm);
        let pessimistic_lock = PessimisticLock {
            primary: pk.to_vec().into_boxed_slice(),
            start_ts,
            ttl: 2000,
            for_update_ts,
            min_commit_ts: TimeStamp::zero(),
            last_change: LastChange::Unknown,
            is_locked_with_conflict: false,
        };
        let mut shared_locks = SharedLocks::new();
        shared_locks
            .insert_lock(pessimistic_lock.into_lock())
            .unwrap();
        txn.put_shared_locks(Key::from_raw(key), &shared_locks, true);
        write(engine, &ctx, txn.into_modifies());
    }

    // Insert has a constraint that key should not exist
    pub fn try_prewrite_insert<E: Engine>(
        engine: &mut E,
        key: &[u8],
        value: &[u8],
        pk: &[u8],
        ts: impl Into<TimeStamp>,
    ) -> Result<()> {
        let ctx = Context::default();
        let snapshot = engine.snapshot(Default::default()).unwrap();
        let ts = ts.into();
        let cm = ConcurrencyManager::new(ts);
        let mut txn = MvccTxn::new(ts, cm);
        let mut reader = SnapshotReader::new(ts, snapshot, true);

        let mut props = optimistic_txn_props(pk, ts);
        props.need_old_value = true;
        let (_, old_value) = prewrite(
            &mut txn,
            &mut reader,
            &props,
            Mutation::make_insert(Key::from_raw(key), value.to_vec()),
            &None,
            SkipPessimisticCheck,
            None,
        )?;
        // Insert must be None if the key is not lock, or be Unspecified if the
        // key is already locked.
        assert!(
            matches!(old_value, OldValue::None | OldValue::Unspecified),
            "{:?}",
            old_value
        );
        write(engine, &ctx, txn.into_modifies());
        Ok(())
    }

    pub fn try_prewrite_check_not_exists<E: Engine>(
        engine: &mut E,
        key: &[u8],
        pk: &[u8],
        ts: impl Into<TimeStamp>,
    ) -> Result<()> {
        let snapshot = engine.snapshot(Default::default()).unwrap();
        let ts = ts.into();
        let cm = ConcurrencyManager::new(ts);
        let mut txn = MvccTxn::new(ts, cm);
        let mut reader = SnapshotReader::new(ts, snapshot, true);

        let (_, old_value) = prewrite(
            &mut txn,
            &mut reader,
            &optimistic_txn_props(pk, ts),
            Mutation::make_check_not_exists(Key::from_raw(key)),
            &None,
            DoPessimisticCheck,
            None,
        )?;
        assert_eq!(old_value, OldValue::Unspecified);
        Ok(())
    }

    #[test]
    fn test_async_commit_prewrite_check_max_commit_ts() {
        let mut engine = crate::ports::tikv::storage::TestEngineBuilder::new().build().unwrap();
        let cm = ConcurrencyManager::new(42.into());

        let snapshot = engine.snapshot(Default::default()).unwrap();
        let mut txn = MvccTxn::new(10.into(), cm.clone());
        let mut reader = SnapshotReader::new(10.into(), snapshot, true);

        // calculated commit_ts = 43 ≤ 50, ok
        let (_, old_value) = prewrite(
            &mut txn,
            &mut reader,
            &optimistic_async_props(b"k1", 10.into(), 50.into(), 2, false),
            Mutation::make_put(Key::from_raw(b"k1"), b"v1".to_vec()),
            &Some(vec![b"k2".to_vec()]),
            SkipPessimisticCheck,
            None,
        )
        .unwrap();
        assert_eq!(old_value, OldValue::None);

        cm.update_max_ts(60.into(), "").unwrap();
        // calculated commit_ts = 61 > 50, err
        let err = prewrite(
            &mut txn,
            &mut reader,
            &optimistic_async_props(b"k1", 10.into(), 50.into(), 1, false),
            Mutation::make_put(Key::from_raw(b"k2"), b"v2".to_vec()),
            &Some(vec![]),
            SkipPessimisticCheck,
            None,
        )
        .unwrap_err();
        assert!(matches!(
            err,
            Error(deref!(ErrorInner::CommitTsTooLarge { .. }))
        ));

        let modifies = txn.into_modifies();
        assert_eq!(modifies.len(), 2); // the mutation that meets CommitTsTooLarge still exists
        write(&engine, &Default::default(), modifies);
        assert!(must_locked(&mut engine, b"k1", 10).use_async_commit);
        // The written lock should not have use_async_commit flag.
        assert!(!must_locked(&mut engine, b"k2", 10).use_async_commit);
    }

    #[test]
    fn test_async_commit_prewrite_min_commit_ts() {
        let mut engine = crate::ports::tikv::storage::TestEngineBuilder::new().build().unwrap();
        let cm = ConcurrencyManager::new(41.into());
        let snapshot = engine.snapshot(Default::default()).unwrap();

        // should_not_write mutations don't write locks or change data so that they
        // needn't ask the concurrency manager for max_ts. Its min_commit_ts may
        // be less than or equal to max_ts.
        let mut props = optimistic_async_props(b"k0", 10.into(), 50.into(), 2, false);
        props.min_commit_ts = 11.into();
        let mut txn = MvccTxn::new(10.into(), cm.clone());
        let mut reader = SnapshotReader::new(10.into(), snapshot.clone(), false);
        let (min_ts, old_value) = prewrite(
            &mut txn,
            &mut reader,
            &props,
            Mutation::make_check_not_exists(Key::from_raw(b"k0")),
            &Some(vec![]),
            SkipPessimisticCheck,
            None,
        )
        .unwrap();
        assert!(min_ts > props.start_ts);
        assert!(min_ts >= props.min_commit_ts);
        assert!(min_ts < 41.into());
        assert_eq!(old_value, OldValue::Unspecified);

        // `checkNotExists` is equivalent to a get operation, so it should update the
        // max_ts.
        let mut props = optimistic_txn_props(b"k0", 42.into());
        props.min_commit_ts = 43.into();
        let mut txn = MvccTxn::new(42.into(), cm.clone());
        let mut reader = SnapshotReader::new(42.into(), snapshot.clone(), false);
        let (_, old_value) = prewrite(
            &mut txn,
            &mut reader,
            &props,
            Mutation::make_check_not_exists(Key::from_raw(b"k0")),
            &Some(vec![]),
            SkipPessimisticCheck,
            None,
        )
        .unwrap();
        assert_eq!(cm.max_ts(), props.start_ts);
        assert_eq!(old_value, OldValue::Unspecified);

        // should_write mutations' min_commit_ts must be > max_ts
        let mut txn = MvccTxn::new(10.into(), cm.clone());
        let mut reader = SnapshotReader::new(10.into(), snapshot.clone(), false);
        let (min_ts, old_value) = prewrite(
            &mut txn,
            &mut reader,
            &optimistic_async_props(b"k1", 10.into(), 50.into(), 2, false),
            Mutation::make_put(Key::from_raw(b"k1"), b"v1".to_vec()),
            &Some(vec![b"k2".to_vec()]),
            SkipPessimisticCheck,
            None,
        )
        .unwrap();
        assert!(min_ts > 42.into());
        assert!(min_ts < 50.into());
        assert_eq!(old_value, OldValue::None);

        for &should_not_write in &[false, true] {
            let mutation = if should_not_write {
                Mutation::make_check_not_exists(Key::from_raw(b"k3"))
            } else {
                Mutation::make_put(Key::from_raw(b"k3"), b"v1".to_vec())
            };

            // min_commit_ts must be > start_ts
            let mut txn = MvccTxn::new(44.into(), cm.clone());
            let mut reader = SnapshotReader::new(44.into(), snapshot.clone(), false);
            let (min_ts, old_value) = prewrite(
                &mut txn,
                &mut reader,
                &optimistic_async_props(b"k3", 44.into(), 50.into(), 2, false),
                mutation.clone(),
                &Some(vec![b"k4".to_vec()]),
                SkipPessimisticCheck,
                None,
            )
            .unwrap();
            assert!(min_ts > 44.into());
            assert!(min_ts < 50.into());
            txn.take_guards();
            if should_not_write {
                assert_eq!(old_value, OldValue::Unspecified);
            } else {
                assert_eq!(old_value, OldValue::None);
            }

            // min_commit_ts must be > for_update_ts
            if !should_not_write {
                let mut props = optimistic_async_props(b"k5", 44.into(), 50.into(), 2, false);
                props.kind = TransactionKind::Pessimistic(45.into());
                let (min_ts, old_value) = prewrite(
                    &mut txn,
                    &mut reader,
                    &props,
                    mutation.clone(),
                    &Some(vec![b"k6".to_vec()]),
                    SkipPessimisticCheck,
                    None,
                )
                .unwrap();
                assert!(min_ts > 45.into());
                assert!(min_ts < 50.into());
                txn.take_guards();
                // Pessimistic txn skips constraint check, does not read previous write.
                assert_eq!(old_value, OldValue::Unspecified);
            }

            // min_commit_ts must be >= txn min_commit_ts
            let mut props = optimistic_async_props(b"k7", 44.into(), 50.into(), 2, false);
            props.min_commit_ts = 46.into();
            let (min_ts, old_value) = prewrite(
                &mut txn,
                &mut reader,
                &props,
                mutation.clone(),
                &Some(vec![b"k8".to_vec()]),
                SkipPessimisticCheck,
                None,
            )
            .unwrap();
            assert!(min_ts >= 46.into());
            assert!(min_ts < 50.into());
            txn.take_guards();
            if should_not_write {
                assert_eq!(old_value, OldValue::Unspecified);
            } else {
                assert_eq!(old_value, OldValue::None);
            }
        }
    }

    #[test]
    fn test_1pc_check_max_commit_ts() {
        let mut engine = crate::ports::tikv::storage::TestEngineBuilder::new().build().unwrap();
        let cm = ConcurrencyManager::new(42.into());

        let snapshot = engine.snapshot(Default::default()).unwrap();

        let mut txn = MvccTxn::new(10.into(), cm.clone());
        let mut reader = SnapshotReader::new(10.into(), snapshot, false);
        // calculated commit_ts = 43 ≤ 50, ok
        let (_, old_value) = prewrite(
            &mut txn,
            &mut reader,
            &optimistic_async_props(b"k1", 10.into(), 50.into(), 2, true),
            Mutation::make_put(Key::from_raw(b"k1"), b"v1".to_vec()),
            &None,
            SkipPessimisticCheck,
            None,
        )
        .unwrap();
        assert_eq!(old_value, OldValue::None);

        cm.update_max_ts(60.into(), "").unwrap();
        // calculated commit_ts = 61 > 50, err
        let err = prewrite(
            &mut txn,
            &mut reader,
            &optimistic_async_props(b"k1", 10.into(), 50.into(), 1, true),
            Mutation::make_put(Key::from_raw(b"k2"), b"v2".to_vec()),
            &None,
            SkipPessimisticCheck,
            None,
        )
        .unwrap_err();
        assert!(matches!(
            err,
            Error(deref!(ErrorInner::CommitTsTooLarge { .. }))
        ));

        fallback_1pc_locks(&mut txn);
        let modifies = txn.into_modifies();
        assert_eq!(modifies.len(), 2); // the mutation that meets CommitTsTooLarge still exists
        write(&engine, &Default::default(), modifies);
        // success 1pc prewrite needs to be transformed to locks
        assert!(!must_locked(&mut engine, b"k1", 10).use_async_commit);
        assert!(!must_locked(&mut engine, b"k2", 10).use_async_commit);
        assert!(!must_locked(&mut engine, b"k1", 10).use_one_pc);
        assert!(!must_locked(&mut engine, b"k2", 10).use_one_pc);
    }

    pub fn try_pessimistic_prewrite_check_not_exists<E: Engine>(
        engine: &mut E,
        key: &[u8],
        pk: &[u8],
        ts: impl Into<TimeStamp>,
    ) -> Result<()> {
        let snapshot = engine.snapshot(Default::default()).unwrap();
        let ts = ts.into();
        let cm = ConcurrencyManager::new(ts);
        let mut txn = MvccTxn::new(ts, cm);
        let mut reader = SnapshotReader::new(ts, snapshot, false);

        let (_, old_value) = prewrite(
            &mut txn,
            &mut reader,
            &TransactionProperties {
                start_ts: ts,
                kind: TransactionKind::Pessimistic(TimeStamp::default()),
                commit_kind: CommitKind::TwoPc,
                primary: pk,
                txn_size: 0,
                lock_ttl: 0,
                min_commit_ts: TimeStamp::default(),
                need_old_value: true,
                is_retry_request: false,
                assertion_level: AssertionLevel::Off,
                txn_source: 0,
            },
            Mutation::make_check_not_exists(Key::from_raw(key)),
            &None,
            SkipPessimisticCheck,
            None,
        )?;
        assert_eq!(old_value, OldValue::Unspecified);
        Ok(())
    }

    #[test]
    fn test_async_commit_pessimistic_prewrite_check_max_commit_ts() {
        let mut engine = crate::ports::tikv::storage::TestEngineBuilder::new().build().unwrap();
        let cm = ConcurrencyManager::new(42.into());

        must_acquire_pessimistic_lock(&mut engine, b"k1", b"k1", 10, 10);
        must_acquire_pessimistic_lock(&mut engine, b"k2", b"k1", 10, 10);

        let snapshot = engine.snapshot(Default::default()).unwrap();

        let mut txn = MvccTxn::new(10.into(), cm.clone());
        let mut reader = SnapshotReader::new(10.into(), snapshot, false);
        let txn_props = TransactionProperties {
            start_ts: 10.into(),
            kind: TransactionKind::Pessimistic(20.into()),
            commit_kind: CommitKind::Async(50.into()),
            primary: b"k1",
            txn_size: 2,
            lock_ttl: 2000,
            min_commit_ts: 10.into(),
            need_old_value: true,
            is_retry_request: false,
            assertion_level: AssertionLevel::Off,
            txn_source: 0,
        };
        // calculated commit_ts = 43 ≤ 50, ok
        let (_, old_value) = prewrite(
            &mut txn,
            &mut reader,
            &txn_props,
            Mutation::make_put(Key::from_raw(b"k1"), b"v1".to_vec()),
            &Some(vec![b"k2".to_vec()]),
            DoPessimisticCheck,
            None,
        )
        .unwrap();
        // Pessimistic txn skips constraint check, does not read previous write.
        assert_eq!(old_value, OldValue::Unspecified);

        cm.update_max_ts(60.into(), "").unwrap();
        // calculated commit_ts = 61 > 50, ok
        prewrite(
            &mut txn,
            &mut reader,
            &txn_props,
            Mutation::make_put(Key::from_raw(b"k2"), b"v2".to_vec()),
            &Some(vec![]),
            DoPessimisticCheck,
            None,
        )
        .unwrap_err();
    }

    #[test]
    fn test_1pc_pessimistic_prewrite_check_max_commit_ts() {
        let mut engine = crate::ports::tikv::storage::TestEngineBuilder::new().build().unwrap();
        let cm = ConcurrencyManager::new(42.into());

        must_acquire_pessimistic_lock(&mut engine, b"k1", b"k1", 10, 10);
        must_acquire_pessimistic_lock(&mut engine, b"k2", b"k1", 10, 10);

        let snapshot = engine.snapshot(Default::default()).unwrap();

        let mut txn = MvccTxn::new(10.into(), cm.clone());
        let mut reader = SnapshotReader::new(10.into(), snapshot, false);
        let txn_props = TransactionProperties {
            start_ts: 10.into(),
            kind: TransactionKind::Pessimistic(20.into()),
            commit_kind: CommitKind::OnePc(50.into()),
            primary: b"k1",
            txn_size: 2,
            lock_ttl: 2000,
            min_commit_ts: 10.into(),
            need_old_value: true,
            is_retry_request: false,
            assertion_level: AssertionLevel::Off,
            txn_source: 0,
        };
        // calculated commit_ts = 43 ≤ 50, ok
        let (_, old_value) = prewrite(
            &mut txn,
            &mut reader,
            &txn_props,
            Mutation::make_put(Key::from_raw(b"k1"), b"v1".to_vec()),
            &None,
            DoPessimisticCheck,
            None,
        )
        .unwrap();
        // Pessimistic txn skips constraint check, does not read previous write.
        assert_eq!(old_value, OldValue::Unspecified);

        cm.update_max_ts(60.into(), "").unwrap();
        // calculated commit_ts = 61 > 50, ok
        prewrite(
            &mut txn,
            &mut reader,
            &txn_props,
            Mutation::make_put(Key::from_raw(b"k2"), b"v2".to_vec()),
            &None,
            DoPessimisticCheck,
            None,
        )
        .unwrap_err();
    }

    #[test]
    fn test_prewrite_check_gc_fence() {
        let mut engine = crate::ports::tikv::storage::TestEngineBuilder::new().build().unwrap();
        let cm = ConcurrencyManager::new(1.into());

        // PUT,           Read
        //  `------^
        must_prewrite_put(&mut engine, b"k1", b"v1", b"k1", 10);
        must_commit(&mut engine, b"k1", 10, 30);
        must_cleanup_with_gc_fence(&mut engine, b"k1", 30, 0, 40, true);

        // PUT,           Read
        //  * (GC fence ts = 0)
        must_prewrite_put(&mut engine, b"k2", b"v2", b"k2", 11);
        must_commit(&mut engine, b"k2", 11, 30);
        must_cleanup_with_gc_fence(&mut engine, b"k2", 30, 0, 0, true);

        // PUT, LOCK,   LOCK, Read
        //  `---------^
        must_prewrite_put(&mut engine, b"k3", b"v3", b"k3", 12);
        must_commit(&mut engine, b"k3", 12, 30);
        must_prewrite_lock(&mut engine, b"k3", b"k3", 37);
        must_commit(&mut engine, b"k3", 37, 38);
        must_cleanup_with_gc_fence(&mut engine, b"k3", 30, 0, 40, true);
        must_prewrite_lock(&mut engine, b"k3", b"k3", 42);
        must_commit(&mut engine, b"k3", 42, 43);

        // PUT, LOCK,   LOCK, Read
        //  *
        must_prewrite_put(&mut engine, b"k4", b"v4", b"k4", 13);
        must_commit(&mut engine, b"k4", 13, 30);
        must_prewrite_lock(&mut engine, b"k4", b"k4", 37);
        must_commit(&mut engine, b"k4", 37, 38);
        must_prewrite_lock(&mut engine, b"k4", b"k4", 42);
        must_commit(&mut engine, b"k4", 42, 43);
        must_cleanup_with_gc_fence(&mut engine, b"k4", 30, 0, 0, true);

        // PUT,   PUT,    READ
        //  `-----^ `------^
        must_prewrite_put(&mut engine, b"k5", b"v5", b"k5", 14);
        must_commit(&mut engine, b"k5", 14, 20);
        must_prewrite_put(&mut engine, b"k5", b"v5x", b"k5", 21);
        must_commit(&mut engine, b"k5", 21, 30);
        must_cleanup_with_gc_fence(&mut engine, b"k5", 20, 0, 30, false);
        must_cleanup_with_gc_fence(&mut engine, b"k5", 30, 0, 40, true);

        // PUT,   PUT,    READ
        //  `-----^ *
        must_prewrite_put(&mut engine, b"k6", b"v6", b"k6", 15);
        must_commit(&mut engine, b"k6", 15, 20);
        must_prewrite_put(&mut engine, b"k6", b"v6x", b"k6", 22);
        must_commit(&mut engine, b"k6", 22, 30);
        must_cleanup_with_gc_fence(&mut engine, b"k6", 20, 0, 30, false);
        must_cleanup_with_gc_fence(&mut engine, b"k6", 30, 0, 0, true);

        // PUT,  LOCK,    READ
        //  `----------^
        // Note that this case is special because usually the `LOCK` is the first write
        // already got during prewrite/acquire_pessimistic_lock and will continue
        // searching an older version from the `LOCK` record.
        must_prewrite_put(&mut engine, b"k7", b"v7", b"k7", 16);
        must_commit(&mut engine, b"k7", 16, 30);
        must_prewrite_lock(&mut engine, b"k7", b"k7", 37);
        must_commit(&mut engine, b"k7", 37, 38);
        must_cleanup_with_gc_fence(&mut engine, b"k7", 30, 0, 40, true);

        // 1. Check GC fence when doing constraint check with the older version.
        let snapshot = engine.snapshot(Default::default()).unwrap();

        let mut txn = MvccTxn::new(50.into(), cm.clone());
        let mut reader = SnapshotReader::new(50.into(), snapshot.clone(), false);
        let txn_props = TransactionProperties {
            start_ts: 50.into(),
            kind: TransactionKind::Optimistic(false),
            commit_kind: CommitKind::TwoPc,
            primary: b"k1",
            txn_size: 6,
            lock_ttl: 2000,
            min_commit_ts: 51.into(),
            need_old_value: true,
            is_retry_request: false,
            assertion_level: AssertionLevel::Off,
            txn_source: 0,
        };

        let cases = vec![
            (b"k1", true),
            (b"k2", false),
            (b"k3", true),
            (b"k4", false),
            (b"k5", true),
            (b"k6", false),
            (b"k7", true),
        ];

        for (key, success) in cases {
            let res = prewrite(
                &mut txn,
                &mut reader,
                &txn_props,
                Mutation::make_check_not_exists(Key::from_raw(key)),
                &None,
                SkipPessimisticCheck,
                None,
            );
            if success {
                let res = res.unwrap();
                assert_eq!(res.1, OldValue::Unspecified);
            } else {
                res.unwrap_err();
            }

            let res = prewrite(
                &mut txn,
                &mut reader,
                &txn_props,
                Mutation::make_insert(Key::from_raw(key), b"value".to_vec()),
                &None,
                SkipPessimisticCheck,
                None,
            );
            if success {
                let res = res.unwrap();
                assert_eq!(res.1, OldValue::None);
            } else {
                res.unwrap_err();
            }
        }
        // Don't actually write the txn so that the test data is not changed.
        drop(txn);

        // 2. Check GC fence when reading the old value.
        let mut txn = MvccTxn::new(50.into(), cm);
        let mut reader = SnapshotReader::new(50.into(), snapshot, false);
        let txn_props = TransactionProperties {
            start_ts: 50.into(),
            kind: TransactionKind::Optimistic(false),
            commit_kind: CommitKind::TwoPc,
            primary: b"k1",
            txn_size: 6,
            lock_ttl: 2000,
            min_commit_ts: 51.into(),
            need_old_value: true,
            is_retry_request: false,
            assertion_level: AssertionLevel::Off,
            txn_source: 0,
        };

        let cases: Vec<_> = vec![
            (b"k1" as &[u8], None),
            (b"k2", Some(b"v2" as &[u8])),
            (b"k3", None),
            (b"k4", Some(b"v4")),
            (b"k5", None),
            (b"k6", Some(b"v6x")),
            (b"k7", None),
        ]
        .into_iter()
        .map(|(k, v)| {
            let old_value = v
                .map(|value| OldValue::Value {
                    value: value.to_vec(),
                })
                .unwrap_or(OldValue::None);
            (Key::from_raw(k), old_value)
        })
        .collect();

        for (key, expected_value) in &cases {
            let (_, old_value) = prewrite(
                &mut txn,
                &mut reader,
                &txn_props,
                Mutation::make_put(key.clone(), b"value".to_vec()),
                &None,
                SkipPessimisticCheck,
                None,
            )
            .unwrap();
            assert_eq!(&old_value, expected_value, "key: {}", key);
        }
    }

    #[test]
    fn test_resend_prewrite_non_pessimistic_lock() {
        let mut engine = crate::ports::tikv::storage::TestEngineBuilder::new().build().unwrap();

        must_acquire_pessimistic_lock(&mut engine, b"k1", b"k1", 10, 10);
        must_pessimistic_prewrite_put_async_commit(
            &mut engine,
            b"k1",
            b"v1",
            b"k1",
            &Some(vec![b"k2".to_vec()]),
            10,
            10,
            DoPessimisticCheck,
            15,
        );
        must_pessimistic_prewrite_put_async_commit(
            &mut engine,
            b"k2",
            b"v2",
            b"k1",
            &Some(vec![]),
            10,
            10,
            SkipPessimisticCheck,
            15,
        );

        // The transaction may be committed by another reader.
        must_commit(&mut engine, b"k1", 10, 20);
        must_commit(&mut engine, b"k2", 10, 20);

        // This is a re-sent prewrite. It should report a PessimisticLockNotFound. In
        // production, the caller will need to check if the current transaction is
        // already committed before, in order to provide the idempotency.
        let err = must_retry_pessimistic_prewrite_put_err(
            &mut engine,
            b"k2",
            b"v2",
            b"k1",
            &Some(vec![]),
            10,
            10,
            SkipPessimisticCheck,
            0,
        );
        assert!(matches!(
            err,
            Error(deref!(ErrorInner::PessimisticLockNotFound { .. }))
        ));
        // Commit repeatedly, these operations should have no effect.
        must_commit(&mut engine, b"k1", 10, 25);
        must_commit(&mut engine, b"k2", 10, 25);

        // Seek from 30, we should read commit_ts = 20 instead of 25.
        must_seek_write(&mut engine, b"k1", 30, 10, 20, WriteType::Put);
        must_seek_write(&mut engine, b"k2", 30, 10, 20, WriteType::Put);

        // Write another version to the keys.
        must_prewrite_put(&mut engine, b"k1", b"v11", b"k1", 35);
        must_prewrite_put(&mut engine, b"k2", b"v22", b"k1", 35);
        must_commit(&mut engine, b"k1", 35, 40);
        must_commit(&mut engine, b"k2", 35, 40);

        // A retrying non-pessimistic-lock prewrite request should not skip constraint
        // checks. It reports a PessimisticLockNotFound.
        let err = must_retry_pessimistic_prewrite_put_err(
            &mut engine,
            b"k2",
            b"v2",
            b"k1",
            &Some(vec![]),
            10,
            10,
            SkipPessimisticCheck,
            0,
        );
        assert!(matches!(
            err,
            Error(deref!(ErrorInner::PessimisticLockNotFound { .. }))
        ));
        must_unlocked(&mut engine, b"k2");

        let err = must_retry_pessimistic_prewrite_put_err(
            &mut engine,
            b"k2",
            b"v2",
            b"k1",
            &None,
            10,
            10,
            SkipPessimisticCheck,
            0,
        );
        assert!(matches!(
            err,
            Error(deref!(ErrorInner::PessimisticLockNotFound { .. }))
        ));
        must_unlocked(&mut engine, b"k2");
        // Committing still does nothing.
        must_commit(&mut engine, b"k2", 10, 25);
        // Try a different txn start ts (which haven't been successfully committed
        // before).
        let err = must_retry_pessimistic_prewrite_put_err(
            &mut engine,
            b"k2",
            b"v2",
            b"k1",
            &None,
            11,
            11,
            SkipPessimisticCheck,
            0,
        );
        assert!(matches!(
            err,
            Error(deref!(ErrorInner::PessimisticLockNotFound { .. }))
        ));
        must_unlocked(&mut engine, b"k2");
        // However conflict still won't be checked if there's a non-retry request
        // arriving.
        must_prewrite_put_impl(
            &mut engine,
            b"k2",
            b"v2",
            b"k1",
            &None,
            12.into(),
            SkipPessimisticCheck,
            100,
            12.into(),
            1,
            15.into(),
            TimeStamp::default(),
            false,
            crate::ports::tikv::shims::kvproto::kvrpcpb::Assertion::None,
            crate::ports::tikv::shims::kvproto::kvrpcpb::AssertionLevel::Off,
        );
        must_locked(&mut engine, b"k2", 12);
        must_rollback(&mut engine, b"k2", 12, false);

        // And conflict check is according to the for_update_ts for pessimistic
        // prewrite. So, it will not report error if for_update_ts is large
        // enough.
        must_prewrite_put_impl(
            &mut engine,
            b"k2",
            b"v2",
            b"k1",
            &None,
            13.into(),
            SkipPessimisticCheck,
            100,
            55.into(),
            1,
            60.into(),
            TimeStamp::default(),
            true,
            crate::ports::tikv::shims::kvproto::kvrpcpb::Assertion::None,
            crate::ports::tikv::shims::kvproto::kvrpcpb::AssertionLevel::Off,
        );
        must_locked(&mut engine, b"k2", 13);
        must_rollback(&mut engine, b"k2", 13, false);

        // Write a Rollback at 50 first. A retried prewrite at the same ts should
        // report WriteConflict.
        must_rollback(&mut engine, b"k2", 50, false);
        let err = must_retry_pessimistic_prewrite_put_err(
            &mut engine,
            b"k2",
            b"v2",
            b"k1",
            &None,
            50,
            50,
            SkipPessimisticCheck,
            0,
        );
        assert!(
            matches!(err, Error(deref!(ErrorInner::WriteConflict { .. }))),
            "{:?}",
            err
        );
        // But prewriting at 48 can succeed because a newer rollback is allowed.
        must_prewrite_put_impl(
            &mut engine,
            b"k2",
            b"v2",
            b"k1",
            &None,
            48.into(),
            SkipPessimisticCheck,
            100,
            48.into(),
            1,
            49.into(),
            TimeStamp::default(),
            true,
            crate::ports::tikv::shims::kvproto::kvrpcpb::Assertion::None,
            crate::ports::tikv::shims::kvproto::kvrpcpb::AssertionLevel::Off,
        );
        must_locked(&mut engine, b"k2", 48);
    }

    #[test]
    fn test_old_value_rollback_and_lock() {
        let mut engine_rollback = crate::ports::tikv::storage::TestEngineBuilder::new().build().unwrap();

        must_prewrite_put(&mut engine_rollback, b"k1", b"v1", b"k1", 10);
        must_commit(&mut engine_rollback, b"k1", 10, 30);

        must_prewrite_put(&mut engine_rollback, b"k1", b"v2", b"k1", 40);
        must_rollback(&mut engine_rollback, b"k1", 40, false);

        let mut engine_lock = crate::ports::tikv::storage::TestEngineBuilder::new().build().unwrap();

        must_prewrite_put(&mut engine_lock, b"k1", b"v1", b"k1", 10);
        must_commit(&mut engine_lock, b"k1", 10, 30);

        must_prewrite_lock(&mut engine_lock, b"k1", b"k1", 40);
        must_commit(&mut engine_lock, b"k1", 40, 45);

        for engine in &mut [engine_rollback, engine_lock] {
            let start_ts = TimeStamp::from(50);
            let txn_props = TransactionProperties {
                start_ts,
                kind: TransactionKind::Optimistic(false),
                commit_kind: CommitKind::TwoPc,
                primary: b"k1",
                txn_size: 0,
                lock_ttl: 0,
                min_commit_ts: TimeStamp::default(),
                need_old_value: true,
                is_retry_request: false,
                assertion_level: AssertionLevel::Off,
                txn_source: 0,
            };
            let snapshot = engine.snapshot(Default::default()).unwrap();
            let cm = ConcurrencyManager::new(start_ts);
            let mut txn = MvccTxn::new(start_ts, cm);
            let mut reader = SnapshotReader::new(start_ts, snapshot, true);
            let (_, old_value) = prewrite(
                &mut txn,
                &mut reader,
                &txn_props,
                Mutation::make_put(Key::from_raw(b"k1"), b"value".to_vec()),
                &None,
                SkipPessimisticCheck,
                None,
            )
            .unwrap();
            assert_eq!(
                old_value,
                OldValue::Value {
                    value: b"v1".to_vec(),
                }
            );
        }
    }

    // Prepares a test case that put, delete and lock a key and returns
    // a timestamp for testing the case.
    #[cfg(test)]
    pub fn old_value_put_delete_lock_insert<E: Engine>(engine: &mut E, key: &[u8]) -> TimeStamp {
        must_prewrite_put(engine, key, b"v1", key, 10);
        must_commit(engine, key, 10, 20);

        must_prewrite_delete(engine, key, key, 30);
        must_commit(engine, key, 30, 40);

        must_prewrite_lock(engine, key, key, 50);
        must_commit(engine, key, 50, 60);

        70.into()
    }

    #[test]
    fn test_old_value_put_delete_lock_insert() {
        let mut engine = crate::ports::tikv::storage::TestEngineBuilder::new().build().unwrap();
        let start_ts = old_value_put_delete_lock_insert(&mut engine, b"k1");
        let txn_props = TransactionProperties {
            start_ts,
            kind: TransactionKind::Optimistic(false),
            commit_kind: CommitKind::TwoPc,
            primary: b"k1",
            txn_size: 0,
            lock_ttl: 0,
            min_commit_ts: TimeStamp::default(),
            need_old_value: true,
            is_retry_request: false,
            assertion_level: AssertionLevel::Off,
            txn_source: 0,
        };
        let snapshot = engine.snapshot(Default::default()).unwrap();
        let cm = ConcurrencyManager::new(start_ts);
        let mut txn = MvccTxn::new(start_ts, cm);
        let mut reader = SnapshotReader::new(start_ts, snapshot, true);
        let (_, old_value) = prewrite(
            &mut txn,
            &mut reader,
            &txn_props,
            Mutation::make_insert(Key::from_raw(b"k1"), b"v2".to_vec()),
            &None,
            SkipPessimisticCheck,
            None,
        )
        .unwrap();
        assert_eq!(old_value, OldValue::None);
    }

    #[cfg(test)]
    pub type OldValueRandomTest = Box<dyn Fn(Arc<RocksSnapshot>, TimeStamp) -> Result<OldValue>>;
    #[cfg(test)]
    pub fn old_value_random(
        key: &[u8],
        require_old_value_none: bool,
        tests: Vec<OldValueRandomTest>,
    ) {
        let mut ts = 1u64;
        let mut tso = || {
            ts += 1;
            ts
        };

        use std::time::SystemTime;
        // A simple valid operation sequence: p[prld]*
        // p: put, r: rollback, l: lock, d: delete
        let seed = SystemTime::now()
            .duration_since(SystemTime::UNIX_EPOCH)
            .unwrap()
            .as_secs();
        let mut rg = rand::rngs::StdRng::seed_from_u64(seed);

        // Generate 1000 random cases;
        let mut engine = crate::ports::tikv::storage::TestEngineBuilder::new().build().unwrap();
        let cases = 1000;
        for _ in 0..cases {
            // At most 12 ops per-case.
            let ops_count = rg.gen::<u8>() % 12;
            let ops = (0..ops_count)
                .enumerate()
                .map(|(i, _)| {
                    if i == 0 {
                        // The first op must be put.
                        0
                    } else {
                        rg.gen::<u8>() % 4
                    }
                })
                .collect::<Vec<_>>();

            for (i, op) in ops.iter().enumerate() {
                let start_ts = tso();
                let commit_ts = tso();

                match op {
                    0 => {
                        must_prewrite_put(&mut engine, key, &[i as u8], key, start_ts);
                        must_commit(&mut engine, key, start_ts, commit_ts);
                    }
                    1 => {
                        must_prewrite_delete(&mut engine, key, key, start_ts);
                        must_commit(&mut engine, key, start_ts, commit_ts);
                    }
                    2 => {
                        must_prewrite_lock(&mut engine, key, key, start_ts);
                        must_commit(&mut engine, key, start_ts, commit_ts);
                    }
                    3 => {
                        must_prewrite_put(&mut engine, key, &[i as u8], key, start_ts);
                        must_rollback(&mut engine, key, start_ts, false);
                    }
                    _ => unreachable!(),
                }
            }
            let start_ts = TimeStamp::from(tso());
            let snapshot = engine.snapshot(Default::default()).unwrap();
            let expect = {
                let mut reader = SnapshotReader::new(start_ts, snapshot.clone(), true);
                if let Some(write) = reader
                    .reader
                    .get_write(&Key::from_raw(key), start_ts, Some(start_ts))
                    .unwrap()
                {
                    assert_eq!(write.write_type, WriteType::Put);
                    match write.short_value {
                        Some(value) => OldValue::Value { value },
                        None => OldValue::ValueTimeStamp {
                            start_ts: write.start_ts,
                        },
                    }
                } else {
                    OldValue::None
                }
            };
            if require_old_value_none && expect != OldValue::None {
                continue;
            }
            for test in &tests {
                match test(snapshot.clone(), start_ts) {
                    Ok(old_value) => {
                        assert_eq!(old_value, expect, "seed: {} ops: {:?}", seed, ops);
                    }
                    Err(e) => {
                        panic!("error: {:?} seed: {} ops: {:?}", e, seed, ops);
                    }
                }
            }
        }
    }

    #[test]
    fn test_old_value_random() {
        let key = b"k1";
        let require_old_value_none = false;
        old_value_random(
            key,
            require_old_value_none,
            vec![Box::new(move |snapshot, start_ts| {
                let cm = ConcurrencyManager::new(start_ts);
                let mut txn = MvccTxn::new(start_ts, cm);
                let mut reader = SnapshotReader::new(start_ts, snapshot, true);
                let txn_props = TransactionProperties {
                    start_ts,
                    kind: TransactionKind::Optimistic(false),
                    commit_kind: CommitKind::TwoPc,
                    primary: key,
                    txn_size: 0,
                    lock_ttl: 0,
                    min_commit_ts: TimeStamp::default(),
                    need_old_value: true,
                    is_retry_request: false,
                    assertion_level: AssertionLevel::Off,
                    txn_source: 0,
                };
                let (_, old_value) = prewrite(
                    &mut txn,
                    &mut reader,
                    &txn_props,
                    Mutation::make_put(Key::from_raw(key), b"v2".to_vec()),
                    &None,
                    SkipPessimisticCheck,
                    None,
                )?;
                Ok(old_value)
            })],
        )
    }

    #[test]
    fn test_old_value_random_none() {
        let key = b"k1";
        let require_old_value_none = true;
        old_value_random(
            key,
            require_old_value_none,
            vec![Box::new(move |snapshot, start_ts| {
                let cm = ConcurrencyManager::new(start_ts);
                let mut txn = MvccTxn::new(start_ts, cm);
                let mut reader = SnapshotReader::new(start_ts, snapshot, true);
                let txn_props = TransactionProperties {
                    start_ts,
                    kind: TransactionKind::Optimistic(false),
                    commit_kind: CommitKind::TwoPc,
                    primary: key,
                    txn_size: 0,
                    lock_ttl: 0,
                    min_commit_ts: TimeStamp::default(),
                    need_old_value: true,
                    is_retry_request: false,
                    assertion_level: AssertionLevel::Off,
                    txn_source: 0,
                };
                let (_, old_value) = prewrite(
                    &mut txn,
                    &mut reader,
                    &txn_props,
                    Mutation::make_insert(Key::from_raw(key), b"v2".to_vec()),
                    &None,
                    SkipPessimisticCheck,
                    None,
                )?;
                Ok(old_value)
            })],
        )
    }

    #[test]
    fn test_prewrite_with_assertion() {
        let mut engine = crate::ports::tikv::storage::TestEngineBuilder::new().build().unwrap();

        fn prewrite_put<E: Engine>(
            engine: &mut E,
            key: &[u8],
            value: &[u8],
            ts: u64,
            pessimistic_action: PrewriteRequestPessimisticAction,
            for_update_ts: u64,
            assertion: Assertion,
            assertion_level: AssertionLevel,
            expect_success: bool,
        ) {
            if expect_success {
                must_prewrite_put_impl(
                    engine,
                    key,
                    value,
                    key,
                    &None,
                    ts.into(),
                    pessimistic_action,
                    100,
                    for_update_ts.into(),
                    1,
                    (ts + 1).into(),
                    0.into(),
                    false,
                    assertion,
                    assertion_level,
                );
            } else {
                let err = must_prewrite_put_err_impl(
                    engine,
                    key,
                    value,
                    key,
                    &None,
                    ts,
                    for_update_ts,
                    pessimistic_action,
                    0,
                    false,
                    assertion,
                    assertion_level,
                );
                assert!(matches!(err, Error(deref!(ErrorInner::AssertionFailed { .. }))));
            }
        }

        let mut test =
            |key_prefix: &[u8],
             assertion_level,
             prepare: &mut dyn for<'a> FnMut(&mut RocksEngine, &'a [u8])| {
                let k1 = [key_prefix, b"k1"].concat();
                let k2 = [key_prefix, b"k2"].concat();
                let k3 = [key_prefix, b"k3"].concat();
                let k4 = [key_prefix, b"k4"].concat();

                for k in &[&k1, &k2, &k3, &k4] {
                    prepare(&mut engine, k.as_slice());
                }

                // Assertion passes (optimistic).
                prewrite_put(
                    &mut engine,
                    &k1,
                    b"v1",
                    10,
                    SkipPessimisticCheck,
                    0,
                    Assertion::NotExist,
                    assertion_level,
                    true,
                );
                must_commit(&mut engine, &k1, 10, 15);

                prewrite_put(
                    &mut engine,
                    &k1,
                    b"v1",
                    20,
                    SkipPessimisticCheck,
                    0,
                    Assertion::Exist,
                    assertion_level,
                    true,
                );
                must_commit(&mut engine, &k1, 20, 25);

                // Assertion passes (pessimistic).
                prewrite_put(
                    &mut engine,
                    &k2,
                    b"v2",
                    10,
                    DoPessimisticCheck,
                    11,
                    Assertion::NotExist,
                    assertion_level,
                    true,
                );
                must_commit(&mut engine, &k2, 10, 15);

                prewrite_put(
                    &mut engine,
                    &k2,
                    b"v2",
                    20,
                    DoPessimisticCheck,
                    21,
                    Assertion::Exist,
                    assertion_level,
                    true,
                );
                must_commit(&mut engine, &k2, 20, 25);

                // Optimistic transaction assertion fail on fast/strict level.
                let pass = assertion_level == AssertionLevel::Off;
                prewrite_put(
                    &mut engine,
                    &k1,
                    b"v1",
                    30,
                    SkipPessimisticCheck,
                    0,
                    Assertion::NotExist,
                    assertion_level,
                    pass,
                );
                prewrite_put(
                    &mut engine,
                    &k3,
                    b"v3",
                    30,
                    SkipPessimisticCheck,
                    0,
                    Assertion::Exist,
                    assertion_level,
                    pass,
                );
                must_rollback(&mut engine, &k1, 30, true);
                must_rollback(&mut engine, &k3, 30, true);

                // Pessimistic transaction assertion fail on fast/strict level if assertion
                // happens during amending pessimistic lock.
                let pass = assertion_level == AssertionLevel::Off;
                prewrite_put(
                    &mut engine,
                    &k2,
                    b"v2",
                    30,
                    DoPessimisticCheck,
                    31,
                    Assertion::NotExist,
                    assertion_level,
                    pass,
                );
                prewrite_put(
                    &mut engine,
                    &k4,
                    b"v4",
                    30,
                    DoPessimisticCheck,
                    31,
                    Assertion::Exist,
                    assertion_level,
                    pass,
                );
                must_rollback(&mut engine, &k2, 30, true);
                must_rollback(&mut engine, &k4, 30, true);

                // Pessimistic transaction fail on strict level no matter what
                // `pessimistic_action` is.
                let pass = assertion_level != AssertionLevel::Strict;
                prewrite_put(
                    &mut engine,
                    &k1,
                    b"v1",
                    40,
                    SkipPessimisticCheck,
                    41,
                    Assertion::NotExist,
                    assertion_level,
                    pass,
                );
                prewrite_put(
                    &mut engine,
                    &k3,
                    b"v3",
                    40,
                    SkipPessimisticCheck,
                    41,
                    Assertion::Exist,
                    assertion_level,
                    pass,
                );
                must_rollback(&mut engine, &k1, 40, true);
                must_rollback(&mut engine, &k3, 40, true);

                must_acquire_pessimistic_lock(&mut engine, &k2, &k2, 40, 41);
                must_acquire_pessimistic_lock(&mut engine, &k4, &k4, 40, 41);
                prewrite_put(
                    &mut engine,
                    &k2,
                    b"v2",
                    40,
                    DoPessimisticCheck,
                    41,
                    Assertion::NotExist,
                    assertion_level,
                    pass,
                );
                prewrite_put(
                    &mut engine,
                    &k4,
                    b"v4",
                    40,
                    DoPessimisticCheck,
                    41,
                    Assertion::Exist,
                    assertion_level,
                    pass,
                );
                must_rollback(&mut engine, &k1, 40, true);
                must_rollback(&mut engine, &k3, 40, true);
            };

        let mut prepare_rollback =
            |engine: &mut RocksEngine, k: &'_ _| must_rollback(engine, k, 3, true);
        let mut prepare_lock_record = |engine: &mut RocksEngine, k: &'_ _| {
            must_prewrite_lock(engine, k, k, 3);
            must_commit(engine, k, 3, 5);
        };
        let mut prepare_delete = |engine: &mut RocksEngine, k: &'_ _| {
            must_prewrite_put(engine, k, b"deleted-value", k, 3);
            must_commit(engine, k, 3, 5);
            must_prewrite_delete(engine, k, k, 7);
            must_commit(engine, k, 7, 9);
        };
        let mut prepare_gc_fence = |engine: &mut RocksEngine, k: &'_ _| {
            must_prewrite_put(engine, k, b"deleted-value", k, 3);
            must_commit(engine, k, 3, 5);
            must_cleanup_with_gc_fence(engine, k, 5, 0, 7, true);
        };

        // Test multiple cases without recreating the engine. So use a increasing key
        // prefix to avoid each case interfering each other.
        let mut key_prefix = b'a';

        let mut test_all_levels = |prepare: &mut dyn for<'a> FnMut(&mut RocksEngine, &'a [u8])| {
            test(&[key_prefix], AssertionLevel::Off, prepare);
            key_prefix += 1;
            test(&[key_prefix], AssertionLevel::Fast, prepare);
            key_prefix += 1;
            test(&[key_prefix], AssertionLevel::Strict, prepare);
            key_prefix += 1;
        };

        test_all_levels(&mut |_, _| ());
        test_all_levels(&mut prepare_rollback);
        test_all_levels(&mut prepare_lock_record);
        test_all_levels(&mut prepare_delete);
        test_all_levels(&mut prepare_gc_fence);
    }

    #[test]
    fn test_deferred_constraint_check() {
        let mut engine = crate::ports::tikv::storage::TestEngineBuilder::new().build().unwrap();
        let key = b"key";
        let key2 = b"key2";
        let value = b"value";

        // 1. write conflict
        must_prewrite_put(&mut engine, key, value, key, 1);
        must_commit(&mut engine, key, 1, 5);
        must_pessimistic_prewrite_insert(&mut engine, key2, value, key, 3, 3, SkipPessimisticCheck);
        let err = must_pessimistic_prewrite_insert_err(
            &mut engine,
            key,
            value,
            key,
            3,
            3,
            DoConstraintCheck,
        );
        assert!(matches!(
            err,
            Error(deref!(ErrorInner::WriteConflict {
                reason: WriteConflictReason::LazyUniquenessCheck,
                ..
            }))
        ));

        // 2. unique constraint fail
        must_prewrite_put(&mut engine, key, value, key, 11);
        must_commit(&mut engine, key, 11, 12);
        let err = must_pessimistic_prewrite_insert_err(
            &mut engine,
            key,
            value,
            key,
            13,
            13,
            DoConstraintCheck,
        );
        assert!(matches!(err, Error(deref!(ErrorInner::AlreadyExist { .. }))));

        // 3. success
        must_prewrite_delete(&mut engine, key, key, 21);
        must_commit(&mut engine, key, 21, 22);
        must_pessimistic_prewrite_insert(&mut engine, key, value, key, 23, 23, DoConstraintCheck);
    }

    #[cfg(test)]
    fn test_calculate_last_change_ts_from_latest_write_impl(
        prewrite_func: impl Fn(&mut RocksEngine, LockType, /* start_ts */ u64),
    ) {
        use crate::ports::tikv::shims::engine_traits::CF_WRITE;
        use crate::ports::tikv::shims::pd_client::FeatureGate;

        use crate::ports::tikv::storage::txn::sched_pool::set_tls_feature_gate;

        let mut engine = crate::ports::tikv::storage::TestEngineBuilder::new().build().unwrap();
        let key = b"k";

        // Latest version does not exist
        prewrite_func(&mut engine, LockType::Lock, 2);
        let lock = must_locked(&mut engine, key, 2);
        assert_eq!(lock.last_change, LastChange::NotExist);
        must_rollback(&mut engine, key, 2, false);

        // Latest change ts should not be enabled on TiKV 6.4
        let feature_gate = FeatureGate::default();
        feature_gate.set_version("6.4.0").unwrap();
        set_tls_feature_gate(feature_gate);
        let write = Write::new(WriteType::Put, 5.into(), Some(b"value".to_vec()));
        engine
            .put_cf(
                Default::default(),
                CF_WRITE,
                Key::from_raw(key).append_ts(8.into()),
                write.as_ref().to_bytes(),
            )
            .unwrap();
        prewrite_func(&mut engine, LockType::Lock, 10);
        let lock = must_locked(&mut engine, key, 10);
        assert_eq!(lock.last_change, LastChange::Unknown);
        must_rollback(&mut engine, key, 10, false);

        let feature_gate = FeatureGate::default();
        feature_gate.set_version("6.5.0").unwrap();
        set_tls_feature_gate(feature_gate);

        // Latest version is a PUT. But as we are prewriting a PUT, no need to record
        // `last_change_ts`.
        let write = Write::new(WriteType::Put, 15.into(), Some(b"value".to_vec()));
        engine
            .put_cf(
                Default::default(),
                CF_WRITE,
                Key::from_raw(key).append_ts(20.into()),
                write.as_ref().to_bytes(),
            )
            .unwrap();
        prewrite_func(&mut engine, LockType::Put, 25);
        let lock = must_locked(&mut engine, key, 25);
        assert_eq!(lock.last_change, LastChange::Unknown);
        must_rollback(&mut engine, key, 25, false);

        // Latest version is a PUT
        let write = Write::new(WriteType::Put, 30.into(), Some(b"value".to_vec()));
        engine
            .put_cf(
                Default::default(),
                CF_WRITE,
                Key::from_raw(key).append_ts(35.into()),
                write.as_ref().to_bytes(),
            )
            .unwrap();
        prewrite_func(&mut engine, LockType::Lock, 40);
        let lock = must_locked(&mut engine, key, 40);
        assert_eq!(lock.last_change, LastChange::make_exist(35.into(), 1));
        must_rollback(&mut engine, key, 40, false);

        // Latest version is a DELETE
        let write = Write::new(WriteType::Delete, 45.into(), None);
        engine
            .put_cf(
                Default::default(),
                CF_WRITE,
                Key::from_raw(key).append_ts(50.into()),
                write.as_ref().to_bytes(),
            )
            .unwrap();
        prewrite_func(&mut engine, LockType::Lock, 55);
        let lock = must_locked(&mut engine, key, 55);
        assert_eq!(lock.last_change, LastChange::make_exist(50.into(), 1));
        must_rollback(&mut engine, key, 55, false);

        // Latest version is a LOCK without last_change_ts. It iterates back to find the
        // actual last write. In this case it is a DELETE, so it returns
        // (last_change_ts == 0 && estimated_versions_to_last_change == 1), indicating
        // the key does not exist.
        let write = Write::new(WriteType::Lock, 60.into(), None);
        engine
            .put_cf(
                Default::default(),
                CF_WRITE,
                Key::from_raw(key).append_ts(65.into()),
                write.as_ref().to_bytes(),
            )
            .unwrap();
        prewrite_func(&mut engine, LockType::Lock, 70);
        let lock = must_locked(&mut engine, key, 70);
        assert_eq!(lock.last_change, LastChange::NotExist);
        must_rollback(&mut engine, key, 70, false);

        // Latest version is a ROLLBACK without last_change_ts. Iterate back to find the
        // DELETE.
        let write = Write::new(WriteType::Rollback, 75.into(), None);
        engine
            .put_cf(
                Default::default(),
                CF_WRITE,
                Key::from_raw(key).append_ts(80.into()),
                write.as_ref().to_bytes(),
            )
            .unwrap();
        prewrite_func(&mut engine, LockType::Lock, 85);
        let lock = must_locked(&mut engine, key, 85);
        assert_eq!(lock.last_change, LastChange::NotExist);
        must_rollback(&mut engine, key, 85, false);

        // Latest version is a LOCK with last_change_ts
        let write = Write::new(WriteType::Lock, 90.into(), None)
            .set_last_change(LastChange::make_exist(20.into(), 6));
        engine
            .put_cf(
                Default::default(),
                CF_WRITE,
                Key::from_raw(key).append_ts(95.into()),
                write.as_ref().to_bytes(),
            )
            .unwrap();
        prewrite_func(&mut engine, LockType::Lock, 100);
        let lock = must_locked(&mut engine, key, 100);
        assert_eq!(lock.last_change, LastChange::make_exist(20.into(), 7));
        must_rollback(&mut engine, key, 100, false);

        // Latest version is a LOCK with last_change_ts
        let write = Write::new(WriteType::Lock, 105.into(), None)
            .set_last_change(LastChange::make_exist(20.into(), 8));
        engine
            .put_cf(
                Default::default(),
                CF_WRITE,
                Key::from_raw(key).append_ts(110.into()),
                write.as_ref().to_bytes(),
            )
            .unwrap();
        prewrite_func(&mut engine, LockType::Lock, 120);
        let lock = must_locked(&mut engine, key, 120);
        assert_eq!(lock.last_change, LastChange::make_exist(20.into(), 9));
        must_rollback(&mut engine, key, 120, false);
    }

    #[test]
    fn test_optimistic_txn_calculate_last_change_ts() {
        test_calculate_last_change_ts_from_latest_write_impl(|engine, tp, start_ts| match tp {
            LockType::Put => must_prewrite_put(engine, b"k", b"value", b"k", start_ts),
            LockType::Delete => must_prewrite_delete(engine, b"k", b"k", start_ts),
            LockType::Lock => must_prewrite_lock(engine, b"k", b"k", start_ts),
            _ => unreachable!(),
        });
    }

    #[test]
    fn test_pessimistic_amend_txn_calculate_last_change_ts() {
        test_calculate_last_change_ts_from_latest_write_impl(|engine, tp, start_ts| match tp {
            LockType::Put => must_pessimistic_prewrite_put(
                engine,
                b"k",
                b"value",
                b"k",
                start_ts,
                start_ts,
                DoPessimisticCheck,
            ),
            LockType::Delete => must_pessimistic_prewrite_delete(
                engine,
                b"k",
                b"k",
                start_ts,
                start_ts,
                DoPessimisticCheck,
            ),
            LockType::Lock => must_pessimistic_prewrite_lock(
                engine,
                b"k",
                b"k",
                start_ts,
                start_ts,
                DoPessimisticCheck,
            ),
            _ => unreachable!(),
        });
    }

    #[test]
    fn test_inherit_last_change_ts_from_pessimistic_lock() {
        use crate::ports::tikv::shims::engine_traits::CF_LOCK;

        let mut engine = crate::ports::tikv::storage::TestEngineBuilder::new().build().unwrap();
        let key = b"k";
        let put_lock = |engine: &mut RocksEngine,
                        ts: u64,
                        last_change_ts: u64,
                        estimated_versions_to_last_change| {
            let lock = Lock::new(
                LockType::Pessimistic,
                key.to_vec(),
                ts.into(),
                100,
                None,
                ts.into(),
                5,
                ts.into(),
                false,
            )
            .set_last_change(LastChange::from_parts(
                last_change_ts.into(),
                estimated_versions_to_last_change,
            ));
            engine
                .put_cf(
                    Default::default(),
                    CF_LOCK,
                    Key::from_raw(key),
                    lock.to_bytes(),
                )
                .unwrap();
        };

        // Prewrite LOCK from pessimistic lock without `last_change_ts`
        put_lock(&mut engine, 10, 0, 0);
        must_pessimistic_prewrite_lock(&mut engine, key, key, 10, 10, DoPessimisticCheck);
        let lock = must_locked(&mut engine, key, 10);
        assert_eq!(lock.last_change, LastChange::Unknown);
        must_rollback(&mut engine, key, 10, false);

        // Prewrite LOCK from pessimistic lock with `last_change_ts`
        put_lock(&mut engine, 20, 15, 3);
        must_pessimistic_prewrite_lock(&mut engine, key, key, 20, 20, DoPessimisticCheck);
        let lock = must_locked(&mut engine, key, 20);
        assert_eq!(lock.last_change, LastChange::make_exist(15.into(), 3));
        must_rollback(&mut engine, key, 20, false);

        // Prewrite PUT from pessimistic lock with `last_change_ts`
        put_lock(&mut engine, 30, 15, 5);
        must_pessimistic_prewrite_put(&mut engine, key, b"value", key, 30, 30, DoPessimisticCheck);
        let lock = must_locked(&mut engine, key, 30);
        assert_eq!(lock.last_change, LastChange::Unknown);
        must_rollback(&mut engine, key, 30, false);

        // Prewrite DELETE from pessimistic lock with `last_change_ts`
        put_lock(&mut engine, 40, 15, 5);
        must_pessimistic_prewrite_delete(&mut engine, key, key, 40, 30, DoPessimisticCheck);
        let lock = must_locked(&mut engine, key, 40);
        assert_eq!(lock.last_change, LastChange::Unknown);
        must_rollback(&mut engine, key, 40, false);
    }

    #[test]
    fn test_pessimistic_prewrite_check_for_update_ts() {
        let mut engine = crate::ports::tikv::storage::TestEngineBuilder::new().build().unwrap();
        let key = b"k";
        let value = b"v";

        let prewrite = &must_pessimistic_prewrite_put_check_for_update_ts;
        let prewrite_err = &must_pessimistic_prewrite_put_check_for_update_ts_err;

        let mut test_normal = |start_ts: u64,
                               lock_for_update_ts: u64,
                               prewrite_req_for_update_ts: u64,
                               expected_for_update_ts: u64,
                               success: bool,
                               commit_ts: u64| {
            // In actual cases these kinds of pessimistic locks should be locked in
            // `allow_locking_with_conflict` mode. For simplicity, we pass a large
            // for_update_ts to the pessimistic lock to simulate that case.
            must_acquire_pessimistic_lock(&mut engine, key, key, start_ts, lock_for_update_ts);
            must_pessimistic_locked(&mut engine, key, start_ts, lock_for_update_ts);
            if success {
                prewrite(
                    &mut engine,
                    key,
                    value,
                    key,
                    start_ts,
                    prewrite_req_for_update_ts,
                    Some(expected_for_update_ts),
                );
                must_locked(&mut engine, key, start_ts);
                // Test idempotency.
                prewrite(
                    &mut engine,
                    key,
                    value,
                    key,
                    start_ts,
                    prewrite_req_for_update_ts,
                    Some(expected_for_update_ts),
                );
                let prewrite_lock = must_locked(&mut engine, key, start_ts);
                assert_le!(
                    TimeStamp::from(lock_for_update_ts),
                    prewrite_lock.for_update_ts
                );
                must_commit(&mut engine, key, start_ts, commit_ts);
                must_unlocked(&mut engine, key);
            } else {
                let e = prewrite_err(
                    &mut engine,
                    key,
                    value,
                    key,
                    start_ts,
                    prewrite_req_for_update_ts,
                    Some(expected_for_update_ts),
                );
                match e {
                    Error(deref!(ErrorInner::PessimisticLockNotFound { .. })) => (),
                    e => panic!("unexpected error: {:?}", e),
                }
                must_pessimistic_locked(&mut engine, key, start_ts, lock_for_update_ts);
                must_pessimistic_rollback(&mut engine, key, start_ts, lock_for_update_ts);
                must_unlocked(&mut engine, key);
            }
        };

        test_normal(10, 10, 10, 10, true, 19);
        // Note that the `for_update_ts` field in prewrite request is not guaranteed to
        // be greater or equal to the max for_update_ts that has been written to
        // a pessimistic lock during the transaction.
        test_normal(20, 20, 20, 24, false, 0);
        test_normal(30, 35, 30, 35, true, 39);
        test_normal(40, 45, 40, 40, false, 0);
        test_normal(50, 55, 56, 51, false, 0);

        // Amend pessimistic lock cases. Once amend-lock is passed, it can be guaranteed
        // there are no conflict, so the check won't fail.
        // Amending succeeds.
        must_unlocked(&mut engine, key);
        prewrite(&mut engine, key, value, key, 100, 105, Some(102));
        must_locked(&mut engine, key, 100);
        must_commit(&mut engine, key, 100, 125);

        // Amending fails.
        must_unlocked(&mut engine, key);
        prewrite_err(&mut engine, key, value, key, 120, 120, Some(120));
        must_unlocked(&mut engine, key);
        prewrite_err(&mut engine, key, value, key, 120, 130, Some(130));
        must_unlocked(&mut engine, key);
    }

    #[test]
    fn test_1pc_set_lock_use_one_pc() {
        let mut engine = crate::ports::tikv::storage::TestEngineBuilder::new().build().unwrap();
        let cm = ConcurrencyManager::new(42.into());

        let snapshot = engine.snapshot(Default::default()).unwrap();

        let mut txn = MvccTxn::new(10.into(), cm.clone());
        let mut reader = SnapshotReader::new(10.into(), snapshot, false);

        let k1 = b"k1";
        let k2 = b"k2";

        prewrite(
            &mut txn,
            &mut reader,
            &optimistic_async_props(k1, 10.into(), 50.into(), 2, true),
            Mutation::make_put(Key::from_raw(k1), b"v1".to_vec()),
            &None,
            SkipPessimisticCheck,
            None,
        )
        .unwrap();
        prewrite(
            &mut txn,
            &mut reader,
            &optimistic_async_props(k1, 10.into(), 50.into(), 1, true),
            Mutation::make_put(Key::from_raw(k2), b"v2".to_vec()),
            &None,
            SkipPessimisticCheck,
            None,
        )
        .unwrap();

        // lock.use_one_pc should be set to true when using 1pc.
        assert_eq!(txn.guards.len(), 2);
        txn.guards[0].with_lock(|l| assert!(l.as_ref().unwrap().use_one_pc));
        txn.guards[1].with_lock(|l| assert!(l.as_ref().unwrap().use_one_pc));

        // read with max_ts should be blocked by the lock.
        for &key in &[k1, k2] {
            let k = Key::from_raw(key);
            let res = cm.read_key_check(&k, |l| {
                crate::ports::tikv::txn_types::check_ts_conflict(
                    Cow::Owned(crate::ports::tikv::shims::tikv_util::Either::Left(l.clone())),
                    &k,
                    TimeStamp::max(),
                    &TsSet::Empty,
                    crate::ports::tikv::storage::IsolationLevel::Si,
                )
            });
            assert!(res.is_err());
        }
    }

    #[test]
    fn test_prewrite_shared_lock_merges_sub_lock() {
        let mut engine = crate::ports::tikv::storage::TestEngineBuilder::new().build().unwrap();
        let key = b"shared-lock-key";
        let pk = b"shared-lock-pk";
        let start_ts = TimeStamp::from(10);
        let for_update_ts = TimeStamp::from(20);

        prepare_shared_pessimistic_lock(&mut engine, key, pk, start_ts, for_update_ts);
        let mut shared_locks = must_load_shared_lock(&mut engine, key);
        assert_eq!(shared_locks.len(), 1);
        let sub_lock = shared_locks.get_lock(&start_ts).unwrap().unwrap();
        assert_eq!(sub_lock.lock_type, LockType::Pessimistic);

        let snapshot = engine.snapshot(Default::default()).unwrap();
        let cm = ConcurrencyManager::new(for_update_ts);
        let mut txn = MvccTxn::new(start_ts, cm);
        let mut reader = SnapshotReader::new(start_ts, snapshot, true);

        let props = shared_pessimistic_props(pk, start_ts, for_update_ts, 2000);
        let ctx = Context::default();
        let (min_commit_ts, old_value) = prewrite(
            &mut txn,
            &mut reader,
            &props,
            Mutation::make_shared_lock(Key::from_raw(key)),
            &None,
            DoPessimisticCheck,
            None,
        )
        .unwrap();
        assert_eq!(min_commit_ts, TimeStamp::zero());
        assert_eq!(old_value, OldValue::Unspecified);
        write(&engine, &ctx, txn.into_modifies());

        let mut shared_locks = must_load_shared_lock(&mut engine, key);
        assert_eq!(shared_locks.len(), 1);
        let sub_lock = shared_locks.get_lock(&start_ts).unwrap().unwrap();
        assert_eq!(sub_lock.lock_type, LockType::Lock);
        assert_eq!(sub_lock.primary, pk);
        assert_eq!(sub_lock.for_update_ts, for_update_ts);
        assert_eq!(sub_lock.ttl, props.lock_ttl);
    }

    #[test]
    fn test_prewrite_shared_lock_rejects_async_commit_and_one_pc() {
        let mut engine = crate::ports::tikv::storage::TestEngineBuilder::new().build().unwrap();
        let key = b"shared-lock-key";
        let pk = b"shared-lock-pk";
        let start_ts = TimeStamp::from(10);
        let for_update_ts = TimeStamp::from(20);

        prepare_shared_pessimistic_lock(&mut engine, key, pk, start_ts, for_update_ts);

        for commit_kind in [CommitKind::Async(50.into()), CommitKind::OnePc(50.into())] {
            let snapshot = engine.snapshot(Default::default()).unwrap();
            let cm = ConcurrencyManager::new(for_update_ts);
            let mut txn = MvccTxn::new(start_ts, cm);
            let mut reader = SnapshotReader::new(start_ts, snapshot, true);
            let mut props = shared_pessimistic_props(pk, start_ts, for_update_ts, 100);
            props.commit_kind = commit_kind;
            prewrite(
                &mut txn,
                &mut reader,
                &props,
                Mutation::make_shared_lock(Key::from_raw(key)),
                &Some(vec![b"s".to_vec()]),
                DoPessimisticCheck,
                None,
            )
            .unwrap_err();
        }
    }

    #[test]
    fn test_prewrite_shared_lock_rejects_generation() {
        let mut engine = crate::ports::tikv::storage::TestEngineBuilder::new().build().unwrap();
        let key = b"shared-lock-key";
        let pk = b"shared-lock-pk";
        let start_ts = TimeStamp::from(10);
        let for_update_ts = TimeStamp::from(20);

        prepare_shared_pessimistic_lock(&mut engine, key, pk, start_ts, for_update_ts);

        let snapshot = engine.snapshot(Default::default()).unwrap();
        let cm = ConcurrencyManager::new(for_update_ts);
        let mut txn = MvccTxn::new(start_ts, cm);
        let mut reader = SnapshotReader::new(start_ts, snapshot, true);

        let props = shared_pessimistic_props(pk, start_ts, for_update_ts, 100);
        prewrite_with_generation(
            &mut txn,
            &mut reader,
            &props,
            Mutation::make_shared_lock(Key::from_raw(key)),
            &None,
            DoPessimisticCheck,
            None,
            1,
        )
        .unwrap_err();
    }

    #[test]
    fn test_prewrite_shared_lock_invalid_mutations() {
        let mut engine = crate::ports::tikv::storage::TestEngineBuilder::new().build().unwrap();
        let key = b"shared-lock-key";
        let pk = b"shared-lock-pk";
        let start_ts = TimeStamp::from(10);
        let for_update_ts = TimeStamp::from(20);

        prepare_shared_pessimistic_lock(&mut engine, key, pk, start_ts, for_update_ts);

        for prewrite_type in [
            Mutation::make_put(Key::from_raw(key), b"value".to_vec()),
            Mutation::make_delete(Key::from_raw(key)),
            Mutation::make_lock(Key::from_raw(key)),
            Mutation::make_insert(Key::from_raw(key), b"value".to_vec()),
            Mutation::make_check_not_exists(Key::from_raw(key)),
        ] {
            let snapshot = engine.snapshot(Default::default()).unwrap();
            let cm = ConcurrencyManager::new(for_update_ts);
            let mut txn = MvccTxn::new(start_ts, cm);
            let mut reader = SnapshotReader::new(start_ts, snapshot, true);
            let props = shared_pessimistic_props(pk, start_ts, for_update_ts, 100);
            let err = prewrite(
                &mut txn,
                &mut reader,
                &props,
                prewrite_type,
                &None,
                DoPessimisticCheck,
                None,
            )
            .unwrap_err();
            assert!(matches!(err, Error(deref!(ErrorInner::Other { .. }))));
        }
    }

    #[test]
    fn test_prewrite_shared_lock_rejects_optimistic_prewrite() {
        let mut engine = crate::ports::tikv::storage::TestEngineBuilder::new().build().unwrap();
        let key = b"shared-lock-key";
        let pk = b"shared-lock-pk";
        let start_ts = TimeStamp::from(10);
        let for_update_ts = TimeStamp::from(20);

        prepare_shared_pessimistic_lock(&mut engine, key, pk, start_ts, for_update_ts);

        let mut prewrite = |is_shared: bool, start_ts: TimeStamp| -> Result<_> {
            let snapshot = engine.snapshot(Default::default()).unwrap();
            let cm = ConcurrencyManager::new(for_update_ts);
            let mut txn = MvccTxn::new(start_ts, cm);
            let mut reader = SnapshotReader::new(start_ts, snapshot, true);
            let props = if is_shared {
                shared_pessimistic_props(pk, start_ts, for_update_ts, 100)
            } else {
                optimistic_txn_props(pk, start_ts)
            };
            prewrite(
                &mut txn,
                &mut reader,
                &props,
                if is_shared {
                    Mutation::make_shared_lock(Key::from_raw(key))
                } else {
                    Mutation::make_lock(Key::from_raw(key))
                },
                &None,
                if is_shared {
                    DoPessimisticCheck
                } else {
                    DoConstraintCheck
                },
                None,
            )
        };

        // TODO: optimistic prewrite should return all the locks inside a shared lock.
        let err = prewrite(false, TimeStamp::from(20)).unwrap_err();
        assert!(
            matches!(err, Error(deref!(ErrorInner::KeyIsLocked { .. }))),
            "{:?}",
            err
        );
        prewrite(true, start_ts).unwrap();
        let err = prewrite(false, TimeStamp::from(30)).unwrap_err();
        assert!(
            matches!(err, Error(deref!(ErrorInner::KeyIsLocked { .. }))),
            "{:?}",
            err
        );
    }
}
