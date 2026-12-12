//! Port of TiKV `src/storage/mvcc/mod.rs` (pinned: third_party/tikv.lock, v8.5.8).
//! Seeded verbatim by scripts/port_seed_tikv.py (import re-anchoring, dropping the thiserror
//! derive and the declarations of unported modules only); every further edit is logged in
//! docs/ghost-log/tikv/port-audit.md.

// Copyright 2016 TiKV Project Authors. Licensed under Apache-2.0.

// #[PerformanceCriticalPath]
//! Multi-version concurrency control functionality.

// [port, T9-mod] mod consistency_check;  (not ported; its items come from the shims)
pub(super) mod metrics;
// [port, T9-mod] pub mod mvcc_read_tracker;  (not ported; its items come from the shims)
pub(crate) mod reader;
pub(super) mod txn;
// [port, T-slice, T9-vis] the write buffer's specifications, for the commands' contracts
pub use self::txn::{pending_lock, buffer_frame, appended_put, appended_del};

use std::{error, io};
use vstd::prelude::*;

use crate::ports::tikv::shims::error_code::{self, ErrorCode, ErrorCodeExt};
use crate::ports::tikv::shims::kvproto::kvrpcpb::{self, Assertion, IsolationLevel};
// [port, T9-derive] use thiserror::Error;  (the derive is expanded at the end of this file)
use crate::ports::tikv::shims::tikv_util::{
    Either, metrics::CRITICAL_ERROR, panic_when_unexpected_key_or_data, set_panic_mark,
};
pub use crate::ports::tikv::txn_types::{
    Key, Lock, LockType, Mutation, SHORT_VALUE_MAX_LEN, SharedLocks, TimeStamp, Value, Write,
    WriteRef, WriteType,
};

pub use self::{
    metrics::{GC_DELETE_VERSIONS_HISTOGRAM, MVCC_VERSIONS_HISTOGRAM},
    reader::*,
    txn::{GcInfo, MAX_TXN_WRITE_SIZE, MvccTxn, ReleasedLock},
};

verus! { // [port, T-slice] the error type the verified decision core constructs and converts through
#[derive(Debug)]
pub enum ErrorInner {
    Kv(crate::ports::tikv::storage::kv::Error),

    Io(io::Error),

    Codec(crate::ports::tikv::shims::tikv_util::codec::Error),

    KeyIsLocked(kvrpcpb::LockInfo),

    BadFormat(crate::ports::tikv::txn_types::Error),

    Committed {
        start_ts: TimeStamp,
        commit_ts: TimeStamp,
        key: Vec<u8>,
    },

    PessimisticLockRolledBack { start_ts: TimeStamp, key: Vec<u8> },

    TxnLockNotFound {
        start_ts: TimeStamp,
        commit_ts: TimeStamp,
        key: Vec<u8>,
    },

    TxnNotFound { start_ts: TimeStamp, key: Vec<u8> },

    LockTypeNotMatch {
        start_ts: TimeStamp,
        key: Vec<u8>,
        pessimistic: bool,
    },

    WriteConflict {
        start_ts: TimeStamp,
        conflict_start_ts: TimeStamp,
        conflict_commit_ts: TimeStamp,
        key: Vec<u8>,
        primary: Vec<u8>,
        reason: kvrpcpb::WriteConflictReason,
    },

    Deadlock {
        start_ts: TimeStamp,
        lock_ts: TimeStamp,
        lock_key: Vec<u8>,
        deadlock_key_hash: u64,
        wait_chain: Vec<crate::ports::tikv::shims::kvproto::deadlock::WaitForEntry>,
    },

    AlreadyExist {
        key: Vec<u8>,
        existing_start_ts: TimeStamp,
    },

    DefaultNotFound { key: Vec<u8> },

    CommitTsExpired {
        start_ts: TimeStamp,
        commit_ts: TimeStamp,
        key: Vec<u8>,
        min_commit_ts: TimeStamp,
    },

    KeyVersion,

    PessimisticLockNotFound {
        start_ts: TimeStamp,
        key: Vec<u8>,
        reason: PessimisticLockNotFoundReason,
    },

    CommitTsTooLarge {
        start_ts: TimeStamp,
        min_commit_ts: TimeStamp,
        max_commit_ts: TimeStamp,
    },

    AssertionFailed {
        start_ts: TimeStamp,
        key: Vec<u8>,
        assertion: Assertion,
        existing_start_ts: TimeStamp,
        existing_commit_ts: TimeStamp,
    },

    LockIfExistsFailed { start_ts: TimeStamp, key: Vec<u8> },

    PrimaryMismatch(kvrpcpb::LockInfo),

    GenerationOutOfOrder(u64, Key, Lock),

    InvalidMaxTsUpdate(crate::ports::tikv::shims::concurrency_manager::InvalidMaxTsUpdate),

    NotInShrinkMode(SharedLocks),

    Other(crate::ports::tikv::surface::host_types::DynError), // [port, T-slice, T9-syntax] `Box<dyn Error + Sync + Send>` behind a newtype
}
} // verus!

impl ErrorInner {
    pub fn maybe_clone(&self) -> Option<ErrorInner> {
        match self {
            ErrorInner::Kv(e) => e.maybe_clone().map(ErrorInner::Kv),
            ErrorInner::Codec(e) => e.maybe_clone().map(ErrorInner::Codec),
            ErrorInner::KeyIsLocked(info) => Some(ErrorInner::KeyIsLocked(info.clone())),
            ErrorInner::BadFormat(e) => e.maybe_clone().map(ErrorInner::BadFormat),
            ErrorInner::TxnLockNotFound {
                start_ts,
                commit_ts,
                key,
            } => Some(ErrorInner::TxnLockNotFound {
                start_ts: *start_ts,
                commit_ts: *commit_ts,
                key: key.to_owned(),
            }),
            ErrorInner::TxnNotFound { start_ts, key } => Some(ErrorInner::TxnNotFound {
                start_ts: *start_ts,
                key: key.to_owned(),
            }),
            ErrorInner::LockTypeNotMatch {
                start_ts,
                key,
                pessimistic,
            } => Some(ErrorInner::LockTypeNotMatch {
                start_ts: *start_ts,
                key: key.to_owned(),
                pessimistic: *pessimistic,
            }),
            ErrorInner::WriteConflict {
                start_ts,
                conflict_start_ts,
                conflict_commit_ts,
                key,
                primary,
                reason,
            } => Some(ErrorInner::WriteConflict {
                start_ts: *start_ts,
                conflict_start_ts: *conflict_start_ts,
                conflict_commit_ts: *conflict_commit_ts,
                key: key.to_owned(),
                primary: primary.to_owned(),
                reason: reason.to_owned(),
            }),
            ErrorInner::Deadlock {
                start_ts,
                lock_ts,
                lock_key,
                deadlock_key_hash,
                wait_chain,
            } => Some(ErrorInner::Deadlock {
                start_ts: *start_ts,
                lock_ts: *lock_ts,
                lock_key: lock_key.to_owned(),
                deadlock_key_hash: *deadlock_key_hash,
                wait_chain: wait_chain.clone(),
            }),
            ErrorInner::AlreadyExist {
                key,
                existing_start_ts,
            } => Some(ErrorInner::AlreadyExist {
                key: key.clone(),
                existing_start_ts: *existing_start_ts,
            }),
            ErrorInner::DefaultNotFound { key } => Some(ErrorInner::DefaultNotFound {
                key: key.to_owned(),
            }),
            ErrorInner::CommitTsExpired {
                start_ts,
                commit_ts,
                key,
                min_commit_ts,
            } => Some(ErrorInner::CommitTsExpired {
                start_ts: *start_ts,
                commit_ts: *commit_ts,
                key: key.clone(),
                min_commit_ts: *min_commit_ts,
            }),
            ErrorInner::KeyVersion => Some(ErrorInner::KeyVersion),
            ErrorInner::Committed {
                start_ts,
                commit_ts,
                key,
            } => Some(ErrorInner::Committed {
                start_ts: *start_ts,
                commit_ts: *commit_ts,
                key: key.clone(),
            }),
            ErrorInner::PessimisticLockRolledBack { start_ts, key } => {
                Some(ErrorInner::PessimisticLockRolledBack {
                    start_ts: *start_ts,
                    key: key.to_owned(),
                })
            }
            ErrorInner::PessimisticLockNotFound {
                start_ts,
                key,
                reason,
            } => Some(ErrorInner::PessimisticLockNotFound {
                start_ts: *start_ts,
                key: key.to_owned(),
                reason: *reason,
            }),
            ErrorInner::CommitTsTooLarge {
                start_ts,
                min_commit_ts,
                max_commit_ts,
            } => Some(ErrorInner::CommitTsTooLarge {
                start_ts: *start_ts,
                min_commit_ts: *min_commit_ts,
                max_commit_ts: *max_commit_ts,
            }),
            ErrorInner::AssertionFailed {
                start_ts,
                key,
                assertion,
                existing_start_ts,
                existing_commit_ts,
            } => Some(ErrorInner::AssertionFailed {
                start_ts: *start_ts,
                key: key.clone(),
                assertion: *assertion,
                existing_start_ts: *existing_start_ts,
                existing_commit_ts: *existing_commit_ts,
            }),
            ErrorInner::LockIfExistsFailed { start_ts, key } => {
                Some(ErrorInner::LockIfExistsFailed {
                    start_ts: *start_ts,
                    key: key.clone(),
                })
            }
            ErrorInner::PrimaryMismatch(l) => Some(ErrorInner::PrimaryMismatch(l.clone())),
            ErrorInner::GenerationOutOfOrder(gen, key, lock_info) => Some(
                ErrorInner::GenerationOutOfOrder(*gen, key.clone(), lock_info.clone()),
            ),
            ErrorInner::InvalidMaxTsUpdate(e) => Some(ErrorInner::InvalidMaxTsUpdate(e.clone())),
            ErrorInner::NotInShrinkMode(shared_locks) => {
                Some(ErrorInner::NotInShrinkMode(shared_locks.clone()))
            }
            ErrorInner::Io(_) | ErrorInner::Other(_) => None,
        }
    }
}

verus! { // [port, T-slice]
#[derive(Debug)]
pub struct Error(pub Box<ErrorInner>);

/// [port, T-slice] The conversions into `Error` (`T: Into<ErrorInner> => From<T>`, below), specified from
/// outside: `error_from` is what a conversion yields; converting an `ErrorInner` boxes it.
pub uninterp spec fn error_from<T>(t: T) -> Error;

pub broadcast proof fn axiom_error_from_inner(e: ErrorInner)
    ensures *(#[trigger] error_from::<ErrorInner>(e)).0 == e,
{ admit(); }

/// [T4c-H3f] An error other than the shared-lock refusal (`NotInShrinkMode`, which `acquire_pessimistic_lock` raises over
/// a key holding shared locks alone): what the acquire's reads and the action return under the widened view (no
/// shared-lock record), so the command's shared-lock arm is dead.
pub open spec fn not_shrink(e: Error) -> bool { !((*e.0) is NotInShrinkMode) }

/// [F-WR] An error of neither kind a caller dispatches on: not the shared-lock refusal (`not_shrink`) and not the async
/// fallback's `CommitTsTooLarge` (which only `write_lock` raises, after it put the record). What a read, a codec, the
/// concurrency manager and the prewrite's early checks return, so a prewrite's `CommitTsTooLarge` is always the fallback's.
pub open spec fn ordinary_err(e: Error) -> bool { not_shrink(e) && !((*e.0) is CommitTsTooLarge) }

/// [T4c-H3f] The conversions from the other crates' errors (the `From` impls below: `Kv`, `Codec`, a txn_types error's
/// `Io` / `Codec` / own variant, the shim codec's `box_err!` `Other`) never yield the shared-lock refusal; [F-WR] nor
/// `CommitTsTooLarge` (`ordinary_err`). One admitted fact per source type, as `axiom_error_from_inner` is for `ErrorInner`
/// itself.
pub broadcast proof fn axiom_error_from_kv(e: crate::ports::tikv::storage::kv::Error)
    ensures ordinary_err(#[trigger] error_from::<crate::ports::tikv::storage::kv::Error>(e)),
{ admit(); }

pub broadcast proof fn axiom_error_from_codec(e: crate::ports::tikv::shims::tikv_util::codec::Error)
    ensures ordinary_err(#[trigger] error_from::<crate::ports::tikv::shims::tikv_util::codec::Error>(e)),
{ admit(); }

pub broadcast proof fn axiom_error_from_txn_types(e: crate::ports::tikv::txn_types::Error)
    ensures ordinary_err(#[trigger] error_from::<crate::ports::tikv::txn_types::Error>(e)),
{ admit(); }

pub broadcast group group_error_not_shrink {
    axiom_error_from_inner,
    axiom_error_from_kv,
    axiom_error_from_codec,
    axiom_error_from_txn_types,
}

pub assume_specification<T: Into<ErrorInner>>[ <Error as From<T>>::from ](err: T) -> (r: Error)
    ensures r == error_from::<T>(err);

} // verus!

impl Error {
    pub fn maybe_clone(&self) -> Option<Error> {
        self.0.maybe_clone().map(Error::from)
    }
}


// [port, T-slice, T9-syntax] TiKV has a specific `From<ErrorInner>` and this blanket as a specialised pair
// (`default fn`); the verifier's trait checker rejects the overlap, so the blanket alone boxes the converted
// value (the reflexive `Into` covers `ErrorInner`; the same conversions, no specialisation).
impl<T: Into<ErrorInner>> From<T> for Error {
    #[inline]
    fn from(err: T) -> Self {
        Error(Box::new(err.into()))
    }
}

impl From<crate::ports::tikv::shims::codec::Error> for ErrorInner {
    fn from(err: crate::ports::tikv::shims::codec::Error) -> Self {
        box_err!("{}", err)
    }
}

impl From<crate::ports::tikv::shims::pd_client::Error> for ErrorInner {
    fn from(err: crate::ports::tikv::shims::pd_client::Error) -> Self {
        box_err!("{}", err)
    }
}

impl From<crate::ports::tikv::txn_types::Error> for ErrorInner {
    fn from(err: crate::ports::tikv::txn_types::Error) -> Self {
        match err {
            crate::ports::tikv::txn_types::Error(deref!(crate::ports::tikv::txn_types::ErrorInner::Io(e))) => ErrorInner::Io(e),
            crate::ports::tikv::txn_types::Error(deref!(crate::ports::tikv::txn_types::ErrorInner::Codec(e))) => ErrorInner::Codec(e),
            crate::ports::tikv::txn_types::Error(deref!(crate::ports::tikv::txn_types::ErrorInner::BadFormatLock))
            | crate::ports::tikv::txn_types::Error(deref!(crate::ports::tikv::txn_types::ErrorInner::BadFormatWrite)) => {
                ErrorInner::BadFormat(err)
            }
            crate::ports::tikv::txn_types::Error(deref!(crate::ports::tikv::txn_types::ErrorInner::KeyIsLocked(lock_info))) => {
                ErrorInner::KeyIsLocked(lock_info)
            }
            crate::ports::tikv::txn_types::Error(deref!(crate::ports::tikv::txn_types::ErrorInner::WriteConflict {
                start_ts,
                conflict_start_ts,
                conflict_commit_ts,
                key,
                primary,
                reason,
            })) => ErrorInner::WriteConflict {
                start_ts,
                conflict_start_ts,
                conflict_commit_ts,
                key,
                primary,
                reason,
            },
            crate::ports::tikv::txn_types::Error(e @ deref!(crate::ports::tikv::txn_types::ErrorInner::InvalidOperation(_))) => {
                // This error indicates misuse of SharedLocks API. It
                // should be handled internally.
                ErrorInner::Other(crate::ports::tikv::surface::host_types::DynError(e)) // [port, T-slice, T9-syntax] the newtype
            }
        }
    }
}

pub type Result<T> = std::result::Result<T, Error>;

impl ErrorCodeExt for Error {
    fn error_code(&self) -> ErrorCode {
        match self.0.as_ref() {
            ErrorInner::Kv(e) => e.error_code(),
            ErrorInner::Io(_) => crate::ports::tikv::shims::error_code::storage::IO,
            ErrorInner::Codec(e) => e.error_code(),
            ErrorInner::KeyIsLocked(_) => crate::ports::tikv::shims::error_code::storage::KEY_IS_LOCKED,
            ErrorInner::BadFormat(e) => e.error_code(),
            ErrorInner::Committed { .. } => crate::ports::tikv::shims::error_code::storage::COMMITTED,
            ErrorInner::PessimisticLockRolledBack { .. } => {
                crate::ports::tikv::shims::error_code::storage::PESSIMISTIC_LOCK_ROLLED_BACK
            }
            ErrorInner::TxnLockNotFound { .. } => crate::ports::tikv::shims::error_code::storage::TXN_LOCK_NOT_FOUND,
            ErrorInner::TxnNotFound { .. } => crate::ports::tikv::shims::error_code::storage::TXN_NOT_FOUND,
            ErrorInner::LockTypeNotMatch { .. } => crate::ports::tikv::shims::error_code::storage::LOCK_TYPE_NOT_MATCH,
            ErrorInner::WriteConflict { .. } => crate::ports::tikv::shims::error_code::storage::WRITE_CONFLICT,
            ErrorInner::Deadlock { .. } => crate::ports::tikv::shims::error_code::storage::DEADLOCK,
            ErrorInner::AlreadyExist { .. } => crate::ports::tikv::shims::error_code::storage::ALREADY_EXIST,
            ErrorInner::DefaultNotFound { .. } => crate::ports::tikv::shims::error_code::storage::DEFAULT_NOT_FOUND,
            ErrorInner::CommitTsExpired { .. } => crate::ports::tikv::shims::error_code::storage::COMMIT_TS_EXPIRED,
            ErrorInner::KeyVersion => crate::ports::tikv::shims::error_code::storage::KEY_VERSION,
            ErrorInner::PessimisticLockNotFound { .. } => {
                crate::ports::tikv::shims::error_code::storage::PESSIMISTIC_LOCK_NOT_FOUND
            }
            ErrorInner::CommitTsTooLarge { .. } => crate::ports::tikv::shims::error_code::storage::COMMIT_TS_TOO_LARGE,
            ErrorInner::AssertionFailed { .. } => crate::ports::tikv::shims::error_code::storage::ASSERTION_FAILED,
            ErrorInner::LockIfExistsFailed { .. } => crate::ports::tikv::shims::error_code::storage::LOCK_IF_EXISTS_FAILED,
            ErrorInner::PrimaryMismatch(_) => crate::ports::tikv::shims::error_code::storage::PRIMARY_MISMATCH,
            ErrorInner::GenerationOutOfOrder(..) => crate::ports::tikv::shims::error_code::storage::GENERATION_OUT_OF_ORDER,
            ErrorInner::InvalidMaxTsUpdate(_) => crate::ports::tikv::shims::error_code::storage::INVALID_MAX_TS_UPDATE,
            ErrorInner::NotInShrinkMode(_) => crate::ports::tikv::shims::error_code::storage::KEY_IS_LOCKED,
            ErrorInner::Other(_) => crate::ports::tikv::shims::error_code::storage::UNKNOWN,
        }
    }
}

/// Generates `DefaultNotFound` error or panic directly based on config.
verus! { // [port, T-slice] the "default value not found" error (a reply or a panic by configuration), trusted at the signature
#[inline(never)]
#[verifier::external_body]
pub fn default_not_found_error(key: Vec<u8>, hint: &str) -> Error {
    CRITICAL_ERROR
        .with_label_values(&["default value not found"])
        .inc();
    if panic_when_unexpected_key_or_data() {
        set_panic_mark();
        panic!(
            "default value not found for key {:?} when {}",
            &crate::ports::tikv::shims::log_wrappers::Value::key(&key),
            hint,
        );
    } else {
        error!(
            "default value not found";
            "key" => &crate::ports::tikv::shims::log_wrappers::Value::key(&key),
            "hint" => hint,
        );
        Error::from(ErrorInner::DefaultNotFound { key })
    }
}
} // verus!

verus! { // [port, T-slice]
#[derive(Clone, Copy, PartialEq, Eq, Structural, Debug)]
pub enum PessimisticLockNotFoundReason {
    LockTsMismatch,
    LockMissingAmendFail,
    LockForUpdateTsMismatch,
    NonLockKeyConflict,
    FailpointInjected,
}
} // verus!

#[cfg(test)] // [port, T9-cfg] TiKV exposes its mvcc test helpers to other crates; here they compile only as tests
pub mod tests {
    use std::borrow::Cow;

    use crate::ports::tikv::shims::engine_traits::CF_WRITE;
    use crate::ports::tikv::shims::kvproto::kvrpcpb::Context;
    use crate::ports::tikv::txn_types::Key;

    use super::*;
    use crate::ports::tikv::storage::kv::{Engine, Modify, ScanMode, SnapContext, Snapshot, WriteData};

    pub fn write<E: Engine>(engine: &E, ctx: &Context, modifies: Vec<Modify>) {
        if !modifies.is_empty() {
            engine
                .write(ctx, WriteData::from_modifies(modifies))
                .unwrap();
        }
    }

    pub fn must_get<E: Engine>(
        engine: &mut E,
        key: &[u8],
        ts: impl Into<TimeStamp>,
        expect: &[u8],
    ) {
        must_get_impl(engine, None, key, ts, expect);
    }

    pub fn must_get_on_region<E: Engine>(
        engine: &mut E,
        region_id: u64,
        key: &[u8],
        ts: impl Into<TimeStamp>,
        expect: &[u8],
    ) {
        must_get_impl(engine, Some(region_id), key, ts, expect);
    }

    fn must_get_impl<E: Engine>(
        engine: &mut E,
        region_id: Option<u64>,
        key: &[u8],
        ts: impl Into<TimeStamp>,
        expect: &[u8],
    ) {
        let ts = ts.into();
        let mut ctx = Context::default();
        if let Some(region_id) = region_id {
            ctx.region_id = region_id;
        }
        let snap_ctx = SnapContext {
            pb_ctx: &ctx,
            ..Default::default()
        };
        let snapshot = engine.snapshot(snap_ctx).unwrap();
        let mut reader = SnapshotReader::new(ts, snapshot, true);
        let key = &Key::from_raw(key);

        check_lock(&mut reader, key, ts).unwrap();
        assert_eq!(reader.get(key, ts).unwrap().unwrap(), expect);
    }

    pub fn must_get_no_lock_check<E: Engine>(
        engine: &mut E,
        key: &[u8],
        ts: impl Into<TimeStamp>,
        expect: &[u8],
    ) {
        let ts = ts.into();
        let ctx = SnapContext::default();
        let snapshot = engine.snapshot(ctx).unwrap();
        let mut reader = SnapshotReader::new(ts, snapshot, true);
        assert_eq!(
            reader.get(&Key::from_raw(key), ts).unwrap().unwrap(),
            expect
        );
    }

    /// Checks if there is a lock which blocks reading the key at the given ts.
    /// Returns the blocking lock as the `Err` variant.
    fn check_lock(
        reader: &mut SnapshotReader<impl Snapshot>,
        key: &Key,
        ts: TimeStamp,
    ) -> Result<()> {
        if let Some(lock_or_shared_locks) = reader.load_lock(key)? {
            if let Err(e) = crate::ports::tikv::txn_types::check_ts_conflict(
                Cow::Owned(lock_or_shared_locks),
                key,
                ts,
                &Default::default(),
                IsolationLevel::Si,
            ) {
                return Err(e.into());
            }
        }
        Ok(())
    }

    pub fn must_get_none<E: Engine>(engine: &mut E, key: &[u8], ts: impl Into<TimeStamp>) {
        must_get_none_impl(engine, key, ts, None);
    }

    pub fn must_get_none_on_region<E: Engine>(
        engine: &mut E,
        region_id: u64,
        key: &[u8],
        ts: impl Into<TimeStamp>,
    ) {
        must_get_none_impl(engine, key, ts, Some(region_id));
    }

    fn must_get_none_impl<E: Engine>(
        engine: &mut E,
        key: &[u8],
        ts: impl Into<TimeStamp>,
        region_id: Option<u64>,
    ) {
        let mut ctx = Context::default();
        if let Some(region_id) = region_id {
            ctx.region_id = region_id;
        }
        let snap_ctx = SnapContext {
            pb_ctx: &ctx,
            ..Default::default()
        };
        let snapshot = engine.snapshot(snap_ctx).unwrap();
        let ts = ts.into();
        let mut reader = SnapshotReader::new(ts, snapshot, true);
        let key = &Key::from_raw(key);
        check_lock(&mut reader, key, ts).unwrap();
        assert!(reader.get(key, ts).unwrap().is_none());
    }

    pub fn must_get_err<E: Engine>(engine: &mut E, key: &[u8], ts: impl Into<TimeStamp>) {
        let ts = ts.into();
        let ctx = SnapContext::default();
        let snapshot = engine.snapshot(ctx).unwrap();
        let mut reader = SnapshotReader::new(ts, snapshot, true);
        let key = &Key::from_raw(key);
        if check_lock(&mut reader, key, ts).is_err() {
            return;
        }
        reader.get(key, ts).unwrap_err();
    }

    pub fn must_locked<E: Engine>(
        engine: &mut E,
        key: &[u8],
        start_ts: impl Into<TimeStamp>,
    ) -> Lock {
        let snapshot = engine.snapshot(Default::default()).unwrap();
        let mut reader = MvccReader::new(snapshot, None, true);
        let lock = match reader.load_lock(&Key::from_raw(key)).unwrap().unwrap() {
            Either::Left(lock) => lock,
            Either::Right(_shared_locks) => {
                unimplemented!("SharedLocks returned from load_lock is not supported here")
            }
        };
        assert_eq!(lock.ts, start_ts.into());
        assert!(!lock.is_pessimistic_lock());
        lock
    }

    pub fn must_locked_with_ttl<E: Engine>(
        engine: &mut E,
        key: &[u8],
        start_ts: impl Into<TimeStamp>,
        ttl: u64,
    ) {
        let snapshot = engine.snapshot(Default::default()).unwrap();
        let mut reader = MvccReader::new(snapshot, None, true);
        let lock = match reader.load_lock(&Key::from_raw(key)).unwrap().unwrap() {
            Either::Left(lock) => lock,
            Either::Right(_shared_locks) => {
                unimplemented!("SharedLocks returned from load_lock is not supported here")
            }
        };
        assert_eq!(lock.ts, start_ts.into());
        assert!(!lock.is_pessimistic_lock());
        assert_eq!(lock.ttl, ttl);
    }

    pub fn must_large_txn_locked<E: Engine>(
        engine: &mut E,
        key: &[u8],
        start_ts: impl Into<TimeStamp>,
        ttl: u64,
        min_commit_ts: impl Into<TimeStamp>,
        is_pessimistic: bool,
    ) {
        let snapshot = engine.snapshot(Default::default()).unwrap();
        let mut reader = MvccReader::new(snapshot, None, true);
        let lock = match reader.load_lock(&Key::from_raw(key)).unwrap().unwrap() {
            Either::Left(lock) => lock,
            Either::Right(_shared_locks) => {
                unimplemented!("SharedLocks returned from load_lock is not supported here")
            }
        };
        assert_eq!(lock.ts, start_ts.into());
        assert_eq!(lock.ttl, ttl);
        assert_eq!(lock.min_commit_ts, min_commit_ts.into());
        if is_pessimistic {
            assert!(lock.is_pessimistic_lock())
        } else {
            assert!(!lock.is_pessimistic_lock());
        }
    }

    pub fn must_unlocked<E: Engine>(engine: &mut E, key: &[u8]) {
        let snapshot = engine.snapshot(Default::default()).unwrap();
        let mut reader = MvccReader::new(snapshot, None, true);
        assert!(reader.load_lock(&Key::from_raw(key)).unwrap().is_none());
    }

    pub fn must_written<E: Engine>(
        engine: &mut E,
        key: &[u8],
        start_ts: impl Into<TimeStamp>,
        commit_ts: impl Into<TimeStamp>,
        tp: WriteType,
    ) -> Write {
        let snapshot = engine.snapshot(Default::default()).unwrap();
        let k = Key::from_raw(key).append_ts(commit_ts.into());
        let v = snapshot.get_cf(CF_WRITE, &k).unwrap().unwrap();
        let write = WriteRef::parse(&v).unwrap();
        assert_eq!(write.start_ts, start_ts.into());
        assert_eq!(write.write_type, tp);
        write.to_owned()
    }

    pub fn must_have_write<E: Engine>(
        engine: &mut E,
        key: &[u8],
        commit_ts: impl Into<TimeStamp>,
    ) -> Write {
        let snapshot = engine.snapshot(Default::default()).unwrap();
        let k = Key::from_raw(key).append_ts(commit_ts.into());
        let v = snapshot.get_cf(CF_WRITE, &k).unwrap().unwrap();
        let write = WriteRef::parse(&v).unwrap();
        write.to_owned()
    }

    pub fn must_not_have_write<E: Engine>(
        engine: &mut E,
        key: &[u8],
        commit_ts: impl Into<TimeStamp>,
    ) {
        let snapshot = engine.snapshot(Default::default()).unwrap();
        let k = Key::from_raw(key).append_ts(commit_ts.into());
        let v = snapshot.get_cf(CF_WRITE, &k).unwrap();
        assert!(v.is_none());
    }

    pub fn must_seek_write_none<E: Engine>(engine: &mut E, key: &[u8], ts: impl Into<TimeStamp>) {
        let snapshot = engine.snapshot(Default::default()).unwrap();
        let mut reader = MvccReader::new(snapshot, None, true);
        assert!(
            reader
                .seek_write(&Key::from_raw(key), ts.into())
                .unwrap()
                .is_none()
        );
    }

    pub fn must_seek_write<E: Engine>(
        engine: &mut E,
        key: &[u8],
        ts: impl Into<TimeStamp>,
        start_ts: impl Into<TimeStamp>,
        commit_ts: impl Into<TimeStamp>,
        write_type: WriteType,
    ) {
        let snapshot = engine.snapshot(Default::default()).unwrap();
        let mut reader = MvccReader::new(snapshot, None, true);
        let (t, write) = reader
            .seek_write(&Key::from_raw(key), ts.into())
            .unwrap()
            .unwrap();
        assert_eq!(t, commit_ts.into());
        assert_eq!(write.start_ts, start_ts.into());
        assert_eq!(write.write_type, write_type);
    }

    pub fn must_get_commit_ts<E: Engine>(
        engine: &mut E,
        key: &[u8],
        start_ts: impl Into<TimeStamp>,
        commit_ts: impl Into<TimeStamp>,
    ) {
        let snapshot = engine.snapshot(Default::default()).unwrap();
        let mut reader = SnapshotReader::new(start_ts.into(), snapshot, true);
        let (ts, write_type) = reader
            .get_txn_commit_record(&Key::from_raw(key))
            .unwrap()
            .info()
            .unwrap();
        assert_ne!(write_type, WriteType::Rollback);
        assert_eq!(ts, commit_ts.into());
    }

    pub fn must_get_txn_source<E: Engine>(engine: &mut E, key: &[u8], ts: u64, txn_source: u64) {
        let snapshot = engine.snapshot(Default::default()).unwrap();
        let mut reader = SnapshotReader::new(TimeStamp::from(ts), snapshot, true);
        let write = reader
            .get_write(&Key::from_raw(key), TimeStamp::from(ts))
            .unwrap()
            .unwrap();
        assert_eq!(write.txn_source, txn_source);
    }

    pub fn must_get_commit_ts_none<E: Engine>(
        engine: &mut E,
        key: &[u8],
        start_ts: impl Into<TimeStamp>,
    ) {
        let snapshot = engine.snapshot(Default::default()).unwrap();
        let mut reader = SnapshotReader::new(start_ts.into(), snapshot, true);

        let ret = reader.get_txn_commit_record(&Key::from_raw(key)).unwrap();
        match ret.info() {
            None => {}
            Some((_, write_type)) => {
                assert_eq!(write_type, WriteType::Rollback);
            }
        }
    }

    pub fn must_get_rollback_ts<E: Engine>(
        engine: &mut E,
        key: &[u8],
        start_ts: impl Into<TimeStamp>,
    ) {
        let start_ts = start_ts.into();
        let snapshot = engine.snapshot(Default::default()).unwrap();
        let mut reader = SnapshotReader::new(start_ts, snapshot, true);

        let (ts, write_type) = reader
            .get_txn_commit_record(&Key::from_raw(key))
            .unwrap()
            .info()
            .unwrap();
        assert_eq!(ts, start_ts);
        assert_eq!(write_type, WriteType::Rollback);
    }

    pub fn must_get_rollback_ts_none<E: Engine>(
        engine: &mut E,
        key: &[u8],
        start_ts: impl Into<TimeStamp>,
    ) {
        let snapshot = engine.snapshot(Default::default()).unwrap();
        let mut reader = SnapshotReader::new(start_ts.into(), snapshot, true);

        let ret = reader
            .get_txn_commit_record(&Key::from_raw(key))
            .unwrap()
            .info();
        assert_eq!(ret, None);
    }

    pub fn must_get_rollback_protected<E: Engine>(
        engine: &mut E,
        key: &[u8],
        start_ts: impl Into<TimeStamp>,
        protected: bool,
    ) {
        let snapshot = engine.snapshot(Default::default()).unwrap();
        let mut reader = MvccReader::new(snapshot, None, true);

        let start_ts = start_ts.into();
        let (ts, write) = reader
            .seek_write(&Key::from_raw(key), start_ts)
            .unwrap()
            .unwrap();
        assert_eq!(ts, start_ts);
        assert_eq!(write.write_type, WriteType::Rollback);
        assert_eq!(write.as_ref().is_protected(), protected);
    }

    pub fn must_get_overlapped_rollback<E: Engine, T: Into<TimeStamp>>(
        engine: &mut E,
        key: &[u8],
        start_ts: T,
        overlapped_start_ts: T,
        overlapped_write_type: WriteType,
        gc_fence: Option<T>,
    ) {
        let snapshot = engine.snapshot(Default::default()).unwrap();
        let mut reader = MvccReader::new(snapshot, None, true);

        let start_ts = start_ts.into();
        let overlapped_start_ts = overlapped_start_ts.into();
        let (ts, write) = reader
            .seek_write(&Key::from_raw(key), start_ts)
            .unwrap()
            .unwrap();
        assert_eq!(ts, start_ts);
        assert!(write.has_overlapped_rollback);
        assert_eq!(write.start_ts, overlapped_start_ts);
        assert_eq!(write.write_type, overlapped_write_type);
        assert_eq!(write.gc_fence, gc_fence.map(|x| x.into()));
    }

    pub fn must_scan_keys<E: Engine>(
        engine: &mut E,
        start: Option<&[u8]>,
        limit: usize,
        keys: Vec<&[u8]>,
        next_start: Option<&[u8]>,
    ) {
        let expect = (
            keys.into_iter().map(Key::from_raw).collect(),
            next_start.map(|x| Key::from_raw(x).append_ts(TimeStamp::zero())),
        );
        let snapshot = engine.snapshot(Default::default()).unwrap();
        let mut reader = MvccReader::new(snapshot, Some(ScanMode::Mixed), false);
        assert_eq!(
            reader.scan_keys(start.map(Key::from_raw), limit).unwrap(),
            expect
        );
    }

    pub fn must_load_shared_lock<E: Engine>(engine: &mut E, key: &[u8]) -> SharedLocks {
        let snapshot = engine.snapshot(Default::default()).unwrap();
        let mut reader = MvccReader::new(snapshot, None, true);
        let lock_or_shared = reader.load_lock(&Key::from_raw(key)).unwrap().unwrap();
        match lock_or_shared {
            Either::Right(shared_locks) => shared_locks,
            Either::Left(_) => panic!("Expected SharedLocks, got Lock"),
        }
    }
}

// [port, T9-derive] The `crate::ports::tikv::shims::thiserror::Error` derives of this file, expanded by scripts/port_seed_tikv.py from the
// dropped `#[error(..)]`, `#[from]` and `#[source]` attributes: the same messages, sources and conversions.

#[allow(unused_variables)]
impl std::fmt::Display for ErrorInner {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ErrorInner::Kv(_0) => write!(f, "{_0}"),
            ErrorInner::Io(_0) => write!(f, "{_0}"),
            ErrorInner::Codec(_0) => write!(f, "{_0}"),
            ErrorInner::KeyIsLocked(_0) => write!(f, "key is locked (backoff or cleanup) {_0:?}"),
            ErrorInner::BadFormat(_0) => write!(f, "{_0}"),
            ErrorInner::Committed { start_ts, commit_ts, key } => write!(f, "txn already committed, start_ts: {}, commit_ts: {}, key: {}", start_ts, commit_ts, crate::ports::tikv::shims::log_wrappers::Value::key(key)),
            ErrorInner::PessimisticLockRolledBack { start_ts, key } => write!(f, "pessimistic lock already rollbacked, start_ts:{}, key:{}", start_ts, crate::ports::tikv::shims::log_wrappers::Value::key(key)),
            ErrorInner::TxnLockNotFound { start_ts, commit_ts, key } => write!(f, "txn lock not found {}-{} key:{}", start_ts, commit_ts, crate::ports::tikv::shims::log_wrappers::Value::key(key)),
            ErrorInner::TxnNotFound { start_ts, key } => write!(f, "txn not found {} key: {}", start_ts, crate::ports::tikv::shims::log_wrappers::Value::key(key)),
            ErrorInner::LockTypeNotMatch { start_ts, key, pessimistic } => write!(f, "lock type not match, start_ts:{}, key:{}, pessimistic:{}", start_ts, crate::ports::tikv::shims::log_wrappers::Value::key(key), pessimistic),
            ErrorInner::WriteConflict { start_ts, conflict_start_ts, conflict_commit_ts, key, primary, reason } => write!(f, "write conflict, start_ts:{}, conflict_start_ts:{}, conflict_commit_ts:{}, key:{}, primary:{}, reason: {:?}", start_ts, conflict_start_ts, conflict_commit_ts, crate::ports::tikv::shims::log_wrappers::Value::key(key), crate::ports::tikv::shims::log_wrappers::Value::key(primary), reason),
            ErrorInner::Deadlock { start_ts, lock_ts, lock_key, deadlock_key_hash, wait_chain } => write!(f, "deadlock occurs between txn:{} and txn:{}, lock_key:{}, deadlock_key_hash:{}", start_ts, lock_ts, crate::ports::tikv::shims::log_wrappers::Value::key(lock_key), deadlock_key_hash),
            ErrorInner::AlreadyExist { key, existing_start_ts } => write!(f, "key {} already exists with existing_start_ts={}", crate::ports::tikv::shims::log_wrappers::Value::key(key), existing_start_ts),
            ErrorInner::DefaultNotFound { key } => write!(f, "default not found: key:{}, maybe read truncated/dropped table data?", crate::ports::tikv::shims::log_wrappers::Value::key(key)),
            ErrorInner::CommitTsExpired { start_ts, commit_ts, key, min_commit_ts } => write!(f, "try to commit key {} with commit_ts {} but min_commit_ts is {}", crate::ports::tikv::shims::log_wrappers::Value::key(key), commit_ts, min_commit_ts),
            ErrorInner::KeyVersion => write!(f, "bad format key(version)"),
            ErrorInner::PessimisticLockNotFound { start_ts, key, reason } => write!(f, "pessimistic lock not found, start_ts:{}, key:{}, reason: {:?}", start_ts, crate::ports::tikv::shims::log_wrappers::Value::key(key), reason),
            ErrorInner::CommitTsTooLarge { start_ts, min_commit_ts, max_commit_ts } => write!(f, "min_commit_ts {} is larger than max_commit_ts {}, start_ts: {}", min_commit_ts, max_commit_ts, start_ts),
            ErrorInner::AssertionFailed { start_ts, key, assertion, existing_start_ts, existing_commit_ts } => write!(f, "assertion on data failed, start_ts:{}, key:{}, assertion:{:?}, existing_start_ts:{}, existing_commit_ts:{}", start_ts, crate::ports::tikv::shims::log_wrappers::Value::key(key), assertion, existing_start_ts, existing_commit_ts),
            ErrorInner::LockIfExistsFailed { start_ts, key } => write!(f, "Lock_only_if_exists of a pessimistic lock request is set to true, but return_value is not, start_ts:{}, key:{}", start_ts, crate::ports::tikv::shims::log_wrappers::Value::key(key)),
            ErrorInner::PrimaryMismatch(_0) => write!(f, "check_txn_status sent to secondary lock, current lock: {_0:?}"),
            ErrorInner::GenerationOutOfOrder(_0, _1, _2) => write!(f, "generation out of order: current = {_0}, key={_1:?}, lock = {_1:?}"),
            ErrorInner::InvalidMaxTsUpdate(_0) => write!(f, "{_0}"),
            ErrorInner::NotInShrinkMode(_0) => write!(f, "key is locked by shared locks without shrink-only flag: {_0:?}"),
            ErrorInner::Other(_0) => write!(f, "{_0:?}"),
        }
    }
}
impl std::error::Error for ErrorInner {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            ErrorInner::Kv(source) => Some(source),
            ErrorInner::Io(source) => Some(source),
            ErrorInner::Codec(source) => Some(source),
            ErrorInner::BadFormat(source) => Some(source),
            ErrorInner::InvalidMaxTsUpdate(source) => Some(source),
            ErrorInner::Other(source) => Some(&*source.0),
            _ => None,
        }
    }
}
impl From<crate::ports::tikv::storage::kv::Error> for ErrorInner {
    fn from(source: crate::ports::tikv::storage::kv::Error) -> Self { ErrorInner::Kv(source) }
}
impl From<io::Error> for ErrorInner {
    fn from(source: io::Error) -> Self { ErrorInner::Io(source) }
}
impl From<crate::ports::tikv::shims::tikv_util::codec::Error> for ErrorInner {
    fn from(source: crate::ports::tikv::shims::tikv_util::codec::Error) -> Self { ErrorInner::Codec(source) }
}
impl From<crate::ports::tikv::shims::concurrency_manager::InvalidMaxTsUpdate> for ErrorInner {
    fn from(source: crate::ports::tikv::shims::concurrency_manager::InvalidMaxTsUpdate) -> Self { ErrorInner::InvalidMaxTsUpdate(source) }
}
impl From<Box<dyn error::Error + Sync + Send>> for ErrorInner {
    fn from(source: Box<dyn error::Error + Sync + Send>) -> Self { ErrorInner::Other(crate::ports::tikv::surface::host_types::DynError(source)) }
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { std::fmt::Display::fmt(&self.0, f) }
}
impl std::error::Error for Error {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> { std::error::Error::source(&self.0) }
}
impl From<Box<ErrorInner>> for Error {
    fn from(source: Box<ErrorInner>) -> Self { Error(source) }
}
