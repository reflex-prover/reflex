//! Port of TiKV `src/storage/txn/mod.rs` (pinned: third_party/tikv.lock, v8.5.8).
//! Seeded verbatim by scripts/port_seed_tikv.py (import re-anchoring, dropping the thiserror
//! derive and the declarations of unported modules only); every further edit is logged in
//! docs/ghost-log/tikv/port-audit.md.

// Copyright 2016 TiKV Project Authors. Licensed under Apache-2.0.

//! Storage Transactions

pub mod commands;
pub mod flow_controller; // [port, T2-3, T9-subset] the type the scheduler's struct names
pub mod sched_pool;
pub mod scheduler;
pub mod txn_status_cache;

mod actions;
// [port, T-slice, T9-vis] the prewrite action's specifications, read by the proof surface (`surface/segments.rs`)
pub use actions::prewrite::{prewrite_step, lock_batch, lock_shape, lock_type_of, long_value, lock_batch_async, lock_shape_async, too_large, secs};
pub use actions::prewrite::{prewrite_facts, prewrite_step_1pc, lock_shape_1pc, value_batch, pending_1pc, value_cost}; // [port, 1PC-3b, T9-vis] the one-phase step's specifications, for the surface
pub use actions::prewrite::{prewrite_step_pess, lock_batch_p, batch_lock}; // [port, T4c-H3g, T9-vis] the pessimistic step's specifications, for the surface
pub use actions::prewrite::{lock_batch_ap, pess_rec_2pc, pess_min, lock_idx, amend_facts}; // [port, T4d-3b, T9-vis] the pessimistic async step's specifications, for the surface
pub use actions::prewrite::{prewrite_step_pess_1pc, pending_1pc_p, lock_shape_1pc_p}; // [port, T4d-5c, T9-vis] the pessimistic one-phase step's
pub use actions::prewrite::{own_fut_ok, own_futs_ok}; // [port, fix T-4, T9-vis] the converted lock's `for_update_ts` bound, for the surface
// [port, T1c, T9-vis] the rollback's action enum, named by the outcome specifications (`surface/abort.rs`)
pub use actions::check_txn_status::MissingLockAction;
mod latch;
pub(crate) mod clatch; // [T2-4a] the latches with the slot mutexes real (vstd `RwLock`), the abstract value shared as ghost state
pub(crate) mod sched_view; // [T2-4b] the scheduler's fine-grained invariant over the authorities' value, and its steps
pub(crate) mod sched_ghost;
pub(crate) mod sched_store; // [T2-4b] the authorities in an atomic invariant; the scheduler as the latches' client
// [port, T9-mod] mod store;  (not ported; its items come from the shims)
pub(crate) mod task; // [port, T2-3] seeded (an item subset, `allocate` is the host's)

use std::{error::Error as StdError, io::Error as IoError};
use vstd::prelude::*;

use crate::ports::tikv::shims::error_code::{self, ErrorCode, ErrorCodeExt};
use crate::ports::tikv::shims::kvproto::kvrpcpb::LockInfo;
// [port, T9-derive] use thiserror::Error;  (the derive is expanded at the end of this file)
use crate::ports::tikv::txn_types::{Key, TimeStamp, Value};

pub use self::{
    actions::{
        acquire_pessimistic_lock::acquire_pessimistic_lock, // [T4b]
        cleanup::cleanup, // [T1b]
        commit::commit,
        prewrite::{CommitKind, TransactionKind, TransactionProperties, prewrite},
    },
    commands::{Command, RESOLVE_LOCK_BATCH_SIZE}, // [T1b] the constant is back with `resolve_lock`
    latch::{Latches, Lock, Toks, hash_set, lock_for_keys, lemma_first_none, lemma_tokens_disjoint}, // [port, T-slice, T9-vis] the slice's lock constructor and a queue lemma, for the drivers
};
use crate::ports::tikv::storage::{
    Error as StorageError, ErrorInner as StorageErrorInner, Result as StorageResult,
    mvcc::{Error as MvccError, ErrorInner as MvccErrorInner},
    types::{MvccInfo, PessimisticLockResults, PrewriteResult, SecondaryLocksStatus, TxnStatus},
};

verus! { // [port, T-slice] the result the verified commands build (the other variants' payloads are opaque)
/// Process result of a command.
#[allow(clippy::large_enum_variant)]
#[derive(Debug)]
pub enum ProcessResult {
    Res,
    MultiRes {
        results: Vec<StorageResult<()>>,
    },
    PrewriteResult {
        result: PrewriteResult,
    },
    MvccKey {
        mvcc: MvccInfo,
    },
    MvccStartTs {
        mvcc: Option<(Key, MvccInfo)>,
    },
    Locks {
        locks: Vec<LockInfo>,
    },
    TxnStatus {
        txn_status: TxnStatus,
    },
    NextCommand {
        cmd: Command,
    },
    Failed {
        err: StorageError,
    },
    PessimisticLockRes {
        res: StorageResult<PessimisticLockResults>,
    },
    SecondaryLocksStatus {
        status: SecondaryLocksStatus,
    },
    RawCompareAndSwapRes {
        previous_value: Option<Value>,
        succeed: bool,
    },
}
} // verus!

impl ProcessResult {
    pub fn maybe_clone(&self) -> Option<ProcessResult> {
        match self {
            ProcessResult::PessimisticLockRes { res: Ok(r) } => {
                Some(ProcessResult::PessimisticLockRes { res: Ok(r.clone()) })
            }
            _ => None,
        }
    }

    pub fn get_key_lock_info(&self) -> Option<&LockInfo> {
        match self {
            ProcessResult::PessimisticLockRes {
                res:
                    Err(StorageError(deref!(StorageErrorInner::Txn(Error(deref!(ErrorInner::Mvcc(
                        MvccError(deref!(MvccErrorInner::KeyIsLocked(lock_info))),
                    ))))))),
            } => Some(lock_info),
            _ => None,
        }
    }
}

verus! { // [port, T-slice] the error type the verified decision core constructs and converts through
#[derive(Debug)]
pub enum ErrorInner {
    Engine(crate::ports::tikv::storage::kv::Error),

    Codec(crate::ports::tikv::shims::tikv_util::codec::Error),

    ProtoBuf(crate::ports::tikv::shims::protobuf::error::ProtobufError),

    Mvcc(crate::ports::tikv::storage::mvcc::Error),

    Other(crate::ports::tikv::surface::host_types::DynError), // [port, T-slice, T9-syntax] `Box<dyn Error + Sync + Send>` behind a newtype

    Io(IoError),

    InvalidTxnTso {
        start_ts: TimeStamp,
        commit_ts: TimeStamp,
    },

    InvalidReqRange {
        start: Option<Vec<u8>>,
        end: Option<Vec<u8>>,
        lower_bound: Option<Vec<u8>>,
        upper_bound: Option<Vec<u8>>,
    },

    MaxTimestampNotSynced { region_id: u64, start_ts: TimeStamp },

    RawKvMaxTimestampNotSynced { region_id: u64 },

    FlashbackNotPrepared(u64),

    InvalidMaxTsUpdate(crate::ports::tikv::shims::concurrency_manager::InvalidMaxTsUpdate),
}
// [port, T1c, T9-vis] moved into `verus!` from the `impl Error` below (the verified `CheckTxnStatus` names it on its
// shared-lock arm, which the gate shows dead); the conversion itself is forwarded
impl Error {
    #[verifier::external_body]
    pub fn from_mvcc<T: Into<MvccError>>(err: T) -> Self {
        let err = err.into();
        Error::from(ErrorInner::Mvcc(err))
    }
}

} // verus!

impl ErrorInner {
    pub fn maybe_clone(&self) -> Option<ErrorInner> {
        match *self {
            ErrorInner::Engine(ref e) => e.maybe_clone().map(ErrorInner::Engine),
            ErrorInner::Codec(ref e) => e.maybe_clone().map(ErrorInner::Codec),
            ErrorInner::Mvcc(ref e) => e.maybe_clone().map(ErrorInner::Mvcc),
            ErrorInner::InvalidTxnTso {
                start_ts,
                commit_ts,
            } => Some(ErrorInner::InvalidTxnTso {
                start_ts,
                commit_ts,
            }),
            ErrorInner::InvalidReqRange {
                ref start,
                ref end,
                ref lower_bound,
                ref upper_bound,
            } => Some(ErrorInner::InvalidReqRange {
                start: start.clone(),
                end: end.clone(),
                lower_bound: lower_bound.clone(),
                upper_bound: upper_bound.clone(),
            }),
            ErrorInner::MaxTimestampNotSynced {
                region_id,
                start_ts,
            } => Some(ErrorInner::MaxTimestampNotSynced {
                region_id,
                start_ts,
            }),
            ErrorInner::RawKvMaxTimestampNotSynced { region_id } => {
                Some(ErrorInner::RawKvMaxTimestampNotSynced { region_id })
            }
            ErrorInner::FlashbackNotPrepared(region_id) => {
                Some(ErrorInner::FlashbackNotPrepared(region_id))
            }
            ErrorInner::InvalidMaxTsUpdate(ref e) => {
                Some(ErrorInner::InvalidMaxTsUpdate(e.clone()))
            }
            ErrorInner::Other(_) | ErrorInner::ProtoBuf(_) | ErrorInner::Io(_) => None,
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

pub type Result<T> = std::result::Result<T, Error>;

impl ErrorCodeExt for Error {
    fn error_code(&self) -> ErrorCode {
        match self.0.as_ref() {
            ErrorInner::Engine(e) => e.error_code(),
            ErrorInner::Codec(e) => e.error_code(),
            ErrorInner::ProtoBuf(_) => crate::ports::tikv::shims::error_code::storage::PROTOBUF,
            ErrorInner::Mvcc(e) => e.error_code(),
            ErrorInner::Other(_) => crate::ports::tikv::shims::error_code::storage::UNKNOWN,
            ErrorInner::Io(_) => crate::ports::tikv::shims::error_code::storage::IO,
            ErrorInner::InvalidTxnTso { .. } => crate::ports::tikv::shims::error_code::storage::INVALID_TXN_TSO,
            ErrorInner::InvalidReqRange { .. } => crate::ports::tikv::shims::error_code::storage::INVALID_REQ_RANGE,
            ErrorInner::MaxTimestampNotSynced { .. } => {
                crate::ports::tikv::shims::error_code::storage::MAX_TIMESTAMP_NOT_SYNCED
            }
            ErrorInner::RawKvMaxTimestampNotSynced { .. } => {
                crate::ports::tikv::shims::error_code::storage::MAX_TIMESTAMP_NOT_SYNCED
            }
            ErrorInner::FlashbackNotPrepared(_) => crate::ports::tikv::shims::error_code::storage::FLASHBACK_NOT_PREPARED,
            ErrorInner::InvalidMaxTsUpdate { .. } => crate::ports::tikv::shims::error_code::storage::INVALID_MAX_TS_UPDATE,
        }
    }
}

#[cfg(test)] // [port, T9-cfg] TiKV exposes its mvcc test helpers to other crates; here they compile only as tests
pub mod tests {
    pub use actions::{
        acquire_pessimistic_lock::tests::{
            must_acquire_shared_pessimistic_lock, must_err as must_acquire_pessimistic_lock_err,
            must_err_return_value as must_acquire_pessimistic_lock_return_value_err,
            must_err_shared_lock as must_acquire_shared_lock_err, must_pessimistic_locked,
            must_succeed as must_acquire_pessimistic_lock,
            must_succeed_allow_lock_with_conflict as must_acquire_pessimistic_lock_allow_lock_with_conflict,
            must_succeed_for_large_txn as must_acquire_pessimistic_lock_for_large_txn,
            must_succeed_impl as must_acquire_pessimistic_lock_impl,
            must_succeed_return_value as must_acquire_pessimistic_lock_return_value,
            must_succeed_with_ttl as must_acquire_pessimistic_lock_with_ttl,
        },
        cleanup::tests::{
            must_cleanup_with_gc_fence, must_err as must_cleanup_err, must_succeed as must_cleanup,
        },
        commit::tests::{
            must_err as must_commit_err, must_succeed as must_commit,
            must_succeed_on_region as must_commit_on_region,
        },
        gc::tests::must_succeed as must_gc,
        prewrite::tests::{
            try_pessimistic_prewrite_check_not_exists, try_prewrite_check_not_exists,
            try_prewrite_insert,
        },
        tests::*,
    };

    use super::*;
}

// [port, T9-derive] The `crate::ports::tikv::shims::thiserror::Error` derives of this file, expanded by scripts/port_seed_tikv.py from the
// dropped `#[error(..)]`, `#[from]` and `#[source]` attributes: the same messages, sources and conversions.

#[allow(unused_variables)]
impl std::fmt::Display for ErrorInner {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ErrorInner::Engine(_0) => write!(f, "{_0}"),
            ErrorInner::Codec(_0) => write!(f, "{_0}"),
            ErrorInner::ProtoBuf(_0) => write!(f, "{_0}"),
            ErrorInner::Mvcc(_0) => write!(f, "{_0}"),
            ErrorInner::Other(_0) => write!(f, "{_0:?}"),
            ErrorInner::Io(_0) => write!(f, "{_0}"),
            ErrorInner::InvalidTxnTso { start_ts, commit_ts } => write!(f, "Invalid transaction tso with start_ts:{start_ts}, commit_ts:{commit_ts}"),
            ErrorInner::InvalidReqRange { start, end, lower_bound, upper_bound } => write!(f, "Request range exceeds bound, request range:[{}, {}), physical bound:[{}, {})", start.as_ref().map(|x| &x[..]).map(crate::ports::tikv::shims::log_wrappers::Value::key).map(|x| format!("{:?}", x)).unwrap_or_else(|| "(none)".to_owned()), end.as_ref().map(|x| &x[..]).map(crate::ports::tikv::shims::log_wrappers::Value::key).map(|x| format!("{:?}", x)).unwrap_or_else(|| "(none)".to_owned()), lower_bound.as_ref().map(|x| &x[..]).map(crate::ports::tikv::shims::log_wrappers::Value::key).map(|x| format!("{:?}", x)).unwrap_or_else(|| "(none)".to_owned()), upper_bound.as_ref().map(|x| &x[..]).map(crate::ports::tikv::shims::log_wrappers::Value::key).map(|x| format!("{:?}", x)).unwrap_or_else(|| "(none)".to_owned())),
            ErrorInner::MaxTimestampNotSynced { region_id, start_ts } => write!(f, "Prewrite for async commit fails due to potentially stale max timestamp, \
        start_ts: {start_ts}, region_id: {region_id}"),
            ErrorInner::RawKvMaxTimestampNotSynced { region_id } => write!(f, "RawKV write fails due to potentially stale max timestamp, region_id: {region_id}"),
            ErrorInner::FlashbackNotPrepared(_0) => write!(f, "region {_0} not prepared the flashback"),
            ErrorInner::InvalidMaxTsUpdate(_0) => write!(f, "{_0}"),
        }
    }
}
impl std::error::Error for ErrorInner {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            ErrorInner::Engine(source) => Some(source),
            ErrorInner::Codec(source) => Some(source),
            ErrorInner::ProtoBuf(source) => Some(source),
            ErrorInner::Mvcc(source) => Some(source),
            ErrorInner::Other(source) => Some(&*source.0),
            ErrorInner::Io(source) => Some(source),
            ErrorInner::InvalidMaxTsUpdate(source) => Some(source),
            _ => None,
        }
    }
}
impl From<crate::ports::tikv::storage::kv::Error> for ErrorInner {
    fn from(source: crate::ports::tikv::storage::kv::Error) -> Self { ErrorInner::Engine(source) }
}
impl From<crate::ports::tikv::shims::tikv_util::codec::Error> for ErrorInner {
    fn from(source: crate::ports::tikv::shims::tikv_util::codec::Error) -> Self { ErrorInner::Codec(source) }
}
impl From<crate::ports::tikv::shims::protobuf::error::ProtobufError> for ErrorInner {
    fn from(source: crate::ports::tikv::shims::protobuf::error::ProtobufError) -> Self { ErrorInner::ProtoBuf(source) }
}
impl From<crate::ports::tikv::storage::mvcc::Error> for ErrorInner {
    fn from(source: crate::ports::tikv::storage::mvcc::Error) -> Self { ErrorInner::Mvcc(source) }
}
impl From<Box<dyn StdError + Sync + Send>> for ErrorInner {
    fn from(source: Box<dyn StdError + Sync + Send>) -> Self { ErrorInner::Other(crate::ports::tikv::surface::host_types::DynError(source)) }
}
impl From<IoError> for ErrorInner {
    fn from(source: IoError) -> Self { ErrorInner::Io(source) }
}
impl From<crate::ports::tikv::shims::concurrency_manager::InvalidMaxTsUpdate> for ErrorInner {
    fn from(source: crate::ports::tikv::shims::concurrency_manager::InvalidMaxTsUpdate) -> Self { ErrorInner::InvalidMaxTsUpdate(source) }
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
