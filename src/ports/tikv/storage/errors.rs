//! Port of TiKV `src/storage/errors.rs` (pinned: third_party/tikv.lock, v8.5.8).
//! Seeded verbatim by scripts/port_seed_tikv.py (import re-anchoring, dropping the thiserror
//! derive and the declarations of unported modules only); every further edit is logged in
//! docs/ghost-log/tikv/port-audit.md.

// Copyright 2019 TiKV Project Authors. Licensed under Apache-2.0.

//! Types for storage related errors and associated helper methods.
use std::{
    convert::TryFrom,
    error::Error as StdError,
    fmt::{self, Debug, Display, Formatter},
    io::Error as IoError,
    sync::Arc,
};

use crate::ports::tikv::shims::error_code::{self, ErrorCode, ErrorCodeExt};
use vstd::prelude::*;
use crate::ports::tikv::shims::kvproto::{errorpb, kvrpcpb, kvrpcpb::ApiVersion};
// [port, T9-derive] use thiserror::Error;  (the derive is expanded at the end of this file)
use crate::ports::tikv::shims::tikv_util::deadline::{DeadlineError, set_deadline_exceeded_busy_error};
use crate::ports::tikv::txn_types::{KvPair, KvPairEntry, TimeStamp, ValueEntry};

use crate::ports::tikv::storage::{
    CommandKind, Result,
    kv::{self, Error as KvError, ErrorInner as KvErrorInner},
    mvcc::{Error as MvccError, ErrorInner as MvccErrorInner},
    txn::{self, Error as TxnError, ErrorInner as TxnErrorInner},
};

verus! { // [port, T-slice] the error type the verified decision core constructs and converts through
#[derive(Debug)]
/// Detailed errors for storage operations. This enum also unifies code for
/// basic error handling functionality in a single place instead of being spread
/// out.
pub enum ErrorInner {
    Kv(kv::Error),

    Txn(txn::Error),

    Engine(crate::ports::tikv::shims::engine_traits::Error),

    Closed,

    Other(crate::ports::tikv::surface::host_types::DynError), // [port, T-slice, T9-syntax] `Box<dyn Error + Sync + Send>` behind a newtype

    Io(IoError),

    SchedTooBusy,

    GcWorkerTooBusy,

    KeyTooLarge { size: usize, limit: usize },

    InvalidCf(String),

    CfDeprecated(String),

    TtlNotEnabled,

    DeadlineExceeded,

    TtlLenNotEqualsToPairs,

    ApiVersionNotMatched {
        cmd: CommandKind,
        storage_api_version: ApiVersion,
        req_api_version: ApiVersion,
    },

    InvalidKeyMode {
        cmd: CommandKind,
        storage_api_version: ApiVersion,
        key: String,
    },

    InvalidKeyRangeMode {
        cmd: CommandKind,
        storage_api_version: ApiVersion,
        range: (Option<String>, Option<String>),
    },
}
} // verus!

impl ErrorInner {
    pub fn invalid_key_mode(cmd: CommandKind, storage_api_version: ApiVersion, key: &[u8]) -> Self {
        ErrorInner::InvalidKeyMode {
            cmd,
            storage_api_version,
            key: crate::ports::tikv::shims::log_wrappers::hex_encode_upper(key),
        }
    }

    pub fn invalid_key_range_mode(
        cmd: CommandKind,
        storage_api_version: ApiVersion,
        range: (Option<&[u8]>, Option<&[u8]>),
    ) -> Self {
        ErrorInner::InvalidKeyRangeMode {
            cmd,
            storage_api_version,
            range: (
                range.0.map(crate::ports::tikv::shims::log_wrappers::hex_encode_upper),
                range.1.map(crate::ports::tikv::shims::log_wrappers::hex_encode_upper),
            ),
        }
    }
}

impl From<DeadlineError> for ErrorInner {
    fn from(_: DeadlineError) -> Self {
        ErrorInner::DeadlineExceeded
    }
}

/// Errors for storage module. Wrapper type of `ErrorInner`.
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


// [port, T-slice, T9-syntax] TiKV has a specific `From<ErrorInner>` and this blanket as a specialised pair
// (`default fn`); the verifier's trait checker rejects the overlap, so the blanket alone boxes the converted
// value (the reflexive `Into` covers `ErrorInner`; the same conversions, no specialisation).
impl<T: Into<ErrorInner>> From<T> for Error {
    #[inline]
    fn from(err: T) -> Self {
        Error(Box::new(err.into()))
    }
}

impl ErrorCodeExt for Error {
    fn error_code(&self) -> ErrorCode {
        match self.0.as_ref() {
            ErrorInner::Kv(e) => e.error_code(),
            ErrorInner::Txn(e) => e.error_code(),
            ErrorInner::Engine(e) => e.error_code(),
            ErrorInner::Closed => crate::ports::tikv::shims::error_code::storage::CLOSED,
            ErrorInner::Other(_) => crate::ports::tikv::shims::error_code::storage::UNKNOWN,
            ErrorInner::Io(_) => crate::ports::tikv::shims::error_code::storage::IO,
            ErrorInner::SchedTooBusy => crate::ports::tikv::shims::error_code::storage::SCHED_TOO_BUSY,
            ErrorInner::GcWorkerTooBusy => crate::ports::tikv::shims::error_code::storage::GC_WORKER_TOO_BUSY,
            ErrorInner::KeyTooLarge { .. } => crate::ports::tikv::shims::error_code::storage::KEY_TOO_LARGE,
            ErrorInner::InvalidCf(_) => crate::ports::tikv::shims::error_code::storage::INVALID_CF,
            ErrorInner::CfDeprecated(_) => crate::ports::tikv::shims::error_code::storage::CF_DEPRECATED,
            ErrorInner::TtlNotEnabled => crate::ports::tikv::shims::error_code::storage::TTL_NOT_ENABLED,
            ErrorInner::DeadlineExceeded => crate::ports::tikv::shims::error_code::storage::DEADLINE_EXCEEDED,
            ErrorInner::TtlLenNotEqualsToPairs => crate::ports::tikv::shims::error_code::storage::TTL_LEN_NOT_EQUALS_TO_PAIRS,
            ErrorInner::ApiVersionNotMatched { .. } => crate::ports::tikv::shims::error_code::storage::API_VERSION_NOT_MATCHED,
            ErrorInner::InvalidKeyMode { .. } => crate::ports::tikv::shims::error_code::storage::INVALID_KEY_MODE,
            ErrorInner::InvalidKeyRangeMode { .. } => crate::ports::tikv::shims::error_code::storage::INVALID_KEY_MODE,
        }
    }
}

/// Tags of errors for storage module.
pub enum ErrorHeaderKind {
    NotLeader,
    RegionNotFound,
    KeyNotInRegion,
    EpochNotMatch,
    ServerIsBusy,
    StaleCommand,
    StoreNotMatch,
    RaftEntryTooLarge,
    ReadIndexNotReady,
    ProposalInMergeMode,
    DataNotReady,
    RegionNotInitialized,
    DiskFull,
    RecoveryInProgress,
    FlashbackInProgress,
    BucketsVersionNotMatch,
    Other,
}

impl ErrorHeaderKind {
    /// TODO: This function is only used for bridging existing & legacy metric
    /// tags. It should be removed once Coprocessor starts using new static
    /// metrics.
    pub fn get_str(&self) -> &'static str {
        match *self {
            ErrorHeaderKind::NotLeader => "not_leader",
            ErrorHeaderKind::RegionNotFound => "region_not_found",
            ErrorHeaderKind::KeyNotInRegion => "key_not_in_region",
            ErrorHeaderKind::EpochNotMatch => "epoch_not_match",
            ErrorHeaderKind::ServerIsBusy => "server_is_busy",
            ErrorHeaderKind::StaleCommand => "stale_command",
            ErrorHeaderKind::StoreNotMatch => "store_not_match",
            ErrorHeaderKind::RaftEntryTooLarge => "raft_entry_too_large",
            ErrorHeaderKind::ReadIndexNotReady => "read_index_not_ready",
            ErrorHeaderKind::ProposalInMergeMode => "proposal_in_merge_mode",
            ErrorHeaderKind::DataNotReady => "data_not_ready",
            ErrorHeaderKind::RegionNotInitialized => "region_not_initialized",
            ErrorHeaderKind::DiskFull => "disk_full",
            ErrorHeaderKind::RecoveryInProgress => "recovery_in_progress",
            ErrorHeaderKind::FlashbackInProgress => "flashback_in_progress",
            ErrorHeaderKind::BucketsVersionNotMatch => "buckets_version_not_match",
            ErrorHeaderKind::Other => "other",
        }
    }
}

impl Display for ErrorHeaderKind {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.get_str())
    }
}

const SCHEDULER_IS_BUSY: &str = "scheduler is busy";
const GC_WORKER_IS_BUSY: &str = "gc worker is busy";

/// Get the `ErrorHeaderKind` enum that corresponds to the error in the protobuf
/// message. Returns `ErrorHeaderKind::Other` if no match found.
pub fn get_error_kind_from_header(header: &errorpb::Error) -> ErrorHeaderKind {
    if header.has_not_leader() {
        ErrorHeaderKind::NotLeader
    } else if header.has_region_not_found() {
        ErrorHeaderKind::RegionNotFound
    } else if header.has_key_not_in_region() {
        ErrorHeaderKind::KeyNotInRegion
    } else if header.has_epoch_not_match() {
        ErrorHeaderKind::EpochNotMatch
    } else if header.has_server_is_busy() {
        ErrorHeaderKind::ServerIsBusy
    } else if header.has_stale_command() {
        ErrorHeaderKind::StaleCommand
    } else if header.has_store_not_match() {
        ErrorHeaderKind::StoreNotMatch
    } else if header.has_raft_entry_too_large() {
        ErrorHeaderKind::RaftEntryTooLarge
    } else if header.has_read_index_not_ready() {
        ErrorHeaderKind::ReadIndexNotReady
    } else if header.has_proposal_in_merging_mode() {
        ErrorHeaderKind::ProposalInMergeMode
    } else if header.has_data_is_not_ready() {
        ErrorHeaderKind::DataNotReady
    } else if header.has_region_not_initialized() {
        ErrorHeaderKind::RegionNotInitialized
    } else if header.has_disk_full() {
        ErrorHeaderKind::DiskFull
    } else if header.has_recovery_in_progress() {
        ErrorHeaderKind::RecoveryInProgress
    } else if header.has_flashback_in_progress() {
        ErrorHeaderKind::FlashbackInProgress
    } else if header.has_bucket_version_not_match() {
        ErrorHeaderKind::BucketsVersionNotMatch
    } else {
        ErrorHeaderKind::Other
    }
}

/// Get the metric tag of the error in the protobuf message.
/// Returns "other" if no match found.
pub fn get_tag_from_header(header: &errorpb::Error) -> &'static str {
    get_error_kind_from_header(header).get_str()
}

pub fn extract_region_error_from_error(e: &Error) -> Option<errorpb::Error> {
    match e {
        // TODO: use `Error::cause` instead.
        Error(deref!(ErrorInner::Kv(KvError(deref!(KvErrorInner::Request(ref e))))))
        | Error(deref!(ErrorInner::Txn(TxnError(deref!(TxnErrorInner::Engine(KvError(
            deref!(KvErrorInner::Request(ref e)),
        )))))))
        | Error(deref!(ErrorInner::Txn(TxnError(deref!(TxnErrorInner::Mvcc(MvccError(
            deref!(MvccErrorInner::Kv(KvError(deref!(KvErrorInner::Request(ref e))))),
        ))))))) => Some(e.to_owned()),
        Error(deref!(ErrorInner::Txn(TxnError(deref!(TxnErrorInner::MaxTimestampNotSynced {
            ..
        }))))) => {
            let mut err = errorpb::Error::default();
            err.set_max_timestamp_not_synced(Default::default());
            Some(err)
        }
        Error(deref!(ErrorInner::Txn(
            e @ TxnError(deref!(TxnErrorInner::RawKvMaxTimestampNotSynced { .. })),
        ))) => {
            let mut err = errorpb::Error::default();
            err.set_max_timestamp_not_synced(Default::default());
            err.set_message(format!("{}", e));
            Some(err)
        }
        Error(deref!(ErrorInner::Txn(TxnError(deref!(TxnErrorInner::FlashbackNotPrepared(
            region_id,
        )))))) => {
            let mut err = errorpb::Error::default();
            let mut flashback_not_prepared_err = errorpb::FlashbackNotPrepared::default();
            flashback_not_prepared_err.set_region_id(*region_id);
            err.set_flashback_not_prepared(flashback_not_prepared_err);
            Some(err)
        }
        Error(deref!(ErrorInner::Txn(TxnError(deref!(TxnErrorInner::InvalidMaxTsUpdate(
            invalid_max_ts_update,
        )))))) => {
            let mut err = errorpb::Error::default();
            err.set_message(invalid_max_ts_update.to_string());
            Some(err)
        }
        Error(deref!(ErrorInner::Txn(TxnError(deref!(TxnErrorInner::Mvcc(MvccError(
            deref!(MvccErrorInner::InvalidMaxTsUpdate(invalid_max_ts_update)),
        ))))))) => {
            let mut err = errorpb::Error::default();
            err.set_message(invalid_max_ts_update.to_string());
            Some(err)
        }
        Error(deref!(ErrorInner::SchedTooBusy)) => {
            let mut err = errorpb::Error::default();
            let mut server_is_busy_err = errorpb::ServerIsBusy::default();
            server_is_busy_err.set_reason(SCHEDULER_IS_BUSY.to_owned());
            err.set_server_is_busy(server_is_busy_err);
            Some(err)
        }
        Error(deref!(ErrorInner::GcWorkerTooBusy)) => {
            let mut err = errorpb::Error::default();
            let mut server_is_busy_err = errorpb::ServerIsBusy::default();
            server_is_busy_err.set_reason(GC_WORKER_IS_BUSY.to_owned());
            err.set_server_is_busy(server_is_busy_err);
            Some(err)
        }
        Error(deref!(ErrorInner::Closed)) => {
            // TiKV is closing, return an RegionError to tell the client that this region is
            // unavailable temporarily, the client should retry the request in other TiKVs.
            let mut err = errorpb::Error::default();
            err.set_message("TiKV is Closing".to_string());
            Some(err)
        }
        Error(deref!(ErrorInner::DeadlineExceeded)) => {
            let mut err = errorpb::Error::default();
            err.set_message(e.to_string());
            set_deadline_exceeded_busy_error(&mut err);
            Some(err)
        }
        _ => None,
    }
}

pub fn extract_region_error<T>(res: &Result<T>) -> Option<errorpb::Error> {
    match res {
        Ok(_) => None,
        Err(e) => extract_region_error_from_error(e),
    }
}

pub fn extract_committed(err: &Error) -> Option<TimeStamp> {
    match *err {
        Error(deref!(ErrorInner::Txn(TxnError(deref!(TxnErrorInner::Mvcc(MvccError(
            deref!(MvccErrorInner::Committed { commit_ts, .. }),
        ))))))) => Some(commit_ts),
        _ => None,
    }
}

pub fn extract_key_error(err: &Error) -> kvrpcpb::KeyError {
    let mut key_error = kvrpcpb::KeyError::default();
    match err {
        Error(deref!(ErrorInner::Txn(TxnError(deref!(TxnErrorInner::Mvcc(MvccError(
            deref!(MvccErrorInner::KeyIsLocked(info)),
        )))))))
        | Error(deref!(ErrorInner::Txn(TxnError(deref!(TxnErrorInner::Engine(KvError(
            deref!(KvErrorInner::KeyIsLocked(info)),
        )))))))
        | Error(deref!(ErrorInner::Kv(KvError(deref!(KvErrorInner::KeyIsLocked(info)))))) => {
            key_error.set_locked(info.clone());
        }
        // failed in prewrite or pessimistic lock
        Error(deref!(ErrorInner::Txn(TxnError(deref!(TxnErrorInner::Mvcc(MvccError(
            deref!(MvccErrorInner::WriteConflict {
                start_ts,
                conflict_start_ts,
                conflict_commit_ts,
                key,
                primary,
                reason,
            }),
        ))))))) => {
            let mut write_conflict = kvrpcpb::WriteConflict::default();
            write_conflict.set_start_ts(start_ts.into_inner());
            write_conflict.set_conflict_ts(conflict_start_ts.into_inner());
            write_conflict.set_conflict_commit_ts(conflict_commit_ts.into_inner());
            write_conflict.set_key(key.to_owned());
            write_conflict.set_primary(primary.to_owned());
            write_conflict.set_reason(reason.to_owned());
            key_error.set_conflict(write_conflict);
            // for compatibility with older versions.
            key_error.set_retryable(format!("{:?}", err));
        }
        Error(deref!(ErrorInner::Txn(TxnError(deref!(TxnErrorInner::Mvcc(MvccError(
            deref!(MvccErrorInner::AlreadyExist { key, .. }),
        ))))))) => {
            let mut exist = kvrpcpb::AlreadyExist::default();
            exist.set_key(key.clone());
            key_error.set_already_exist(exist);
        }
        // failed in commit
        Error(deref!(ErrorInner::Txn(TxnError(deref!(TxnErrorInner::Mvcc(MvccError(
            deref!(MvccErrorInner::TxnLockNotFound { .. }),
        ))))))) => {
            warn!("txn conflicts"; "err" => ?err);
            key_error.set_retryable(format!("{:?}", err));
        }
        Error(deref!(ErrorInner::Txn(TxnError(deref!(TxnErrorInner::Mvcc(MvccError(
            deref!(MvccErrorInner::TxnNotFound { start_ts, key }),
        ))))))) => {
            let mut txn_not_found = kvrpcpb::TxnNotFound::default();
            txn_not_found.set_start_ts(start_ts.into_inner());
            txn_not_found.set_primary_key(key.to_owned());
            key_error.set_txn_not_found(txn_not_found);
        }
        Error(deref!(ErrorInner::Txn(TxnError(deref!(TxnErrorInner::Mvcc(MvccError(
            deref!(MvccErrorInner::Deadlock {
                lock_ts,
                lock_key,
                deadlock_key_hash,
                wait_chain,
                ..
            }),
        ))))))) => {
            warn!("txn deadlocks"; "err" => ?err);
            let mut deadlock = kvrpcpb::Deadlock::default();
            deadlock.set_lock_ts(lock_ts.into_inner());
            deadlock.set_lock_key(lock_key.to_owned());
            deadlock.set_deadlock_key_hash(*deadlock_key_hash);
            deadlock.set_wait_chain(wait_chain.clone().into());
            key_error.set_deadlock(deadlock);
        }
        Error(deref!(ErrorInner::Txn(TxnError(deref!(TxnErrorInner::Mvcc(MvccError(
            deref!(MvccErrorInner::CommitTsExpired {
                start_ts,
                commit_ts,
                key,
                min_commit_ts,
            }),
        ))))))) => {
            let mut commit_ts_expired = kvrpcpb::CommitTsExpired::default();
            commit_ts_expired.set_start_ts(start_ts.into_inner());
            commit_ts_expired.set_attempted_commit_ts(commit_ts.into_inner());
            commit_ts_expired.set_key(key.to_owned());
            commit_ts_expired.set_min_commit_ts(min_commit_ts.into_inner());
            key_error.set_commit_ts_expired(commit_ts_expired);
        }
        Error(deref!(ErrorInner::Txn(TxnError(deref!(TxnErrorInner::Mvcc(MvccError(
            deref!(MvccErrorInner::CommitTsTooLarge { min_commit_ts, .. }),
        ))))))) => {
            let mut commit_ts_too_large = kvrpcpb::CommitTsTooLarge::default();
            commit_ts_too_large.set_commit_ts(min_commit_ts.into_inner());
            key_error.set_commit_ts_too_large(commit_ts_too_large);
        }
        Error(deref!(ErrorInner::Txn(TxnError(deref!(TxnErrorInner::Mvcc(MvccError(
            deref!(MvccErrorInner::AssertionFailed {
                start_ts,
                key,
                assertion,
                existing_start_ts,
                existing_commit_ts,
            }),
        ))))))) => {
            let mut assertion_failed = kvrpcpb::AssertionFailed::default();
            assertion_failed.set_start_ts(start_ts.into_inner());
            assertion_failed.set_key(key.to_owned());
            assertion_failed.set_assertion(*assertion);
            assertion_failed.set_existing_start_ts(existing_start_ts.into_inner());
            assertion_failed.set_existing_commit_ts(existing_commit_ts.into_inner());
            key_error.set_assertion_failed(assertion_failed);
        }
        Error(deref!(ErrorInner::Txn(TxnError(deref!(TxnErrorInner::Mvcc(MvccError(
            deref!(MvccErrorInner::PrimaryMismatch(lock_info)),
        ))))))) => {
            let mut primary_mismatch = kvrpcpb::PrimaryMismatch::default();
            primary_mismatch.set_lock_info(lock_info.clone());
            key_error.set_primary_mismatch(primary_mismatch);
        }
        _ => {
            warn!("txn aborts"; "err" => ?err);
            key_error.set_abort(format!("{:?}", err));
        }
    }
    key_error
}

pub fn extract_kv_pairs(res: Result<Vec<Result<KvPair>>>) -> Vec<kvrpcpb::KvPair> {
    match res {
        Ok(res) => map_kv_pairs(res),
        Err(e) => {
            let mut pair = kvrpcpb::KvPair::default();
            pair.set_error(extract_key_error(&e));
            vec![pair]
        }
    }
}

pub fn map_kv_pairs(r: Vec<Result<KvPair>>) -> Vec<kvrpcpb::KvPair> {
    r.into_iter()
        .map(|r| r.map(|(k, v)| (k, ValueEntry::from_value(v))))
        .map(entry_result_to_kv_pair)
        .collect()
}

pub fn map_kv_pair_entries(r: Vec<Result<KvPairEntry>>) -> Vec<kvrpcpb::KvPair> {
    r.into_iter().map(entry_result_to_kv_pair).collect()
}

fn entry_result_to_kv_pair(result: Result<KvPairEntry>) -> kvrpcpb::KvPair {
    match result {
        Ok((key, value)) => {
            let mut pair = kvrpcpb::KvPair::default();
            pair.set_key(key);
            pair.set_value(value.value);
            if let Some(commit_ts) = value.commit_ts {
                pair.set_commit_ts(commit_ts.into_inner());
            }
            pair
        }
        Err(e) => {
            let mut pair = kvrpcpb::KvPair::default();
            pair.set_error(extract_key_error(&e));
            pair
        }
    }
}

pub fn extract_key_errors(res: Result<Vec<Result<()>>>) -> Vec<kvrpcpb::KeyError> {
    match res {
        Ok(res) => res
            .into_iter()
            .filter_map(|x| match x {
                Err(e) => Some(extract_key_error(&e)),
                Ok(_) => None,
            })
            .collect(),
        Err(e) => vec![extract_key_error(&e)],
    }
}

/// The shared version of [`Error`]. In some cases, it's necessary to pass a
/// single error to more than one requests, since the inner error doesn't
/// support cloning.
#[derive(Debug, Clone)]
pub struct SharedError(pub Arc<Error>);

impl SharedError {
    pub fn inner(&self) -> &ErrorInner {
        &self.0.0
    }
}

impl From<ErrorInner> for SharedError {
    fn from(e: ErrorInner) -> Self {
        Self(Arc::new(Error::from(e)))
    }
}

impl From<Error> for SharedError {
    fn from(e: Error) -> Self {
        Self(Arc::new(e))
    }
}

/// Tries to convert the shared error to owned one. It can success only when
/// it's the only reference to the error.
impl TryFrom<SharedError> for Error {
    type Error = ();

    fn try_from(e: SharedError) -> std::result::Result<Self, Self::Error> {
        Arc::try_unwrap(e.0).map_err(|_| ())
    }
}

#[cfg(test)]
mod test {
    use crate::ports::tikv::shims::kvproto::kvrpcpb::WriteConflictReason;

    use super::*;

    #[test]
    fn test_extract_key_error_write_conflict() {
        let start_ts = 110.into();
        let conflict_start_ts = 108.into();
        let conflict_commit_ts = 109.into();
        let key = b"key".to_vec();
        let primary = b"primary".to_vec();
        let case = Error::from(TxnError::from(MvccError::from(
            MvccErrorInner::WriteConflict {
                start_ts,
                conflict_start_ts,
                conflict_commit_ts,
                key: key.clone(),
                primary: primary.clone(),
                reason: WriteConflictReason::LazyUniquenessCheck,
            },
        )));
        let mut expect = kvrpcpb::KeyError::default();
        let mut write_conflict = kvrpcpb::WriteConflict::default();
        write_conflict.set_start_ts(start_ts.into_inner());
        write_conflict.set_conflict_ts(conflict_start_ts.into_inner());
        write_conflict.set_conflict_commit_ts(conflict_commit_ts.into_inner());
        write_conflict.set_key(key);
        write_conflict.set_primary(primary);
        write_conflict.set_reason(WriteConflictReason::LazyUniquenessCheck);
        expect.set_conflict(write_conflict);
        expect.set_retryable(format!("{:?}", case));

        let got = extract_key_error(&case);
        assert_eq!(got, expect);
    }
}

// [port, T9-derive] The `crate::ports::tikv::shims::thiserror::Error` derives of this file, expanded by scripts/port_seed_tikv.py from the
// dropped `#[error(..)]`, `#[from]` and `#[source]` attributes: the same messages, sources and conversions.

#[allow(unused_variables)]
impl std::fmt::Display for ErrorInner {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ErrorInner::Kv(_0) => write!(f, "{_0}"),
            ErrorInner::Txn(_0) => write!(f, "{_0}"),
            ErrorInner::Engine(_0) => write!(f, "{_0}"),
            ErrorInner::Closed => write!(f, "storage is closed."),
            ErrorInner::Other(_0) => write!(f, "{_0}"),
            ErrorInner::Io(_0) => write!(f, "{_0}"),
            ErrorInner::SchedTooBusy => write!(f, "scheduler is too busy"),
            ErrorInner::GcWorkerTooBusy => write!(f, "gc worker is too busy"),
            ErrorInner::KeyTooLarge { size, limit } => write!(f, "max key size exceeded, size: {}, limit: {}", size, limit),
            ErrorInner::InvalidCf(_0) => write!(f, "invalid cf name: {_0}"),
            ErrorInner::CfDeprecated(_0) => write!(f, "cf is deprecated in API V2, cf name: {_0}"),
            ErrorInner::TtlNotEnabled => write!(f, "ttl is not enabled, but get put request with ttl"),
            ErrorInner::DeadlineExceeded => write!(f, "Deadline is exceeded"),
            ErrorInner::TtlLenNotEqualsToPairs => write!(f, "The length of ttls does not equal to the length of pairs"),
            ErrorInner::ApiVersionNotMatched { cmd, storage_api_version, req_api_version } => write!(f, "Api version in request does not match with TiKV storage, cmd: {:?}, storage: {:?}, request: {:?}", cmd, storage_api_version, req_api_version),
            ErrorInner::InvalidKeyMode { cmd, storage_api_version, key } => write!(f, "Key mode mismatched with the request mode, cmd: {:?}, storage: {:?}, key: {}", cmd, storage_api_version, key),
            ErrorInner::InvalidKeyRangeMode { cmd, storage_api_version, range } => write!(f, "Key mode mismatched with the request mode, cmd: {:?}, storage: {:?}, range: {:?}", cmd, storage_api_version, range),
        }
    }
}
impl std::error::Error for ErrorInner {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            ErrorInner::Kv(source) => Some(source),
            ErrorInner::Txn(source) => Some(source),
            ErrorInner::Engine(source) => Some(source),
            ErrorInner::Other(source) => Some(&*source.0),
            ErrorInner::Io(source) => Some(source),
            _ => None,
        }
    }
}
impl From<kv::Error> for ErrorInner {
    fn from(source: kv::Error) -> Self { ErrorInner::Kv(source) }
}
impl From<txn::Error> for ErrorInner {
    fn from(source: txn::Error) -> Self { ErrorInner::Txn(source) }
}
impl From<crate::ports::tikv::shims::engine_traits::Error> for ErrorInner {
    fn from(source: crate::ports::tikv::shims::engine_traits::Error) -> Self { ErrorInner::Engine(source) }
}
impl From<Box<dyn StdError + Send + Sync>> for ErrorInner {
    fn from(source: Box<dyn StdError + Send + Sync>) -> Self { ErrorInner::Other(crate::ports::tikv::surface::host_types::DynError(source)) }
}
impl From<IoError> for ErrorInner {
    fn from(source: IoError) -> Self { ErrorInner::Io(source) }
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

impl std::fmt::Display for SharedError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { std::fmt::Display::fmt(&self.0, f) }
}
impl std::error::Error for SharedError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> { std::error::Error::source(&self.0) }
}
