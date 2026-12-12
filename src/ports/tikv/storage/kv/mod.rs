//! TiKV `src/storage/kv` (`components/tikv_kv/src/lib.rs`), the subset the ported code reads through
//! (T9-subset, docs/ghost-log/tikv/port-audit.md): `Modify`, `WriteData`, `Snapshot`, `SnapshotExt`,
//! `Iterator`, `ScanMode`, the error type, `SEEK_BOUND`; the items are the pinned source's, item by item,
//! without the engine trait, the callbacks and the TLS engine (async; the scheduler's side, the host of
//! roadmap §3.6). `cursor.rs` is the pinned `cursor.rs` verbatim (seeded); `stats.rs` is the statistics
//! reduced to their counters. `Snapshot` is the host trait of roadmap §3.6 (b).
pub mod cursor;
pub mod stats;

use std::{error, fmt, sync::Arc};

use crate::ports::tikv::shims::error_code::{self, ErrorCode, ErrorCodeExt};
use crate::ports::tikv::shims::engine_traits::{CfName, IterOptions, MetricsExt, ReadOptions, CF_DEFAULT, CF_LOCK, CF_WRITE};
use crate::ports::tikv::shims::kvproto::{errorpb, import_sstpb::SstMeta, kvrpcpb::{self, DiskFullOpt, ExtraOp as TxnExtraOp}};
use crate::ports::tikv::shims::tikv_util::deadline::Deadline;
use crate::ports::tikv::shims::raftstore::store::TxnExt;
use crate::ports::tikv::shims::tikv_util::memory::HeapSize;
use crate::ports::tikv::txn_types::{Key, PessimisticLock, TxnExtra, Value};
use vstd::prelude::*;
use crate::ports::tikv::surface::views::{MvccView, cf_of, opt_bytes_eq};

pub use cursor::{Cursor, CursorBuilder};
pub use stats::{CfStatistics, FlowStatistics, Statistics};

pub type ErrorHeader = errorpb::Error;

verus! { // [T-slice] the storage interface the verified decision core reads and writes through

pub const SEEK_BOUND: u64 = 8;

pub type Result<T> = std::result::Result<T, Error>;

/// [T-slice] The bytes a column-family name is charged in a batch entry's size (`Modify::size`).
pub open spec fn cf_size(cf: CfName) -> int {
    if cf@ == CF_DEFAULT@ { 0 } else { cf@.len() as int }
}

/// [T-slice] The size a batch entry is charged (`Modify::size`), as the specification counts it.
pub open spec fn modify_size(m: Modify) -> int {
    match m {
        Modify::Delete(cf, k) => cf_size(cf) + k.0@.len(),
        Modify::Put(cf, k, v) => cf_size(cf) + k.0@.len() + v@.len(),
        Modify::PessimisticLock(k, _) => cf_size(CF_LOCK) + k.0@.len(),
        _ => 0,
    }
}

#[derive(Debug, Clone)]
#[verifier::allow(autoderive_clone_without_spec)]
pub enum Modify {
    Delete(CfName, Key),
    Put(CfName, Key, Value),
    PessimisticLock(Key, PessimisticLock),
    // cf_name, start_key, end_key, notify_only
    DeleteRange(CfName, Key, Key, bool),
    Ingest(Box<SstMeta>),
}

#[verifier::external] // [T-slice] memory accounting (`HeapSize`), not read by the decision core
impl HeapSize for Modify {
    fn approximate_heap_size(&self) -> usize {
        match self {
            Modify::Delete(_, k) => k.approximate_heap_size(),
            Modify::Put(_, k, v) => k.approximate_heap_size() + v.approximate_heap_size(),
            Modify::PessimisticLock(k, _) => k.approximate_heap_size(),
            Modify::DeleteRange(_, k1, k2, _) => k1.approximate_heap_size() + k2.approximate_heap_size(),
            Modify::Ingest(_) => 0,
        }
    }
}

impl Modify {
    #[verifier::external_body] // [T-slice] a byte count over column-family names (`str::len`); the count is `modify_size`
    pub fn size(&self) -> (r: usize)
        requires self is Delete || self is Put || self is PessimisticLock,
        ensures r == modify_size(*self),
    {
        let cf = match self {
            Modify::Delete(cf, _) => cf,
            Modify::Put(cf, ..) => cf,
            Modify::PessimisticLock(..) => &CF_LOCK,
            Modify::DeleteRange(..) | Modify::Ingest(_) => unreachable!(),
        };
        let cf_size = if *cf == CF_DEFAULT { 0 } else { cf.len() };
        match self {
            Modify::Delete(_, k) => cf_size + k.as_encoded().len(),
            Modify::Put(_, k, v) => cf_size + k.as_encoded().len() + v.len(),
            Modify::PessimisticLock(k, _) => cf_size + k.as_encoded().len(),
            Modify::DeleteRange(..) | Modify::Ingest(_) => unreachable!(),
        }
    }
    pub fn key(&self) -> (r: &Key)
        requires !(self is Ingest),
        ensures *r == self.spec_key(),
    {
        match self {
            Modify::Delete(_, ref k) => k,
            Modify::Put(_, ref k, _) => k,
            Modify::PessimisticLock(ref k, _) => k,
            Modify::DeleteRange(_, ref k, ..) => k,
            Modify::Ingest(_) => unreachable!(),
        }
    }
    pub open spec fn spec_key(&self) -> Key {
        match self {
            Modify::Delete(_, k) => *k,
            Modify::Put(_, k, _) => *k,
            Modify::PessimisticLock(k, _) => *k,
            Modify::DeleteRange(_, k, ..) => *k,
            Modify::Ingest(_) => arbitrary(),
        }
    }
}

#[derive(Default, Debug, Clone)]
#[verifier::allow(autoderive_clone_without_spec)]
#[verifier::external_derive(Default)] // [T4c-H3f] the derive stays outside verification; its contract is in surface/host_types.rs
pub struct WriteData {
    pub modifies: Vec<Modify>,
    pub extra: TxnExtra,
    pub deadline: Option<Deadline>,
    pub disk_full_opt: DiskFullOpt,
    pub avoid_batch: bool,
}

impl WriteData {
    pub fn new(modifies: Vec<Modify>, extra: TxnExtra) -> (r: Self)
        ensures r.modifies == modifies, r.extra == extra, r.deadline is None, r.disk_full_opt == DiskFullOpt::NotAllowedOnFull, !r.avoid_batch
    {
        Self {
            modifies,
            extra,
            deadline: None,
            disk_full_opt: DiskFullOpt::NotAllowedOnFull,
            avoid_batch: false,
        }
    }

    #[verifier::external_body] // [T-slice] `TxnExtra::default()` (a derived `Default` over a `HashMap`; unspecified by vstd)
    pub fn from_modifies(modifies: Vec<Modify>) -> (r: Self)
        ensures r.modifies == modifies, r.extra.old_values@.len() == 0, !r.extra.one_pc, !r.extra.allowed_in_flashback,
            r.deadline is None, r.disk_full_opt == DiskFullOpt::NotAllowedOnFull, !r.avoid_batch
    {
        Self::new(modifies, TxnExtra::default())
    }

    #[verifier::external] // [T-slice] a byte total, not read by the decision core
    pub fn size(&self) -> usize {
        let mut total = 0;
        for m in &self.modifies {
            total += m.size();
        }
        total
    }

    pub fn set_allowed_on_disk_almost_full(&mut self)
        ensures *self == (WriteData { disk_full_opt: DiskFullOpt::AllowedOnAlmostFull, ..*old(self) })
    {
        self.disk_full_opt = DiskFullOpt::AllowedOnAlmostFull
    }

    pub fn set_disk_full_opt(&mut self, level: DiskFullOpt)
        ensures *self == (WriteData { disk_full_opt: level, ..*old(self) })
    {
        self.disk_full_opt = level
    }

    /// Underlying engine may batch up several requests to increase throughput.
    ///
    /// If external correctness depends on isolation of requests, you may need
    /// to set this flag to true.
    pub fn set_avoid_batch(&mut self, avoid_batch: bool)
        ensures *self == (WriteData { avoid_batch, ..*old(self) })
    {
        self.avoid_batch = avoid_batch
    }
}

/// The read side of the store: what the engine gives a command to read from, taken at one effect
/// boundary (roadmap §3.3). The host trait of §3.6 (b). [T-slice] Its contract: a snapshot denotes a fixed
/// `MvccView` (the applied state at the effect boundary it was taken at), and every point read returns what
/// the view holds; iterators are specified through `Cursor` (`cursor.rs`).
pub trait Snapshot: Sync + Send + Clone {
    type Iter: Iterator;
    type Ext<'a>: SnapshotExt where Self: 'a;

    /// The state this snapshot reads: the three column families at one effect boundary. [PL-8] Its lock column is the
    /// effective one: the peer's in-memory pessimistic-lock table over CF_LOCK, as `load_lock` reads it.
    spec fn mvcc_view(&self) -> MvccView;

    /// [PL-8] The keys whose lock the peer's in-memory table holds (reached through the snapshot's `txn_ext`): a direct
    /// CF_LOCK read misses them (`raw_cf`; the table holds a key only where CF_LOCK has no lock, host-contract.md §1).
    spec fn mem_keys(&self) -> Set<Seq<u8>>;

    fn get(&self, key: &Key) -> (r: Result<Option<Value>>)
        ensures r is Ok ==> opt_bytes_eq(r.unwrap(), self.mvcc_view().default.get(key.0@));
    fn get_cf(&self, cf: CfName, key: &Key) -> (r: Result<Option<Value>>)
        ensures r is Ok ==> opt_bytes_eq(r.unwrap(), crate::ports::tikv::surface::views::raw_cf(self.mvcc_view(), self.mem_keys(), cf).get(key.0@));
    fn get_cf_opt(&self, opts: ReadOptions, cf: CfName, key: &Key) -> (r: Result<Option<Value>>)
        ensures r is Ok ==> opt_bytes_eq(r.unwrap(), crate::ports::tikv::surface::views::raw_cf(self.mvcc_view(), self.mem_keys(), cf).get(key.0@));
    fn iter(&self, cf: CfName, iter_opt: IterOptions) -> Result<Self::Iter>;
    #[inline]
    fn lower_bound(&self) -> Option<&[u8]> { None }
    #[inline]
    fn upper_bound(&self) -> Option<&[u8]> { None }
    fn ext(&self) -> Self::Ext<'_>;
}

pub trait SnapshotExt {
    fn get_data_version(&self) -> Option<u64> { None }
    fn is_max_ts_synced(&self) -> bool { true }
    fn get_term(&self) -> Option<u64> { None } // [T-slice, T9-subset] `Option<NonZeroU64>` upstream: the verifier has no view of `NonZero`; not read by the slice
    fn get_region_id(&self) -> Option<u64> { None }
    fn get_txn_extra_op(&self) -> TxnExtraOp { TxnExtraOp::Noop }
    fn get_txn_ext(&self) -> Option<&Arc<TxnExt>> { None }
    fn in_memory_engine_hit(&self) -> bool { false }
}

pub struct DummySnapshotExt;
impl SnapshotExt for DummySnapshotExt {}

pub trait Iterator: Send + MetricsExt {
    fn next(&mut self) -> Result<bool>;
    fn prev(&mut self) -> Result<bool>;
    fn seek(&mut self, key: &Key) -> Result<bool>;
    fn seek_for_prev(&mut self, key: &Key) -> Result<bool>;
    fn seek_to_first(&mut self) -> Result<bool>;
    fn seek_to_last(&mut self) -> Result<bool>;
    fn valid(&self) -> Result<bool>;
    fn validate_key(&self, _key: &Key) -> Result<()> { Ok(()) } // [T-slice, T9-syntax] the parameter named (the verus! macro needs it)
    fn key(&self) -> &[u8];
    fn value(&self) -> &[u8];
}

#[derive(Debug, PartialEq, Eq, Clone, Copy, Structural)]
pub enum ScanMode {
    Forward,
    Backward,
    Mixed,
}

} // verus!

#[derive(Debug)]
pub enum ErrorInner {
    Request(ErrorHeader),
    Timeout(std::time::Duration),
    EmptyRequest,
    KeyIsLocked(kvrpcpb::LockInfo),
    Undetermined(String),
    Other(Box<dyn error::Error + Send + Sync>),
}

impl From<ErrorHeader> for ErrorInner {
    fn from(err: ErrorHeader) -> Self { Self::Request(err) }
}

impl ErrorInner {
    pub fn maybe_clone(&self) -> Option<ErrorInner> {
        match *self {
            ErrorInner::Request(ref e) => Some(ErrorInner::Request(e.clone())),
            ErrorInner::Timeout(d) => Some(ErrorInner::Timeout(d)),
            ErrorInner::EmptyRequest => Some(ErrorInner::EmptyRequest),
            ErrorInner::KeyIsLocked(ref info) => Some(ErrorInner::KeyIsLocked(info.clone())),
            ErrorInner::Undetermined(ref msg) => Some(ErrorInner::Undetermined(msg.clone())),
            ErrorInner::Other(_) => None,
        }
    }
}

impl fmt::Display for ErrorInner {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ErrorInner::Request(e) => write!(f, "{:?}", e),
            ErrorInner::Timeout(d) => write!(f, "timeout after {:?}", d),
            ErrorInner::EmptyRequest => write!(f, "an empty request"),
            ErrorInner::KeyIsLocked(info) => write!(f, "key is locked (backoff or cleanup) {:?}", info),
            ErrorInner::Undetermined(s) => write!(f, "undetermined write result {:?}", s),
            ErrorInner::Other(e) => write!(f, "unknown error {:?}", e),
        }
    }
}
impl error::Error for ErrorInner {}

#[derive(Debug)]
pub struct Error(pub Box<ErrorInner>);

impl Error {
    pub fn maybe_clone(&self) -> Option<Error> { self.0.maybe_clone().map(Error::from) }
}

impl From<ErrorInner> for Error {
    #[inline]
    fn from(e: ErrorInner) -> Self { Error(Box::new(e)) }
}

impl<T: Into<ErrorInner>> From<T> for Error {
    #[inline]
    default fn from(err: T) -> Self { let err = err.into(); err.into() }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { fmt::Display::fmt(&*self.0, f) }
}
impl error::Error for Error {}

impl ErrorCodeExt for Error {
    fn error_code(&self) -> ErrorCode {
        match self.0.as_ref() {
            ErrorInner::Request(e) => e.error_code(),
            ErrorInner::KeyIsLocked(_) => error_code::storage::KEY_IS_LOCKED,
            ErrorInner::Timeout(_) => error_code::storage::TIMEOUT,
            ErrorInner::EmptyRequest => error_code::storage::EMPTY_REQUEST,
            ErrorInner::Undetermined(_) => error_code::storage::UNDETERMINED,
            ErrorInner::Other(_) => error_code::storage::UNKNOWN,
        }
    }
}

// [T2-3, T9-vis] the scheduler's `kv::Engine` is the store contract of the proof surface (`surface/store.rs`: the
// model of raftstore's engine); `with_tls_engine` is upstream's thread-local engine access, the harness sets it
pub use crate::ports::tikv::surface::store::Engine;
thread_local! { static TLS_ENGINE: std::cell::Cell<*mut ()> = const { std::cell::Cell::new(std::ptr::null_mut()) }; }
/// Sets the thread-local engine (upstream: `set_tls_engine`, done by the scheduler worker pool's thread start).
pub fn set_tls_engine<E: Engine>(e: &mut E) { TLS_ENGINE.with(|c| c.set(e as *mut E as *mut ())); }
/// Runs `f` on the thread-local engine.
///
/// # Safety
/// The engine set by `set_tls_engine` must be of type `E` and outlive the call (as upstream).
pub unsafe fn with_tls_engine<E: Engine, F, R>(f: F) -> R where F: FnOnce(&mut E) -> R {
    TLS_ENGINE.with(|c| { let p = c.get() as *mut E; assert!(!p.is_null(), "no thread-local engine"); unsafe { f(&mut *p) } })
}
