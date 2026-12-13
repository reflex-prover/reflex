// The regression harness of the TiKV slice (roadmap §5, acceptance point 3): the verified drivers run on an
// in-memory engine (`mem_engine`: BTreeMaps behind the `Snapshot` / `Engine` contracts, a test double declared to
// the verifier and not verified) over fixed scenarios, and print a trace of what every step read and wrote.
// `run.sh` compares the trace with the recorded one (`expected.txt`). Compiled with `verus --compile --no-verify`.
#![feature(allocator_api)]
#![feature(min_specialization)]
#![allow(unused_imports, dead_code, unused_variables, unused_mut, non_snake_case, incomplete_features)]
#![verifier::deprecated_postcondition_mut_ref_style(true)]
use vstd::prelude::*;
mod ports; // -> ports/mod.rs -> src/ports/tikv
mod protocol; // -> protocol/mod.rs -> src/protocol/TiKV + the ghost-log library

/// The std specifications the port takes from the crate's other ports (src/ports/kad/shims/std_specs.rs, and since
/// the merge into `main` `cmp::max` from src/ports/openraft/shims/verus_glue.rs), here for the harness alone.
mod std_specs {
    use vstd::prelude::*;
    verus! {
    /// `cmp::max`: one of its arguments, the larger under a lawful order (the crate-wide specification's text).
    /// vstd states it itself from Verus 0.2026.12 on.
    #[cfg(not(vstd_hash_wf))]
    pub assume_specification<T: Ord>[ core::cmp::max::<T> ](a: T, b: T) -> (r: T)
        ensures
            r == a || r == b,
            <T as vstd::std_specs::cmp::OrdSpec>::obeys_cmp_spec() ==> (if <T as vstd::std_specs::cmp::OrdSpec>::cmp_spec(&a, &b) == core::cmp::Ordering::Greater { r == a } else { r == b });
    /// `x.to_owned()` on a `Clone` type: std's blanket `impl<T: Clone> ToOwned for T` is `x.clone()`.
    pub assume_specification<T: Clone>[ <T as ToOwned>::to_owned ](t: &T) -> (r: T)
        ensures call_ensures(T::clone, (t,), r);
    #[verifier::external_type_specification]
    #[verifier::external_body]
    pub struct ExIoError(std::io::Error);
    } // verus!
}

/// The in-memory engine: three column families as sorted maps; the history and the run as ghost state the test
/// double assumes (it is the host of the drivers, trusted by construction; the drivers' proofs are elsewhere).
mod mem_engine {
    use vstd::prelude::*;
    use std::collections::BTreeMap;
    use crate::ports::tikv::storage::kv::{Snapshot, SnapshotExt, DummySnapshotExt, Iterator as KvIterator, Result as KvResult, WriteData, Modify};
    use crate::ports::tikv::shims::engine_traits::{CfName, ReadOptions, IterOptions, MetricsExt, NoMetrics, CF_LOCK, CF_WRITE, CF_DEFAULT};
    use crate::ports::tikv::surface::views::{MvccView, HashSlice};
    use crate::ports::tikv::surface::store::{Engine, Receipt};
    use crate::ports::tikv::storage::txn::Toks;
    use vstd::resource::imap::GhostIMapAuth;
    use vstd::resource::Loc;
    use crate::ports::tikv::txn_types::{Key, Value, TimeStamp};
    use crate::protocol::TiKV::ghost_log::{TCfg, Entry};
    use crate::ports::tikv::shims::concurrency_manager::{Fence, KeyHandleGuard}; // [T3b-6]

    verus! {

    pub type Cf = BTreeMap<Vec<u8>, Vec<u8>>;

    /// The view of a column family.
    pub open spec fn cf_view(m: Cf) -> Map<Seq<u8>, Seq<u8>> {
        Map::new(
            m@.dom().map(|kv: Vec<u8>| kv@),
            |k: Seq<u8>| m@[choose|kv: Vec<u8>| kv@ == k && #[trigger] m@.dom().contains(kv)]@,
        )
    }

    #[derive(Clone)]
    pub struct MemSnap {
        pub lock: Cf,
        pub write: Cf,
        pub default: Cf,
        /// [PL-8] the peer's in-memory pessimistic-lock table at the snapshot: key -> the lock's record (also in `lock`,
        /// the effective column; a direct CF_LOCK read skips these keys)
        pub mem: Cf,
        pub mem_g: Ghost<Set<Seq<u8>>>,
    }

    /// [PL-8] the snapshot's extension: the peer's `txn_ext`, its table built from the snapshot's
    pub struct MemSnapExt { pub txn_ext: Option<std::sync::Arc<crate::ports::tikv::shims::raftstore::store::TxnExt>> }
    impl crate::ports::tikv::storage::kv::SnapshotExt for MemSnapExt {
        #[verifier::external_body]
        fn get_txn_ext(&self) -> Option<&std::sync::Arc<crate::ports::tikv::shims::raftstore::store::TxnExt>> { self.txn_ext.as_ref() }
    }

    /// A materialised column family walked by position (`pos == entries.len()` is invalid). [1PC-4c] With `prefix`
    /// (RocksDB prefix seek, `prefix_same_as_start`: what `CursorBuilder::prefix_seek` asks and the cursor's contract
    /// `cur_prefix` describes), a seek or a step that lands on another user key than the target's is a miss; the user
    /// key is the entry key without its 8-byte timestamp (CF_WRITE / CF_DEFAULT's prefix extractor).
    pub struct MemIter {
        pub entries: Vec<(Vec<u8>, Vec<u8>)>,
        pub pos: usize,
        pub prefix: bool,
    }

    fn user_part(k: &[u8]) -> &[u8] { if k.len() >= 8 { &k[..k.len() - 8] } else { k } }

    impl MemIter {
        // a prefix-seek iterator off the target's user key is invalid
        fn clamp(&mut self, target: &[u8]) -> bool {
            if self.pos < self.entries.len() && self.prefix && user_part(&self.entries[self.pos].0) != user_part(target) {
                self.pos = self.entries.len();
            }
            self.pos < self.entries.len()
        }
    }

    impl MetricsExt for MemIter {
        type Collector = NoMetrics;
        #[verifier::external_body]
        fn metrics_collector(&self) -> NoMetrics { NoMetrics }
    }

    impl KvIterator for MemIter {
        #[verifier::external_body]
        fn next(&mut self) -> KvResult<bool> {
            if self.pos < self.entries.len() {
                let from = self.entries[self.pos].0.clone();
                self.pos += 1;
                return Ok(self.clamp(&from));
            }
            Ok(false)
        }
        #[verifier::external_body]
        fn prev(&mut self) -> KvResult<bool> {
            if self.pos == 0 || self.pos > self.entries.len() { self.pos = self.entries.len(); return Ok(false); }
            let from = if self.pos < self.entries.len() { Some(self.entries[self.pos].0.clone()) } else { None };
            self.pos -= 1;
            match from { Some(f) => Ok(self.clamp(&f)), None => Ok(true) }
        }
        #[verifier::external_body]
        fn seek(&mut self, key: &Key) -> KvResult<bool> {
            self.pos = self.entries.partition_point(|(k, _)| k.as_slice() < key.0.as_slice());
            Ok(self.clamp(&key.0))
        }
        #[verifier::external_body]
        fn seek_for_prev(&mut self, key: &Key) -> KvResult<bool> {
            let p = self.entries.partition_point(|(k, _)| k.as_slice() <= key.0.as_slice());
            if p == 0 { self.pos = self.entries.len(); Ok(false) } else { self.pos = p - 1; Ok(self.clamp(&key.0)) }
        }
        #[verifier::external_body]
        fn seek_to_first(&mut self) -> KvResult<bool> { self.pos = 0; Ok(self.pos < self.entries.len()) }
        #[verifier::external_body]
        fn seek_to_last(&mut self) -> KvResult<bool> { if self.entries.is_empty() { self.pos = 0; Ok(false) } else { self.pos = self.entries.len() - 1; Ok(true) } }
        #[verifier::external_body]
        fn valid(&self) -> KvResult<bool> { Ok(self.pos < self.entries.len()) }
        #[verifier::external_body]
        fn key(&self) -> &[u8] { &self.entries[self.pos].0 }
        #[verifier::external_body]
        fn value(&self) -> &[u8] { &self.entries[self.pos].1 }
    }

    impl MemSnap {
        #[verifier::external_body]
        fn cf(&self, cf: CfName) -> &Cf {
            if cf == CF_LOCK { &self.lock } else if cf == CF_WRITE { &self.write } else { &self.default }
        }
        /// [PL-8] a direct read: CF_LOCK without the table's keys
        #[verifier::external_body]
        fn raw(&self, cf: CfName, k: &Vec<u8>) -> Option<Vec<u8>> {
            if cf == CF_LOCK && self.mem.contains_key(k) { None } else { self.cf(cf).get(k).cloned() }
        }
    }

    impl Snapshot for MemSnap {
        type Iter = MemIter;
        type Ext<'a> = MemSnapExt;

        open spec fn mvcc_view(&self) -> MvccView {
            MvccView { lock: cf_view(self.lock), write: cf_view(self.write), default: cf_view(self.default) }
        }
        /// [PL-8] the table's keys
        open spec fn mem_keys(&self) -> Set<Seq<u8>> { self.mem_g@ }

        #[verifier::external_body]
        fn get(&self, key: &Key) -> KvResult<Option<Value>> { Ok(self.default.get(&key.0).cloned()) }
        #[verifier::external_body]
        fn get_cf(&self, cf: CfName, key: &Key) -> KvResult<Option<Value>> { Ok(self.raw(cf, &key.0)) }
        #[verifier::external_body]
        fn get_cf_opt(&self, opts: ReadOptions, cf: CfName, key: &Key) -> KvResult<Option<Value>> { Ok(self.raw(cf, &key.0)) }
        #[verifier::external_body]
        fn iter(&self, cf: CfName, iter_opt: IterOptions) -> KvResult<MemIter> {
            let entries: Vec<(Vec<u8>, Vec<u8>)> = self.cf(cf).iter().filter(|(k, _)| !(cf == CF_LOCK && self.mem.contains_key(*k))).map(|(k, v)| (k.clone(), v.clone())).collect(); // [PL-8] a direct read
            let pos = entries.len();
            let prefix = iter_opt.prefix_same_as_start && iter_opt.seek_mode == crate::ports::tikv::shims::engine_traits::SeekMode::Prefix;
            Ok(MemIter { entries, pos, prefix })
        }
        #[verifier::external_body]
        fn ext(&self) -> MemSnapExt {
            use crate::ports::tikv::shims::raftstore::store::{TxnExt, PeerPessimisticLocks, RwLock};
            let mut locks = PeerPessimisticLocks::default();
            for (k, v) in self.mem.iter() {
                if let Ok(l) = crate::ports::tikv::txn_types::Lock::parse(v) {
                    locks.insert_entry(Key::from_encoded(k.clone()), crate::ports::tikv::txn_types::PessimisticLock {
                        primary: l.primary.clone().into_boxed_slice(), start_ts: l.ts, ttl: l.ttl, for_update_ts: l.for_update_ts,
                        min_commit_ts: l.min_commit_ts, last_change: l.last_change.clone(), is_locked_with_conflict: l.is_locked_with_conflict });
                }
            }
            MemSnapExt { txn_ext: Some(std::sync::Arc::new(TxnExt { pessimistic_locks: RwLock::new(locks) })) }
        }
    }

    /// The store: the applied state, and the run (history, environment log, schedule) as ghost state.
    pub struct MemEngine {
        pub lock: Cf,
        pub write: Cf,
        pub default: Cf,
        pub cfg: Ghost<TCfg>,
        pub log: Ghost<Seq<Entry>>,
        pub env: Ghost<Seq<Entry>>,
        pub others: Ghost<Seq<Seq<Entry>>>, // [MS-1] the other stores' logs
        pub sid: u64, // [MS-3] the store's index
        pub sched: Ghost<Seq<int>>,
        pub trace: Vec<String>,
        /// [T2] the authority of the token map (the test double holds it beside the applied state; a new one per epoch)
        pub auth: Tracked<GhostIMapAuth<u64, HashSlice>>,
        /// [PL-8] the peer's in-memory pessimistic-lock table (key -> record; the record also in `lock`, the effective
        /// column), whether it takes writes, and how many keys it holds at most
        pub mem: Cf,
        pub mem_on: bool,
        pub mem_cap: usize,
        /// [PL-7] the next proposals to refuse, in order: each refused once, after its `Proposed` event when the flag is set
        pub refuse: Vec<bool>,
    }

    impl MemEngine {
        #[verifier::external_body]
        pub fn new() -> Self { Self::new_store(0) }
        /// [MS-3] store `sid` of the cluster
        #[verifier::external_body]
        pub fn new_store(sid: u64) -> Self {
            MemEngine { lock: BTreeMap::new(), write: BTreeMap::new(), default: BTreeMap::new(),
                cfg: Ghost::assume_new(), log: Ghost::assume_new(), env: Ghost::assume_new(), others: Ghost::assume_new(), sid, sched: Ghost::assume_new(), trace: Vec::new(),
                auth: Tracked::assume_new(), refuse: Vec::new(), mem: BTreeMap::new(), mem_on: false, mem_cap: 0 }
        }
        #[verifier::external_body]
        pub fn snap(&self) -> MemSnap { MemSnap { lock: self.lock.clone(), write: self.write.clone(), default: self.default.clone(), mem: self.mem.clone(), mem_g: Ghost::assume_new() } }
        #[verifier::external_body]
        pub fn note(&mut self, s: String) { self.trace.push(s); }
        #[verifier::external_body]
        pub fn dump(&self) -> String {
            let mut out = String::new();
            for (name, cf) in [("lock", &self.lock), ("write", &self.write), ("default", &self.default)] {
                out.push_str(&format!("  {}: {} entries\n", name, cf.len()));
                for (k, v) in cf.iter() { out.push_str(&format!("    {} => {}\n", hex(k), hex(v))); }
            }
            out
        }
    }

    #[verifier::external_body]
    pub fn hex(b: &[u8]) -> String { b.iter().map(|x| format!("{:02x}", x)).collect::<Vec<_>>().join("") }

    impl Engine for MemEngine {
        type Snap = MemSnap;
        open spec fn cfg(&self) -> TCfg { self.cfg@ }
        open spec fn id(&self) -> int { self.sid as int }
        open spec fn log(&self) -> Seq<Entry> { self.log@ }
        open spec fn view(&self) -> MvccView { MvccView { lock: cf_view(self.lock), write: cf_view(self.write), default: cf_view(self.default) } }
        open spec fn env(&self) -> Seq<Entry> { self.env@ }
        open spec fn others(&self) -> Seq<Seq<Entry>> { self.others@ }
        open spec fn sched(&self) -> Seq<int> { self.sched@ }
        open spec fn toks_id(&self) -> Loc { self.auth@.id() }

        #[verifier::external_body]
        fn fresh_tokens(&mut self) -> Tracked<Toks> { self.note("fresh_tokens".to_string()); self.auth = Tracked::assume_new(); Tracked::assume_new() }
        #[verifier::external_body]
        fn agree(&self, toks: Tracked<&Toks>) {}
        /// [PL-8c] the table's keys (the double keeps no ghost of them: its contract is assumed)
        uninterp spec fn mem_seq(&self) -> Seq<Seq<u8>>;
        #[verifier::external_body]
        proof fn table_facts(&self) {}
        #[verifier::external_body]
        fn lose_mem_locks(&mut self, log2: Ghost<Seq<Entry>>, sched2: Ghost<Seq<int>>) {
            let lost: Vec<String> = self.mem.keys().map(|k| hex(k)).collect();
            for k in self.mem.keys() { self.lock.remove(k); }
            self.mem.clear();
            self.note(format!("in-memory table lost [{}]", lost.join(", ")));
            self.log = log2; self.sched = sched2;
        }
        #[verifier::external_body]
        fn try_write_in_memory(&mut self, batch: &WriteData, log2: Ghost<Seq<Entry>>, sched2: Ghost<Seq<int>>, toks: Tracked<&mut Toks>) -> bool {
            if !self.mem_on || batch.modifies.iter().any(|m| !matches!(m, Modify::PessimisticLock(..))) { return false; }
            let fresh = batch.modifies.iter().filter(|m| match m { Modify::PessimisticLock(k, _) => !self.mem.contains_key(&k.0), _ => false }).count();
            if self.mem.len() + fresh > self.mem_cap {
                self.note(format!("in-memory table full ({} + {} > {}): through Raft", self.mem.len(), fresh, self.mem_cap));
                return false;
            }
            let mut lines = Vec::new();
            for m in batch.modifies.iter() {
                if let Modify::PessimisticLock(k, lock) = m {
                    let v = lock.clone().into_lock().to_bytes();
                    lines.push(format!("table {}", hex(&k.0)));
                    self.mem.insert(k.0.clone(), v.clone());
                    self.lock.insert(k.0.clone(), v);
                }
            }
            self.note(format!("write in memory [{}]", lines.join("; ")));
            self.log = log2; self.sched = sched2;
            true
        }
        #[verifier::external_body]
        fn proposal_refused(&mut self) -> Option<(crate::ports::tikv::storage::kv::Error, bool)> {
            if self.refuse.is_empty() { return None; }
            let proposed = self.refuse.remove(0);
            self.note(format!("proposal refused (not leader){}", if proposed { " after its proposal" } else { "" }));
            let mut header = crate::ports::tikv::shims::kvproto::errorpb::Error::default();
            header.set_not_leader(crate::ports::tikv::shims::kvproto::errorpb::NotLeader { region_id: 1 });
            Some((crate::ports::tikv::storage::kv::Error::from(crate::ports::tikv::storage::kv::ErrorInner::Request(header)), proposed))
        }
        #[verifier::external_body]
        fn write_held(&mut self, batch: WriteData, log2: Ghost<Seq<Entry>>, sched2: Ghost<Seq<int>>, toks: Tracked<&mut Toks>) -> Ghost<Receipt> {
            let r = self.write(batch, log2, sched2);
            self.note("(held)".to_string());
            r
        }

        #[verifier::external_body]
        fn snapshot(&self) -> MemSnap { self.snap() }
        #[verifier::external_body]
        fn read_snapshot(&mut self, key: &Key, ts: TimeStamp, f: Tracked<Fence>) -> MemSnap {
            self.note(format!("read_snapshot key={} ts={} (fenced)", hex(&key.0), ts.0));
            self.log = Ghost::assume_new(); self.sched = Ghost::assume_new();
            self.snap()
        }
        // [T3b-6] the trusted double keeps no tokens: the engine's fence contract is assumed (the manager's argument)
        #[verifier::external_body]
        proof fn fenced(&self, g: &KeyHandleGuard) {}
        #[verifier::external_body]
        proof fn rb_fenced(&self, g: &KeyHandleGuard) {} // [T4d-4] the manager's fence over the protected rollbacks, assumed
        #[verifier::external_body]
        fn write(&mut self, batch: WriteData, log2: Ghost<Seq<Entry>>, sched2: Ghost<Seq<int>>) -> Ghost<Receipt> {
            let mut lines = Vec::new();
            for m in batch.modifies.into_iter() {
                match m {
                    // [PL-8] a write to CF_LOCK through Raft drops the key's table entry (the host contract; TiKV drops it for
                    // `Put` / `Delete` alone, findings.md T-5)
                    Modify::Put(cf, k, v) => { lines.push(format!("put {} {} => {}", cf, hex(&k.0), hex(&v))); if cf == CF_LOCK { self.mem.remove(&k.0); } self.cf_mut(cf).insert(k.0, v); },
                    Modify::Delete(cf, k) => { lines.push(format!("del {} {}", cf, hex(&k.0))); if cf == CF_LOCK { self.mem.remove(&k.0); } self.cf_mut(cf).remove(&k.0); },
                    // [T4b] the engine puts a pessimistic lock's record into CF_LOCK (`tikv_kv`: `lock.into_lock().to_bytes()`)
                    Modify::PessimisticLock(k, lock) => { let v = lock.into_lock().to_bytes(); lines.push(format!("put lock {} => {}", hex(&k.0), hex(&v))); self.mem.remove(&k.0); self.cf_mut(CF_LOCK).insert(k.0, v); },
                    _ => { lines.push("other".to_string()); },
                }
            }
            self.note(format!("write [{}]", lines.join("; ")));
            self.log = log2; self.sched = sched2;
            self.auth = Tracked::assume_new(); // [T2] a token-free write closes the tokens' epoch
            Ghost::assume_new()
        }
        #[verifier::external_body]
        fn complete(&mut self, log2: Ghost<Seq<Entry>>, sched2: Ghost<Seq<int>>) { self.note("complete".to_string()); self.log = log2; self.sched = sched2; }
        #[verifier::external_body]
        fn applied(&self, r: Ghost<Receipt>) {}
        #[verifier::external_body]
        fn precheck_write_with_ctx(&self, _ctx: &crate::ports::tikv::shims::kvproto::kvrpcpb::Context) -> KvResult<()> { Ok(()) }
        #[verifier::external_body]
        fn observe(&mut self, t: Ghost<int>) { self.note("observe".to_string()); self.log = Ghost::assume_new(); self.sched = Ghost::assume_new(); }
        #[verifier::external_body]
        fn begin(&mut self, t: Ghost<int>) { self.note("begin".to_string()); self.env = Ghost::assume_new(); self.sched = Ghost::assume_new(); }
        #[verifier::external_body]
        fn snapshot_ts(&mut self, ts: Ghost<int>) { self.note("snapshot_ts".to_string()); self.env = Ghost::assume_new(); self.sched = Ghost::assume_new(); }
        #[verifier::external_body]
        fn issue_commit(&mut self, t: Ghost<int>, ts: Ghost<int>) { self.note("issue_commit".to_string()); self.env = Ghost::assume_new(); self.sched = Ghost::assume_new(); }
        #[verifier::external_body]
        fn decide_async(&mut self, t: Ghost<int>, ts: Ghost<int>) { self.note("decide_async".to_string()); self.log = Ghost::assume_new(); self.sched = Ghost::assume_new(); } // [T3b-4 step 2]
        #[verifier::external_body]
        fn other_step(&mut self, j: Ghost<int>, label: Ghost<crate::protocol::TiKV::ghost_log::TLabel>) { self.note("other_step".to_string()); self.others = Ghost::assume_new(); self.sched = Ghost::assume_new(); } // [MS-3]
    }

    impl MemEngine {
        #[verifier::external_body]
        fn cf_mut(&mut self, cf: CfName) -> &mut Cf {
            if cf == CF_LOCK { &mut self.lock } else if cf == CF_WRITE { &mut self.write } else { &mut self.default }
        }
    }

    } // verus!
}

mod scenarios {
    use std::sync::Arc;
    use vstd::prelude::Tracked; // [T2] the ghost token argument of the latches
    use std::time::Duration;
    use crate::mem_engine::{MemEngine, hex};
    use crate::ports::tikv::storage::txn::commands::{Commit, Prewrite, Cleanup, CheckTxnStatus, Rollback, ResolveLockLite, ResolveLock, WriteCommand, WriteContext, WriteResult, CheckSecondaryLocks};
    use crate::ports::tikv::storage::txn::commands::{AcquirePessimisticLock, PrewritePessimistic, PessimisticRollback}; // [T4c-H4] the pessimistic requests
    use crate::ports::tikv::storage::txn::commands::TxnHeartBeat; // [HB-5]
    use crate::ports::tikv::storage::txn::commands::AcquirePessimisticLockResumed; // [PL-6c]
    use crate::ports::tikv::storage::txn::commands::acquire_pessimistic_lock_resumed::ResumedPessimisticLockItem; // [PL-6c]
    use crate::ports::tikv::storage::types::PessimisticLockParameters; // [PL-6c]
    use crate::ports::tikv::storage::lock_manager::LockWaitToken; // [PL-6c]
    use crate::ports::tikv::storage::lock_manager::lock_wait_context::LockWaitContextSharedState; // [PL-6c]
    use crate::ports::tikv::surface::heartbeat::drive_heartbeat; // [HB-5]
    use crate::ports::tikv::shims::kvproto::kvrpcpb::PrewriteRequestPessimisticAction;
    use crate::ports::tikv::txn_types::{Lock, LockType};
    use crate::ports::tikv::shims::collections::HashMap;
    use crate::ports::tikv::storage::txn::{Latches, lock_for_keys};
    use crate::ports::tikv::storage::txn::txn_status_cache::TxnStatusCache;
    use crate::ports::tikv::storage::lock_manager::MockLockManager;
    use crate::ports::tikv::storage::kv::Statistics;
    use crate::ports::tikv::storage::types::StorageCallback; // [T2-3c] the host's reply callbacks
    use crate::ports::tikv::storage::txn::commands::Command; // [T2-3d] the host's requests, any kind
    use crate::ports::tikv::storage::txn::scheduler::Host; // [T2-3c] the host's steps over the verified scheduler
    use crate::ports::tikv::storage::txn::scheduler::{CHost, spawn_worker}; // [T2-4c] the concurrent host and its worker threads
    use crate::ports::tikv::storage::Context;
    use crate::ports::tikv::shims::concurrency_manager::ConcurrencyManager;
    use crate::ports::tikv::shims::kvproto::kvrpcpb::{AssertionLevel, ExtraOp};
    use crate::ports::tikv::shims::tikv_util::deadline::Deadline;
    use crate::ports::tikv::surface::drivers::{drive_run, drive_async_run, drive_commit_commit, drive_read_after_effect, drive_duplicate_in_flight, drive_latch_parked, drive_commit_commit_latched,
        drive_cleanup, drive_check, drive_rollback, drive_resolve_lite, drive_resolve, drive_csl, drive_prewrite_async, drive_read,
        drive_prewrite_1pc};
    use crate::ports::tikv::surface::drivers::{drive_acquire, drive_prewrite_pess, drive_pess_rollback, drive_issue_commit, drive_other_step, drive_prewrite_pess_async}; // [T4c-H4]
    use crate::ports::tikv::surface::drivers::drive_lose_mem_locks; // [PL-8c]
    use crate::ports::tikv::surface::store::Engine;
    use crate::ports::tikv::txn_types::{Key, Mutation, TimeStamp};
    use vstd::prelude::Ghost;

    fn key(s: &str) -> Key { Key::from_raw(s.as_bytes()) }
    fn deadline() -> Deadline { Deadline::from_now(Duration::from_secs(60)) }

    /// [T3b-6] One concurrency manager per scenario block (its `max_ts` and memory lock table are what the fence reads
    /// across the block's commands); before, every context carried a fresh one. A block starts a new manager
    /// (`fresh_cm_epoch`): the earlier blocks push `max_ts` far ahead (a status check's clock), which would decide every
    /// later async transaction at that clock.
    thread_local! { static CM: std::cell::RefCell<ConcurrencyManager> = std::cell::RefCell::new(ConcurrencyManager::new(TimeStamp::new(1))); }
    fn shared_cm() -> ConcurrencyManager { CM.with(|c| c.borrow().clone()) }
    fn fresh_cm_epoch() { CM.with(|c| *c.borrow_mut() = ConcurrencyManager::new(TimeStamp::new(1))); }

    fn ctx<'a>(lm: &'a MockLockManager, stats: &'a mut Statistics, cache: &Arc<TxnStatusCache>) -> WriteContext<'a, MockLockManager> {
        WriteContext {
            lock_mgr: lm, concurrency_manager: shared_cm(), extra_op: ExtraOp::Noop,
            statistics: stats, async_apply_prewrite: false, raw_ext: None, txn_status_cache: cache.clone(),
        }
    }

    fn prewrite_cmd(keys: &[&str], start_ts: u64) -> Prewrite {
        let mutations: Vec<Mutation> = keys.iter().map(|k| Mutation::make_put(key(k), format!("v{}@{}", k, start_ts).into_bytes())).collect();
        Prewrite {
            ctx: Context::default(), deadline: deadline(),
            mutations, primary: keys[0].as_bytes().to_vec(), start_ts: TimeStamp::new(start_ts), lock_ttl: 3000,
            skip_constraint_check: false, txn_size: keys.len() as u64, min_commit_ts: TimeStamp::new(start_ts + 1),
            max_commit_ts: TimeStamp::zero(), secondary_keys: None, try_one_pc: false, assertion_level: AssertionLevel::Off,
        }
    }

    // [T3b-4 step 2b] an async-commit prewrite: the secondaries listed (every key but the primary), no `max_commit_ts` bound
    fn prewrite_async_cmd(keys: &[&str], start_ts: u64) -> Prewrite {
        let mut p = prewrite_cmd(keys, start_ts);
        p.secondary_keys = Some(keys[1..].iter().map(|k| k.as_bytes().to_vec()).collect());
        p
    }

    // [T3b-5 step 4] an async-commit prewrite of the primary alone, its secondaries listed but never prewritten (a lost
    // prewrite: what `check_secondary_locks` fences)
    fn prewrite_async_primary_only(primary: &str, secondaries: &[&str], start_ts: u64) -> Prewrite {
        let mut p = prewrite_cmd(&[primary], start_ts);
        p.secondary_keys = Some(secondaries.iter().map(|k| k.as_bytes().to_vec()).collect());
        p
    }

    fn commit_cmd(keys: &[&str], lock_ts: u64, commit_ts: u64) -> Commit {
        Commit { ctx: Context::default(), deadline: deadline(), keys: keys.iter().map(|k| key(k)).collect(),
            lock_ts: TimeStamp::new(lock_ts), commit_ts: TimeStamp::new(commit_ts) }
    }

    // [T1c] the rollback-side commands
    fn cleanup_cmd(k: &str, start_ts: u64, current_ts: u64) -> Cleanup {
        Cleanup { ctx: Context::default(), deadline: deadline(), key: key(k), start_ts: TimeStamp::new(start_ts), current_ts: TimeStamp::new(current_ts) }
    }
    fn check_cmd(k: &str, lock_ts: u64, caller_start_ts: u64, current_ts: u64) -> CheckTxnStatus {
        CheckTxnStatus { ctx: Context::default(), deadline: deadline(), primary_key: key(k), lock_ts: TimeStamp::new(lock_ts),
            caller_start_ts: TimeStamp::new(caller_start_ts), current_ts: TimeStamp::new(current_ts), rollback_if_not_exist: true,
            force_sync_commit: false, resolving_pessimistic_lock: false, verify_is_primary: true }
    }
    /// [RP] a check as client-go's resolver sends it for a pessimistic lock it met (`resolving_pessimistic_lock`)
    fn check_cmd_res(k: &str, lock_ts: u64, caller_start_ts: u64, current_ts: u64, resolving: bool) -> CheckTxnStatus {
        let mut c = check_cmd(k, lock_ts, caller_start_ts, current_ts);
        c.resolving_pessimistic_lock = resolving;
        c
    }
    fn csl_cmd(keys: &[&str], start_ts: u64) -> CheckSecondaryLocks { // [T3b-3]
        CheckSecondaryLocks { ctx: Context::default(), deadline: deadline(), keys: keys.iter().map(|k| key(k)).collect(), start_ts: TimeStamp::new(start_ts) }
    }
    fn rollback_cmd(keys: &[&str], start_ts: u64) -> Rollback {
        Rollback { ctx: Context::default(), deadline: deadline(), keys: keys.iter().map(|k| key(k)).collect(), start_ts: TimeStamp::new(start_ts) }
    }
    fn lite_cmd(keys: &[&str], start_ts: u64, commit_ts: u64) -> ResolveLockLite {
        ResolveLockLite { ctx: Context::default(), deadline: deadline(), start_ts: TimeStamp::new(start_ts), commit_ts: TimeStamp::new(commit_ts),
            resolve_keys: keys.iter().map(|k| key(k)).collect() }
    }
    /// A resolve over locks the scan would have found: each key's lock of its transaction (the fields the command reads).
    fn resolve_cmd(locks: &[(&str, u64)], statuses: &[(u64, u64)]) -> ResolveLock {
        let mut txn_status = HashMap::new();
        for (t, c) in statuses { txn_status.insert(TimeStamp::new(*t), TimeStamp::new(*c)); }
        let key_locks = locks.iter().map(|(k, t)| (key(k), Lock::new(LockType::Put, k.as_bytes().to_vec(), TimeStamp::new(*t), 3000, None,
            TimeStamp::zero(), 1, TimeStamp::new(*t + 1), false))).collect();
        ResolveLock { ctx: Context::default(), deadline: deadline(), txn_status, scan_key: None, key_locks }
    }

    /// [T3b-5 step 3c-ii] An async-commit prewrite outside the drivers (to set a scene: the locks stay, their minima read).
    fn prewrite_async_direct(e: &mut MemEngine, keys: &[&str], start_ts: u64) {
        let lm = MockLockManager::new();
        let mut stats = Statistics::default();
        let cache = Arc::new(TxnStatusCache::new_for_test());
        let snap = e.snapshot();
        let r = <Prewrite as WriteCommand<_, MockLockManager>>::process_write(prewrite_async_cmd(keys, start_ts), snap, ctx(&lm, &mut stats, &cache));
        match r {
            Ok(w) => { e.note(format!("prewrite_async_direct {:?} @{} ok rows={}", keys, start_ts, w.rows)); e.write(w.to_be_write, Ghost::assume_new(), Ghost::assume_new()); },
            Err(err) => e.note(format!("prewrite_async_direct {:?} @{} err {}", keys, start_ts, err)),
        }
    }

    /// A prewrite outside the drivers (to set a scene): the command through the store's effect event.
    fn prewrite_direct(e: &mut MemEngine, keys: &[&str], start_ts: u64) {
        let lm = MockLockManager::new();
        let mut stats = Statistics::default();
        let cache = Arc::new(TxnStatusCache::new_for_test());
        let snap = e.snapshot();
        let r = <Prewrite as WriteCommand<_, MockLockManager>>::process_write(prewrite_cmd(keys, start_ts), snap, ctx(&lm, &mut stats, &cache));
        match r {
            Ok(w) => { e.note(format!("prewrite_direct {:?} @{} ok rows={}", keys, start_ts, w.rows)); e.write(w.to_be_write, Ghost::assume_new(), Ghost::assume_new()); },
            Err(err) => e.note(format!("prewrite_direct {:?} @{} err {}", keys, start_ts, err)),
        }
    }

    /// [T3b-5 step 3c-ii] The rollback marks of the lock at `k`, read back off the engine (the trace shows the mark).
    fn lock_marks(e: &MemEngine, k: &str) -> String {
        match e.lock.get(&key(k).0) {
            Some(b) => match Lock::parse(b) { Ok(l) => format!("{:?}", l.rollback_ts.iter().map(|t| t.0).collect::<Vec<u64>>()), Err(_) => "unparsable".to_string() },
            None => "no lock".to_string(),
        }
    }

    /// [T3b-6] The minimum of the lock at `k`, read back off the engine (the fence shows in the trace).
    // [1PC-4b] the commit timestamps of `k`'s write records (the store's order: newest first)
    fn commit_ts_of(e: &MemEngine, k: &str) -> Vec<u64> {
        let kb = key(k).0;
        let mut ts: Vec<u64> = Vec::new();
        for (p, _) in e.write.iter() {
            if p.len() == kb.len() + 8 && p[..kb.len()] == kb[..] {
                let mut b = [0u8; 8];
                b.copy_from_slice(&p[kb.len()..]);
                ts.push(!u64::from_be_bytes(b));
            }
        }
        ts
    }
    fn commit_ts_note(e: &MemEngine, k: &str) -> String { format!("{:?}", commit_ts_of(e, k)) }

    // [1PC-4b] a one-phase prewrite: no secondaries, `try_one_pc`
    fn prewrite_1pc_cmd(keys: &[&str], start_ts: u64) -> Prewrite {
        let mut p = prewrite_cmd(keys, start_ts);
        p.try_one_pc = true;
        p
    }

    // [T4c-H4] a pessimistic transaction's requests, as client-go sends them: the acquire names the transaction's primary
    // and takes `for_update_ts + 1` as its minimum (no value, no existence check, no waiting); the two-phase prewrite
    // checks every key's pessimistic lock (`DoPessimisticCheck`) at the latest `for_update_ts`, minimum `for_update_ts + 1`;
    // the pessimistic rollback names the keys and the `for_update_ts` the locks were taken at
    fn acquire_cmd(primary: &str, keys: &[&str], start_ts: u64, fut: u64) -> AcquirePessimisticLock {
        AcquirePessimisticLock { ctx: Context::default(), deadline: deadline(),
            keys: keys.iter().map(|k| (key(k), false, false)).collect(), primary: primary.as_bytes().to_vec(),
            start_ts: TimeStamp::new(start_ts), lock_ttl: 3000, is_first_lock: false, for_update_ts: TimeStamp::new(fut),
            wait_timeout: None, return_values: false, min_commit_ts: TimeStamp::new(fut + 1), check_existence: false,
            lock_only_if_exists: false, allow_lock_with_conflict: false }
    }
    fn prewrite_pess_cmd(keys: &[&str], start_ts: u64, fut: u64) -> PrewritePessimistic {
        let mutations = keys.iter().map(|k| (Mutation::make_put(key(k), format!("v{}@{}", k, start_ts).into_bytes()), PrewriteRequestPessimisticAction::DoPessimisticCheck)).collect();
        PrewritePessimistic { ctx: Context::default(), deadline: deadline(), mutations, primary: keys[0].as_bytes().to_vec(),
            start_ts: TimeStamp::new(start_ts), lock_ttl: 3000, for_update_ts: TimeStamp::new(fut), txn_size: keys.len() as u64,
            min_commit_ts: TimeStamp::new(fut + 1), max_commit_ts: TimeStamp::zero(), secondary_keys: None, try_one_pc: false,
            assertion_level: AssertionLevel::Off, for_update_ts_constraints: Vec::new() }
    }
    /// [PL-6c] A woken waiter's item: a fair-locking request (`allow_lock_with_conflict`) of one key, as the wait queues
    /// hand it to `AcquirePessimisticLockResumed::from_lock_wait_entries`.
    fn resumed_item(primary: &str, k: &str, start_ts: u64, fut: u64, token: u64) -> ResumedPessimisticLockItem {
        let params = PessimisticLockParameters { pb_ctx: Context::default(), primary: primary.as_bytes().to_vec(),
            start_ts: TimeStamp::new(start_ts), lock_ttl: 3000, for_update_ts: TimeStamp::new(fut), wait_timeout: None,
            return_values: false, min_commit_ts: TimeStamp::new(fut + 1), check_existence: false, is_first_lock: false,
            lock_only_if_exists: false, allow_lock_with_conflict: true };
        ResumedPessimisticLockItem { key: key(k), should_not_exist: false, params, lock_wait_token: LockWaitToken(Some(token)),
            req_states: Arc::new(LockWaitContextSharedState::new_dummy(LockWaitToken(Some(token)), key(k))) }
    }
    fn pess_rollback_cmd(keys: &[&str], start_ts: u64, fut: u64) -> PessimisticRollback {
        PessimisticRollback { ctx: Context::default(), deadline: deadline(), keys: keys.iter().map(|k| key(k)).collect(),
            start_ts: TimeStamp::new(start_ts), for_update_ts: TimeStamp::new(fut), scan_key: None }
    }
    /// [T4c-H4] The lock record at `k`: its kind, transaction, `for_update_ts` and minimum (what the pessimistic steps change).
    fn lock_note(e: &MemEngine, k: &str) -> String {
        match e.lock.get(&key(k).0) {
            Some(b) => match Lock::parse(b) {
                Ok(l) => format!("{:?} ts={} fut={} min={}", l.lock_type, l.ts.0, l.for_update_ts.0, l.min_commit_ts.0),
                Err(_) => "unparsable".to_string() },
            None => "no lock".to_string(),
        }
    }
    /// [HB-5] A heartbeat as client-go's TTL manager sends it: the primary, the start, the advised TTL (no minimum: not a
    /// pipelined transaction).
    fn heartbeat_cmd(k: &str, start_ts: u64, advise_ttl: u64) -> TxnHeartBeat {
        TxnHeartBeat { ctx: Context::default(), deadline: deadline(), primary_key: key(k), start_ts: TimeStamp::new(start_ts),
            advise_ttl, min_commit_ts: 0 }
    }
    /// [HB-5] The lock record at `k`: its kind, transaction and TTL.
    fn ttl_note(e: &MemEngine, k: &str) -> String {
        match e.lock.get(&key(k).0) {
            Some(b) => match Lock::parse(b) {
                Ok(l) => format!("{:?} ts={} ttl={}", l.lock_type, l.ts.0, l.ttl),
                Err(_) => "unparsable".to_string() },
            None => "no lock".to_string(),
        }
    }
    /// [T4c-H4] An acquire outside the drivers (to set a scene for the concurrent host's prewrites).
    /// [PL-8c] An acquire whose locks go into the engine's in-memory table (the table on, room enough).
    fn acquire_into_table(e: &mut MemEngine, primary: &str, keys: &[&str], start_ts: u64, fut: u64) {
        let lm = MockLockManager::new();
        let mut stats = Statistics::default();
        let cache = Arc::new(TxnStatusCache::new_for_test());
        let snap = e.snapshot();
        let r = <AcquirePessimisticLock as WriteCommand<_, MockLockManager>>::process_write(acquire_cmd(primary, keys, start_ts, fut), snap, ctx(&lm, &mut stats, &cache));
        match r {
            Ok(w) => {
                let took = e.try_write_in_memory(&w.to_be_write, Ghost::assume_new(), Ghost::assume_new(), Tracked::assume_new());
                e.note(format!("acquire_into_table {:?} @{} fut {}: {}", keys, start_ts, fut, if took { "in the table" } else { "refused" }));
            },
            Err(err) => e.note(format!("acquire_into_table {:?} @{} err {}", keys, start_ts, err)),
        }
    }

    fn acquire_direct(e: &mut MemEngine, primary: &str, keys: &[&str], start_ts: u64, fut: u64) {
        let lm = MockLockManager::new();
        let mut stats = Statistics::default();
        let cache = Arc::new(TxnStatusCache::new_for_test());
        let snap = e.snapshot();
        let r = <AcquirePessimisticLock as WriteCommand<_, MockLockManager>>::process_write(acquire_cmd(primary, keys, start_ts, fut), snap, ctx(&lm, &mut stats, &cache));
        match r {
            Ok(w) => { e.note(format!("acquire_direct {:?} @{} fut {} ok", keys, start_ts, fut)); e.write(w.to_be_write, Ghost::assume_new(), Ghost::assume_new()); },
            Err(err) => e.note(format!("acquire_direct {:?} @{} err {}", keys, start_ts, err)),
        }
    }

    fn lock_min_note(e: &MemEngine, k: &str) -> String {
        match e.lock.get(&key(k).0) {
            Some(b) => match Lock::parse(b) { Ok(l) => format!("{}", l.min_commit_ts.0), Err(_) => "unparsable".to_string() },
            None => "no lock".to_string(),
        }
    }

    fn report(name: &str, e: &mut MemEngine, r: Result<String, String>) {
        e.note(format!("{} -> {}", name, match r { Ok(s) => s, Err(s) => format!("Err({})", s) }));
    }

    pub fn run_all() -> Vec<String> {
        let mut e = MemEngine::new();
        let lm = MockLockManager::new();
        let cache = Arc::new(TxnStatusCache::new_for_test());

        // A. the run of the slice: t=10 prewrites k1 (primary), k2, k3; commit at 20
        {
            let mut s1 = Statistics::default(); let mut s2 = Statistics::default(); let mut s3 = Statistics::default();
            let r = drive_run(&mut e, prewrite_cmd(&["k1", "k2", "k3"], 10), ctx(&lm, &mut s1, &cache),
                vec![key("k1"), key("k2"), key("k3")], commit_cmd(&["k1"], 10, 20), ctx(&lm, &mut s2, &cache),
                commit_cmd(&["k2", "k3"], 10, 20), ctx(&lm, &mut s3, &cache));
            report("A drive_run", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
        }
        // B. (i) two commits on disjoint keys, the earlier snapshot's effect last
        {
            prewrite_direct(&mut e, &["a", "b"], 30);
            prewrite_direct(&mut e, &["c", "d"], 40);
            let mut s1 = Statistics::default(); let mut s2 = Statistics::default();
            let r = drive_commit_commit(&mut e, commit_cmd(&["a", "b"], 30, 35), commit_cmd(&["c", "d"], 40, 45), ctx(&lm, &mut s1, &cache), ctx(&lm, &mut s2, &cache));
            report("B drive_commit_commit", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
        }
        // C. (ii) a read between a commit's effect and its receipt
        {
            prewrite_direct(&mut e, &["x"], 50);
            let mut s1 = Statistics::default();
            let r = drive_read_after_effect(&mut e, commit_cmd(&["x"], 50, 55), ctx(&lm, &mut s1, &cache), &shared_cm(), key("x"), TimeStamp::new(60));
            report("C drive_read_after_effect", &mut e, r.map(|v| format!("read {:?}", v.map(|b| String::from_utf8_lossy(&b).to_string()))).map_err(|x| format!("{}", x)));
            let mut s2 = Statistics::default();
            let r = drive_read_after_effect(&mut e, commit_cmd(&["x"], 50, 55), ctx(&lm, &mut s2, &cache), &shared_cm(), key("x"), TimeStamp::new(52));
            report("C' read below the commit (duplicate commit, older snapshot)", &mut e, r.map(|v| format!("read {:?}", v.map(|b| String::from_utf8_lossy(&b).to_string()))).map_err(|x| format!("{}", x)));
        }
        // D. (iv) a duplicate commit completing without a write while another key's commit is in flight
        {
            prewrite_direct(&mut e, &["p"], 60);
            prewrite_direct(&mut e, &["q"], 70);
            let mut s0 = Statistics::default();
            let r = drive_read_after_effect(&mut e, commit_cmd(&["p"], 60, 65), ctx(&lm, &mut s0, &cache), &shared_cm(), key("p"), TimeStamp::new(66));
            report("D0 commit p", &mut e, r.map(|v| format!("read {:?}", v.map(|b| String::from_utf8_lossy(&b).to_string()))).map_err(|x| format!("{}", x)));
            let mut s1 = Statistics::default(); let mut s2 = Statistics::default();
            let r = drive_duplicate_in_flight(&mut e, commit_cmd(&["p"], 60, 65), commit_cmd(&["q"], 70, 75), ctx(&lm, &mut s1, &cache), ctx(&lm, &mut s2, &cache));
            report("D drive_duplicate_in_flight", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
        }
        // E. (iii) the latch: a holds {m, n}, b wants {n, o} and is parked; a's release wakes b
        {
            prewrite_direct(&mut e, &["m", "n"], 80);
            prewrite_direct(&mut e, &["o"], 90);
            let mut latches = Latches::new(16, e.fresh_tokens()); // [T2] the token map, minted by the engine (a new epoch)
            let mut s1 = Statistics::default(); let mut s2 = Statistics::default();
            let r = drive_latch_parked(&mut e, &mut latches, commit_cmd(&["m", "n"], 80, 85), commit_cmd(&["n", "o"], 90, 95),
                ctx(&lm, &mut s1, &cache), ctx(&lm, &mut s2, &cache), 1, 2);
            report("E drive_latch_parked", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            // G. [T2-2] (i) again, under the latches: the two commands hold their tokens; b takes effect first and a's
            //    certificate is carried to the new view by its tokens' agreement (no interleaving read by the proof)
            prewrite_direct(&mut e, &["g1", "g2"], 200);
            prewrite_direct(&mut e, &["g3", "g4"], 210);
            let mut latches2 = Latches::new(16, e.fresh_tokens());
            let mut s3 = Statistics::default(); let mut s4 = Statistics::default();
            let r = drive_commit_commit_latched(&mut e, &mut latches2, commit_cmd(&["g1", "g2"], 200, 205), commit_cmd(&["g3", "g4"], 210, 215),
                ctx(&lm, &mut s3, &cache), ctx(&lm, &mut s4, &cache), 3, 4);
            report("G drive_commit_commit_latched", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
        }
        // F. [T1c] the rollback side: cleanup at the primary, the status observed, a secondary resolved by the resolver;
        //    the status check: an expired lock rolled back (and collapsing an earlier unprotected rollback), a live
        //    lock's minimum pushed; a rollback of several keys; a resolve over scanned locks of two transactions
        {
            prewrite_direct(&mut e, &["r1", "r2"], 100);
            let mut s1 = Statistics::default();
            let r = drive_cleanup(&mut e, cleanup_cmd("r1", 100, 0), ctx(&lm, &mut s1, &cache));
            report("F1 drive_cleanup primary", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            e.observe(Ghost::assume_new());
            let mut s2 = Statistics::default();
            let r = drive_resolve_lite(&mut e, lite_cmd(&["r2"], 100, 0), ctx(&lm, &mut s2, &cache));
            report("F1 drive_resolve_lite rollback secondary", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));

            prewrite_direct(&mut e, &["s1"], 110);
            let mut s3 = Statistics::default();
            // a live lock (the clock at the lock's physical time): the caller 120 pushes the minimum past itself
            let r = drive_check(&mut e, check_cmd("s1", 110, 120, 125), ctx(&lm, &mut s3, &cache));
            report("F2 drive_check push", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            let mut s4 = Statistics::default();
            // the clock far ahead (physical 4000 ms > ttl 3000): the lock expired, the transaction rolled back
            let r = drive_check(&mut e, check_cmd("s1", 110, 130, 4000 << 18), ctx(&lm, &mut s4, &cache));
            report("F2 drive_check ttl", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            let mut s5 = Statistics::default();
            // a check of a transaction with neither lock nor record: the protected rollback record, then a duplicate
            let r = drive_check(&mut e, check_cmd("s9", 115, 0, 0), ctx(&lm, &mut s5, &cache));
            report("F2 drive_check missing", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));

            prewrite_direct(&mut e, &["u1", "u2"], 130);
            let mut s6 = Statistics::default();
            let r = drive_rollback(&mut e, rollback_cmd(&["u1", "u2"], 130), ctx(&lm, &mut s6, &cache));
            report("F3 drive_rollback", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            // the rollback of 135 on u2 collapses 130's unprotected rollback record there (u1's, the primary's, is
            // protected and would stay)
            let mut s7 = Statistics::default();
            let r = drive_rollback(&mut e, rollback_cmd(&["u2"], 135), ctx(&lm, &mut s7, &cache));
            report("F3 drive_rollback collapse", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));

            prewrite_direct(&mut e, &["w1", "w2"], 140);
            prewrite_direct(&mut e, &["w3"], 150);
            let mut s8 = Statistics::default();
            // 140 committed at 160 (as the resolver learned), 150 rolled back
            let r = drive_resolve(&mut e, resolve_cmd(&[("w1", 140), ("w2", 140), ("w3", 150)], &[(140, 160), (150, 0)]), ctx(&lm, &mut s8, &cache));
            report("F4 drive_resolve", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
        }
        // H. [T2-3c] the host's steps over the verified scheduler, one schedule: c1 [h1,h2] and c2 [h2,h3] share a
        //    latch (c2 parks behind c1), c3 [h4] is independent; the host runs c1 and c3, c3 takes effect first, the
        //    deadline event answers c2 while it is parked, c1 takes effect and wakes c2 (which re-acquires and is
        //    pooled), the host takes c2 and finds it owned by the deadline event: finished with the deadline error,
        //    no effect (c2 is a request the store would refuse — h2 is 300's — and the schedule never runs it);
        //    c4 [h5] arrives, runs and takes effect last
        {
            prewrite_direct(&mut e, &["h1", "h2"], 300);
            prewrite_direct(&mut e, &["h3"], 310);
            prewrite_direct(&mut e, &["h4"], 320);
            prewrite_direct(&mut e, &["h5"], 330);
            let cb = || StorageCallback::TxnStatus(Box::new(|_r| {}));
            let mut host = Host::new(e, 16, MockLockManager::new(), ConcurrencyManager::new(TimeStamp::new(1)), cache.clone());
            host.arrive(Command::Commit(commit_cmd(&["h1", "h2"], 300, 305)), cb());
            host.arrive(Command::Commit(commit_cmd(&["h2", "h3"], 310, 315)), cb());
            host.arrive(Command::Commit(commit_cmd(&["h4"], 320, 325)), cb());
            host.run_next(); // c1
            host.run_next(); // c3 (c2 is parked)
            host.e.note(format!("H in flight: {}", host.inflight.entries.len()));
            let mut s1 = Statistics::default();
            host.effect(1, ctx(&lm, &mut s1, &cache)); // c3
            host.deadline(2); // c2's deadline event: parked, its callback answered
            let mut s2 = Statistics::default();
            host.effect(0, ctx(&lm, &mut s2, &cache)); // c1: releases h1, h2; c2 woken, finished with the deadline error
            host.run_next(); // c2, woken and pooled: owned by the deadline event, finished with its error
            host.arrive(Command::Commit(commit_cmd(&["h5"], 330, 335)), cb());
            host.run_next();
            let mut s3 = Statistics::default();
            host.effect(0, ctx(&lm, &mut s3, &cache));
            host.e.note(format!("H in flight: {}", host.inflight.entries.len()));
            // H2. [T2-3d] the other kinds through the same host, one schedule: a cleanup (primary, txn 400), a
            //     rollback (txn 410), a status check pushing a live lock (txn 420), a lite resolve committing (txn 440);
            //     all four in flight, taking effect out of arrival order
            prewrite_direct(&mut host.e, &["q1", "q2"], 400);
            prewrite_direct(&mut host.e, &["r3"], 410);
            prewrite_direct(&mut host.e, &["s5"], 420);
            prewrite_direct(&mut host.e, &["t7", "t8"], 440);
            let cb_bool = || StorageCallback::Boolean(Box::new(|_r| {}));
            host.arrive(Command::Cleanup(cleanup_cmd("q1", 400, 0)), cb_bool());
            host.arrive(Command::Rollback(rollback_cmd(&["r3"], 410)), cb_bool());
            host.arrive(Command::CheckTxnStatus(check_cmd("s5", 420, 430, 435)), cb());
            host.arrive(Command::ResolveLockLite(lite_cmd(&["t7", "t8"], 440, 445)), cb_bool());
            host.run_next(); host.run_next(); host.run_next(); host.run_next();
            host.e.note(format!("H2 in flight: {}", host.inflight.entries.len()));
            let mut s4 = Statistics::default();
            host.effect(3, ctx(&lm, &mut s4, &cache)); // the lite resolve
            let mut s5 = Statistics::default();
            host.effect(1, ctx(&lm, &mut s5, &cache)); // the rollback
            let mut s6 = Statistics::default();
            host.effect(0, ctx(&lm, &mut s6, &cache)); // the cleanup
            let mut s7 = Statistics::default();
            host.effect(0, ctx(&lm, &mut s7, &cache)); // the check
            // a resolve over two transactions' locks (450 committed at 455, 460 rolled back)
            prewrite_direct(&mut host.e, &["u1"], 450);
            prewrite_direct(&mut host.e, &["u2"], 460);
            host.arrive(Command::ResolveLock(resolve_cmd(&[("u1", 450), ("u2", 460)], &[(450, 455), (460, 0)])), cb_bool());
            host.run_next();
            let mut s8 = Statistics::default();
            host.effect(0, ctx(&lm, &mut s8, &cache));
            host.e.note(format!("H2 in flight: {}", host.inflight.entries.len()));
            let Host { e: e2, .. } = host;
            e = e2;
            report("H host schedule", &mut e, Ok("ok".to_string()));
        }
        // M. [T2-4c] the concurrent host: four worker threads over a shared `Arc<CHost>` while the main thread
        //    delivers twelve commits (24 distinct keys over 16 latch slots: latch contention without lock conflicts;
        //    each commit's arrival event under the engine's lock, then `arrive`); the workers run `run_next` /
        //    `effect` in whatever interleaving the scheduler produces, the main thread drains what is left. The
        //    trace of this engine is interleaving-dependent and not recorded; what is recorded is interleaving-free:
        //    the number of effects written, the final state.
        {
            let mut em = MemEngine::new();
            let n_txn = 12usize;
            let names: Vec<(String, String)> = (0..n_txn).map(|i| (format!("m{}", 2 * i), format!("m{}", 2 * i + 1))).collect();
            for (i, (a, b)) in names.iter().enumerate() {
                prewrite_direct(&mut em, &[a.as_str(), b.as_str()], 1000 + 10 * i as u64);
            }
            let cb = || StorageCallback::TxnStatus(Box::new(|_r| {}));
            let host = Arc::new(CHost::new(em, 16, MockLockManager::new(), ConcurrencyManager::new(TimeStamp::new(1)), cache.clone()));
            let deliver = |i: usize| {
                let (a, b) = &names[i];
                let cmd = Command::Commit(commit_cmd(&[a.as_str(), b.as_str()], 1000 + 10 * i as u64, 1005 + 10 * i as u64));
                let (cell, h) = host.e.acquire_write();
                let mut cell = cell;
                let tok = host.env_arrive(&mut cell, Ghost::assume_new());
                h.release_write(cell);
                host.arrive(cmd, cb(), tok);
            };
            for i in 0..n_txn / 2 { deliver(i); }
            let workers: Vec<_> = (0..4).map(|_| spawn_worker(host.clone(), 2000)).collect();
            for i in n_txn / 2..n_txn { deliver(i); }
            for w in workers { let _ = w.join(); }
            let mut stats = Statistics::default();
            let mut drained = 0usize;
            while host.work_once(&mut stats) { drained += 1; }
            let (cell, h) = host.e.acquire_write();
            let writes = cell.e.trace.iter().filter(|l| l.starts_with("write [") && !l.starts_with("write []")).count(); // the non-empty batches
            let dump_m = cell.e.dump();
            h.release_write(cell);
            e.note(format!("M concurrent host: {} commits delivered, 4 workers, drained by main: {}, effects written: {}", n_txn, drained, writes));
            e.note(format!("M final state:\n{}", dump_m));
        }
        // M2. [T2-4e] a duplicate command in flight: the same commit (txn 2000, keys d0 d1, commit 2005) delivered twice,
        //     plus a resolve of the same transaction, to two worker threads; whichever takes effect first installs the
        //     records, the others find the keys committed already and write nothing (the commit's `None` outcome). The
        //     arrival event asks nothing of the other live commands' transactions (the sequential host's premise, gone).
        {
            let mut em = MemEngine::new();
            prewrite_direct(&mut em, &["d0", "d1"], 2000);
            let cb = || StorageCallback::TxnStatus(Box::new(|_r| {}));
            let cb_bool = || StorageCallback::Boolean(Box::new(|_r| {}));
            let host = Arc::new(CHost::new(em, 16, MockLockManager::new(), ConcurrencyManager::new(TimeStamp::new(1)), cache.clone()));
            let deliver = |cmd: Command, cb: StorageCallback| {
                let (cell, h) = host.e.acquire_write();
                let mut cell = cell;
                let tok = host.env_arrive(&mut cell, Ghost::assume_new());
                h.release_write(cell);
                host.arrive(cmd, cb, tok);
            };
            deliver(Command::Commit(commit_cmd(&["d0", "d1"], 2000, 2005)), cb());
            deliver(Command::Commit(commit_cmd(&["d0", "d1"], 2000, 2005)), cb());
            deliver(Command::ResolveLockLite(lite_cmd(&["d0", "d1"], 2000, 2005)), cb_bool());
            let workers: Vec<_> = (0..2).map(|_| spawn_worker(host.clone(), 2000)).collect();
            for w in workers { let _ = w.join(); }
            let mut stats = Statistics::default();
            let mut drained = 0usize;
            while host.work_once(&mut stats) { drained += 1; }
            let (cell, h) = host.e.acquire_write();
            let writes = cell.e.trace.iter().filter(|l| l.starts_with("write [") && !l.starts_with("write []")).count(); // the non-empty batches
            let dump_m = cell.e.dump();
            h.release_write(cell);
            e.note(format!("M2 duplicate in flight: 3 commands of txn 2000 delivered, 2 workers, drained by main: {}, effects written: {}", drained, writes));
            e.note(format!("M2 final state:\n{}", dump_m));
        }
        // M3. [T2-4g] prewrites through the concurrent host: six transactions prewrite two keys each on three worker
        //     threads, then their commits are delivered; the prewrites' locks and the commits' records, no lock left
        {
            let em = MemEngine::new();
            let cb = || StorageCallback::TxnStatus(Box::new(|_r| {}));
            let cb_pw = || StorageCallback::Prewrite(Box::new(|_r| {}));
            let host = Arc::new(CHost::new(em, 16, MockLockManager::new(), ConcurrencyManager::new(TimeStamp::new(1)), cache.clone()));
            let deliver = |cmd: Command, cb: StorageCallback| {
                let (cell, h) = host.e.acquire_write();
                let mut cell = cell;
                let tok = host.env_arrive(&mut cell, Ghost::assume_new());
                h.release_write(cell);
                host.arrive(cmd, cb, tok);
            };
            let n_txn = 6usize;
            for i in 0..n_txn {
                let (a, b) = (format!("p{}", 2 * i), format!("p{}", 2 * i + 1));
                deliver(Command::Prewrite(prewrite_cmd(&[a.as_str(), b.as_str()], 3000 + 10 * i as u64)), cb_pw());
            }
            let workers: Vec<_> = (0..3).map(|_| spawn_worker(host.clone(), 2000)).collect();
            for w in workers { let _ = w.join(); }
            let mut stats = Statistics::default();
            while host.work_once(&mut stats) {}
            let (cell, h) = host.e.acquire_write();
            let dump_pw = cell.e.dump();
            h.release_write(cell);
            for i in 0..n_txn {
                let (a, b) = (format!("p{}", 2 * i), format!("p{}", 2 * i + 1));
                deliver(Command::Commit(commit_cmd(&[a.as_str(), b.as_str()], 3000 + 10 * i as u64, 3005 + 10 * i as u64)), cb());
            }
            let workers: Vec<_> = (0..3).map(|_| spawn_worker(host.clone(), 2000)).collect();
            for w in workers { let _ = w.join(); }
            while host.work_once(&mut stats) {}
            let (cell, h) = host.e.acquire_write();
            let writes = cell.e.trace.iter().filter(|l| l.starts_with("write [") && !l.starts_with("write []")).count();
            let dump_m = cell.e.dump();
            h.release_write(cell);
            e.note(format!("M3 prewrites then commits through the concurrent host: {} transactions, 3 workers, effects written: {}", n_txn, writes));
            e.note(format!("M3 after the prewrites:\n{}", dump_pw));
            e.note(format!("M3 final state:\n{}", dump_m));
        }
        // N. [T3b-3] check_secondary_locks: a secondary still locked by its transaction → Locked (nothing written); a
        //    secondary with neither lock nor record → the fence (a protected rollback record at the start timestamp),
        //    then the same check again → RolledBack (nothing written); a fence over an earlier unprotected rollback
        //    collapses it
        {
            prewrite_direct(&mut e, &["x1", "x2"], 500);
            let mut s1 = Statistics::default();
            let r = drive_csl(&mut e, csl_cmd(&["x2"], 500), ctx(&lm, &mut s1, &cache));
            report("N1 drive_csl locked", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            let mut s2 = Statistics::default();
            let r = drive_csl(&mut e, csl_cmd(&["x9"], 510), ctx(&lm, &mut s2, &cache));
            report("N2 drive_csl fence", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            let mut s3 = Statistics::default();
            let r = drive_csl(&mut e, csl_cmd(&["x9"], 510), ctx(&lm, &mut s3, &cache));
            report("N2 drive_csl fenced already", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            // an unprotected rollback of 520 on x8 (a rollback command's), then a fence of 525 on x8 collapses it
            let mut s4 = Statistics::default();
            let r = drive_rollback(&mut e, rollback_cmd(&["x8"], 520), ctx(&lm, &mut s4, &cache));
            report("N3 drive_rollback unprotected", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            let mut s5 = Statistics::default();
            let r = drive_csl(&mut e, csl_cmd(&["x8"], 525), ctx(&lm, &mut s5, &cache));
            report("N3 drive_csl collapse", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
        }
        let dump = e.dump();
        e.note(format!("final state:\n{}", dump));
        // AA. [T3b-4 step 2b] the async run: t=9000 prewrites za1 (primary), za2, za3 asynchronously (fresh keys; the
        //     secondaries listed, no `max_commit_ts` bound: no fallback); the client reads the minima off the locks and
        //     decides their maximum (`decide_async`); the primary, then the secondaries, commit at it — `ResolveCommit`
        //     under the decision, no reply of the primary and no TSO ticket in between
        {
            fresh_cm_epoch();
            let mut s1 = Statistics::default(); let mut s2 = Statistics::default(); let mut s3 = Statistics::default();
            let r = drive_async_run(&mut e, prewrite_async_cmd(&["za1", "za2", "za3"], 9000), ctx(&lm, &mut s1, &cache),
                vec![key("za1"), key("za2"), key("za3")], commit_cmd(&["za1"], 9000, 0), ctx(&lm, &mut s2, &cache),
                commit_cmd(&["za2", "za3"], 9000, 0), ctx(&lm, &mut s3, &cache));
            report("AA drive_async_run", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            e.note(format!("AA final state:\n{}", e.dump()));
        }
        // AB. [T3b-5 step 3c-ii] the mark of a mismatching async lock: t=9100 holds async locks on zb1 (primary) and zb2
        //     (its minimum 9101); a check of t=9105 at zb1 (no lock, no record of it; `rollback_if_not_exist`) writes the
        //     protected rollback record of 9105 and first marks 9100's lock with it (the lock's eventual commit at or above
        //     9105 must carry the rollback as its flag); the fence of 9105 at zb2 (`check_secondary_locks`) marks likewise;
        //     a second check of 9105 finds its record (a duplicate: nothing written)
        {
            fresh_cm_epoch();
            prewrite_async_direct(&mut e, &["zb1", "zb2"], 9100);
            let mut s1 = Statistics::default();
            let r = drive_check(&mut e, check_cmd("zb1", 9105, 0, 0), ctx(&lm, &mut s1, &cache));
            report("AB drive_check marks the async lock", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            let m = lock_marks(&e, "zb1"); e.note(format!("AB zb1 lock marks {}", m));
            let mut s2 = Statistics::default();
            let r = drive_csl(&mut e, csl_cmd(&["zb2"], 9105), ctx(&lm, &mut s2, &cache));
            report("AB drive_csl fence marks the async lock", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            let m = lock_marks(&e, "zb2"); e.note(format!("AB zb2 lock marks {}", m));
            let mut s3 = Statistics::default();
            let r = drive_check(&mut e, check_cmd("zb1", 9105, 0, 0), ctx(&lm, &mut s3, &cache));
            report("AB drive_check duplicate", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            e.note(format!("AB final state:\n{}", e.dump()));
        }
        // AC. [T3b-5 step 3c (C)] a rollback over another transaction's commit record at its start timestamp (a decided
        //     commit meets a later start): t=9200's async run commits zc1 (primary), zc2 at the decided 9201; then for
        //     t=9201 — (1) a `Rollback` at zc2 (no lock of 9201, the unprotected action, 9200's record at 9201): nothing
        //     written, a stutter; (2) 9201 prewrites zc3 (primary), zc2 (a commit at the start timestamp is no conflict);
        //     (3) the cleanup of its primary zc3 (a protected record there); (4) the resolver's lite resolve at zc2: the lock
        //     goes and no record is written (`ResolveAbort` then `Collapse`), 9200's record at 9201 stays unflagged
        {
            fresh_cm_epoch();
            let mut s1 = Statistics::default(); let mut s2 = Statistics::default(); let mut s3 = Statistics::default();
            let r = drive_async_run(&mut e, prewrite_async_cmd(&["zc1", "zc2"], 9200), ctx(&lm, &mut s1, &cache),
                vec![key("zc1"), key("zc2")], commit_cmd(&["zc1"], 9200, 0), ctx(&lm, &mut s2, &cache),
                commit_cmd(&["zc2"], 9200, 0), ctx(&lm, &mut s3, &cache));
            report("AC drive_async_run", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            let mut s4 = Statistics::default();
            let r = drive_rollback(&mut e, rollback_cmd(&["zc2"], 9201), ctx(&lm, &mut s4, &cache));
            report("AC drive_rollback missing over the commit at the start (nothing written)", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            prewrite_direct(&mut e, &["zc3", "zc2"], 9201);
            let mut s5 = Statistics::default();
            let r = drive_cleanup(&mut e, cleanup_cmd("zc3", 9201, 0), ctx(&lm, &mut s5, &cache));
            report("AC drive_cleanup primary", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            let mut s6 = Statistics::default();
            let r = drive_resolve_lite(&mut e, lite_cmd(&["zc2"], 9201, 0), ctx(&lm, &mut s6, &cache));
            report("AC drive_resolve_lite secondary over the commit at the start (no record)", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            e.note(format!("AC final state:\n{}", e.dump()));
        }
        // AD. [T3b-5 step 4] the mixed history: the resolver's side of an async transaction. t=9300 prewrites its primary zd1
        //     asynchronously with zd2 listed as a secondary (`drive_prewrite_async`), and zd2's prewrite is lost; a check of
        //     9300 at zd1 stutters (an async primary is never rolled back or pushed by `check_txn_status`); the resolver
        //     checks zd2 (`check_secondary_locks`): no lock, no record → the fence (a protected rollback of 9300 at zd2);
        //     then it resolves zd1 (`ResolveLock`, status 9300 → 0): the async primary rolled back under the fence
        //     (`AbortPrimary` with `Ev.fenced`); a second check of 9300 finds its record
        {
            fresh_cm_epoch();
            let mut s1 = Statistics::default();
            let r = drive_prewrite_async(&mut e, prewrite_async_primary_only("zd1", &["zd2"], 9300), ctx(&lm, &mut s1, &cache));
            report("AD drive_prewrite_async primary only", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            let mut s2 = Statistics::default();
            let r = drive_check(&mut e, check_cmd("zd1", 9300, 9305, 4000 << 18), ctx(&lm, &mut s2, &cache));
            report("AD drive_check async primary (a stutter)", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            let mut s3 = Statistics::default();
            let r = drive_csl(&mut e, csl_cmd(&["zd2"], 9300), ctx(&lm, &mut s3, &cache));
            report("AD drive_csl fences the lost secondary", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            let mut s4 = Statistics::default();
            let r = drive_resolve(&mut e, resolve_cmd(&[("zd1", 9300)], &[(9300, 0)]), ctx(&lm, &mut s4, &cache));
            report("AD drive_resolve rolls back the async primary under the fence", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            let mut s5 = Statistics::default();
            let r = drive_check(&mut e, check_cmd("zd1", 9300, 0, 0), ctx(&lm, &mut s5, &cache));
            report("AD drive_check rolled back", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            e.note(format!("AD final state:\n{}", e.dump()));
        }
        // AE. [T3b-6] the fence's general form: a read of ze1 at 9500 goes through the manager (shared across the run:
        //     `max_ts` pushed to 9500, the slot checked, the fence token handed to the store with the read's segment); the
        //     async prewrite of 9410 at ze1 then publishes a minimum above 9500 (`min_commit_ts` in the trace: the spec's
        //     guard is read off the fence tokens, not off a premise about the reads)
        {
            fresh_cm_epoch();
            let cm = shared_cm();
            let r = drive_read(&mut e, &cm, key("ze1"), TimeStamp::new(9500));
            report("AE drive_read ze1@9500", &mut e, r.map(|v| format!("read {:?}", v.map(|b| String::from_utf8_lossy(&b).to_string()))).map_err(|x| format!("{}", x)));
            let mut s1 = Statistics::default();
            let r = drive_prewrite_async(&mut e, prewrite_async_primary_only("ze1", &["ze2"], 9410), ctx(&lm, &mut s1, &cache));
            report("AE drive_prewrite_async ze1@9410 after the read", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            let m = lock_min_note(&e, "ze1"); e.note(format!("AE ze1 lock min_commit_ts {} (above the read at 9500)", m));
        }
        // AF. [T3b-6c] reads through the concurrent host: six prewritten transactions commit on three worker threads while
        //     the main thread reads their keys at timestamps above the start and below the commit (each read: the TSO's
        //     timestamp, the manager's push and check, the snapshot with the read's segment under the engine's lock, the
        //     getter off it; `KeyIsLocked` or the value, interleaving-dependent — not recorded); then a read after every
        //     commit landed (recorded), and the number of read snapshots fenced
        {
            let mut em = MemEngine::new();
            fresh_cm_epoch();
            let n_txn = 6usize;
            for i in 0..n_txn {
                let (a, b) = (format!("q{}", 2 * i), format!("q{}", 2 * i + 1));
                prewrite_direct(&mut em, &[a.as_str(), b.as_str()], 4000 + 10 * i as u64);
            }
            let cb = || StorageCallback::TxnStatus(Box::new(|_r| {}));
            let host = Arc::new(CHost::new(em, 16, MockLockManager::new(), shared_cm(), cache.clone()));
            let deliver = |cmd: Command, cb: StorageCallback| {
                let (cell, h) = host.e.acquire_write();
                let mut cell = cell;
                let tok = host.env_arrive(&mut cell, Ghost::assume_new());
                h.release_write(cell);
                host.arrive(cmd, cb, tok);
            };
            for i in 0..n_txn {
                let (a, b) = (format!("q{}", 2 * i), format!("q{}", 2 * i + 1));
                deliver(Command::Commit(commit_cmd(&[a.as_str(), b.as_str()], 4000 + 10 * i as u64, 4005 + 10 * i as u64)), cb());
            }
            let workers: Vec<_> = (0..3).map(|_| spawn_worker(host.clone(), 2000)).collect();
            let cm = shared_cm();
            let read_at = |k: &str, ts: u64| -> Result<Option<Vec<u8>>, String> {
                let kk = key(k);
                let t = TimeStamp::new(ts);
                let (cell, h) = host.e.acquire_write();
                let mut cell = cell;
                host.env_snapshot_ts(&mut cell, Ghost::assume_new());
                let s = host.read_snap(&mut cell, &cm, &kk, t, Tracked::assume_new()); // [TIO-4] the read reply's ticket (ghost)
                h.release_write(cell);
                match s {
                    Ok(s) => CHost::<MemEngine, MockLockManager>::read_get(s, &kk, t, Tracked::assume_new(), Tracked::assume_new()).map_err(|x| format!("{}", x)),
                    Err(x) => Err(format!("{}", x)),
                }
            };
            let mut _through = 0usize;
            for i in 0..n_txn { if read_at(&format!("q{}", 2 * i), 4003 + 10 * i as u64).is_ok() { _through += 1; } }
            for w in workers { let _ = w.join(); }
            let mut stats = Statistics::default();
            while host.work_once(&mut stats) {}
            let after = read_at("q0", 5000).map(|v| format!("{:?}", v.map(|b| String::from_utf8_lossy(&b).to_string()))).unwrap_or_else(|x| format!("Err({})", x));
            let (cell, h) = host.e.acquire_write();
            let fenced = cell.e.trace.iter().filter(|l| l.contains("(fenced)")).count();
            h.release_write(cell);
            e.note(format!("AF reads through the concurrent host: {} read snapshots fenced ({} during the commits, 1 after); q0@5000 after the commits -> {}", fenced, n_txn, after));
        }

        // [T3b-6c-2] AG: async-commit prewrites through the concurrent host, reads racing them. Six transactions'
        //     async prewrites (a primary and a secondary each) run on three workers while the main thread reads each
        //     primary at a timestamp above the start: the read either precedes the prewrite's minimum (it pushes
        //     `max_ts`, so the record lands above it) or meets the memory lock / the record and is let through only
        //     below the minimum (`KeyIsLocked` otherwise). Which happens is interleaving-dependent; recorded is that
        //     every read that went through is below the landed lock's minimum (the fence held). A seventh request's
        //     `max_commit_ts` is below its minimum: it falls back, and its lock lands classic (the fallback wrote).
        {
            let em = MemEngine::new();
            fresh_cm_epoch();
            let cb_pw = || StorageCallback::Prewrite(Box::new(|_r| {}));
            let host = Arc::new(CHost::new(em, 16, MockLockManager::new(), shared_cm(), cache.clone()));
            let deliver = |cmd: Command, cb: StorageCallback| {
                let (cell, h) = host.e.acquire_write();
                let mut cell = cell;
                let tok = host.env_arrive(&mut cell, Ghost::assume_new());
                h.release_write(cell);
                host.arrive(cmd, cb, tok);
            };
            let n_txn = 6usize;
            for i in 0..n_txn {
                let (a, b) = (format!("r{}", 2 * i), format!("r{}", 2 * i + 1));
                deliver(Command::Prewrite(prewrite_async_cmd(&[a.as_str(), b.as_str()], 6000 + 10 * i as u64)), cb_pw());
            }
            let mut pf = prewrite_async_cmd(&["rf0", "rf1"], 6100);
            pf.max_commit_ts = TimeStamp::new(6100); // below the request's own minimum (6101): `CommitTsTooLarge`, the fallback
            deliver(Command::Prewrite(pf), cb_pw());
            let workers: Vec<_> = (0..3).map(|_| spawn_worker(host.clone(), 2000)).collect();
            let cm = shared_cm();
            let read_at = |k: &str, ts: u64| -> Result<Option<Vec<u8>>, String> {
                let kk = key(k);
                let t = TimeStamp::new(ts);
                let (cell, h) = host.e.acquire_write();
                let mut cell = cell;
                host.env_snapshot_ts(&mut cell, Ghost::assume_new());
                let s = host.read_snap(&mut cell, &cm, &kk, t, Tracked::assume_new()); // [TIO-4] the read reply's ticket (ghost)
                h.release_write(cell);
                match s {
                    Ok(s) => CHost::<MemEngine, MockLockManager>::read_get(s, &kk, t, Tracked::assume_new(), Tracked::assume_new()).map_err(|x| format!("{}", x)),
                    Err(x) => Err(format!("{}", x)),
                }
            };
            let mut reads: Vec<(String, u64, bool)> = Vec::new();
            for i in 0..n_txn {
                let k = format!("r{}", 2 * i);
                let ts = 6005 + 10 * i as u64;
                let ok = read_at(&k, ts).is_ok();
                reads.push((k, ts, ok));
            }
            for w in workers { let _ = w.join(); }
            let mut stats = Statistics::default();
            while host.work_once(&mut stats) {}
            let (cell, h) = host.e.acquire_write();
            let mut through = 0usize;
            let mut fence_held = 0usize;
            for (k, ts, ok) in &reads {
                if *ok {
                    through += 1;
                    if lock_min_note(&cell.e, k).parse::<u64>().map(|m| m > *ts).unwrap_or(false) { fence_held += 1; }
                }
            }
            let landed = (0..n_txn).filter(|i| cell.e.lock.get(&key(&format!("r{}", 2 * i)).0).is_some()).count();
            let fb_classic = match cell.e.lock.get(&key("rf0").0) {
                Some(b) => match Lock::parse(b) { Ok(l) => !l.use_async_commit && l.secondaries.is_empty(), Err(_) => false },
                None => false,
            };
            h.release_write(cell);
            e.note(format!("AG async prewrites through the concurrent host: {} of {} async primaries landed; the fence held for every read that went through -> {}; the fallback request's lock classic -> {}",
                landed, n_txn, fence_held == through, fb_classic));
        }
        // AI. [1PC-4c] one-phase prewrites through the concurrent host, reads racing them. Six transactions' one-phase
        //     writes (a primary and a secondary each) run on three workers while the main thread reads each primary at a
        //     timestamp above the start. A read before the write pushes `max_ts`, so the commit lands above it; one meeting
        //     the memory lock below its minimum is refused (`KeyIsLocked`); one after the commit sees it if it landed at
        //     or below. Which happens is interleaving-dependent; recorded is that every read that went through agrees with
        //     the commit timestamp that landed, that every transaction committed (no lock left), and that a seventh
        //     request whose `max_commit_ts` is below its minimum fell back (classic locks, nothing committed).
        {
            let em = MemEngine::new();
            fresh_cm_epoch();
            let cb_pw = || StorageCallback::Prewrite(Box::new(|_r| {}));
            let host = Arc::new(CHost::new(em, 16, MockLockManager::new(), shared_cm(), cache.clone()));
            let deliver = |cmd: Command, cb: StorageCallback| {
                let (cell, h) = host.e.acquire_write();
                let mut cell = cell;
                let tok = host.env_arrive(&mut cell, Ghost::assume_new());
                h.release_write(cell);
                host.arrive(cmd, cb, tok);
            };
            let n_txn = 6usize;
            for i in 0..n_txn {
                let (a, b) = (format!("o{}", 2 * i), format!("o{}", 2 * i + 1));
                deliver(Command::Prewrite(prewrite_1pc_cmd(&[a.as_str(), b.as_str()], 7000 + 10 * i as u64)), cb_pw());
            }
            let mut pf = prewrite_1pc_cmd(&["of0", "of1"], 7100);
            pf.max_commit_ts = TimeStamp::new(7100); // below the request's own minimum (7101): the fallback
            deliver(Command::Prewrite(pf), cb_pw());
            let workers: Vec<_> = (0..3).map(|_| spawn_worker(host.clone(), 2000)).collect();
            let cm = shared_cm();
            let read_at = |k: &str, ts: u64| -> Result<Option<Vec<u8>>, String> {
                let kk = key(k);
                let t = TimeStamp::new(ts);
                let (cell, h) = host.e.acquire_write();
                let mut cell = cell;
                host.env_snapshot_ts(&mut cell, Ghost::assume_new());
                let s = host.read_snap(&mut cell, &cm, &kk, t, Tracked::assume_new()); // [TIO-4] the read reply's ticket (ghost)
                h.release_write(cell);
                match s {
                    Ok(s) => CHost::<MemEngine, MockLockManager>::read_get(s, &kk, t, Tracked::assume_new(), Tracked::assume_new()).map_err(|x| format!("{}", x)),
                    Err(x) => Err(format!("{}", x)),
                }
            };
            let mut reads: Vec<(String, u64, Result<Option<Vec<u8>>, String>)> = Vec::new();
            for i in 0..n_txn {
                let k = format!("o{}", 2 * i);
                let ts = 7005 + 10 * i as u64;
                let r = read_at(&k, ts);
                reads.push((k, ts, r));
            }
            for w in workers { let _ = w.join(); }
            let mut stats = Statistics::default();
            while host.work_once(&mut stats) {}
            let (cell, h) = host.e.acquire_write();
            let mut through = 0usize;
            let mut agree = 0usize;
            for (k, ts, r) in &reads {
                if let Ok(v) = r {
                    through += 1;
                    let c = commit_ts_of(&cell.e, k);
                    let visible = c.len() == 1 && c[0] <= *ts;
                    if v.is_some() == visible { agree += 1; }
                }
            }
            let committed = (0..2 * n_txn).filter(|i| {
                let k = format!("o{}", i);
                cell.e.lock.get(&key(&k).0).is_none() && commit_ts_of(&cell.e, &k).len() == 1
            }).count();
            let fb_classic = ["of0", "of1"].iter().all(|k| match cell.e.lock.get(&key(k).0) {
                Some(b) => match Lock::parse(b) { Ok(l) => !l.use_async_commit && !l.use_one_pc, Err(_) => false },
                None => false,
            }) && commit_ts_of(&cell.e, "of0").is_empty();
            h.release_write(cell);
            e.note(format!("AI one-phase prewrites through the concurrent host: {} of {} keys committed with no lock left; every read that went through agrees with the commit that landed -> {}; the fallback request's locks classic, nothing committed -> {}",
                committed, 2 * n_txn, agree == through, fb_classic));
        }
        // AH. [1PC-4b] one-phase commit (`drive_prewrite_1pc`). t=9600 writes zh1 (primary) and zh2 in one phase: no lock
        //     reaches the store, the commit records land at the maximum of the minima; a read of zh2 above it sees the
        //     value. t=9700 writes zi1, zi2 with `max_commit_ts` below its minimum: `CommitTsTooLarge` at the first key, the
        //     fallback — classic locks, nothing committed. A read of zj1 at 9900 goes through the manager, then t=9800
        //     writes zj1 in one phase: its commit timestamp is above the read (the fence, as the async prewrite's).
        {
            fresh_cm_epoch();
            let mut s1 = Statistics::default();
            let r = drive_prewrite_1pc(&mut e, prewrite_1pc_cmd(&["zh1", "zh2"], 9600), ctx(&lm, &mut s1, &cache));
            report("AH drive_prewrite_1pc zh1,zh2@9600", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            let c1 = commit_ts_note(&e, "zh1"); let c2 = commit_ts_note(&e, "zh2"); let l1 = lock_min_note(&e, "zh1");
            e.note(format!("AH zh1 commits {} zh2 commits {} zh1 lock: {}", c1, c2, l1));
            let cm = shared_cm();
            let r = drive_read(&mut e, &cm, key("zh2"), TimeStamp::new(9650));
            report("AH drive_read zh2@9650", &mut e, r.map(|v| format!("read {:?}", v.map(|b| String::from_utf8_lossy(&b).to_string()))).map_err(|x| format!("{}", x)));
            fresh_cm_epoch();
            let mut s2 = Statistics::default();
            let mut pf = prewrite_1pc_cmd(&["zi1", "zi2"], 9700);
            pf.max_commit_ts = TimeStamp::new(9700); // below the request's own minimum (9701): the fallback
            let r = drive_prewrite_1pc(&mut e, pf, ctx(&lm, &mut s2, &cache));
            report("AH drive_prewrite_1pc zi1,zi2@9700 (max_commit_ts below the minimum: the fallback)", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            let m1 = lock_min_note(&e, "zi1"); let m2 = lock_min_note(&e, "zi2"); let c3 = commit_ts_note(&e, "zi1");
            e.note(format!("AH zi1 lock min {} zi2 lock min {} zi1 commits {}", m1, m2, c3));
            fresh_cm_epoch();
            let cm = shared_cm();
            let r = drive_read(&mut e, &cm, key("zj1"), TimeStamp::new(9900));
            report("AH drive_read zj1@9900", &mut e, r.map(|v| format!("read {:?}", v.map(|b| String::from_utf8_lossy(&b).to_string()))).map_err(|x| format!("{}", x)));
            let mut s3 = Statistics::default();
            let r = drive_prewrite_1pc(&mut e, prewrite_1pc_cmd(&["zj1"], 9800), ctx(&lm, &mut s3, &cache));
            report("AH drive_prewrite_1pc zj1@9800 after the read", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            let c4 = commit_ts_note(&e, "zj1");
            e.note(format!("AH zj1 commits {} (above the read at 9900)", c4));
        }

        // AJ. [T4c-H4] a pessimistic transaction end to end through the drivers. t=10000 acquires pa1 (its primary) and pa2
        //     at for_update_ts 10000: two pessimistic lock records (minimum 10001); its two-phase prewrite converts both
        //     into prewrite records (the minimum kept); the TSO issues its ticket; the primary commits at 10010, then the
        //     secondary; a read of each above the commit sees the value.
        {
            fresh_cm_epoch();
            let mut s1 = Statistics::default();
            let r = drive_acquire(&mut e, acquire_cmd("pa1", &["pa1"], 10000, 10000), ctx(&lm, &mut s1, &cache));
            report("AJ drive_acquire pa1@10000 fut 10000", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            let mut s2 = Statistics::default();
            let r = drive_acquire(&mut e, acquire_cmd("pa1", &["pa2"], 10000, 10000), ctx(&lm, &mut s2, &cache));
            report("AJ drive_acquire pa2@10000 fut 10000", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            e.note(format!("AJ pa1 lock: {}; pa2 lock: {}", lock_note(&e, "pa1"), lock_note(&e, "pa2")));
            let mut s3 = Statistics::default();
            let r = drive_prewrite_pess(&mut e, prewrite_pess_cmd(&["pa1", "pa2"], 10000, 10000), ctx(&lm, &mut s3, &cache));
            report("AJ drive_prewrite_pess pa1,pa2@10000 fut 10000 (the conversion)", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            e.note(format!("AJ pa1 lock: {}; pa2 lock: {}", lock_note(&e, "pa1"), lock_note(&e, "pa2")));
            drive_issue_commit(&mut e, Ghost::assume_new(), Ghost::assume_new());
            let cm = shared_cm();
            let mut s4 = Statistics::default();
            let r = drive_read_after_effect(&mut e, commit_cmd(&["pa1"], 10000, 10010), ctx(&lm, &mut s4, &cache), &cm, key("pa1"), TimeStamp::new(10020));
            report("AJ commit pa1@10000->10010 then read pa1@10020", &mut e, r.map(|v| format!("read {:?}", v.map(|b| String::from_utf8_lossy(&b).to_string()))).map_err(|x| format!("{}", x)));
            let mut s5 = Statistics::default();
            let r = drive_read_after_effect(&mut e, commit_cmd(&["pa2"], 10000, 10010), ctx(&lm, &mut s5, &cache), &cm, key("pa2"), TimeStamp::new(10020));
            report("AJ commit pa2@10000->10010 then read pa2@10020", &mut e, r.map(|v| format!("read {:?}", v.map(|b| String::from_utf8_lossy(&b).to_string()))).map_err(|x| format!("{}", x)));
            e.note(format!("AJ pa1 lock: {}; pa1 commits {}; pa2 commits {}", lock_note(&e, "pa1"), commit_ts_note(&e, "pa1"), commit_ts_note(&e, "pa2")));
        }
        // AK. [T4c-H4] the amend: t=10100's prewrite checks pessimistic locks it never took on pb1, pb2 (a pipelined lock
        //     lost, in TiKV's reading): with no newer version, each key is amended — the prewrite record written as if the
        //     acquire had landed (the spec's `AcquirePessimistic` at the start then `PrewritePessimistic`).
        {
            fresh_cm_epoch();
            let mut s1 = Statistics::default();
            let r = drive_prewrite_pess(&mut e, prewrite_pess_cmd(&["pb1", "pb2"], 10100, 10100), ctx(&lm, &mut s1, &cache));
            report("AK drive_prewrite_pess pb1,pb2@10100 with no pessimistic lock (the amend)", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            e.note(format!("AK pb1 lock: {}; pb2 lock: {}", lock_note(&e, "pb1"), lock_note(&e, "pb2")));
        }
        // AL. [T4c-H4] a re-lock and a pushed primary. t=10200 acquires pc1 at 10200, then again at 10250 (a later statement:
        //     the record's `for_update_ts` rises, the lock stays its own); a status check by a reader at 10300 (clock 10310)
        //     pushes the pessimistic primary's minimum to `max(caller_start_ts + 1, current_ts)` = 10310 (a stutter for the
        //     spec: the lock's floor is still the start's); the prewrite at 10250 converts it keeping the larger minimum
        //     (10310 over the request's 10251).
        {
            fresh_cm_epoch();
            let mut s1 = Statistics::default();
            let r = drive_acquire(&mut e, acquire_cmd("pc1", &["pc1"], 10200, 10200), ctx(&lm, &mut s1, &cache));
            report("AL drive_acquire pc1@10200 fut 10200", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            let mut s2 = Statistics::default();
            let r = drive_acquire(&mut e, acquire_cmd("pc1", &["pc1"], 10200, 10250), ctx(&lm, &mut s2, &cache));
            report("AL drive_acquire pc1@10200 fut 10250 (the re-lock)", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            e.note(format!("AL pc1 lock: {}", lock_note(&e, "pc1")));
            let mut s3 = Statistics::default();
            let r = drive_check(&mut e, check_cmd("pc1", 10200, 10300, 10310), ctx(&lm, &mut s3, &cache));
            report("AL drive_check pc1@10200 caller 10300 (the push)", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            e.note(format!("AL pc1 lock: {}", lock_note(&e, "pc1")));
            let mut s4 = Statistics::default();
            let r = drive_prewrite_pess(&mut e, prewrite_pess_cmd(&["pc1"], 10200, 10250), ctx(&lm, &mut s4, &cache));
            report("AL drive_prewrite_pess pc1@10200 fut 10250 (the conversion of a pushed primary)", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            e.note(format!("AL pc1 lock: {}", lock_note(&e, "pc1")));
        }
        // AM. [T4c-H4] the conflicts. pd1 committed at 10450 (t=10400). t=10420's acquire at for_update_ts 10420 meets the
        //     newer commit: `WriteConflict`, nothing written; at 10460 it locks. t=10470's acquire then meets that lock:
        //     the reply carries the lock (`KeyIsLocked`; no waiting under the gate), an empty batch.
        {
            fresh_cm_epoch();
            prewrite_direct(&mut e, &["pd1"], 10400);
            let cm = shared_cm();
            let mut s0 = Statistics::default();
            let r = drive_read_after_effect(&mut e, commit_cmd(&["pd1"], 10400, 10450), ctx(&lm, &mut s0, &cache), &cm, key("pd1"), TimeStamp::new(10455));
            report("AM commit pd1@10400->10450 then read pd1@10455", &mut e, r.map(|v| format!("read {:?}", v.map(|b| String::from_utf8_lossy(&b).to_string()))).map_err(|x| format!("{}", x)));
            let mut s1 = Statistics::default();
            let r = drive_acquire(&mut e, acquire_cmd("pd1", &["pd1"], 10420, 10420), ctx(&lm, &mut s1, &cache));
            report("AM drive_acquire pd1@10420 fut 10420 (below the commit at 10450)", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            e.note(format!("AM pd1 lock: {}", lock_note(&e, "pd1")));
            let mut s2 = Statistics::default();
            let r = drive_acquire(&mut e, acquire_cmd("pd1", &["pd1"], 10420, 10460), ctx(&lm, &mut s2, &cache));
            report("AM drive_acquire pd1@10420 fut 10460 (above the commit)", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            e.note(format!("AM pd1 lock: {}", lock_note(&e, "pd1")));
            let mut s3 = Statistics::default();
            let r = drive_acquire(&mut e, acquire_cmd("pd1", &["pd1"], 10470, 10470), ctx(&lm, &mut s3, &cache));
            report("AM drive_acquire pd1@10470 fut 10470 (another transaction's lock)", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            e.note(format!("AM pd1 lock: {}", lock_note(&e, "pd1")));
        }
        // AN. [T4c-H4] the pessimistic rollback: t=10500 acquires pe1, pe2 and gives them up: the two records deleted, no
        //     rollback record written (the transaction may lock again).
        {
            fresh_cm_epoch();
            let mut s1 = Statistics::default();
            let r = drive_acquire(&mut e, acquire_cmd("pe1", &["pe1", "pe2"], 10500, 10500), ctx(&lm, &mut s1, &cache));
            report("AN drive_acquire pe1,pe2@10500 fut 10500", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            let mut s2 = Statistics::default();
            let r = drive_pess_rollback(&mut e, pess_rollback_cmd(&["pe1", "pe2"], 10500, 10500), ctx(&lm, &mut s2, &cache));
            report("AN drive_pess_rollback pe1,pe2@10500", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            e.note(format!("AN pe1 lock: {}; pe2 lock: {}; pe1 records {}", lock_note(&e, "pe1"), lock_note(&e, "pe2"), commit_ts_note(&e, "pe1")));
        }
        // AO. [T4c-H4] the pessimistic requests through the sequential host `Host`, one schedule: three transactions'
        //     acquires (10600: pf1, pf2; 10610: pf3; 10620: pf2 — parked behind 10600's latch, then refused by its lock),
        //     a pessimistic rollback of 10610 and a commit of an optimistic transaction (10630 on pg1) in flight together,
        //     taking effect out of arrival order.
        {
            prewrite_direct(&mut e, &["pg1"], 10630);
            let cb_pl = || StorageCallback::PessimisticLock(Box::new(|_r| {}));
            let cb_bools = || StorageCallback::Booleans(Box::new(|_r| {}));
            let cb_ts = || StorageCallback::TxnStatus(Box::new(|_r| {}));
            let mut host = Host::new(e, 16, MockLockManager::new(), ConcurrencyManager::new(TimeStamp::new(1)), cache.clone());
            host.arrive(Command::AcquirePessimisticLock(acquire_cmd("pf1", &["pf1", "pf2"], 10600, 10600)), cb_pl());
            host.arrive(Command::AcquirePessimisticLock(acquire_cmd("pf3", &["pf3"], 10610, 10610)), cb_pl());
            host.arrive(Command::AcquirePessimisticLock(acquire_cmd("pf2", &["pf2"], 10620, 10620)), cb_pl());
            host.arrive(Command::Commit(commit_cmd(&["pg1"], 10630, 10635)), cb_ts());
            host.run_next(); host.run_next(); host.run_next(); host.run_next(); // 10620's acquire is parked behind pf2
            host.e.note(format!("AO in flight: {}", host.inflight.entries.len()));
            let mut s1 = Statistics::default();
            host.effect(2, ctx(&lm, &mut s1, &cache)); // the commit
            let mut s2 = Statistics::default();
            host.effect(1, ctx(&lm, &mut s2, &cache)); // 10610's acquire
            host.arrive(Command::PessimisticRollback(pess_rollback_cmd(&["pf3"], 10610, 10610)), cb_bools());
            host.run_next();
            let mut s3 = Statistics::default();
            host.effect(1, ctx(&lm, &mut s3, &cache)); // the pessimistic rollback of 10610
            let mut s4 = Statistics::default();
            host.effect(0, ctx(&lm, &mut s4, &cache)); // 10600's acquire: releases pf1, pf2; 10620's acquire woken
            host.run_next();
            let mut s5 = Statistics::default();
            host.effect(0, ctx(&lm, &mut s5, &cache)); // 10620's acquire: pf2 is 10600's
            host.e.note(format!("AO in flight: {}", host.inflight.entries.len()));
            let n1 = lock_note(&host.e, "pf1"); let n2 = lock_note(&host.e, "pf2"); let n3 = lock_note(&host.e, "pf3"); let n4 = lock_note(&host.e, "pg1"); let c4 = commit_ts_note(&host.e, "pg1");
            host.e.note(format!("AO pf1 lock: {}; pf2 lock: {}; pf3 lock: {}; pg1 lock: {} commits {}", n1, n2, n3, n4, c4));
            let Host { e: e2, .. } = host;
            e = e2;
            report("AO host schedule", &mut e, Ok("ok".to_string()));
        }
        // AP. [T4c-H4] pessimistic prewrites through the concurrent host `CHost`: six transactions acquired their two keys
        //     (a scene set directly), their prewrites run on three workers while the main thread reads each primary above
        //     its start. A read meeting the prewrite's lock is refused (`KeyIsLocked`), one before it goes through (no
        //     version: `None`); which happens is interleaving-dependent. Recorded: every key's pessimistic record became
        //     a prewrite record with the request's minimum (`for_update_ts + 1`), and no read returned a value.
        {
            let mut em = MemEngine::new();
            fresh_cm_epoch();
            let n_txn = 6usize;
            for i in 0..n_txn {
                let (a, b) = (format!("ph{}", 2 * i), format!("ph{}", 2 * i + 1));
                acquire_direct(&mut em, a.as_str(), &[a.as_str(), b.as_str()], 10700 + 10 * i as u64, 10700 + 10 * i as u64);
            }
            let cb_pw = || StorageCallback::Prewrite(Box::new(|_r| {}));
            let host = Arc::new(CHost::new(em, 16, MockLockManager::new(), shared_cm(), cache.clone()));
            let deliver = |cmd: Command, cb: StorageCallback| {
                let (cell, h) = host.e.acquire_write();
                let mut cell = cell;
                let tok = host.env_arrive(&mut cell, Ghost::assume_new());
                h.release_write(cell);
                host.arrive(cmd, cb, tok);
            };
            for i in 0..n_txn {
                let (a, b) = (format!("ph{}", 2 * i), format!("ph{}", 2 * i + 1));
                deliver(Command::PrewritePessimistic(prewrite_pess_cmd(&[a.as_str(), b.as_str()], 10700 + 10 * i as u64, 10700 + 10 * i as u64)), cb_pw());
            }
            let workers: Vec<_> = (0..3).map(|_| spawn_worker(host.clone(), 2000)).collect();
            let cm = shared_cm();
            let read_at = |k: &str, ts: u64| -> Result<Option<Vec<u8>>, String> {
                let kk = key(k);
                let t = TimeStamp::new(ts);
                let (cell, h) = host.e.acquire_write();
                let mut cell = cell;
                host.env_snapshot_ts(&mut cell, Ghost::assume_new());
                let s = host.read_snap(&mut cell, &cm, &kk, t, Tracked::assume_new()); // [TIO-4] the read reply's ticket (ghost)
                h.release_write(cell);
                match s {
                    Ok(s) => CHost::<MemEngine, MockLockManager>::read_get(s, &kk, t, Tracked::assume_new(), Tracked::assume_new()).map_err(|x| format!("{}", x)),
                    Err(x) => Err(format!("{}", x)),
                }
            };
            let mut reads: Vec<Result<Option<Vec<u8>>, String>> = Vec::new();
            for i in 0..n_txn {
                let k = format!("ph{}", 2 * i);
                reads.push(read_at(&k, 10705 + 10 * i as u64));
            }
            for w in workers { let _ = w.join(); }
            let mut stats = Statistics::default();
            while host.work_once(&mut stats) {}
            let (cell, h) = host.e.acquire_write();
            let converted = (0..2 * n_txn).filter(|i| {
                let k = format!("ph{}", i);
                let t = 10700 + 10 * (i / 2) as u64;
                match cell.e.lock.get(&key(&k).0) {
                    Some(b) => match Lock::parse(b) { Ok(l) => l.lock_type == LockType::Put && l.ts.0 == t && l.min_commit_ts.0 == t + 1 && l.for_update_ts.0 == t, Err(_) => false },
                    None => false,
                }
            }).count();
            let no_value = reads.iter().all(|r| match r { Ok(v) => v.is_none(), Err(_) => true });
            h.release_write(cell);
            e.note(format!("AP pessimistic prewrites through the concurrent host: {} of {} pessimistic records converted with the request's minimum; no read returned a value -> {}", converted, 2 * n_txn, no_value));
        }
        // AQ. [MS-3] two stores: t=10900's primary qa on store 0, its secondary qb on store 1. The primary's commit runs on
        //     store 0; the cluster relays store 0's step to store 1 (`drive_other_step`: store 1's copy of store 0's log
        //     gains the commit and its authority, the secondary's evidence); then the secondary's commit runs on store 1.
        //     Recorded: each store's commit record of its key, and the events store 1 saw.
        {
            let mut e0 = MemEngine::new_store(0);
            let mut e1 = MemEngine::new_store(1);
            prewrite_direct(&mut e0, &["qa"], 10900);
            let mut p1 = prewrite_cmd(&["qb"], 10900);
            p1.primary = b"qa".to_vec();
            let mut sp = Statistics::default();
            let snap = e1.snapshot();
            match <Prewrite as WriteCommand<_, MockLockManager>>::process_write(p1, snap, ctx(&lm, &mut sp, &cache)) {
                Ok(w) => { e1.note(format!("prewrite qb (primary qa) @10900 ok rows={}", w.rows)); e1.write(w.to_be_write, Ghost::assume_new(), Ghost::assume_new()); },
                Err(err) => e1.note(format!("prewrite qb (primary qa) @10900 err {}", err)),
            }
            let mut s1 = Statistics::default();
            let r = drive_read_after_effect(&mut e0, commit_cmd(&["qa"], 10900, 10950), ctx(&lm, &mut s1, &cache), &shared_cm(), key("qa"), TimeStamp::new(10960));
            report("AQ store 0: commit qa@10900->10950 then read qa@10960", &mut e0, r.map(|v| format!("read {:?}", v.map(|b| String::from_utf8_lossy(&b).to_string()))).map_err(|x| format!("{}", x)));
            drive_other_step(&mut e1, Ghost::assume_new(), Ghost::assume_new());
            let mut s2 = Statistics::default();
            let r = drive_read_after_effect(&mut e1, commit_cmd(&["qb"], 10900, 10950), ctx(&lm, &mut s2, &cache), &shared_cm(), key("qb"), TimeStamp::new(10960));
            report("AQ store 1: commit qb@10900->10950 then read qb@10960", &mut e1, r.map(|v| format!("read {:?}", v.map(|b| String::from_utf8_lossy(&b).to_string()))).map_err(|x| format!("{}", x)));
            e.note(format!("AQ two stores: store 0 qa commits {}, store 1 qb commits {}; store 0 saw [{}]; store 1 saw [{}]",
                commit_ts_note(&e0, "qa"), commit_ts_note(&e1, "qb"), e0.trace.join(" | "), e1.trace.join(" | ")));
        }
        // AR. [T4d-4] a pessimistic transaction's async-commit prewrite on the store: t=11000 holds pessimistic locks on pr1
        //     (its primary) and pr2; its prewrite of pr1, pr2, pr3 with async commit (the primary listing pr2, pr3) converts
        //     the two locks and amends pr3 (no lock taken). Recorded: three async-commit records, each with a minimum above
        //     the for_update_ts; then the commit at the largest minimum (the client's decision) and a read of pr1 above it.
        {
            fresh_cm_epoch();
            acquire_direct(&mut e, "pr1", &["pr1", "pr2"], 11000, 11000);
            let mut c = prewrite_pess_cmd(&["pr1", "pr2", "pr3"], 11000, 11000);
            c.secondary_keys = Some(vec![b"pr2".to_vec(), b"pr3".to_vec()]);
            let mut s1 = Statistics::default();
            let r = drive_prewrite_pess_async(&mut e, c, ctx(&lm, &mut s1, &cache));
            report("AR drive_prewrite_pess_async pr1,pr2 (converted), pr3 (amended) @11000 fut 11000", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            let mut max_min = 0u64;
            let mut notes = Vec::new();
            for k in ["pr1", "pr2", "pr3"] {
                match e.lock.get(&key(k).0).map(|b| Lock::parse(b)) {
                    Some(Ok(l)) => {
                        if l.min_commit_ts.0 > max_min { max_min = l.min_commit_ts.0; }
                        notes.push(format!("{} {:?} fut={} min={} async={} secondaries={}", k, l.lock_type, l.for_update_ts.0, l.min_commit_ts.0,
                            l.use_async_commit, l.secondaries.len()));
                    }
                    _ => notes.push(format!("{} no lock", k)),
                }
            }
            e.note(format!("AR locks: {}", notes.join("; ")));
            let mut s2 = Statistics::default();
            let r = drive_read_after_effect(&mut e, commit_cmd(&["pr1", "pr2", "pr3"], 11000, max_min), ctx(&lm, &mut s2, &cache), &shared_cm(), key("pr1"), TimeStamp::new(max_min + 5));
            report(&format!("AR commit at the largest minimum {} then read pr1 above it", max_min), &mut e,
                r.map(|v| format!("read {:?}", v.map(|b| String::from_utf8_lossy(&b).to_string()))).map_err(|x| format!("{}", x)));
        }
        // AS. [T4d-4b] pessimistic async prewrites through the concurrent host `CHost`: six transactions acquired their two
        //     keys (a scene set directly); their async-commit prewrites (the primary listing the other key) run on three
        //     workers while the main thread reads each primary above its start. A read after the record is refused when
        //     the record's minimum is at or below it, and goes through below it; a read before it raises `max_ts`, which the
        //     record's minimum then exceeds. Recorded: every pessimistic record became an async-commit record with a minimum
        //     above the `for_update_ts`, and every read that returned no value was below its primary's minimum.
        {
            let mut em = MemEngine::new();
            fresh_cm_epoch();
            let n_txn = 6usize;
            for i in 0..n_txn {
                let (a, b) = (format!("ps{}", 2 * i), format!("ps{}", 2 * i + 1));
                acquire_direct(&mut em, a.as_str(), &[a.as_str(), b.as_str()], 11100 + 10 * i as u64, 11100 + 10 * i as u64);
            }
            let cb_pw = || StorageCallback::Prewrite(Box::new(|_r| {}));
            let host = Arc::new(CHost::new(em, 16, MockLockManager::new(), shared_cm(), cache.clone()));
            let deliver = |cmd: Command, cb: StorageCallback| {
                let (cell, h) = host.e.acquire_write();
                let mut cell = cell;
                let tok = host.env_arrive(&mut cell, Ghost::assume_new());
                h.release_write(cell);
                host.arrive(cmd, cb, tok);
            };
            for i in 0..n_txn {
                let (a, b) = (format!("ps{}", 2 * i), format!("ps{}", 2 * i + 1));
                let mut c = prewrite_pess_cmd(&[a.as_str(), b.as_str()], 11100 + 10 * i as u64, 11100 + 10 * i as u64);
                c.secondary_keys = Some(vec![b.as_bytes().to_vec()]);
                deliver(Command::PrewritePessimistic(c), cb_pw());
            }
            let workers: Vec<_> = (0..3).map(|_| spawn_worker(host.clone(), 2000)).collect();
            let cm = shared_cm();
            let read_at = |k: &str, ts: u64| -> Result<Option<Vec<u8>>, String> {
                let kk = key(k);
                let t = TimeStamp::new(ts);
                let (cell, h) = host.e.acquire_write();
                let mut cell = cell;
                host.env_snapshot_ts(&mut cell, Ghost::assume_new());
                let s = host.read_snap(&mut cell, &cm, &kk, t, Tracked::assume_new()); // [TIO-4] the read reply's ticket (ghost)
                h.release_write(cell);
                match s {
                    Ok(s) => CHost::<MemEngine, MockLockManager>::read_get(s, &kk, t, Tracked::assume_new(), Tracked::assume_new()).map_err(|x| format!("{}", x)),
                    Err(x) => Err(format!("{}", x)),
                }
            };
            let mut reads: Vec<Result<Option<Vec<u8>>, String>> = Vec::new();
            for i in 0..n_txn {
                let k = format!("ps{}", 2 * i);
                reads.push(read_at(&k, 11105 + 10 * i as u64));
            }
            for w in workers { let _ = w.join(); }
            let mut stats = Statistics::default();
            while host.work_once(&mut stats) {}
            let (cell, h) = host.e.acquire_write();
            let min_of = |k: &str| -> Option<Lock> { cell.e.lock.get(&key(k).0).and_then(|b| Lock::parse(b).ok()) };
            let converted = (0..2 * n_txn).filter(|i| {
                let t = 11100 + 10 * (i / 2) as u64;
                match min_of(&format!("ps{}", i)) {
                    Some(l) => l.lock_type == LockType::Put && l.ts.0 == t && l.use_async_commit && l.for_update_ts.0 == t && l.min_commit_ts.0 > t,
                    None => false,
                }
            }).count();
            let fenced = (0..n_txn).all(|i| match &reads[i] {
                Ok(None) => match min_of(&format!("ps{}", 2 * i)) { Some(l) => l.min_commit_ts.0 > 11105 + 10 * i as u64, None => false },
                Ok(Some(_)) => false,
                Err(_) => true,
            });
            h.release_write(cell);
            e.note(format!("AS pessimistic async prewrites through the concurrent host: {} of {} pessimistic records async with a minimum above the for_update_ts; every read that returned no value was below its primary's minimum -> {}", converted, 2 * n_txn, fenced));
        }
        // AT. [T4d-5e] pessimistic one-phase prewrites through the concurrent host `CHost`: six transactions acquired their two
        //     keys (a scene set directly); their one-phase prewrites run on three workers. The even ones commit (the store
        //     decides): each key's pessimistic lock deleted, a commit record above the `for_update_ts`. The odd ones carry a
        //     `max_commit_ts` below their minimum and fall back (`CommitTsTooLarge`): two-phase records at the conversion's
        //     `for_update_ts`, nothing committed. Recorded: the counts of each.
        {
            let mut em = MemEngine::new();
            fresh_cm_epoch();
            let n_txn = 6usize;
            for i in 0..n_txn {
                let (a, b) = (format!("pu{}", 2 * i), format!("pu{}", 2 * i + 1));
                acquire_direct(&mut em, a.as_str(), &[a.as_str(), b.as_str()], 11300 + 10 * i as u64, 11300 + 10 * i as u64);
            }
            let cb_pw = || StorageCallback::Prewrite(Box::new(|_r| {}));
            let host = Arc::new(CHost::new(em, 16, MockLockManager::new(), shared_cm(), cache.clone()));
            let deliver = |cmd: Command, cb: StorageCallback| {
                let (cell, h) = host.e.acquire_write();
                let mut cell = cell;
                let tok = host.env_arrive(&mut cell, Ghost::assume_new());
                h.release_write(cell);
                host.arrive(cmd, cb, tok);
            };
            for i in 0..n_txn {
                let (a, b) = (format!("pu{}", 2 * i), format!("pu{}", 2 * i + 1));
                let st = 11300 + 10 * i as u64;
                let mut c = prewrite_pess_cmd(&[a.as_str(), b.as_str()], st, st);
                c.try_one_pc = true;
                if i % 2 == 1 { c.max_commit_ts = TimeStamp::new(st); } // below any minimum: the fallback
                deliver(Command::PrewritePessimistic(c), cb_pw());
            }
            let workers: Vec<_> = (0..3).map(|_| spawn_worker(host.clone(), 2000)).collect();
            for w in workers { let _ = w.join(); }
            let mut stats = Statistics::default();
            while host.work_once(&mut stats) {}
            let (cell, h) = host.e.acquire_write();
            let committed = (0..n_txn).filter(|i| i % 2 == 0).filter(|i| {
                let st = 11300 + 10 * *i as u64;
                [2 * i, 2 * i + 1].iter().all(|j| {
                    let k = format!("pu{}", j);
                    let cts = commit_ts_of(&cell.e, &k);
                    cell.e.lock.get(&key(&k).0).is_none() && cts.len() == 1 && cts[0] > st
                })
            }).count();
            let fell_back = (0..n_txn).filter(|i| i % 2 == 1).filter(|i| {
                let st = 11300 + 10 * *i as u64;
                [2 * i, 2 * i + 1].iter().all(|j| {
                    let k = format!("pu{}", j);
                    commit_ts_of(&cell.e, &k).is_empty() && match cell.e.lock.get(&key(&k).0).map(|b| Lock::parse(b)) {
                        Some(Ok(l)) => l.lock_type == LockType::Put && l.ts.0 == st && l.for_update_ts.0 == st && !l.use_one_pc && !l.use_async_commit,
                        _ => false,
                    }
                })
            }).count();
            h.release_write(cell);
            e.note(format!("AT pessimistic one-phase prewrites through the concurrent host: {} of {} committed by the store (locks deleted, records above the for_update_ts); {} of {} fell back to two-phase records", committed, n_txn / 2, fell_back, n_txn / 2));
        }
        // AU. [HB-5] heartbeats. Sequential host: an optimistic transaction (11500 on hb1, TTL 3000) and a pessimistic one
        //     (11510 on hb2) — a larger advised TTL rewrites the lock, a smaller one leaves it, a heartbeat of a transaction
        //     holding no lock there fails and writes nothing. Concurrent host: six transactions' primaries, their heartbeats
        //     (TTL 9000) on three workers with six other transactions' commits; recorded: the counts.
        {
            fresh_cm_epoch();
            prewrite_direct(&mut e, &["hb1"], 11500);
            let mut s1 = Statistics::default();
            let r = drive_heartbeat(&mut e, heartbeat_cmd("hb1", 11500, 5000), ctx(&lm, &mut s1, &cache));
            report("AU drive_heartbeat hb1@11500 ttl 5000", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            e.note(format!("AU hb1 lock: {}", ttl_note(&e, "hb1")));
            let mut s2 = Statistics::default();
            let r = drive_heartbeat(&mut e, heartbeat_cmd("hb1", 11500, 4000), ctx(&lm, &mut s2, &cache));
            report("AU drive_heartbeat hb1@11500 ttl 4000 (smaller)", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            e.note(format!("AU hb1 lock: {}", ttl_note(&e, "hb1")));
            let mut s3 = Statistics::default();
            let r = drive_heartbeat(&mut e, heartbeat_cmd("hb1", 11505, 6000), ctx(&lm, &mut s3, &cache));
            report("AU drive_heartbeat hb1@11505 (no lock of 11505)", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            e.note(format!("AU hb1 lock: {}", ttl_note(&e, "hb1")));
            let mut s4 = Statistics::default();
            let r = drive_acquire(&mut e, acquire_cmd("hb2", &["hb2"], 11510, 11510), ctx(&lm, &mut s4, &cache));
            report("AU drive_acquire hb2@11510", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            let mut s5 = Statistics::default();
            let r = drive_heartbeat(&mut e, heartbeat_cmd("hb2", 11510, 20000), ctx(&lm, &mut s5, &cache));
            report("AU drive_heartbeat hb2@11510 ttl 20000 (a pessimistic lock)", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            e.note(format!("AU hb2 lock: {}", ttl_note(&e, "hb2")));
        }
        {
            let mut em = MemEngine::new();
            fresh_cm_epoch();
            let n_txn = 6usize;
            for i in 0..n_txn {
                prewrite_direct(&mut em, &[format!("hc{}", i).as_str()], 11600 + 10 * i as u64);
                prewrite_direct(&mut em, &[format!("hd{}", i).as_str()], 11605 + 10 * i as u64);
            }
            let cb_ts = || StorageCallback::TxnStatus(Box::new(|_r| {}));
            let host = Arc::new(CHost::new(em, 16, MockLockManager::new(), shared_cm(), cache.clone()));
            let deliver = |cmd: Command, cb: StorageCallback| {
                let (cell, h) = host.e.acquire_write();
                let mut cell = cell;
                let tok = host.env_arrive(&mut cell, Ghost::assume_new());
                h.release_write(cell);
                host.arrive(cmd, cb, tok);
            };
            for i in 0..n_txn {
                deliver(Command::TxnHeartBeat(heartbeat_cmd(format!("hc{}", i).as_str(), 11600 + 10 * i as u64, 9000)), cb_ts());
                deliver(Command::Commit(commit_cmd(&[format!("hd{}", i).as_str()], 11605 + 10 * i as u64, 11608 + 10 * i as u64)), cb_ts());
            }
            let workers: Vec<_> = (0..3).map(|_| spawn_worker(host.clone(), 2000)).collect();
            for w in workers { let _ = w.join(); }
            let mut stats = Statistics::default();
            while host.work_once(&mut stats) {}
            let (cell, h) = host.e.acquire_write();
            let beat = (0..n_txn).filter(|i| match cell.e.lock.get(&key(&format!("hc{}", i)).0).map(|b| Lock::parse(b)) {
                Some(Ok(l)) => l.ts.0 == 11600 + 10 * *i as u64 && l.ttl == 9000,
                _ => false,
            }).count();
            let committed = (0..n_txn).filter(|i| {
                let k = format!("hd{}", i);
                cell.e.lock.get(&key(&k).0).is_none() && commit_ts_of(&cell.e, &k) == vec![11608 + 10 * *i as u64]
            }).count();
            h.release_write(cell);
            e.note(format!("AU heartbeats through the concurrent host: {} of {} locks at TTL 9000; {} of {} commits in flight with them applied", beat, n_txn, committed, n_txn));
        }
        // AV. [RP] the status check resolving a pessimistic lock (`resolving_pessimistic_lock`): a live pessimistic primary
        //     (11700 on rp1) is left; once expired it is unlocked with no rollback record (`PessimisticRollBack`); a primary
        //     with no lock and no record is left alone (`LockNotExistDoNothing`), where the check without the flag writes
        //     the protected rollback record.
        {
            fresh_cm_epoch();
            let mut s1 = Statistics::default();
            let r = drive_acquire(&mut e, acquire_cmd("rp1", &["rp1"], 11700, 11700), ctx(&lm, &mut s1, &cache));
            report("AV drive_acquire rp1@11700", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            let mut s2 = Statistics::default();
            let r = drive_check(&mut e, check_cmd_res("rp1", 11700, 0, 0, true), ctx(&lm, &mut s2, &cache));
            report("AV drive_check rp1@11700 resolving (alive)", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            e.note(format!("AV rp1 lock: {}", lock_note(&e, "rp1")));
            let mut s3 = Statistics::default();
            let r = drive_check(&mut e, check_cmd_res("rp1", 11700, 0, 4000 << 18, true), ctx(&lm, &mut s3, &cache));
            report("AV drive_check rp1@11700 resolving (expired)", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            e.note(format!("AV rp1 lock: {}; rp1 records {}", lock_note(&e, "rp1"), commit_ts_note(&e, "rp1")));
            let mut s4 = Statistics::default();
            let r = drive_check(&mut e, check_cmd_res("rp2", 11710, 0, 0, true), ctx(&lm, &mut s4, &cache));
            report("AV drive_check rp2@11710 resolving (no lock, no record)", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            e.note(format!("AV rp2 records {}", commit_ts_note(&e, "rp2")));
            let mut s5 = Statistics::default();
            let r = drive_check(&mut e, check_cmd_res("rp2", 11710, 0, 0, false), ctx(&lm, &mut s5, &cache));
            report("AV drive_check rp2@11710 not resolving (no lock, no record)", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            e.note(format!("AV rp2 records {}", commit_ts_note(&e, "rp2")));
        }
        {
            let mut em = MemEngine::new();
            fresh_cm_epoch();
            let n_txn = 6usize;
            for i in 0..n_txn {
                let k = format!("rq{}", i);
                acquire_direct(&mut em, k.as_str(), &[k.as_str()], 11800 + 10 * i as u64, 11800 + 10 * i as u64);
            }
            let cb_ts = || StorageCallback::TxnStatus(Box::new(|_r| {}));
            let host = Arc::new(CHost::new(em, 16, MockLockManager::new(), shared_cm(), cache.clone()));
            let deliver = |cmd: Command, cb: StorageCallback| {
                let (cell, h) = host.e.acquire_write();
                let mut cell = cell;
                let tok = host.env_arrive(&mut cell, Ghost::assume_new());
                h.release_write(cell);
                host.arrive(cmd, cb, tok);
            };
            for i in 0..n_txn {
                // the even ones expired, the odd ones alive
                let now = if i % 2 == 0 { 4000 << 18 } else { 0 };
                deliver(Command::CheckTxnStatus(check_cmd_res(format!("rq{}", i).as_str(), 11800 + 10 * i as u64, 0, now, true)), cb_ts());
            }
            let workers: Vec<_> = (0..3).map(|_| spawn_worker(host.clone(), 2000)).collect();
            for w in workers { let _ = w.join(); }
            let mut stats = Statistics::default();
            while host.work_once(&mut stats) {}
            let (cell, h) = host.e.acquire_write();
            let unlocked = (0..n_txn).filter(|i| i % 2 == 0).filter(|i| {
                let k = format!("rq{}", i);
                cell.e.lock.get(&key(&k).0).is_none() && commit_ts_of(&cell.e, &k).is_empty()
            }).count();
            let kept = (0..n_txn).filter(|i| i % 2 == 1).filter(|i| match cell.e.lock.get(&key(&format!("rq{}", i)).0).map(|b| Lock::parse(b)) {
                Some(Ok(l)) => l.lock_type == LockType::Pessimistic && l.ts.0 == 11800 + 10 * *i as u64,
                _ => false,
            }).count();
            h.release_write(cell);
            e.note(format!("AV resolving checks through the concurrent host: {} of {} expired pessimistic primaries unlocked with no record; {} of {} live ones kept", unlocked, n_txn / 2, kept, n_txn / 2));
        }
        // AX. [PL-3] whole pessimistic transactions through the concurrent host `CHost`: six transactions acquire their two
        //     keys, prewrite them and commit them, each phase delivered to three workers (the acquire admitted since PL-3).
        //     Interleaving-free summary: every key carries its transaction's commit record at the commit timestamp and no
        //     lock is left.
        {
            let em = MemEngine::new();
            fresh_cm_epoch();
            let n_txn = 6usize;
            let cb_ac = || StorageCallback::PessimisticLock(Box::new(|_r| {}));
            let cb_pw = || StorageCallback::Prewrite(Box::new(|_r| {}));
            let cb_c = || StorageCallback::TxnStatus(Box::new(|_r| {}));
            let host = Arc::new(CHost::new(em, 16, MockLockManager::new(), shared_cm(), cache.clone()));
            let deliver = |cmd: Command, cb: StorageCallback| {
                let (cell, h) = host.e.acquire_write();
                let mut cell = cell;
                let tok = host.env_arrive(&mut cell, Ghost::assume_new());
                h.release_write(cell);
                host.arrive(cmd, cb, tok);
            };
            let names: Vec<(String, String)> = (0..n_txn).map(|i| (format!("px{}", 2 * i), format!("px{}", 2 * i + 1))).collect();
            let start = |i: usize| 12000 + 10 * i as u64;
            let mut stats = Statistics::default();
            for (i, (a, b)) in names.iter().enumerate() {
                deliver(Command::AcquirePessimisticLock(acquire_cmd(a.as_str(), &[a.as_str(), b.as_str()], start(i), start(i))), cb_ac());
            }
            let workers: Vec<_> = (0..3).map(|_| spawn_worker(host.clone(), 2000)).collect();
            for w in workers { let _ = w.join(); }
            while host.work_once(&mut stats) {}
            for (i, (a, b)) in names.iter().enumerate() {
                deliver(Command::PrewritePessimistic(prewrite_pess_cmd(&[a.as_str(), b.as_str()], start(i), start(i))), cb_pw());
            }
            let workers: Vec<_> = (0..3).map(|_| spawn_worker(host.clone(), 2000)).collect();
            for w in workers { let _ = w.join(); }
            while host.work_once(&mut stats) {}
            for (i, (a, b)) in names.iter().enumerate() {
                deliver(Command::Commit(commit_cmd(&[a.as_str(), b.as_str()], start(i), start(i) + 5)), cb_c());
            }
            let workers: Vec<_> = (0..3).map(|_| spawn_worker(host.clone(), 2000)).collect();
            for w in workers { let _ = w.join(); }
            while host.work_once(&mut stats) {}
            let (cell, h) = host.e.acquire_write();
            let committed = (0..2 * n_txn).filter(|i| {
                let k = format!("px{}", i);
                commit_ts_of(&cell.e, &k) == vec![start(i / 2) + 5]
            }).count();
            let locks_left = (0..2 * n_txn).filter(|i| cell.e.lock.get(&key(&format!("px{}", i)).0).is_some()).count();
            h.release_write(cell);
            e.note(format!("AX whole pessimistic transactions through the concurrent host: {} of {} keys committed at their commit timestamp, {} locks left", committed, 2 * n_txn, locks_left));
        }
        // AY. [PL-6c] lock waiting through the concurrent host: a holder (12200) locks ly0 and ly1 and commits at 12205; the
        //     two waiters (12201 on ly0, 12202 on ly1, begun before that commit and queued behind the holder's locks) are
        //     woken together, as the wait queues do on release: one resumed acquire with an item of each transaction. Their
        //     requests' `for_update_ts` is their start, below the holder's commit: fair locking takes the lock anyway, at the
        //     conflict's commit timestamp (`LockedWithConflict`). Each waiter then prewrites and commits its key.
        {
            let em = MemEngine::new();
            fresh_cm_epoch();
            let cb_ac = || StorageCallback::PessimisticLock(Box::new(|_r| {}));
            let cb_pw = || StorageCallback::Prewrite(Box::new(|_r| {}));
            let cb_c = || StorageCallback::TxnStatus(Box::new(|_r| {}));
            let host = Arc::new(CHost::new(em, 16, MockLockManager::new(), shared_cm(), cache.clone()));
            let deliver = |cmd: Command, cb: StorageCallback| {
                let (cell, h) = host.e.acquire_write();
                let mut cell = cell;
                let tok = host.env_arrive(&mut cell, Ghost::assume_new());
                h.release_write(cell);
                host.arrive(cmd, cb, tok);
            };
            let mut stats = Statistics::default();
            let run = |stats: &mut Statistics| {
                let workers: Vec<_> = (0..2).map(|_| spawn_worker(host.clone(), 2000)).collect();
                for w in workers { let _ = w.join(); }
                while host.work_once(stats) {}
            };
            deliver(Command::AcquirePessimisticLock(acquire_cmd("ly0", &["ly0", "ly1"], 12200, 12200)), cb_ac());
            run(&mut stats);
            deliver(Command::PrewritePessimistic(prewrite_pess_cmd(&["ly0", "ly1"], 12200, 12200)), cb_pw());
            run(&mut stats);
            deliver(Command::Commit(commit_cmd(&["ly0", "ly1"], 12200, 12205)), cb_c());
            run(&mut stats);
            let items = vec![resumed_item("ly0", "ly0", 12201, 12201, 1), resumed_item("ly1", "ly1", 12202, 12202, 2)];
            deliver(Command::AcquirePessimisticLockResumed(AcquirePessimisticLockResumed { ctx: Context::default(), deadline: deadline(), items }), cb_ac());
            run(&mut stats);
            let (cell, h) = host.e.acquire_write();
            e.note(format!("AY after the resumed acquire: ly0 {}; ly1 {}", lock_note(&cell.e, "ly0"), lock_note(&cell.e, "ly1")));
            let relocked = ["ly0", "ly1"].iter().zip([12201u64, 12202]).filter(|(k, t)| match cell.e.lock.get(&key(k).0).map(|b| Lock::parse(b)) {
                Some(Ok(l)) => l.lock_type == LockType::Pessimistic && l.ts.0 == *t && l.for_update_ts.0 == 12205,
                _ => false,
            }).count();
            h.release_write(cell);
            deliver(Command::PrewritePessimistic(prewrite_pess_cmd(&["ly0"], 12201, 12205)), cb_pw());
            deliver(Command::PrewritePessimistic(prewrite_pess_cmd(&["ly1"], 12202, 12205)), cb_pw());
            run(&mut stats);
            deliver(Command::Commit(commit_cmd(&["ly0"], 12201, 12230)), cb_c());
            deliver(Command::Commit(commit_cmd(&["ly1"], 12202, 12240)), cb_c());
            run(&mut stats);
            let (cell, h) = host.e.acquire_write();
            let committed = ["ly0", "ly1"].iter().zip([12230u64, 12240]).filter(|(k, c)| commit_ts_of(&cell.e, k) == vec![*c, 12205]).count();
            let locks_left = ["ly0", "ly1"].iter().filter(|k| cell.e.lock.get(&key(k).0).is_some()).count();
            h.release_write(cell);
            e.note(format!("AY lock waiting through the concurrent host: {} of 2 waiters re-locked by one resumed acquire at the holder's commit 12205; {} of 2 committed after the holder; {} locks left", relocked, committed, locks_left));
        }
        // AZ. [PL-7] pipelined pessimistic locks through the concurrent host (`pipelined_pessimistic_lock` on): an acquire's
        //     reply goes out at its proposal, before the context and the latches go. (1) pz0: the write applies; the lock
        //     is there. (2) pz1: the proposal is refused after it was made (a leader change dropped it): the client was
        //     told the lock is held, none was written — a lost lock; its pessimistic prewrite (`DoPessimisticCheck`)
        //     amends it (`amend_pessimistic_lock`: no write newer than the request's `for_update_ts`, so the lock is
        //     taken then) and prewrites. (3) pz2: the proposal is refused before it was made: the reply is the error, no
        //     lock.
        {
            use std::sync::Mutex as StdMutex;
            let em = MemEngine::new();
            fresh_cm_epoch();
            let replies: Arc<StdMutex<Vec<String>>> = Arc::new(StdMutex::new(Vec::new()));
            let cb_ac = |name: &'static str| {
                let rs = replies.clone();
                StorageCallback::PessimisticLock(Box::new(move |r| rs.lock().unwrap().push(format!("{} {}", name, if r.is_ok() { "locked" } else { "failed" }))))
            };
            let cb_pw = |name: &'static str| {
                let rs = replies.clone();
                StorageCallback::Prewrite(Box::new(move |r| rs.lock().unwrap().push(format!("{} {}", name, match r {
                    Ok(p) => if p.locks.iter().all(|l| l.is_ok()) { "prewritten".to_string() } else { "prewrite refused (a lock's error)".to_string() },
                    Err(err) => format!("prewrite failed: {}", err),
                }))))
            };
            let host = Arc::new(CHost::new(em, 16, MockLockManager::new(), shared_cm(), cache.clone()));
            host.sched.pipelined_pessimistic_lock.store(true, std::sync::atomic::Ordering::Relaxed);
            let deliver = |cmd: Command, cb: StorageCallback| {
                let (cell, h) = host.e.acquire_write();
                let mut cell = cell;
                let tok = host.env_arrive(&mut cell, Ghost::assume_new());
                h.release_write(cell);
                host.arrive(cmd, cb, tok);
            };
            let refuse = |flags: Vec<bool>| {
                let (cell, h) = host.e.acquire_write();
                let mut cell = cell;
                cell.e.refuse = flags;
                h.release_write(cell);
            };
            let mut stats = Statistics::default();
            deliver(Command::AcquirePessimisticLock(acquire_cmd("pz0", &["pz0"], 12300, 12300)), cb_ac("pz0@12300 acquire:"));
            while host.work_once(&mut stats) {}
            refuse(vec![true]);
            deliver(Command::AcquirePessimisticLock(acquire_cmd("pz1", &["pz1"], 12310, 12310)), cb_ac("pz1@12310 acquire:"));
            while host.work_once(&mut stats) {}
            refuse(vec![false]);
            deliver(Command::AcquirePessimisticLock(acquire_cmd("pz2", &["pz2"], 12320, 12320)), cb_ac("pz2@12320 acquire:"));
            while host.work_once(&mut stats) {}
            deliver(Command::PrewritePessimistic(prewrite_pess_cmd(&["pz1"], 12310, 12310)), cb_pw("pz1@12310"));
            while host.work_once(&mut stats) {}
            let (cell, h) = host.e.acquire_write();
            e.note(format!("AZ locks: pz0 {}; pz1 {}; pz2 {}", lock_note(&cell.e, "pz0"), lock_note(&cell.e, "pz1"), lock_note(&cell.e, "pz2")));
            for line in cell.e.trace.iter().filter(|l| l.starts_with("proposal refused")) { e.note(format!("AZ engine: {}", line)); }
            h.release_write(cell);
            for r in replies.lock().unwrap().iter() { e.note(format!("AZ reply {}", r)); }
        }
        // BA. [PL-8] in-memory pessimistic locks through the concurrent host (`pessimistic-txn.in-memory`, TiKV's default; the
        //     mode `InMemory`, so no acquire is pipelined): T (12500) locks mb0 and mb1 into the peer's table, with no
        //     proposal; a direct CF_LOCK read misses them, `load_lock` (the table first) finds them; a read at 12600 passes
        //     them (pessimistic locks block no read). T prewrites (its locks converted through Raft: the table's entries
        //     dropped) and commits. With the table full (one key left), U (12510) locks mb2 and mb3 through Raft.
        {
            let mut em = MemEngine::new();
            em.mem_on = true;
            em.mem_cap = 3;
            fresh_cm_epoch();
            let cb_ac = || StorageCallback::PessimisticLock(Box::new(|_r| {}));
            let cb_pw = || StorageCallback::Prewrite(Box::new(|_r| {}));
            let cb_c = || StorageCallback::TxnStatus(Box::new(|_r| {}));
            let host = Arc::new(CHost::new(em, 16, MockLockManager::new(), shared_cm(), cache.clone()));
            host.sched.pipelined_pessimistic_lock.store(true, std::sync::atomic::Ordering::Relaxed);
            host.sched.in_memory_pessimistic_lock.store(true, std::sync::atomic::Ordering::Relaxed);
            let deliver = |cmd: Command, cb: StorageCallback| {
                let (cell, h) = host.e.acquire_write();
                let mut cell = cell;
                let tok = host.env_arrive(&mut cell, Ghost::assume_new());
                h.release_write(cell);
                host.arrive(cmd, cb, tok);
            };
            let note_table = |e: &mut MemEngine, at: &str| {
                let (cell, h) = host.e.acquire_write();
                let table: Vec<String> = cell.e.mem.keys().map(|k| hex(k)).collect();
                let raw: Vec<String> = ["mb0", "mb1", "mb2", "mb3"].iter().map(|k| format!("{} {}", k,
                    if cell.e.mem.contains_key(&key(k).0) { "in the table" } else if cell.e.lock.contains_key(&key(k).0) { "in CF_LOCK" } else { "unlocked" })).collect();
                h.release_write(cell);
                e.note(format!("BA {}: table [{}]; {}", at, table.join(", "), raw.join(", ")));
            };
            let cm = shared_cm();
            let read_at = |k: &str, ts: u64| -> Result<Option<Vec<u8>>, String> {
                let kk = key(k);
                let t = TimeStamp::new(ts);
                let (cell, h) = host.e.acquire_write();
                let mut cell = cell;
                host.env_snapshot_ts(&mut cell, Ghost::assume_new());
                let s = host.read_snap(&mut cell, &cm, &kk, t, Tracked::assume_new()); // [TIO-4] the read reply's ticket (ghost)
                h.release_write(cell);
                match s {
                    Ok(s) => CHost::<MemEngine, MockLockManager>::read_get(s, &kk, t, Tracked::assume_new(), Tracked::assume_new()).map_err(|x| format!("{}", x)),
                    Err(x) => Err(format!("{}", x)),
                }
            };
            let mut stats = Statistics::default();
            deliver(Command::AcquirePessimisticLock(acquire_cmd("mb0", &["mb0", "mb1"], 12500, 12500)), cb_ac());
            while host.work_once(&mut stats) {}
            note_table(&mut e, "after T's acquire");
            let r = read_at("mb0", 12600);
            e.note(format!("BA read mb0@12600: {}", match r { Ok(v) => format!("ok {:?}", v.map(|x| String::from_utf8_lossy(&x).to_string())), Err(x) => format!("err {}", x) }));
            deliver(Command::AcquirePessimisticLock(acquire_cmd("mb2", &["mb2", "mb3"], 12510, 12510)), cb_ac());
            while host.work_once(&mut stats) {}
            note_table(&mut e, "after U's acquire");
            deliver(Command::PrewritePessimistic(prewrite_pess_cmd(&["mb0", "mb1"], 12500, 12500)), cb_pw());
            while host.work_once(&mut stats) {}
            note_table(&mut e, "after T's prewrite");
            deliver(Command::Commit(commit_cmd(&["mb0", "mb1"], 12500, 12505)), cb_c());
            while host.work_once(&mut stats) {}
            let (cell, h) = host.e.acquire_write();
            let committed = ["mb0", "mb1"].iter().filter(|k| commit_ts_of(&cell.e, k) == vec![12505]).count();
            let trace: Vec<String> = cell.e.trace.iter().filter(|l| l.starts_with("write in memory") || l.starts_with("in-memory table full")).cloned().collect();
            h.release_write(cell);
            for l in trace { e.note(format!("BA engine: {}", l)); }
            e.note(format!("BA in-memory locks through the concurrent host: {} of 2 of T's keys committed at 12505", committed));
        }

        // BB. [PL-8c] the in-memory table lost at a step-down (sequential drivers): T (12700) locks mz0 and mz1 into the
        //     table; the leader steps down and the table is gone with no write (`drive_lose_mem_locks`: a
        //     `PessimisticRollback` of T at each key). U (12710) then writes mz1 and commits at 12715. T's pessimistic
        //     prewrite amends mz0 (no newer version: the lock taken then) and is refused at mz1 (U's commit is newer than T's
        //     `for_update_ts`: `WriteConflict`) — the lost lock costs T a retry, never a wrong commit.
        {
            fresh_cm_epoch();
            e.mem_on = true;
            e.mem_cap = 16;
            acquire_into_table(&mut e, "mz0", &["mz0", "mz1"], 12700, 12700);
            e.note(format!("BB before the step-down: mz0 {}; mz1 {}; table {} keys", lock_note(&e, "mz0"), lock_note(&e, "mz1"), e.mem.len()));
            drive_lose_mem_locks(&mut e);
            e.mem_on = false;
            e.note(format!("BB after the step-down: mz0 {}; mz1 {}; table {} keys", lock_note(&e, "mz0"), lock_note(&e, "mz1"), e.mem.len()));
            prewrite_direct(&mut e, &["mz1"], 12710);
            let mut s0 = Statistics::default();
            let r = drive_read_after_effect(&mut e, commit_cmd(&["mz1"], 12710, 12715), ctx(&lm, &mut s0, &cache), &shared_cm(), key("mz1"), TimeStamp::new(12720));
            report("BB U commits mz1@12710->12715 then reads it@12720", &mut e, r.map(|v| format!("read {:?}", v.map(|b| String::from_utf8_lossy(&b).to_string()))).map_err(|x| format!("{}", x)));
            let mut s1 = Statistics::default();
            let r = drive_prewrite_pess(&mut e, prewrite_pess_cmd(&["mz0"], 12700, 12700), ctx(&lm, &mut s1, &cache));
            report("BB T's pessimistic prewrite of mz0@12700 (its lock lost: the amend)", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            let mut s2 = Statistics::default();
            let r = drive_prewrite_pess(&mut e, prewrite_pess_cmd(&["mz1"], 12700, 12700), ctx(&lm, &mut s2, &cache));
            report("BB T's pessimistic prewrite of mz1@12700 (its lock lost, U committed since)", &mut e, r.map(|_| "ok".to_string()).map_err(|x| format!("{}", x)));
            e.note(format!("BB mz0 {}; mz1 {}; mz1 commits {}", lock_note(&e, "mz0"), lock_note(&e, "mz1"), commit_ts_note(&e, "mz1")));
        }

        e.trace
    }
}

fn main() {
    for line in scenarios::run_all() { println!("{}", line); }
}
