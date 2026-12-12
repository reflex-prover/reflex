//! Port of TiKV `src/storage/mvcc/reader/point_getter.rs` (pinned: third_party/tikv.lock, v8.5.8).
//! Seeded verbatim by scripts/port_seed_tikv.py (import re-anchoring, dropping the thiserror
//! derive and the declarations of unported modules only); every further edit is logged in
//! docs/ghost-log/tikv/port-audit.md.

// Copyright 2019 TiKV Project Authors. Licensed under Apache-2.0.

// #[PerformanceCriticalPath
use std::borrow::Cow;
use vstd::prelude::*;
use crate::ports::tikv::surface::codec::{is_encoded, with_ts, ts_of, user_of, lex_lt, axiom_with_ts, axiom_with_ts_order_same, axiom_with_ts_order_diff};
use crate::ports::tikv::surface::views::{MvccView, view_ok, lock_at, write_at, has_version, cf_of, least_ge, least_gt, axiom_least_ge, axiom_least_gt, restrict, no_data_below, fence_target};
use crate::ports::tikv::storage::mvcc::reader::{is_newest_data, is_data, newest_loop, lemma_seek_miss, lemma_newest_found, lemma_restrict_none};
use crate::ports::tikv::storage::kv::cursor::{cur_cf, cur_pos, cur_prefix, seek_result, next_result, cb_view, cb_cf, cb_lower, cb_upper, cb_prefix};
use crate::ports::tikv::txn_types::{ts_set_has, lock_lets_through, write_ref_is};
use crate::ports::tikv::shims::resource_metering::record_read_keys;
use crate::ports::tikv::shims::engine_traits::{CF_DEFAULT, CF_LOCK, CF_WRITE};
use crate::ports::tikv::shims::kvproto::kvrpcpb::{IsolationLevel, WriteConflictReason};
use crate::ports::tikv::storage::kv::SEEK_BOUND;
use crate::ports::tikv::txn_types::{
    Key, LastChange, Lock, LockType, TimeStamp, TsSet, Value, ValueEntry, WriteRef, WriteType,
};

use crate::ports::tikv::storage::{
    kv::{Cursor, CursorBuilder, ScanMode, Snapshot, Statistics},
    mvcc::{ErrorInner::WriteConflict, NewerTsCheckState, Result, default_not_found_error},
    need_check_locks,
};

/// `PointGetter` factory.
verus! { // [port, T-slice] the point read, with its certificate (`coupling.md` §3, the point read)

broadcast use axiom_with_ts, axiom_least_ge, axiom_least_gt;

/// [T-slice] The getter under the gate (`gate.md` G6): a snapshot-isolation read below the maximum timestamp, no
/// bypass or access locks, no newer-data check; its write cursor walks the snapshot's CF_WRITE with prefix seeks.
pub open spec fn pg_gate<S: Snapshot>(pg: PointGetter<S>) -> bool {
    &&& pg.isolation_level == IsolationLevel::Si
    &&& pg.met_newer_ts_data == NewerTsCheckState::Unknown
    &&& pg.ts.0 < u64::MAX
    &&& forall|t: TimeStamp| !(#[trigger] ts_set_has(pg.bypass_locks, t))
    &&& forall|t: TimeStamp| !(#[trigger] ts_set_has(pg.access_locks, t))
    &&& cur_cf(pg.write_cursor) == pg.snapshot.mvcc_view().write && cur_prefix(pg.write_cursor)
    // [PL-8] the in-memory table holds pessimistic locks alone (a read does not see them and need not: they let it through)
    &&& crate::ports::tikv::surface::views::mem_ok(pg.snapshot.mvcc_view(), pg.snapshot.mem_keys())
}

/// The getter after a read: the same snapshot and parameters (the cursor moved, the statistics grew).
pub open spec fn pg_frame<S: Snapshot>(a: PointGetter<S>, b: PointGetter<S>) -> bool {
    &&& b.snapshot == a.snapshot && b.omit_value == a.omit_value && b.isolation_level == a.isolation_level
    &&& b.ts == a.ts && b.bypass_locks == a.bypass_locks && b.access_locks == a.access_locks
    &&& b.met_newer_ts_data == a.met_newer_ts_data
    &&& cur_cf(b.write_cursor) == cur_cf(a.write_cursor) && cur_prefix(b.write_cursor) == cur_prefix(a.write_cursor)
}

/// The value an entry carries.
pub open spec fn entry_value(e: Option<ValueEntry>) -> Option<Value> {
    match e { Some(e) => Some(e.value), None => None }
}

/// What a read reports: `Some` is the newest data version's value when it is a `Put` (its short value, or the
/// default CF's entry at its start timestamp; empty when values are omitted); `None` when the newest data version
/// at or below the read timestamp is a `Delete`, or there is none. The spec's `Read.writer` is that version's start
/// timestamp (0 when there is none).
pub open spec fn read_value_ok(v: MvccView, kb: Seq<u8>, ts: int, omit: bool, r: Option<Value>) -> bool {
    match r {
        Some(val) => exists|c: int| #[trigger] is_newest_data(v, kb, ts, c) && {
            let w = write_at(v, kb, c).unwrap();
            &&& w.write_type == WriteType::Put
            &&& (omit ==> val@.len() == 0)
            &&& (!omit && w.short_value is Some ==> val@ == w.short_value.unwrap()@)
            &&& (!omit && w.short_value is None ==>
                v.default.dom().contains(with_ts(kb, w.start_ts.0 as int)) && val@ == v.default[with_ts(kb, w.start_ts.0 as int)])
        },
        None => (exists|c: int| #[trigger] is_newest_data(v, kb, ts, c) && write_at(v, kb, c).unwrap().write_type == WriteType::Delete)
            || no_data_below(v, kb, ts),
    }
}

/// The lock the read saw let it through (`lock_lets_through`, snapshot isolation): the spec's `readable`.
pub open spec fn read_lock_ok(v: MvccView, key: Key, ts: TimeStamp, bypass: TsSet) -> bool {
    lock_at(v, key.0@) is Some ==> lock_lets_through(lock_at(v, key.0@).unwrap(), key, ts, bypass, false)
}

/// A prefix seek to `with_ts(kb, ts)` that found `pos`: the newest version of `kb` at or below `ts`.
pub proof fn lemma_seek_found(v: MvccView, kb: Seq<u8>, ts: int, pos: Seq<u8>)
    requires view_ok(v), is_encoded(kb), least_ge(v.write, with_ts(kb, ts)) == Some(pos), user_of(pos) == kb,
    ensures
        ts_of(pos) is Some, pos == with_ts(kb, ts_of(pos).unwrap()), has_version(v, kb, ts_of(pos).unwrap()),
        ts_of(pos).unwrap() <= ts,
        forall|t: int| #[trigger] has_version(v, kb, t) && t <= ts ==> t <= ts_of(pos).unwrap(),
{
    let target = with_ts(kb, ts);
    assert(v.write.dom().contains(pos));
    let c0 = ts_of(pos).unwrap();
    assert(pos == with_ts(kb, c0));
    assert(!lex_lt(pos, target));
    axiom_with_ts_order_same(kb, c0, ts);
    assert forall|t: int| #[trigger] has_version(v, kb, t) && t <= ts implies t <= c0 by {
        axiom_with_ts_order_same(kb, t, ts);
        assert(!lex_lt(with_ts(kb, t), target));
        assert(!lex_lt(with_ts(kb, t), pos));
        axiom_with_ts_order_same(kb, t, c0);
    }
}

/// The cursor stepped (`next` under prefix seek) from version `c` of `kb` to `pos`: the next older version, none in
/// between.
pub proof fn lemma_next_version(v: MvccView, kb: Seq<u8>, c: int, pos: Seq<u8>)
    requires view_ok(v), is_encoded(kb), has_version(v, kb, c), least_gt(v.write, with_ts(kb, c)) == Some(pos), user_of(pos) == kb,
    ensures
        ts_of(pos) is Some, pos == with_ts(kb, ts_of(pos).unwrap()), has_version(v, kb, ts_of(pos).unwrap()),
        ts_of(pos).unwrap() < c,
        forall|t: int| #[trigger] has_version(v, kb, t) && t < c ==> t <= ts_of(pos).unwrap(),
{
    let p = with_ts(kb, c);
    assert(v.write.dom().contains(pos));
    let c2 = ts_of(pos).unwrap();
    assert(pos == with_ts(kb, c2));
    assert(lex_lt(p, pos));
    axiom_with_ts_order_same(kb, c, c2);
    assert forall|t: int| #[trigger] has_version(v, kb, t) && t < c implies t <= c2 by {
        axiom_with_ts_order_same(kb, c, t);
        assert(lex_lt(p, with_ts(kb, t)));
        assert(!lex_lt(with_ts(kb, t), pos));
        axiom_with_ts_order_same(kb, t, c2);
    }
}

/// The cursor found no next key of `kb` (prefix seek): no version of `kb` below `c`.
pub proof fn lemma_next_miss(v: MvccView, kb: Seq<u8>, c: int, cf: Map<Seq<u8>, Seq<u8>>, prefix: bool)
    requires
        view_ok(v), is_encoded(kb), has_version(v, kb, c), cf == v.write,
        least_gt(cf, with_ts(kb, c)) is None
            || (prefix && user_of(least_gt(cf, with_ts(kb, c)).unwrap()) != user_of(with_ts(kb, c))),
    ensures forall|t: int| #[trigger] has_version(v, kb, t) ==> t >= c,
{
    let p = with_ts(kb, c);
    axiom_with_ts(kb, c);
    assert forall|t: int| #[trigger] has_version(v, kb, t) implies t >= c by {
        if t < c {
            let q = with_ts(kb, t);
            assert(cf.dom().contains(q));
            axiom_with_ts_order_same(kb, c, t);
            assert(lex_lt(p, q));
            if least_gt(cf, p) is None {
                assert(!lex_lt(p, q));
            } else {
                let pos = least_gt(cf, p).unwrap();
                assert(!lex_lt(q, pos));
                assert(v.write.dom().contains(pos));
                let k2 = user_of(pos);
                let c2 = ts_of(pos).unwrap();
                assert(pos == with_ts(k2, c2));
                assert(is_encoded(k2));
                assert(k2 != kb);
                axiom_with_ts_order_diff(kb, c, k2, c2);
                axiom_with_ts_order_diff(kb, t, k2, c2);
                assert(lex_lt(p, pos));
                assert(lex_lt(kb, k2));
                assert(lex_lt(q, pos));
            }
        }
    }
}

/// [port, T-slice, T9-call] `value.to_vec()`: a copy of the bytes (vstd has no `[T]::to_vec` spec).
#[verifier::external_body]
fn bytes_to_vec(b: &[u8]) -> (r: Vec<u8>)
    ensures r@ == b@
{
    b.to_vec()
}

/// [port, T-slice, T9-call] `a >= b` on byte slices (the near-seek path, outside the gate).
#[verifier::external_body]
fn slice_ge(a: &[u8], b: &[u8]) -> bool {
    a >= b
}

/// [port, T-slice, T9-call] the `WriteConflict { .. }.into()` of an RC-check-TS read (outside the gate).
#[verifier::external_body]
fn rc_check_ts_conflict_error(ts: TimeStamp, key_commit_ts: TimeStamp, cursor_key: &[u8]) -> crate::ports::tikv::storage::mvcc::Error {
    WriteConflict {
        start_ts: ts,
        conflict_start_ts: Default::default(),
        conflict_commit_ts: key_commit_ts,
        key: cursor_key.into(),
        primary: vec![],
        reason: WriteConflictReason::RcCheckTs,
    }
    .into()
}

// [port, T-slice, T9-vis] the fields are `pub` so that the specifications can read them
pub struct PointGetterBuilder<S: Snapshot> {
    pub snapshot: S,
    pub fill_cache: bool,
    pub omit_value: bool,
    pub isolation_level: IsolationLevel,
    pub ts: TimeStamp,
    pub bypass_locks: TsSet,
    pub access_locks: TsSet,
    pub check_has_newer_ts_data: bool,
}

impl<S: Snapshot> PointGetterBuilder<S> {
    /// Initialize a new `PointGetterBuilder`.
    pub fn new(snapshot: S, ts: TimeStamp) -> (r: Self)
        ensures
            r.snapshot == snapshot, r.ts == ts, r.fill_cache, !r.omit_value, r.isolation_level == IsolationLevel::Si,
            !r.check_has_newer_ts_data,
            forall|t: TimeStamp| !(#[trigger] ts_set_has(r.bypass_locks, t)),
            forall|t: TimeStamp| !(#[trigger] ts_set_has(r.access_locks, t)),
    {
        Self {
            snapshot,
            fill_cache: true,
            omit_value: false,
            isolation_level: IsolationLevel::Si,
            ts,
            bypass_locks: Default::default(),
            access_locks: Default::default(),
            check_has_newer_ts_data: false,
        }
    }

    /// Set whether or not read operations should fill the cache.
    ///
    /// Defaults to `true`.
    #[inline]
    #[must_use]
    pub fn fill_cache(mut self, fill_cache: bool) -> (r: Self)
        ensures r == (PointGetterBuilder { fill_cache: fill_cache, ..self })
    {
        self.fill_cache = fill_cache;
        self
    }

    /// Set whether values of the user key should be omitted. When `omit_value`
    /// is `true`, the length of returned value will be 0.
    ///
    /// Previously this option is called `key_only`.
    ///
    /// Defaults to `false`.
    #[inline]
    #[must_use]
    pub fn omit_value(mut self, omit_value: bool) -> (r: Self)
        ensures r == (PointGetterBuilder { omit_value: omit_value, ..self })
    {
        self.omit_value = omit_value;
        self
    }

    /// Set the isolation level.
    ///
    /// Defaults to `IsolationLevel::Si`.
    #[inline]
    #[must_use]
    pub fn isolation_level(mut self, isolation_level: IsolationLevel) -> (r: Self)
        ensures r == (PointGetterBuilder { isolation_level: isolation_level, ..self })
    {
        self.isolation_level = isolation_level;
        self
    }

    /// Set a set to locks that the reading process can bypass.
    ///
    /// Defaults to none.
    #[inline]
    #[must_use]
    pub fn bypass_locks(mut self, locks: TsSet) -> (r: Self)
        ensures r == (PointGetterBuilder { bypass_locks: locks, ..self })
    {
        self.bypass_locks = locks;
        self
    }

    /// Set a set to locks that the reading process can access their values.
    ///
    /// Defaults to none.
    #[inline]
    #[must_use]
    pub fn access_locks(mut self, locks: TsSet) -> (r: Self)
        ensures r == (PointGetterBuilder { access_locks: locks, ..self })
    {
        self.access_locks = locks;
        self
    }

    /// Check whether there is data with newer ts. The result of
    /// `met_newer_ts_data` is Unknown if this option is not set.
    ///
    /// Default is false.
    #[inline]
    #[must_use]
    pub fn check_has_newer_ts_data(mut self, enabled: bool) -> (r: Self)
        ensures r == (PointGetterBuilder { check_has_newer_ts_data: enabled, ..self })
    {
        self.check_has_newer_ts_data = enabled;
        self
    }

    /// Build `PointGetter` from the current configuration.
    pub fn build(self) -> (r: Result<PointGetter<S>>)
        ensures r is Ok ==> {
            let pg = r.unwrap();
            &&& pg.snapshot == self.snapshot && pg.omit_value == self.omit_value && pg.isolation_level == self.isolation_level
            &&& pg.ts == self.ts && pg.bypass_locks == self.bypass_locks && pg.access_locks == self.access_locks
            &&& pg.met_newer_ts_data == (if self.check_has_newer_ts_data { NewerTsCheckState::NotMetYet } else { NewerTsCheckState::Unknown })
            &&& cur_cf(pg.write_cursor) == self.snapshot.mvcc_view().write && cur_prefix(pg.write_cursor)
        },
    {
        let write_cursor = CursorBuilder::new(&self.snapshot, CF_WRITE)
            .fill_cache(self.fill_cache)
            .prefix_seek(true)
            .scan_mode(ScanMode::Mixed)
            .build()?;
        proof {
            assert(CF_WRITE@ != CF_LOCK@);
            lemma_restrict_none(self.snapshot.mvcc_view().write);
        }
        Ok(PointGetter {
            snapshot: self.snapshot,
            omit_value: self.omit_value,
            isolation_level: self.isolation_level,
            ts: self.ts,
            bypass_locks: self.bypass_locks,
            access_locks: self.access_locks,
            met_newer_ts_data: if self.check_has_newer_ts_data {
                NewerTsCheckState::NotMetYet
            } else {
                NewerTsCheckState::Unknown
            },

            statistics: Statistics::default(),

            write_cursor,
        })
    }
}

/// This struct can be used to get the value of user keys. Internally, rollbacks
/// are ignored and smaller version will be tried. If the isolation level is Si,
/// locks will be checked first.
///
/// Use `PointGetterBuilder` to build `PointGetter`.
// [port, T-slice, T9-vis] the fields are `pub` so that the specifications can read them
pub struct PointGetter<S: Snapshot> {
    pub snapshot: S,
    pub omit_value: bool,
    pub isolation_level: IsolationLevel,
    pub ts: TimeStamp,
    pub bypass_locks: TsSet,
    pub access_locks: TsSet,
    pub met_newer_ts_data: NewerTsCheckState,
    pub statistics: Statistics,
    pub write_cursor: Cursor<S::Iter>,
}

impl<S: Snapshot> PointGetter<S> {
    /// Take out and reset the statistics collected so far.
    #[inline]
    pub fn take_statistics(&mut self) -> (r: Statistics)
        ensures pg_frame(*old(self), *self), r == old(self).statistics,
    {
        std::mem::take(&mut self.statistics)
    }

    /// Whether we met newer ts data.
    /// The result is always `Unknown` if `check_has_newer_ts_data` is not set.
    #[inline]
    pub fn met_newer_ts_data(&self) -> (r: NewerTsCheckState)
        ensures r == self.met_newer_ts_data
    {
        self.met_newer_ts_data
    }

    /// Get the value of a user key.
    #[inline]
    pub fn get(&mut self, user_key: &Key) -> (r: Result<Option<Value>>)
        requires pg_gate(*old(self)), view_ok(old(self).snapshot.mvcc_view()), is_encoded(user_key.0@),
        ensures
            pg_frame(*old(self), *self), pg_gate(*self),
            r is Ok ==> read_lock_ok(self.snapshot.mvcc_view(), *user_key, self.ts, self.bypass_locks)
                && read_value_ok(self.snapshot.mvcc_view(), user_key.0@, self.ts.0 as int, self.omit_value, r.unwrap()),
    {
        match self.get_entry(user_key, false)? {
            Some(entry) => Ok(Some(entry.value)),
            None => Ok(None),
        }
    }

    /// Get the value entry of a user key.
    ///
    /// If `load_commit_ts` is true, the commit timestamp will be present in
    /// the return `ValueEntry`, otherwise `ValueEntry.CommitTS` will be `None`.
    /// The access_locks will be skipped if `load_commit_ts` is true to ensure a
    /// valid commit timestamp can be fetched, so, set it to false if you
    /// don't need commit_ts to reduce unnecessary performance overhead.
    #[inline]
    pub fn get_entry(
        &mut self,
        user_key: &Key,
        load_commit_ts: bool,
    ) -> (r: Result<Option<ValueEntry>>)
        requires pg_gate(*old(self)), view_ok(old(self).snapshot.mvcc_view()), is_encoded(user_key.0@),
        ensures
            pg_frame(*old(self), *self), pg_gate(*self),
            r is Ok ==> read_lock_ok(self.snapshot.mvcc_view(), *user_key, self.ts, self.bypass_locks)
                && read_value_ok(self.snapshot.mvcc_view(), user_key.0@, self.ts.0 as int, self.omit_value, entry_value(r.unwrap())),
    {
        fail_point!("point_getter_get");
        if need_check_locks(self.isolation_level) {
            if let Some(lock) = self.load_and_check_lock(user_key, !load_commit_ts)? {
                assert!(!load_commit_ts); // [port, T-slice, T3] `debug_assert!` (the arm is dead under the gate: no access locks)
                // [port, T-slice, T3] `.map(|o| o.map(ValueEntry::from_value))` as matches (no closures)
                return match self.load_data_from_lock(user_key, lock) {
                    Ok(o) => Ok(match o { Some(v) => Some(ValueEntry::from_value(v)), None => None }),
                    Err(e) => Err(e),
                };
            }
        }
        self.load_data(user_key, load_commit_ts)
    }

    /// Get a lock of a user key in the lock CF. If lock exists, it will be
    /// checked to see whether it conflicts with the given `ts` and return
    /// an error if so. If the lock is in access_locks, it will be returned
    /// and caller can read through it.
    ///
    /// In common cases we expect to get nothing in lock cf. Using a `get_cf`
    /// instead of `seek` is fast in such cases due to no need for RocksDB
    /// to continue move and skip deleted entries until find a user key.
    ///
    /// If `extract_access_lock` is true, this method will return the `Lock` if
    /// its start_ts is in the access_locks; otherwise, all locks should be
    /// regarded as a conflict ignoring the access_locks setting.
    /// Sometimes we need to set `extract_access_lock` to false because we need
    /// the commit timestamp to construct the `ValueEntry`, and the commit
    /// timestamp is not stored in the lock.
    /// For other cases, we can set `extract_access_lock` to true to avoid
    /// unnecessary performance overhead.
    fn load_and_check_lock(
        &mut self,
        user_key: &Key,
        extract_access_lock: bool,
    ) -> (r: Result<Option<Lock>>)
        requires pg_gate(*old(self)), view_ok(old(self).snapshot.mvcc_view()),
        ensures
            pg_frame(*old(self), *self), pg_gate(*self),
            r is Ok ==> r.unwrap() is None && read_lock_ok(self.snapshot.mvcc_view(), *user_key, self.ts, self.bypass_locks),
    {
        let ghost v = self.snapshot.mvcc_view();
        self.statistics.lock.get += 1;
        let lock_value = self.snapshot.get_cf(CF_LOCK, user_key)?;
        proof {
            assert(CF_LOCK@ != CF_WRITE@ && CF_LOCK@ != CF_DEFAULT@);
            // [PL-8] a direct CF_LOCK read: the effective lock column but for the in-memory table's keys, which hold
            // pessimistic locks (`mem_ok`), and a pessimistic lock lets every read through
            let mem = self.snapshot.mem_keys();
            if mem.contains(user_key.0@) {
                assert(lock_at(v, user_key.0@) is Some && lock_at(v, user_key.0@).unwrap().lock_type == LockType::Pessimistic);
                assert(read_lock_ok(v, *user_key, self.ts, self.bypass_locks));
                assert(!v.lock.remove_keys(mem).dom().contains(user_key.0@));
            } else {
                assert(v.lock.remove_keys(mem).get(user_key.0@) == v.lock.get(user_key.0@));
            }
        }
        if let Some(ref lock_value) = lock_value {
            let lock_or_shared_locks = crate::ports::tikv::txn_types::parse_lock(lock_value)?;

            if self.met_newer_ts_data == NewerTsCheckState::NotMetYet {
                self.met_newer_ts_data = NewerTsCheckState::Met;
            }
            if let Err(e) = crate::ports::tikv::txn_types::check_ts_conflict(
                Cow::Borrowed(&lock_or_shared_locks),
                user_key,
                self.ts,
                &self.bypass_locks,
                self.isolation_level,
            ) {
                let lock = lock_or_shared_locks
                    .left()
                    .expect("Err result only for single lock");
                self.statistics.lock.processed_keys += 1;
                if extract_access_lock && self.access_locks.contains(lock.ts) {
                    return Ok(Some(lock));
                }
                Err(e.into())
            } else {
                Ok(None)
            }
        } else {
            Ok(None)
        }
    }

    /// Load the value.
    ///
    /// First, a correct version info in the Write CF will be sought. Then,
    /// value will be loaded from Default CF if necessary.
    ///
    /// If `load_commit_ts` is true, the commit timestamp will be present in
    /// the return `ValueEntry`, otherwise it will be `None`.
    /// The access_locks will be skipped if `load_commit_ts` is true to ensure a
    /// valid commit timestamp can be fetched, so, set it to false if you
    /// don't need commit_ts to reduce unnecessary performance overhead.
    fn load_data(&mut self, user_key: &Key, load_commit_ts: bool) -> (r: Result<Option<ValueEntry>>)
        requires pg_gate(*old(self)), view_ok(old(self).snapshot.mvcc_view()), is_encoded(user_key.0@),
        ensures
            pg_frame(*old(self), *self), pg_gate(*self),
            r is Ok ==> read_value_ok(self.snapshot.mvcc_view(), user_key.0@, self.ts.0 as int, self.omit_value, entry_value(r.unwrap())),
    {
        let ghost v = self.snapshot.mvcc_view();
        let ghost kb = user_key.0@;
        let ghost ts = self.ts.0 as int;
        let mut use_near_seek = false;
        let mut seek_key = user_key.clone();
        if self.met_newer_ts_data == NewerTsCheckState::NotMetYet
            || self.isolation_level == IsolationLevel::RcCheckTs
        {
            seek_key = seek_key.append_ts(TimeStamp::max());
            if !self
                .write_cursor
                .seek(&seek_key, &mut self.statistics.write)?
            {
                return Ok(None);
            }
            seek_key = seek_key.truncate_ts()?;
            use_near_seek = true;

            let cursor_key = self.write_cursor.key(&mut self.statistics.write);
            // No need to compare user key because it uses prefix seek.
            let key_commit_ts = Key::decode_ts_from(cursor_key)?;
            if key_commit_ts > self.ts {
                if self.met_newer_ts_data == NewerTsCheckState::NotMetYet {
                    self.met_newer_ts_data = NewerTsCheckState::Met;
                }
                if self.isolation_level == IsolationLevel::RcCheckTs {
                    // [port, T-slice, T9-call] the `WriteConflict { .. }.into()` literal (RC-check-TS reads are outside the gate)
                    return Err(rc_check_ts_conflict_error(self.ts, key_commit_ts, cursor_key));
                }
            }
        }

        seek_key = seek_key.append_ts(self.ts);
        let data_found = if use_near_seek {
            // [port, T-slice, T9-call] `>=` on byte slices (the near-seek path is outside the gate)
            if slice_ge(self.write_cursor.key(&mut self.statistics.write), seek_key.as_encoded().as_slice())
            {
                true
            } else {
                self.write_cursor
                    .near_seek(&seek_key, &mut self.statistics.write)?
            }
        } else {
            self.write_cursor
                .seek(&seek_key, &mut self.statistics.write)?
        };
        if !data_found {
            proof {
                lemma_seek_miss(v, kb, ts, cur_cf(self.write_cursor), cur_prefix(self.write_cursor));
                assert(no_data_below(v, kb, ts));
            }
            return Ok(None);
        }
        proof {
            axiom_with_ts(kb, ts);
            assert(seek_key.0@ == with_ts(kb, ts));
            assert(user_of(cur_pos(self.write_cursor).unwrap()) == kb);
            lemma_seek_found(v, kb, ts, cur_pos(self.write_cursor).unwrap());
        }
        let ghost mut c: int = ts_of(cur_pos(self.write_cursor).unwrap()).unwrap();
        let mut write = WriteRef::parse(self.write_cursor.value(&mut self.statistics.write))?;
        let mut loaded_write_commit_ts = None;
        let mut owned_value: Vec<u8> = Vec::new(); // To work around lifetime problem [port, T-slice, T3] initialized (the verifier has no deferred initialization)
        loop
            invariant
                pg_gate(*self), pg_frame(*old(self), *self), view_ok(v), v == self.snapshot.mvcc_view(),
                is_encoded(kb), kb == user_key.0@, ts == self.ts.0 as int,
                cur_pos(self.write_cursor) == Some(with_ts(kb, c)), has_version(v, kb, c), c <= ts,
                forall|t: int| #[trigger] has_version(v, kb, t) && c < t <= ts ==> !is_data(write_at(v, kb, t).unwrap()),
                write_ref_is(write, write_at(v, kb, c).unwrap()),
                loaded_write_commit_ts is None,
            decreases c,
        {
            proof {
                assert(v.write.dom().contains(with_ts(kb, c)));
                assert(write.last_change == LastChange::Unknown);
                assert(0 < c);
                // [T3b-5] a GC fence names a data version above `c`, hence above `ts` (the versions between are not data)
                if write.gc_fence is Some && write.gc_fence.unwrap().0 != 0 {
                    let c2 = write.gc_fence.unwrap().0 as int;
                    assert(user_of(with_ts(kb, c)) == kb && ts_of(with_ts(kb, c)) == Some(c));
                    assert(fence_target(v, kb, c, c2));
                    assert(c2 > ts);
                }
            }
            if !write.check_gc_fence_as_latest_version(self.ts) {
                return Ok(None);
            }
            match write.write_type {
                WriteType::Put => {
                    proof { lemma_newest_found(v, kb, ts, c, c); }
                    let key_commit_ts = if load_commit_ts {
                        if let Some(ts) = loaded_write_commit_ts {
                            Some(ts)
                        } else {
                            let cursor_key = self.write_cursor.key(&mut self.statistics.write);
                            Some(Key::decode_ts_from(cursor_key)?)
                        }
                    } else {
                        None
                    };
                    self.statistics.write.processed_keys += 1;
                    crate::ports::tikv::shims::resource_metering::record_read_keys(1);

                    if self.omit_value {
                        return Ok(Some(ValueEntry::new(vec![], key_commit_ts)));
                    }
                    match write.short_value {
                        Some(value) => {
                            // [port, T-slice, T3] `+` on the two lengths wraps (statistics; release builds carry no overflow check)
                            self.statistics.processed_size += user_key.len().wrapping_add(value.len());
                            return Ok(Some(ValueEntry::new(bytes_to_vec(value), key_commit_ts))); // [port, T-slice, T9-call] `value.to_vec()`
                        }
                        None => {
                            let start_ts = write.start_ts;
                            let value = self.load_data_from_default_cf(start_ts, user_key)?;
                            self.statistics.processed_size += user_key.len().wrapping_add(value.len()); // [port, T-slice, T3] wraps
                            return Ok(Some(ValueEntry::new(value, key_commit_ts)));
                        }
                    }
                }
                WriteType::Delete => {
                    proof { lemma_newest_found(v, kb, ts, c, c); }
                    return Ok(None);
                }
                WriteType::Lock | WriteType::Rollback => {
                    match write.last_change {
                        LastChange::NotExist => {
                            return Ok(None);
                        }
                        LastChange::Exist {
                            last_change_ts: commit_ts,
                            estimated_versions_to_last_change,
                        } if estimated_versions_to_last_change >= SEEK_BOUND => {
                            let key_with_ts = user_key.clone().append_ts(commit_ts);
                            match self.snapshot.get_cf(CF_WRITE, &key_with_ts)? {
                                Some(v) => owned_value = v,
                                None => return Ok(None),
                            }
                            loaded_write_commit_ts = Some(commit_ts);
                            self.statistics.write.get += 1;
                            write = WriteRef::parse(&owned_value)?;
                            assert!(
                                write.write_type == WriteType::Put
                                    || write.write_type == WriteType::Delete,
                                "Write record pointed by last_change_ts {} should be Put or Delete, but got {:?}",
                                commit_ts,
                                write.write_type,
                            );
                            continue;
                        }
                        _ => {
                            // Continue iterate next `write`.
                        }
                    }
                }
            }

            let ghost c_prev = c;
            if !self.write_cursor.next(&mut self.statistics.write) {
                proof {
                    lemma_next_miss(v, kb, c_prev, cur_cf(self.write_cursor), cur_prefix(self.write_cursor));
                    assert forall|t: int| #[trigger] has_version(v, kb, t) && t <= ts implies !is_data(write_at(v, kb, t).unwrap()) by {
                        if t > c_prev { assert(!is_data(write_at(v, kb, t).unwrap())); }
                        else { assert(t == c_prev); }
                    }
                    assert(no_data_below(v, kb, ts));
                }
                return Ok(None);
            }
            proof {
                let pos = cur_pos(self.write_cursor).unwrap();
                lemma_next_version(v, kb, c_prev, pos);
                c = ts_of(pos).unwrap();
            }
            loaded_write_commit_ts = None;
            write = WriteRef::parse(self.write_cursor.value(&mut self.statistics.write))?;
        }
    }

    /// Load the value from default CF.
    ///
    /// We assume that mostly the keys given to batch get keys are not very
    /// close to each other. `near_seek` will likely fall back to `seek` in
    /// such scenario, which takes 2x time compared to `get_cf`. Thus we use
    /// `get_cf` directly here.
    fn load_data_from_default_cf(
        &mut self,
        write_start_ts: TimeStamp,
        user_key: &Key,
    ) -> (r: Result<Value>)
        ensures
            pg_frame(*old(self), *self), pg_gate(*old(self)) ==> pg_gate(*self),
            r is Ok ==> self.snapshot.mvcc_view().default.dom().contains(with_ts(user_key.0@, write_start_ts.0 as int))
                && r.unwrap()@ == self.snapshot.mvcc_view().default[with_ts(user_key.0@, write_start_ts.0 as int)],
    {
        proof { assert(CF_DEFAULT@ != CF_LOCK@ && CF_DEFAULT@ != CF_WRITE@); }
        self.statistics.data.get += 1;
        // TODO: We can avoid this clone.
        let value = self
            .snapshot
            .get_cf(CF_DEFAULT, &user_key.clone().append_ts(write_start_ts))?;

        if let Some(value) = value {
            self.statistics.data.processed_keys += 1;
            Ok(value)
        } else {
            Err(default_not_found_error(
                user_key.clone().append_ts(write_start_ts).into_encoded(),
                "load_data_from_default_cf",
            ))
        }
    }

    /// Load the value from the lock.
    ///
    /// The lock belongs to a committed transaction and its commit_ts <= read's
    /// start_ts.
    #[verifier::external_body] // [port, T-slice] reading through an access lock: outside the gate (no access locks; signature level)
    fn load_data_from_lock(&mut self, user_key: &Key, lock: Lock) -> Result<Option<Value>> {
        debug_assert!(lock.ts < self.ts && lock.min_commit_ts <= self.ts);
        match lock.lock_type {
            LockType::Put => {
                if self.omit_value {
                    return Ok(Some(vec![]));
                }
                match lock.short_value {
                    Some(value) => {
                        // Value is carried in `lock`.
                        self.statistics.processed_size += user_key.len() + value.len();
                        Ok(Some(value.to_vec()))
                    }
                    None => {
                        let value = self.load_data_from_default_cf(lock.ts, user_key)?;
                        self.statistics.processed_size += user_key.len() + value.len();
                        Ok(Some(value))
                    }
                }
            }
            LockType::Delete => Ok(None),
            LockType::Lock | LockType::Pessimistic | LockType::Shared => {
                // Only when fails to call `crate::ports::tikv::txn_types::check_ts_conflict()`, the function is
                // called, so it's unreachable here.
                unreachable!()
            }
        }
    }
}

} // verus!

#[cfg(test)]
mod tests {

    use crate::ports::tikv::shims::engine_rocks::ReadPerfInstant;
    use crate::ports::tikv::shims::kvproto::kvrpcpb::{Assertion, AssertionLevel, PrewriteRequestPessimisticAction::*};
    use crate::ports::tikv::shims::tidb_query_datatype::{
        crate::ports::tikv::shims::codec::row::v2::{
            RowSlice,
            encoder_for_test::{RowEncoder, prepare_cols_for_test},
        },
        expr::EvalContext,
    };
    use crate::ports::tikv::txn_types::SHORT_VALUE_MAX_LEN;

    use super::*;
    use crate::ports::tikv::storage::{
        kv::{CfStatistics, Engine, RocksEngine, TestEngineBuilder},
        mvcc::{Error, ErrorInner},
        txn::tests::{
            must_acquire_pessimistic_lock, must_cleanup_with_gc_fence, must_commit, must_gc,
            must_pessimistic_prewrite_delete, must_prewrite_delete, must_prewrite_lock,
            must_prewrite_put, must_prewrite_put_impl, must_rollback,
        },
    };

    fn new_point_getter<E: Engine>(engine: &mut E, ts: TimeStamp) -> PointGetter<E::Snap> {
        new_point_getter_with_iso(engine, ts, IsolationLevel::Si)
    }

    fn new_point_getter_with_iso<E: Engine>(
        engine: &mut E,
        ts: TimeStamp,
        iso_level: IsolationLevel,
    ) -> PointGetter<E::Snap> {
        let snapshot = engine.snapshot(Default::default()).unwrap();
        PointGetterBuilder::new(snapshot, ts)
            .isolation_level(iso_level)
            .build()
            .unwrap()
    }

    fn must_get_key<S: Snapshot>(point_getter: &mut PointGetter<S>, key: &[u8]) {
        assert!(point_getter.get(&Key::from_raw(key)).unwrap().is_some());
    }

    fn must_get_value<S: Snapshot>(point_getter: &mut PointGetter<S>, key: &[u8], prefix: &[u8]) {
        let val = point_getter.get(&Key::from_raw(key)).unwrap().unwrap();
        assert!(val.starts_with(prefix));
    }

    fn must_get_entry<S: Snapshot>(
        point_getter: &mut PointGetter<S>,
        key: &[u8],
        load_commit_ts: bool,
        prefix: &[u8],
        commit_ts_opt: Option<u64>,
    ) {
        let entry = point_getter
            .get_entry(&Key::from_raw(key), load_commit_ts)
            .unwrap()
            .unwrap();
        assert!(entry.value.starts_with(prefix));
        if load_commit_ts {
            let commit_ts = commit_ts_opt.unwrap().into();
            assert_eq!(entry.commit_ts, Some(commit_ts));
        } else {
            assert!(commit_ts_opt.is_none());
            assert!(entry.commit_ts.is_none());
        }
    }

    fn must_met_newer_ts_data<E: Engine>(
        engine: &mut E,
        getter_ts: impl Into<TimeStamp>,
        key: &[u8],
        value: &[u8],
        expected_met_newer_ts_data: bool,
    ) {
        let snapshot = engine.snapshot(Default::default()).unwrap();
        let ts = getter_ts.into();
        let mut point_getter = PointGetterBuilder::new(snapshot.clone(), ts)
            .isolation_level(IsolationLevel::Si)
            .check_has_newer_ts_data(true)
            .build()
            .unwrap();
        let val = point_getter.get(&Key::from_raw(key)).unwrap().unwrap();
        assert_eq!(val, value);
        let expected = if expected_met_newer_ts_data {
            NewerTsCheckState::Met
        } else {
            NewerTsCheckState::NotMetYet
        };
        assert_eq!(expected, point_getter.met_newer_ts_data());

        let mut point_getter = PointGetterBuilder::new(snapshot, ts)
            .isolation_level(IsolationLevel::Si)
            .check_has_newer_ts_data(false)
            .build()
            .unwrap();
        let val = point_getter.get(&Key::from_raw(key)).unwrap().unwrap();
        assert_eq!(val, value);
        assert_eq!(NewerTsCheckState::Unknown, point_getter.met_newer_ts_data());
    }

    fn must_get_none<S: Snapshot>(point_getter: &mut PointGetter<S>, key: &[u8]) {
        assert!(point_getter.get(&Key::from_raw(key)).unwrap().is_none());
    }

    fn must_get_err<S: Snapshot>(point_getter: &mut PointGetter<S>, key: &[u8]) {
        point_getter.get(&Key::from_raw(key)).unwrap_err();
    }

    fn must_get_entry_err<S: Snapshot>(
        point_getter: &mut PointGetter<S>,
        key: &[u8],
        load_commit_ts: bool,
    ) -> Error {
        point_getter
            .get_entry(&Key::from_raw(key), load_commit_ts)
            .unwrap_err()
    }

    fn assert_seek_next_prev(stat: &CfStatistics, seek: usize, next: usize, prev: usize) {
        assert_eq!(
            stat.seek, seek,
            "expect seek to be {}, got {}",
            seek, stat.seek
        );
        assert_eq!(
            stat.next, next,
            "expect next to be {}, got {}",
            next, stat.next
        );
        assert_eq!(
            stat.prev, prev,
            "expect prev to be {}, got {}",
            prev, stat.prev
        );
    }

    /// Builds a sample engine with the following data:
    /// LOCK    bar                     (commit at 11)
    /// PUT     bar     -> barvvv...    (commit at 5)
    /// PUT     box     -> boxvv....    (commit at 9)
    /// DELETE  foo1                    (commit at 9)
    /// PUT     foo1    -> foo1vv...    (commit at 3)
    /// LOCK    foo2                    (commit at 101)
    /// ...
    /// LOCK    foo2                    (commit at 23)
    /// LOCK    foo2                    (commit at 21)
    /// PUT     foo2    -> foo2vv...    (commit at 5)
    /// DELETE  xxx                     (commit at 7)
    /// PUT     zz       -> zvzv....    (commit at 103)
    fn new_sample_engine() -> RocksEngine {
        let suffix = "v".repeat(SHORT_VALUE_MAX_LEN + 1);
        let mut engine = TestEngineBuilder::new().build().unwrap();
        must_prewrite_put(
            &mut engine,
            b"foo1",
            &format!("foo1{}", suffix).into_bytes(),
            b"foo1",
            2,
        );
        must_commit(&mut engine, b"foo1", 2, 3);
        must_prewrite_put(
            &mut engine,
            b"foo2",
            &format!("foo2{}", suffix).into_bytes(),
            b"foo2",
            4,
        );
        must_prewrite_put(
            &mut engine,
            b"bar",
            &format!("bar{}", suffix).into_bytes(),
            b"foo2",
            4,
        );
        must_commit(&mut engine, b"foo2", 4, 5);
        must_commit(&mut engine, b"bar", 4, 5);
        must_prewrite_delete(&mut engine, b"xxx", b"xxx", 6);
        must_commit(&mut engine, b"xxx", 6, 7);
        must_prewrite_put(
            &mut engine,
            b"box",
            &format!("box{}", suffix).into_bytes(),
            b"box",
            8,
        );
        must_prewrite_delete(&mut engine, b"foo1", b"box", 8);
        must_commit(&mut engine, b"box", 8, 9);
        must_commit(&mut engine, b"foo1", 8, 9);
        must_prewrite_lock(&mut engine, b"bar", b"bar", 10);
        must_commit(&mut engine, b"bar", 10, 11);
        for i in 20..100 {
            if i % 2 == 0 {
                must_prewrite_lock(&mut engine, b"foo2", b"foo2", i);
                must_commit(&mut engine, b"foo2", i, i + 1);
            }
        }
        must_prewrite_put(
            &mut engine,
            b"zz",
            &format!("zz{}", suffix).into_bytes(),
            b"zz",
            102,
        );
        must_commit(&mut engine, b"zz", 102, 103);
        engine
    }

    /// Builds a sample engine that contains transactions on the way and some
    /// short values embedded in the write CF. The data is as follows:
    /// DELETE  bar                     (start at 4)
    /// PUT     bar     -> barval       (commit at 3)
    /// PUT     foo1    -> foo1vv...    (commit at 3)
    /// PUT     foo2    -> foo2vv...    (start at 4)
    fn new_sample_engine_2() -> RocksEngine {
        let suffix = "v".repeat(SHORT_VALUE_MAX_LEN + 1);
        let mut engine = TestEngineBuilder::new().build().unwrap();
        must_prewrite_put(
            &mut engine,
            b"foo1",
            &format!("foo1{}", suffix).into_bytes(),
            b"foo1",
            2,
        );
        must_prewrite_put(&mut engine, b"bar", b"barval", b"foo1", 2);
        must_commit(&mut engine, b"foo1", 2, 3);
        must_commit(&mut engine, b"bar", 2, 3);

        must_prewrite_put(
            &mut engine,
            b"foo2",
            &format!("foo2{}", suffix).into_bytes(),
            b"foo2",
            4,
        );
        must_prewrite_delete(&mut engine, b"bar", b"foo2", 4);
        engine
    }

    /// No ts larger than get ts
    #[test]
    fn test_basic_1() {
        let mut engine = new_sample_engine();

        let mut getter = new_point_getter(&mut engine, 200.into());

        // Get a deleted key
        must_get_none(&mut getter, b"foo1");
        let s = getter.take_statistics();
        assert_seek_next_prev(&s.write, 1, 0, 0);
        assert_eq!(s.processed_size, 0);
        // Get again
        must_get_none(&mut getter, b"foo1");
        let s = getter.take_statistics();
        assert_seek_next_prev(&s.write, 1, 0, 0);
        assert_eq!(s.processed_size, 0);

        // Get a key that exists
        must_get_value(&mut getter, b"foo2", b"foo2v");
        let s = getter.take_statistics();
        // We have to check every version
        assert_seek_next_prev(&s.write, 1, 0, 0);
        assert_eq!(
            s.processed_size,
            Key::from_raw(b"foo2").len()
                + b"foo2".len()
                + "v".repeat(SHORT_VALUE_MAX_LEN + 1).len()
        );
        // Get again
        must_get_value(&mut getter, b"foo2", b"foo2v");
        let s = getter.take_statistics();
        assert_seek_next_prev(&s.write, 1, 0, 0);
        assert_eq!(s.write.get, 1);
        assert_eq!(
            s.processed_size,
            Key::from_raw(b"foo2").len()
                + b"foo2".len()
                + "v".repeat(SHORT_VALUE_MAX_LEN + 1).len()
        );

        // Get a smaller key
        must_get_none(&mut getter, b"foo1");
        let s = getter.take_statistics();
        assert_seek_next_prev(&s.write, 1, 0, 0);
        assert_eq!(s.processed_size, 0);

        // Get a key that does not exist
        must_get_none(&mut getter, b"z");
        let s = getter.take_statistics();
        assert_seek_next_prev(&s.write, 1, 0, 0);
        assert_eq!(s.processed_size, 0);

        // Get a key that exists
        must_get_value(&mut getter, b"zz", b"zzv");
        let s = getter.take_statistics();
        assert_seek_next_prev(&s.write, 1, 0, 0);
        assert_eq!(
            s.processed_size,
            Key::from_raw(b"zz").len() + b"zz".len() + "v".repeat(SHORT_VALUE_MAX_LEN + 1).len()
        );
        // Get again
        must_get_value(&mut getter, b"zz", b"zzv");
        let s = getter.take_statistics();
        assert_seek_next_prev(&s.write, 1, 0, 0);
        assert_eq!(
            s.processed_size,
            Key::from_raw(b"zz").len() + b"zz".len() + "v".repeat(SHORT_VALUE_MAX_LEN + 1).len()
        );
    }

    #[test]
    fn test_use_prefix_seek() {
        let mut engine = TestEngineBuilder::new().build().unwrap();
        must_prewrite_put(&mut engine, b"foo1", b"bar1", b"foo1", 10);
        must_commit(&mut engine, b"foo1", 10, 20);

        // Mustn't get the next user key even if point getter doesn't compare user key.
        let mut getter = new_point_getter(&mut engine, 30.into());
        must_get_none(&mut getter, b"foo0");

        let mut getter = new_point_getter(&mut engine, 30.into());
        must_get_none(&mut getter, b"foo");
        must_get_none(&mut getter, b"foo0");
    }

    #[test]
    fn test_tombstone() {
        let mut engine = TestEngineBuilder::new().build().unwrap();

        must_prewrite_put(&mut engine, b"foo", b"bar", b"foo", 10);
        must_prewrite_put(&mut engine, b"foo1", b"bar1", b"foo", 10);
        must_prewrite_put(&mut engine, b"foo2", b"bar2", b"foo", 10);
        must_prewrite_put(&mut engine, b"foo3", b"bar3", b"foo", 10);
        must_commit(&mut engine, b"foo", 10, 20);
        must_commit(&mut engine, b"foo1", 10, 20);
        must_commit(&mut engine, b"foo2", 10, 20);
        must_commit(&mut engine, b"foo3", 10, 20);
        must_prewrite_delete(&mut engine, b"foo1", b"foo1", 30);
        must_prewrite_delete(&mut engine, b"foo2", b"foo1", 30);
        must_commit(&mut engine, b"foo1", 30, 40);
        must_commit(&mut engine, b"foo2", 30, 40);

        must_gc(&mut engine, b"foo", 50);
        must_gc(&mut engine, b"foo1", 50);
        must_gc(&mut engine, b"foo2", 50);
        must_gc(&mut engine, b"foo3", 50);

        let mut getter = new_point_getter(&mut engine, TimeStamp::max());
        let perf_statistics = ReadPerfInstant::new();
        must_get_value(&mut getter, b"foo", b"bar");
        assert_eq!(perf_statistics.delta().internal_delete_skipped_count, 0);

        let perf_statistics = ReadPerfInstant::new();
        must_get_none(&mut getter, b"foo1");
        assert_eq!(perf_statistics.delta().internal_delete_skipped_count, 2);

        let perf_statistics = ReadPerfInstant::new();
        must_get_none(&mut getter, b"foo2");
        assert_eq!(perf_statistics.delta().internal_delete_skipped_count, 2);

        let perf_statistics = ReadPerfInstant::new();
        must_get_value(&mut getter, b"foo3", b"bar3");
        assert_eq!(perf_statistics.delta().internal_delete_skipped_count, 0);
    }

    #[test]
    fn test_with_iter_lower_bound() {
        let mut engine = TestEngineBuilder::new().build().unwrap();
        must_prewrite_put(&mut engine, b"foo", b"bar", b"foo", 10);
        must_commit(&mut engine, b"foo", 10, 20);

        let snapshot = engine.snapshot(Default::default()).unwrap();
        let write_cursor = CursorBuilder::new(&snapshot, CF_WRITE)
            .prefix_seek(true)
            .scan_mode(ScanMode::Mixed)
            .range(Some(Key::from_raw(b"a")), None)
            .build()
            .unwrap();
        let mut getter = PointGetter {
            snapshot,
            omit_value: false,
            isolation_level: IsolationLevel::Si,
            ts: TimeStamp::new(30),
            bypass_locks: Default::default(),
            access_locks: Default::default(),
            met_newer_ts_data: NewerTsCheckState::NotMetYet,
            statistics: Statistics::default(),
            write_cursor,
        };
        must_get_value(&mut getter, b"foo", b"bar");
        let s = getter.take_statistics();
        assert_seek_next_prev(&s.write, 1, 0, 0);
        assert_eq!(s.processed_size, Key::from_raw(b"foo").len() + b"bar".len());
    }

    /// Some ts larger than get ts
    #[test]
    fn test_basic_2() {
        let mut engine = new_sample_engine();

        let mut getter = new_point_getter(&mut engine, 5.into());

        must_get_value(&mut getter, b"bar", b"barv");
        let s = getter.take_statistics();
        assert_seek_next_prev(&s.write, 1, 0, 0);
        assert_eq!(
            s.processed_size,
            Key::from_raw(b"bar").len() + b"bar".len() + "v".repeat(SHORT_VALUE_MAX_LEN + 1).len()
        );

        must_get_value(&mut getter, b"bar", b"barv");
        let s = getter.take_statistics();
        assert_seek_next_prev(&s.write, 1, 0, 0);
        assert_eq!(
            s.processed_size,
            Key::from_raw(b"bar").len() + b"bar".len() + "v".repeat(SHORT_VALUE_MAX_LEN + 1).len()
        );

        must_get_none(&mut getter, b"bo");
        let s = getter.take_statistics();
        assert_seek_next_prev(&s.write, 1, 0, 0);
        assert_eq!(s.processed_size, 0);

        must_get_none(&mut getter, b"box");
        let s = getter.take_statistics();
        assert_seek_next_prev(&s.write, 1, 0, 0);
        assert_eq!(s.processed_size, 0);

        must_get_value(&mut getter, b"foo1", b"foo1");
        let s = getter.take_statistics();
        assert_seek_next_prev(&s.write, 1, 0, 0);
        assert_eq!(
            s.processed_size,
            Key::from_raw(b"foo1").len()
                + b"foo1".len()
                + "v".repeat(SHORT_VALUE_MAX_LEN + 1).len()
        );

        must_get_none(&mut getter, b"zz");
        let s = getter.take_statistics();
        assert_seek_next_prev(&s.write, 1, 0, 0);
        assert_eq!(s.processed_size, 0);

        must_get_value(&mut getter, b"foo1", b"foo1");
        let s = getter.take_statistics();
        assert_seek_next_prev(&s.write, 1, 0, 0);
        assert_eq!(
            s.processed_size,
            Key::from_raw(b"foo1").len()
                + b"foo1".len()
                + "v".repeat(SHORT_VALUE_MAX_LEN + 1).len()
        );

        must_get_value(&mut getter, b"bar", b"barv");
        let s = getter.take_statistics();
        assert_seek_next_prev(&s.write, 1, 0, 0);
        assert_eq!(
            s.processed_size,
            Key::from_raw(b"bar").len() + b"bar".len() + "v".repeat(SHORT_VALUE_MAX_LEN + 1).len()
        );
    }

    /// All ts larger than get ts
    #[test]
    fn test_basic_3() {
        let mut engine = new_sample_engine();

        let mut getter = new_point_getter(&mut engine, 2.into());

        must_get_none(&mut getter, b"foo1");
        let s = getter.take_statistics();
        assert_seek_next_prev(&s.write, 1, 0, 0);
        assert_eq!(s.processed_size, 0);

        must_get_none(&mut getter, b"non_exist");
        let s = getter.take_statistics();
        assert_seek_next_prev(&s.write, 1, 0, 0);
        assert_eq!(s.processed_size, 0);

        must_get_none(&mut getter, b"foo1");
        must_get_none(&mut getter, b"foo0");
        let s = getter.take_statistics();
        assert_seek_next_prev(&s.write, 2, 0, 0);
        assert_eq!(s.processed_size, 0);
    }

    /// There are some locks in the Lock CF.
    #[test]
    fn test_locked() {
        let mut engine = new_sample_engine_2();

        let mut getter = new_point_getter(&mut engine, 1.into());
        must_get_none(&mut getter, b"a");
        must_get_none(&mut getter, b"bar");
        must_get_none(&mut getter, b"foo1");
        must_get_none(&mut getter, b"foo2");
        let s = getter.take_statistics();
        assert_seek_next_prev(&s.write, 4, 0, 0);
        assert_eq!(s.processed_size, 0);

        let mut getter = new_point_getter(&mut engine, 3.into());
        must_get_none(&mut getter, b"a");
        must_get_value(&mut getter, b"bar", b"barv");
        must_get_value(&mut getter, b"bar", b"barv");
        must_get_value(&mut getter, b"foo1", b"foo1v");
        must_get_value(&mut getter, b"foo1", b"foo1v");
        must_get_none(&mut getter, b"foo2");
        must_get_none(&mut getter, b"foo2");
        let s = getter.take_statistics();
        assert_seek_next_prev(&s.write, 7, 0, 0);
        assert_eq!(
            s.processed_size,
            (Key::from_raw(b"bar").len() + b"barval".len()) * 2
                + (Key::from_raw(b"foo1").len()
                    + b"foo1".len()
                    + "v".repeat(SHORT_VALUE_MAX_LEN + 1).len())
                    * 2
        );

        let mut getter = new_point_getter(&mut engine, 4.into());
        must_get_none(&mut getter, b"a");
        must_get_err(&mut getter, b"bar");
        must_get_err(&mut getter, b"bar");
        must_get_value(&mut getter, b"foo1", b"foo1v");
        must_get_err(&mut getter, b"foo2");
        must_get_none(&mut getter, b"zz");
        let s = getter.take_statistics();
        assert_seek_next_prev(&s.write, 3, 0, 0);
        assert_eq!(
            s.processed_size,
            Key::from_raw(b"foo1").len()
                + b"foo1".len()
                + "v".repeat(SHORT_VALUE_MAX_LEN + 1).len()
        );
    }

    #[test]
    fn test_omit_value() {
        let mut engine = new_sample_engine_2();

        let snapshot = engine.snapshot(Default::default()).unwrap();

        let mut getter = PointGetterBuilder::new(snapshot, 4.into())
            .isolation_level(IsolationLevel::Si)
            .omit_value(true)
            .build()
            .unwrap();
        must_get_err(&mut getter, b"bar");
        must_get_key(&mut getter, b"foo1");
        must_get_err(&mut getter, b"foo2");
        must_get_none(&mut getter, b"foo3");
    }

    #[test]
    fn test_get_latest_value() {
        let mut engine = TestEngineBuilder::new().build().unwrap();

        let (key, val) = (b"foo", b"bar");
        must_prewrite_put(&mut engine, key, val, key, 10);
        must_commit(&mut engine, key, 10, 20);

        let mut getter = new_point_getter(&mut engine, TimeStamp::max());
        must_get_value(&mut getter, key, val);

        // Ignore the primary lock if read with max ts.
        must_prewrite_delete(&mut engine, key, key, 30);
        let mut getter = new_point_getter(&mut engine, TimeStamp::max());
        must_get_value(&mut getter, key, val);
        must_rollback(&mut engine, key, 30, false);

        // Should not ignore the secondary lock even though reading the latest version
        must_prewrite_delete(&mut engine, key, b"bar", 40);
        let mut getter = new_point_getter(&mut engine, TimeStamp::max());
        must_get_err(&mut getter, key);
        must_rollback(&mut engine, key, 40, false);

        // Should get the latest committed value if there is a primary lock with a ts
        // less than the latest Write's commit_ts.
        //
        // write.start_ts(10) < primary_lock.start_ts(15) < write.commit_ts(20)
        must_acquire_pessimistic_lock(&mut engine, key, key, 15, 50);
        must_pessimistic_prewrite_delete(&mut engine, key, key, 15, 50, DoPessimisticCheck);
        let mut getter = new_point_getter(&mut engine, TimeStamp::max());
        must_get_value(&mut getter, key, val);
    }

    #[test]
    fn test_get_bypass_locks() {
        let mut engine = TestEngineBuilder::new().build().unwrap();

        let (key, val) = (b"foo", b"bar");
        must_prewrite_put(&mut engine, key, val, key, 10);
        must_commit(&mut engine, key, 10, 20);

        must_prewrite_delete(&mut engine, key, key, 30);

        let snapshot = engine.snapshot(Default::default()).unwrap();
        let mut getter = PointGetterBuilder::new(snapshot, 60.into())
            .isolation_level(IsolationLevel::Si)
            .bypass_locks(TsSet::from_u64s(vec![30, 40, 50]))
            .build()
            .unwrap();
        must_get_value(&mut getter, key, val);

        let snapshot = engine.snapshot(Default::default()).unwrap();
        let mut getter = PointGetterBuilder::new(snapshot, 60.into())
            .isolation_level(IsolationLevel::Si)
            .bypass_locks(TsSet::from_u64s(vec![31, 29]))
            .build()
            .unwrap();
        must_get_err(&mut getter, key);
    }

    #[test]
    fn test_get_access_locks() {
        let mut engine = TestEngineBuilder::new().build().unwrap();
        let mut engine_clone = engine.clone();
        let mut build_getter = |ts: u64, bypass_locks, access_locks| {
            let snapshot = engine_clone.snapshot(Default::default()).unwrap();
            PointGetterBuilder::new(snapshot, ts.into())
                .isolation_level(IsolationLevel::Si)
                .bypass_locks(TsSet::from_u64s(bypass_locks))
                .access_locks(TsSet::from_u64s(access_locks))
                .build()
                .unwrap()
        };

        // short value
        let (key, val) = (b"foo", b"bar");
        must_prewrite_put(&mut engine, key, val, key, 10);
        must_get_value(&mut build_getter(20, vec![], vec![10]), key, val);
        must_commit(&mut engine, key, 10, 15);
        must_get_value(&mut build_getter(20, vec![], vec![]), key, val);

        // load value from default cf.
        let val = "v".repeat(SHORT_VALUE_MAX_LEN + 1);
        let val = val.as_bytes();
        must_prewrite_put(&mut engine, key, val, key, 20);
        must_get_value(&mut build_getter(30, vec![], vec![20]), key, val);
        must_commit(&mut engine, key, 20, 25);
        must_get_value(&mut build_getter(30, vec![], vec![]), key, val);

        // delete
        must_prewrite_delete(&mut engine, key, key, 30);
        must_get_none(&mut build_getter(40, vec![], vec![30]), key);
        must_commit(&mut engine, key, 30, 35);
        must_get_none(&mut build_getter(40, vec![], vec![]), key);

        // ignore locks not blocking read
        let (key, val) = (b"foo", b"bar");
        // lock's ts > read's ts
        must_prewrite_put(&mut engine, key, val, key, 50);
        must_get_none(&mut build_getter(45, vec![], vec![50]), key);
        must_commit(&mut engine, key, 50, 55);
        // LockType::Lock
        must_prewrite_lock(&mut engine, key, key, 60);
        must_get_value(&mut build_getter(65, vec![], vec![60]), key, val);
        must_commit(&mut engine, key, 60, 65);
        // LockType::Pessimistic
        must_acquire_pessimistic_lock(&mut engine, key, key, 70, 70);
        must_get_value(&mut build_getter(75, vec![], vec![70]), key, val);
        must_rollback(&mut engine, key, 70, false);
        // lock's min_commit_ts > read's ts
        must_prewrite_put_impl(
            &mut engine,
            key,
            &val[..1],
            key,
            &None,
            80.into(),
            SkipPessimisticCheck,
            100,
            80.into(),
            1,
            100.into(), // min_commit_ts
            TimeStamp::default(),
            false,
            Assertion::None,
            AssertionLevel::Off,
        );
        must_get_value(&mut build_getter(85, vec![], vec![80]), key, val);
        must_rollback(&mut engine, key, 80, false);
        // read'ts == max && lock is a primary lock.
        must_prewrite_put(&mut engine, key, &val[..1], key, 90);
        must_get_value(
            &mut build_getter(TimeStamp::max().into_inner(), vec![], vec![90]),
            key,
            val,
        );
        must_rollback(&mut engine, key, 90, false);
        // lock in resolve_keys(it can't happen).
        must_prewrite_put(&mut engine, key, &val[..1], key, 100);
        must_get_value(&mut build_getter(105, vec![100], vec![100]), key, val);
        must_rollback(&mut engine, key, 100, false);
    }

    #[test]
    fn test_met_newer_ts_data() {
        let mut engine = TestEngineBuilder::new().build().unwrap();

        let (key, val1) = (b"foo", b"bar1");
        must_prewrite_put(&mut engine, key, val1, key, 10);
        must_commit(&mut engine, key, 10, 20);

        let (key, val2) = (b"foo", b"bar2");
        must_prewrite_put(&mut engine, key, val2, key, 30);
        must_commit(&mut engine, key, 30, 40);

        must_met_newer_ts_data(&mut engine, 20, key, val1, true);
        must_met_newer_ts_data(&mut engine, 30, key, val1, true);
        must_met_newer_ts_data(&mut engine, 40, key, val2, false);
        must_met_newer_ts_data(&mut engine, 50, key, val2, false);

        must_prewrite_lock(&mut engine, key, key, 60);

        must_met_newer_ts_data(&mut engine, 50, key, val2, true);
        must_met_newer_ts_data(&mut engine, 60, key, val2, true);
    }

    #[test]
    fn test_point_get_check_gc_fence() {
        let mut engine = TestEngineBuilder::new().build().unwrap();

        // PUT,      Read
        //  `--------------^
        must_prewrite_put(&mut engine, b"k1", b"v1", b"k1", 10);
        must_commit(&mut engine, b"k1", 10, 20);
        must_cleanup_with_gc_fence(&mut engine, b"k1", 20, 0, 50, true);

        // PUT,      Read
        //  `---------^
        must_prewrite_put(&mut engine, b"k2", b"v2", b"k2", 11);
        must_commit(&mut engine, b"k2", 11, 20);
        must_cleanup_with_gc_fence(&mut engine, b"k2", 20, 0, 40, true);

        // PUT,      Read
        //  `-----^
        must_prewrite_put(&mut engine, b"k3", b"v3", b"k3", 12);
        must_commit(&mut engine, b"k3", 12, 20);
        must_cleanup_with_gc_fence(&mut engine, b"k3", 20, 0, 30, true);

        // PUT,   PUT,       Read
        //  `-----^ `----^
        must_prewrite_put(&mut engine, b"k4", b"v4", b"k4", 13);
        must_commit(&mut engine, b"k4", 13, 14);
        must_prewrite_put(&mut engine, b"k4", b"v4x", b"k4", 15);
        must_commit(&mut engine, b"k4", 15, 20);
        must_cleanup_with_gc_fence(&mut engine, b"k4", 14, 0, 20, false);
        must_cleanup_with_gc_fence(&mut engine, b"k4", 20, 0, 30, true);

        // PUT,   DEL,       Read
        //  `-----^ `----^
        must_prewrite_put(&mut engine, b"k5", b"v5", b"k5", 13);
        must_commit(&mut engine, b"k5", 13, 14);
        must_prewrite_delete(&mut engine, b"k5", b"v5", 15);
        must_commit(&mut engine, b"k5", 15, 20);
        must_cleanup_with_gc_fence(&mut engine, b"k5", 14, 0, 20, false);
        must_cleanup_with_gc_fence(&mut engine, b"k5", 20, 0, 30, true);

        // PUT, LOCK, LOCK,   Read
        //  `------------------------^
        must_prewrite_put(&mut engine, b"k6", b"v6", b"k6", 16);
        must_commit(&mut engine, b"k6", 16, 20);
        must_prewrite_lock(&mut engine, b"k6", b"k6", 25);
        must_commit(&mut engine, b"k6", 25, 26);
        must_prewrite_lock(&mut engine, b"k6", b"k6", 28);
        must_commit(&mut engine, b"k6", 28, 29);
        must_cleanup_with_gc_fence(&mut engine, b"k6", 20, 0, 50, true);

        // PUT, LOCK,   LOCK,   Read
        //  `---------^
        must_prewrite_put(&mut engine, b"k7", b"v7", b"k7", 16);
        must_commit(&mut engine, b"k7", 16, 20);
        must_prewrite_lock(&mut engine, b"k7", b"k7", 25);
        must_commit(&mut engine, b"k7", 25, 26);
        must_cleanup_with_gc_fence(&mut engine, b"k7", 20, 0, 27, true);
        must_prewrite_lock(&mut engine, b"k7", b"k7", 28);
        must_commit(&mut engine, b"k7", 28, 29);

        // PUT,  Read
        //  * (GC fence ts is 0)
        must_prewrite_put(&mut engine, b"k8", b"v8", b"k8", 17);
        must_commit(&mut engine, b"k8", 17, 30);
        must_cleanup_with_gc_fence(&mut engine, b"k8", 30, 0, 0, true);

        // PUT, LOCK,     Read
        // `-----------^
        must_prewrite_put(&mut engine, b"k9", b"v9", b"k9", 18);
        must_commit(&mut engine, b"k9", 18, 20);
        must_prewrite_lock(&mut engine, b"k9", b"k9", 25);
        must_commit(&mut engine, b"k9", 25, 26);
        must_cleanup_with_gc_fence(&mut engine, b"k9", 20, 0, 27, true);

        let expected_results = vec![
            (b"k1", Some(b"v1")),
            (b"k2", None),
            (b"k3", None),
            (b"k4", None),
            (b"k5", None),
            (b"k6", Some(b"v6")),
            (b"k7", None),
            (b"k8", Some(b"v8")),
            (b"k9", None),
        ];

        for (k, v) in expected_results.iter().copied() {
            let mut single_getter = new_point_getter(&mut engine, 40.into());
            let value = single_getter.get(&Key::from_raw(k)).unwrap();
            assert_eq!(value, v.map(|v| v.to_vec()));
        }

        let mut getter = new_point_getter(&mut engine, 40.into());
        for (k, v) in expected_results {
            let value = getter.get(&Key::from_raw(k)).unwrap();
            assert_eq!(value, v.map(|v| v.to_vec()));
        }
    }

    #[test]
    fn test_point_get_check_rc_ts() {
        let mut engine = TestEngineBuilder::new().build().unwrap();

        let (key0, val0) = (b"k0", b"v0");
        must_prewrite_put(&mut engine, key0, val0, key0, 1);
        must_commit(&mut engine, key0, 1, 5);

        let (key1, val1) = (b"k1", b"v1");
        must_prewrite_put(&mut engine, key1, val1, key1, 10);
        must_commit(&mut engine, key1, 10, 20);

        let (key2, val2, val22) = (b"k2", b"v2", b"v22");
        must_prewrite_put(&mut engine, key2, val2, key2, 30);
        must_commit(&mut engine, key2, 30, 40);
        must_prewrite_put(&mut engine, key2, val22, key2, 41);
        must_commit(&mut engine, key2, 41, 42);

        let (key3, val3) = (b"k3", b"v3");
        must_prewrite_put(&mut engine, key3, val3, key3, 50);

        let (key4, val4) = (b"k4", b"val4");
        must_prewrite_put(&mut engine, key4, val4, key4, 55);
        must_commit(&mut engine, key4, 55, 56);
        must_prewrite_lock(&mut engine, key4, key4, 60);

        let (key5, val5) = (b"k5", b"val5");
        must_prewrite_put(&mut engine, key5, val5, key5, 57);
        must_commit(&mut engine, key5, 57, 58);
        must_acquire_pessimistic_lock(&mut engine, key5, key5, 65, 65);

        // No more recent version.
        let mut getter_with_ts_ok =
            new_point_getter_with_iso(&mut engine, 25.into(), IsolationLevel::RcCheckTs);
        must_get_value(&mut getter_with_ts_ok, key1, val1);

        // The read_ts is stale error should be reported.
        let mut getter_not_ok =
            new_point_getter_with_iso(&mut engine, 35.into(), IsolationLevel::RcCheckTs);
        must_get_err(&mut getter_not_ok, key2);

        // Though lock.ts > read_ts error should still be reported.
        let mut getter_not_ok =
            new_point_getter_with_iso(&mut engine, 45.into(), IsolationLevel::RcCheckTs);
        must_get_err(&mut getter_not_ok, key3);

        // Error should not be reported if the lock type is rollback or lock.
        let mut getter_ok =
            new_point_getter_with_iso(&mut engine, 70.into(), IsolationLevel::RcCheckTs);
        must_get_value(&mut getter_ok, key4, val4);
        let mut getter_ok =
            new_point_getter_with_iso(&mut engine, 70.into(), IsolationLevel::RcCheckTs);
        must_get_value(&mut getter_ok, key5, val5);

        // Test batch point get. Report error if more recent version is met.
        let mut batch_getter =
            new_point_getter_with_iso(&mut engine, 35.into(), IsolationLevel::RcCheckTs);
        must_get_value(&mut batch_getter, key0, val0);
        must_get_value(&mut batch_getter, key1, val1);
        must_get_err(&mut batch_getter, key2);

        // Test batch point get. Report error if lock is met though lock.ts > read_ts.
        let mut batch_getter =
            new_point_getter_with_iso(&mut engine, 45.into(), IsolationLevel::RcCheckTs);
        must_get_value(&mut batch_getter, key0, val0);
        must_get_value(&mut batch_getter, key1, val1);
        must_get_value(&mut batch_getter, key2, val22);
        must_get_err(&mut batch_getter, key3);

        // Test batch point get. Error should not be reported if the lock type is
        // rollback or lock.
        let mut batch_getter_ok =
            new_point_getter_with_iso(&mut engine, 70.into(), IsolationLevel::RcCheckTs);
        must_get_value(&mut batch_getter_ok, key4, val4);
        must_get_value(&mut batch_getter_ok, key5, val5);
    }

    #[test]
    fn test_point_get_non_exist_skip_lock() {
        let mut engine = TestEngineBuilder::new().build().unwrap();
        let k = b"k";

        // Write enough LOCK recrods
        for start_ts in (1..30).step_by(2) {
            must_prewrite_lock(&mut engine, k, k, start_ts);
            must_commit(&mut engine, k, start_ts, start_ts + 1);
        }

        let mut getter = new_point_getter(&mut engine, 40.into());
        must_get_none(&mut getter, k);
        let s = getter.take_statistics();
        // We can know the key doesn't exist without skipping all these locks according
        // to last_change_ts and estimated_versions_to_last_change.
        assert_eq!(s.write.seek, 1);
        assert_eq!(s.write.next, 0);
        assert_eq!(s.write.get, 0);
    }

    #[test]
    fn test_point_get_with_checksum() {
        let mut engine = TestEngineBuilder::new().build().unwrap();
        let k = b"k";
        let mut val_buf = Vec::new();
        let columns = prepare_cols_for_test();
        val_buf
            .write_row_with_checksum(&mut EvalContext::default(), columns, Some(123))
            .unwrap();

        must_prewrite_put(&mut engine, k, val_buf.as_slice(), k, 1);
        must_commit(&mut engine, k, 1, 2);

        let mut getter = new_point_getter(&mut engine, 40.into());
        let val = getter.get(&Key::from_raw(k)).unwrap().unwrap();
        assert_eq!(val, val_buf.as_slice());
        let row_slice = RowSlice::from_bytes(val.as_slice()).unwrap();
        assert!(row_slice.get_checksum().unwrap().get_checksum_val() > 0);
    }

    #[test]
    fn test_point_get_load_commit_ts() {
        let mut engine = TestEngineBuilder::new().build().unwrap();

        let (key, val) = (b"foo", b"bar");
        let val2 = b"val2";
        must_prewrite_put(&mut engine, key, val, key, 10);
        must_commit(&mut engine, key, 10, 20);
        must_prewrite_put(&mut engine, key, val2, key, 30);
        must_commit(&mut engine, key, 30, 40);

        let mut getter = new_point_getter(&mut engine, 39.into());
        // when load_commit_ts is false, we should get a None commit_ts.
        must_get_entry(&mut getter, key, false, val, None);
        // when load_commit_ts is true, the right commit_ts should be returned.
        must_get_entry(&mut getter, key, true, val, Some(20));

        // Test access_locks for get_entry
        let val = b"val3";
        must_prewrite_put(&mut engine, key, val, key, 50);
        let mut getter =
            PointGetterBuilder::new(engine.snapshot(Default::default()).unwrap(), 60.into())
                .isolation_level(IsolationLevel::Si)
                .access_locks(TsSet::from_u64s(vec![50]))
                .build()
                .unwrap();
        // When load_commit_ts is false, `access_locks` should be processed and
        // return an entry with None commit_ts.
        must_get_entry(&mut getter, key, false, val, None);
        // When load_commit_ts is true, `access_locks` should be ignored and
        // the lock should be seen as conflict
        let err = must_get_entry_err(&mut getter, key, true);
        assert!(matches!(err.0, deref!(ErrorInner::KeyIsLocked { .. })));
    }

    #[test]
    fn test_point_get_load_commit_ts_with_top_lock_versions() {
        let mut engine = new_sample_engine();
        let mut getter = new_point_getter(&mut engine, 200.into());
        // `foo2` has many committed `LOCK` writes on top of one visible `PUT` at
        // commit_ts = 5.
        must_get_entry(&mut getter, b"foo2", true, b"foo2", Some(5));
    }

    #[test]
    fn test_point_get_load_commit_ts_with_lt_seek_bound_lock_versions_above_put() {
        let mut engine = TestEngineBuilder::new().build().unwrap();

        must_prewrite_put(&mut engine, b"k", b"v", b"k", 1);
        must_commit(&mut engine, b"k", 1, 1);

        let lock_count = SEEK_BOUND - 1;
        for ts in 2..=lock_count + 1 {
            must_prewrite_lock(&mut engine, b"k", b"k", ts);
            must_commit(&mut engine, b"k", ts, ts);
        }

        // Sanity check it won't take the `last_change` seek shortcut.
        let snapshot = engine.snapshot(Default::default()).unwrap();
        let top_lock_ts = lock_count + 1;
        let write_value = snapshot
            .get_cf(CF_WRITE, &Key::from_raw(b"k").append_ts(top_lock_ts.into()))
            .unwrap()
            .unwrap();
        let write = WriteRef::parse(&write_value).unwrap();
        assert_eq!(write.write_type, WriteType::Lock);
        match write.last_change {
            LastChange::Exist {
                last_change_ts,
                estimated_versions_to_last_change,
            } => {
                assert_eq!(last_change_ts, 1.into());
                assert!(estimated_versions_to_last_change < SEEK_BOUND);
            }
            other => panic!("unexpected last_change: {:?}", other),
        }

        let mut getter = new_point_getter(&mut engine, (top_lock_ts + 10).into());
        must_get_entry(&mut getter, b"k", true, b"v", Some(1));
    }

    #[test]
    fn test_point_get_load_commit_ts_with_ge_seek_bound_lock_versions_above_put() {
        let mut engine = TestEngineBuilder::new().build().unwrap();

        must_prewrite_put(&mut engine, b"k", b"v", b"k", 1);
        must_commit(&mut engine, b"k", 1, 1);

        let lock_count = SEEK_BOUND + 1;
        for ts in 2..=lock_count + 1 {
            must_prewrite_lock(&mut engine, b"k", b"k", ts);
            must_commit(&mut engine, b"k", ts, ts);
        }

        // Sanity check it will take the `last_change` seek shortcut.
        let snapshot = engine.snapshot(Default::default()).unwrap();
        let top_lock_ts = lock_count + 1;
        let write_value = snapshot
            .get_cf(CF_WRITE, &Key::from_raw(b"k").append_ts(top_lock_ts.into()))
            .unwrap()
            .unwrap();
        let write = WriteRef::parse(&write_value).unwrap();
        assert_eq!(write.write_type, WriteType::Lock);
        match write.last_change {
            LastChange::Exist {
                last_change_ts,
                estimated_versions_to_last_change,
            } => {
                assert_eq!(last_change_ts, 1.into());
                assert!(estimated_versions_to_last_change >= SEEK_BOUND);
            }
            other => panic!("unexpected last_change: {:?}", other),
        }

        let mut getter = new_point_getter(&mut engine, (top_lock_ts + 10).into());
        must_get_entry(&mut getter, b"k", true, b"v", Some(1));
    }

    #[test]
    fn test_point_get_load_commit_ts_with_lt_seek_bound_lock_versions_above_delete() {
        let mut engine = TestEngineBuilder::new().build().unwrap();

        must_prewrite_put(&mut engine, b"k", b"v", b"k", 1);
        must_commit(&mut engine, b"k", 1, 1);
        must_prewrite_delete(&mut engine, b"k", b"k", 2);
        must_commit(&mut engine, b"k", 2, 2);

        let lock_count = SEEK_BOUND - 1;
        for ts in 3..=lock_count + 2 {
            must_prewrite_lock(&mut engine, b"k", b"k", ts);
            must_commit(&mut engine, b"k", ts, ts);
        }

        // Sanity check it won't take the `last_change` seek shortcut.
        let snapshot = engine.snapshot(Default::default()).unwrap();
        let top_lock_ts = lock_count + 2;
        let write_value = snapshot
            .get_cf(CF_WRITE, &Key::from_raw(b"k").append_ts(top_lock_ts.into()))
            .unwrap()
            .unwrap();
        let write = WriteRef::parse(&write_value).unwrap();
        assert_eq!(write.write_type, WriteType::Lock);
        match write.last_change {
            LastChange::Exist {
                last_change_ts,
                estimated_versions_to_last_change,
            } => {
                assert_eq!(last_change_ts, 2.into());
                assert!(estimated_versions_to_last_change < SEEK_BOUND);
            }
            other => panic!("unexpected last_change: {:?}", other),
        }

        let mut getter = new_point_getter(&mut engine, (top_lock_ts + 10).into());
        assert!(
            getter
                .get_entry(&Key::from_raw(b"k"), true)
                .unwrap()
                .is_none()
        );
    }

    #[test]
    fn test_point_get_load_commit_ts_with_ge_seek_bound_lock_versions_above_delete() {
        let mut engine = TestEngineBuilder::new().build().unwrap();

        must_prewrite_put(&mut engine, b"k", b"v", b"k", 1);
        must_commit(&mut engine, b"k", 1, 1);
        must_prewrite_delete(&mut engine, b"k", b"k", 2);
        must_commit(&mut engine, b"k", 2, 2);

        let lock_count = SEEK_BOUND + 1;
        for ts in 3..=lock_count + 2 {
            must_prewrite_lock(&mut engine, b"k", b"k", ts);
            must_commit(&mut engine, b"k", ts, ts);
        }

        // Sanity check it will take the `last_change` seek shortcut.
        let snapshot = engine.snapshot(Default::default()).unwrap();
        let top_lock_ts = lock_count + 2;
        let write_value = snapshot
            .get_cf(CF_WRITE, &Key::from_raw(b"k").append_ts(top_lock_ts.into()))
            .unwrap()
            .unwrap();
        let write = WriteRef::parse(&write_value).unwrap();
        assert_eq!(write.write_type, WriteType::Lock);
        match write.last_change {
            LastChange::Exist {
                last_change_ts,
                estimated_versions_to_last_change,
            } => {
                assert_eq!(last_change_ts, 2.into());
                assert!(estimated_versions_to_last_change >= SEEK_BOUND);
            }
            other => panic!("unexpected last_change: {:?}", other),
        }

        let mut getter = new_point_getter(&mut engine, (top_lock_ts + 10).into());
        assert!(
            getter
                .get_entry(&Key::from_raw(b"k"), true)
                .unwrap()
                .is_none()
        );
    }
}
