//! [DL2 step 3b] The landing obligation (docs/ghost-log/delta-rs/coupling.md §4): when the commit loop's put lands at
//! version v, no version in r0+1..v conflicts with the transaction, in the spec's sense (`model::no_conflict`).
//!
//! The loop checks in segments: versions s+1..=latest against the snapshot at s, then updates the snapshot to latest.
//! Each passing check leaves `check_ok_at(K, h, s, k)`: the checker's facts for version k's actions, read against the
//! snapshot after versions 0..=s. `lemma_landing` turns these into `no_conflict` for the spec transaction
//! `abs_txn(K, h)`, whose read predicate and supported protocols are fixed at the landing version: the spec's sets
//! are finite, and the files and protocols that matter are those of versions below v.
//!
//! Read coverage is the delicate part. A check at k reads the files live at s, not at r0. A file the transaction read
//! at r0 and some version in r0+1..=s removed without dataChange (decision B) is not among them. The rely (`env_ok`:
//! P5b and new Adds) shows that version k cannot remove that file again (`lemma_removed_once`).
use crate::ports::deltars::coupling::checker::*;
use crate::ports::deltars::coupling::history::*;
use crate::ports::deltars::coupling::store::{absent, mine_at, owner, grows_except, StoreView};
use crate::ports::deltars::coupling::views::*;
use crate::ports::deltars::delta_datafusion::{expr_matches, matching_files, axiom_matching_files};
use crate::ports::deltars::kernel::{Action, Add, IsolationLevel, Protocol, Remove};
use crate::ports::deltars::shims::bytes::Bytes;
use crate::ports::deltars::shims::datafusion::logical_expr::Expr;
use crate::ports::deltars::shims::delta_kernel::actions::proto_le;
use crate::protocol::Delta::live::*;
use crate::protocol::Delta::model;
use crate::ports::deltars::kernel::snapshot::{EagerSnapshot, snap_h, snapshot_version};
use crate::ports::deltars::kernel::transaction::CommitData;
use crate::ports::deltars::delta_datafusion::parse_expr;
use crate::ports::deltars::shims::glue::spec_as_deref;
use crate::ports::deltars::table::config::tp_iso;
use std::sync::Arc;
use vstd::prelude::*;

verus! {

broadcast use {vstd::seq_lib::group_seq_lib_default, vstd::set::Set::lemma_map_contains, vstd::map::group_map_lemmas};

/// What the commit loop holds fixed across its checks.
pub struct TxnIn {
    /// The read version.
    pub r0: int,
    /// The transaction's actions (`data.actions`).
    pub acts: Seq<Action>,
    pub whole: bool,
    /// The parsed read predicate.
    pub pred: Option<Expr>,
    /// The files read, when the operation names them (OPTIMIZE's plan).
    pub rf: Option<Seq<Add>>,
    pub app_ids: Set<String>,
    /// The table's isolation level at r0 (no passing check lets Metadata through, so it stays).
    pub iso: IsolationLevel,
    /// The protocol at r0.
    pub proto0: Protocol,
}

/// The read files the code checks, against the snapshot after versions 0..=s.
pub open spec fn reads_at(K: TxnIn, h: Seq<Bytes>, s: int) -> Seq<Add> {
    match K.rf {
        Some(rf) => rf,
        None => match K.pred {
            Some(p) => matching_files(table_files(h.take(s + 1)), seq![p]),
            None => table_files(h.take(s + 1)),
        },
    }
}

/// The check of version k against the snapshot after versions 0..=s.
pub open spec fn check_at(K: TxnIn, h: Seq<Bytes>, s: int, k: int) -> CheckIn {
    CheckIn {
        w: decode(h[k]),
        blind: blind_of(decode(h[k])),
        t: K.acts,
        whole: K.whole,
        pred: K.pred,
        reads: reads_at(K, h, s),
        app_ids: K.app_ids,
        iso: K.iso,
        proto: table_proto(h.take(s + 1)),
    }
}

/// Version k passed a check against the snapshot at s (or was empty, where the checker may downgrade the isolation
/// level and no rule can fire).
pub open spec fn check_ok_at(K: TxnIn, h: Seq<Bytes>, s: int, k: int) -> bool {
    &&& K.r0 <= s < k < h.len()
    &&& proto_le(table_proto(h.take(s + 1)), K.proto0)
    &&& (decode(h[k]).len() == 0 || facts(check_at(K, h, s, k), true))
}

pub open spec fn checked(K: TxnIn, h: Seq<Bytes>, k: int) -> bool {
    exists|s: int| #[trigger] check_ok_at(K, h, s, k)
}

/// What the transaction's preparation guarantees (host: the operation built its actions from the snapshot at r0;
/// gate class 2 until the operations are verified).
pub open spec fn prepared_ok(K: TxnIn, h: Seq<Bytes>) -> bool {
    &&& -1 <= K.r0 < h.len()
    &&& K.proto0 == table_proto(h.take(K.r0 + 1))
    // it removes files live at r0
    &&& forall|f: int| #[trigger] remove_ids(K.acts).contains(f) ==> model::live(abs_log(h), K.r0 + 1).contains(f)
    // the files it names as read are live at r0
    &&& (K.rf matches Some(rf) ==> forall|i: int| 0 <= i < rf.len() ==> model::live(abs_log(h), K.r0 + 1).contains(file_id(#[trigger] rf[i].path)))
    // [3c] one reconciling action per file: it never adds and removes a file, and adds a file once
    &&& add_ids(K.acts).disjoint(remove_ids(K.acts))
    &&& unique_adds(K.acts)
    // [3c] a creator writes the table's Metadata and Protocol
    &&& (K.r0 == -1 ==> metadatas_of(K.acts).len() > 0 && protocols_of(K.acts).len() > 0)
    // [3c] the table is not configured with snapshot isolation (Spark: not a table setting; the checker's downgrade
    // is separate)
    &&& K.iso != IsolationLevel::SnapshotIsolation
    // [3c] the application's isBlindAppend claim is true: no read predicate, no files named as read, not the whole
    // table, only Adds with dataChange
    &&& (blind_of(K.acts) ==> K.pred is None && K.rf is None && !K.whole && removes_of(K.acts).len() == 0
        && metadatas_of(K.acts).len() == 0 && protocols_of(K.acts).len() == 0
        && forall|i: int| 0 <= i < adds_of(K.acts).len() ==> (#[trigger] adds_of(K.acts)[i]).data_change)
}

/// The loop's fixed inputs, read off the prepared commit: the read snapshot's version (-1 for a creator, which read no
/// table), the commit's actions and operation, the files it names as read; the isolation level and protocol at the
/// read version, from the history.
pub open spec fn txn_in_of(table_data: Option<&EagerSnapshot>, data: &CommitData, read_files: &Option<Arc<[Add]>>, h: Seq<Bytes>) -> TxnIn {
    let r0 = match table_data {
        Some(snap) => snapshot_version(snap) as int,
        None => -1,
    };
    TxnIn {
        r0,
        acts: data.actions@,
        whole: data.operation.read_whole_table_spec(),
        pred: match data.operation.read_predicate_spec() {
            Some(p) => Some(parse_expr(p)),
            None => None,
        },
        rf: match spec_as_deref(read_files) {
            Some(x) => Some(x@),
            None => None,
        },
        app_ids: app_ids_of(data.actions@).to_set(),
        iso: tp_iso(table_props(h.take(r0 + 1))),
        proto0: table_proto(h.take(r0 + 1)),
    }
}

/// The prefix of the history up to `n` is the same in `a` and in its extension `b`.
pub proof fn lemma_take_prefix(a: Seq<Bytes>, b: Seq<Bytes>, n: int)
    requires
        a.is_prefix_of(b),
        0 <= n <= a.len(),
    ensures
        b.take(n) == a.take(n),
{
    assert(b.take(n) =~= a.take(n));
}

/// The loop's facts survive the growth of the history.
pub proof fn lemma_grow(K: TxnIn, a: Seq<Bytes>, b: Seq<Bytes>, n: int)
    requires
        a.is_prefix_of(b),
        K.r0 < n <= a.len(),
        prepared_ok(K, a),
        K.iso == tp_iso(table_props(a.take(K.r0 + 1))),
        forall|k: int| K.r0 < k < n ==> #[trigger] checked(K, a, k),
    ensures
        prepared_ok(K, b),
        K.iso == tp_iso(table_props(b.take(K.r0 + 1))),
        forall|k: int| K.r0 < k < n ==> #[trigger] checked(K, b, k),
{
    lemma_take_prefix(a, b, K.r0 + 1);
    lemma_live_prefix(a, b, K.r0 + 1);
    assert forall|k: int| K.r0 < k < n implies #[trigger] checked(K, b, k) by {
        assert(checked(K, a, k));
        let s = choose|s: int| #[trigger] check_ok_at(K, a, s, k);
        lemma_take_prefix(a, b, s + 1);
        assert(b[k] == a[k]);
        assert(check_at(K, b, s, k) == check_at(K, a, s, k));
        assert(check_ok_at(K, b, s, k));
    }
}

/// The live files after `n` versions are the same in `a` and in its extension `b`.
pub proof fn lemma_live_prefix(a: Seq<Bytes>, b: Seq<Bytes>, n: int)
    requires
        a.is_prefix_of(b),
        0 <= n <= a.len(),
    ensures
        model::live(abs_log(b), n) == model::live(abs_log(a), n),
{
    lemma_live_take(abs_log(b), n, n);
    lemma_live_take(abs_log(a), n, n);
    assert(abs_log(b).take(n) =~= abs_log(a).take(n));
}

/// The loop's facts hold of the history's prefix up to `m`.
pub proof fn lemma_take_facts(K: TxnIn, h: Seq<Bytes>, m: int)
    requires
        K.r0 < m <= h.len(),
        prepared_ok(K, h),
        forall|k: int| K.r0 < k < m ==> #[trigger] checked(K, h, k),
    ensures
        prepared_ok(K, h.take(m)),
        forall|k: int| K.r0 < k < m ==> #[trigger] checked(K, h.take(m), k),
{
    let hm = h.take(m);
    assert(hm.is_prefix_of(h));
    lemma_take_prefix(hm, h, K.r0 + 1);
    lemma_live_prefix(hm, h, K.r0 + 1);
    assert forall|k: int| K.r0 < k < m implies #[trigger] checked(K, hm, k) by {
        assert(checked(K, h, k));
        let s = choose|s: int| #[trigger] check_ok_at(K, h, s, k);
        lemma_take_prefix(hm, h, s + 1);
        assert(hm[k] == h[k]);
        assert(check_at(K, hm, s, k) == check_at(K, h, s, k));
        assert(check_ok_at(K, hm, s, k));
    }
}

/// A checked version carries no Metadata, and its protocols are no stronger than the one at the read version.
pub proof fn lemma_checked_meta_proto(K: TxnIn, h: Seq<Bytes>, k: int)
    requires
        checked(K, h, k),
    ensures
        metadatas_of(decode(h[k])).len() == 0,
        forall|i: int| 0 <= i < protocols_of(decode(h[k])).len() ==> proto_le(#[trigger] protocols_of(decode(h[k]))[i], K.proto0),
{
    let s = choose|s: int| #[trigger] check_ok_at(K, h, s, k);
    if decode(h[k]).len() == 0 {
        assert(decode(h[k]) =~= Seq::<Action>::empty());
        assert(metadatas_of(decode(h[k])) == Seq::<crate::ports::deltars::kernel::Metadata>::empty());
        assert(protocols_of(decode(h[k])) == Seq::<Protocol>::empty());
    } else {
        let c = check_at(K, h, s, k);
        assert forall|i: int| 0 <= i < protocols_of(decode(h[k])).len() implies proto_le(#[trigger] protocols_of(decode(h[k]))[i], K.proto0) by {
            assert(proto_le(protocols_of(c.w)[i], c.proto));
            lemma_proto_le_trans(protocols_of(c.w)[i], c.proto, K.proto0);
        }
    }
}

/// The snapshot after versions 0..=s, every version after r0 checked: its protocol is no stronger than the one at
/// r0, and its table properties are those at r0 (no Metadata passed).
pub proof fn lemma_snapshot_bounds(K: TxnIn, h: Seq<Bytes>, s: int)
    requires
        prepared_ok(K, h),
        K.r0 <= s < h.len(),
        forall|k: int| K.r0 < k <= s ==> #[trigger] checked(K, h, k),
    ensures
        proto_le(table_proto(h.take(s + 1)), K.proto0),
        table_props(h.take(s + 1)) == table_props(h.take(K.r0 + 1)),
    decreases s - K.r0,
{
    assert forall|k: int| K.r0 + 1 <= k < s + 1 implies metadatas_of(decode(#[trigger] h[k])).len() == 0 by {
        assert(checked(K, h, k));
        lemma_checked_meta_proto(K, h, k);
    }
    lemma_meta_last_same(h, K.r0 + 1, s + 1);
    if s > K.r0 {
        lemma_snapshot_bounds(K, h, s - 1);
        let hs = h.take(s + 1);
        assert(hs.drop_last() =~= h.take(s));
        assert(hs.last() == h[s]);
        let ps = protocols_of(decode(h[s]));
        if ps.len() > 0 {
            assert(checked(K, h, s));
            lemma_checked_meta_proto(K, h, s);
            assert(proto_le(ps[ps.len() - 1], K.proto0));
        }
    }
}

// ---------------------------------------------------------------- the spec transaction

/// The files the versions of `h` add.
pub open spec fn hist_add_ids(h: Seq<Bytes>) -> Set<int>
    decreases h.len(),
{
    if h.len() == 0 {
        Set::empty()
    } else {
        hist_add_ids(h.drop_last()).union(add_ids(decode(h.last())))
    }
}

/// Some version of `h` adds file f with an Add the predicate matches.
pub open spec fn matched_id(p: Expr, h: Seq<Bytes>, f: int) -> bool {
    exists|k: int, i: int| #![trigger adds_of(decode(h[k]))[i]]
        0 <= k < h.len() && 0 <= i < adds_of(decode(h[k])).len()
        && file_id(adds_of(decode(h[k]))[i].path) == f && expr_matches(p, adds_of(decode(h[k]))[i])
}

pub open spec fn rf_id_seq(rf: Seq<Add>) -> Seq<int> {
    rf.map_values(|a: Add| file_id(a.path))
}

pub open spec fn rf_ids(rf: Seq<Add>) -> Set<int> {
    rf_id_seq(rf).to_set()
}

/// The spec's read predicate: the files named as read, or those of `h` the predicate matches; and the files the
/// transaction removes (it read them to remove them, `txn_ok`).
pub open spec fn abs_pred(K: TxnIn, h: Seq<Bytes>) -> Set<int> {
    let own = remove_ids(K.acts);
    match K.rf {
        Some(rf) => rf_ids(rf).union(own),
        None => match K.pred {
            Some(p) => hist_add_ids(h).filter(|f: int| matched_id(p, h, f)).union(own),
            None => own,
        },
    }
}

/// The protocols of the versions of `h` no stronger than `q`.
pub open spec fn hist_proto_ids(h: Seq<Bytes>, q: Protocol) -> Set<int>
    decreases h.len(),
{
    if h.len() == 0 {
        Set::empty()
    } else {
        hist_proto_ids(h.drop_last(), q).union(
            protocols_of(decode(h.last())).to_set().filter(|x: Protocol| proto_le(x, q)).map(|x: Protocol| proto_id(x)),
        )
    }
}

/// The spec's supported protocols: those of `h` no stronger than the one at r0, that one, and the transaction's own.
pub open spec fn abs_supports(K: TxnIn, h: Seq<Bytes>) -> Set<int> {
    hist_proto_ids(h, K.proto0).insert(proto_id(K.proto0)).union(
        protocols_of(K.acts).to_set().map(|x: Protocol| proto_id(x)),
    )
}

/// `app_int`, as one function value (two closures with the same body are not known to be equal).
pub open spec fn app_int_fn() -> spec_fn(String) -> int {
    |s: String| app_int(s)
}

pub open spec fn abs_txn(K: TxnIn, h: Seq<Bytes>) -> model::Txn {
    let ms = metadatas_of(K.acts);
    let ps = protocols_of(K.acts);
    model::Txn {
        read: K.r0,
        pred: abs_pred(K, h),
        whole: K.whole,
        adds: Map::new(add_ids(K.acts), |f: int| has_dc_add(K.acts, f)),
        removes: Map::new(remove_ids(K.acts), |f: int| has_dc_remove(K.acts, f)),
        meta: if ms.len() > 0 { Some(meta_id(ms.last())) } else { None },
        proto: if ps.len() > 0 { Some(proto_id(ps.last())) } else { None },
        app: K.app_ids.map(app_int_fn()),
        iso: iso_of(K.iso),
        supports: abs_supports(K, h),
        blind: blind_of(K.acts),
    }
}

// ---------------------------------------------------------------- lemmas

pub proof fn lemma_hist_add_ids(h: Seq<Bytes>, k: int, i: int)
    requires
        0 <= k < h.len(),
        0 <= i < adds_of(decode(h[k])).len(),
    ensures
        hist_add_ids(h).contains(file_id(adds_of(decode(h[k]))[i].path)),
    decreases h.len(),
{
    if k == h.len() - 1 {
        lemma_add_ids(decode(h[k]), i);
    } else {
        assert(h.drop_last()[k] == h[k]);
        lemma_hist_add_ids(h.drop_last(), k, i);
    }
}

pub proof fn lemma_hist_proto_ids(h: Seq<Bytes>, q: Protocol, k: int, i: int)
    requires
        0 <= k < h.len(),
        0 <= i < protocols_of(decode(h[k])).len(),
        proto_le(protocols_of(decode(h[k]))[i], q),
    ensures
        hist_proto_ids(h, q).contains(proto_id(protocols_of(decode(h[k]))[i])),
    decreases h.len(),
{
    let x = protocols_of(decode(h[k]))[i];
    if k == h.len() - 1 {
        assert(protocols_of(decode(h.last())).to_set().contains(x));
        assert(protocols_of(decode(h.last())).to_set().filter(|x: Protocol| proto_le(x, q)).contains(x));
    } else {
        assert(h.drop_last()[k] == h[k]);
        lemma_hist_proto_ids(h.drop_last(), q, k, i);
    }
}

pub proof fn lemma_proto_le_trans(a: Protocol, b: Protocol, c: Protocol)
    requires
        proto_le(a, b),
        proto_le(b, c),
    ensures
        proto_le(a, c),
{
}

/// The transaction's view of a check of version k (step 3b): `txn_rel` holds for the spec transaction and version
/// k's spec commit.
pub proof fn lemma_txn_rel_at(K: TxnIn, h: Seq<Bytes>, s: int, k: int)
    requires
        rely(h),
        prepared_ok(K, h),
        check_ok_at(K, h, s, k),
        facts(check_at(K, h, s, k), true),
    ensures
        txn_rel(check_at(K, h, s, k), model::reads(abs_log(h), abs_txn(K, h)), abs_log(h)[k], abs_txn(K, h)),
{
    broadcast use lemma_file_id_injective;
    let c = check_at(K, h, s, k);
    let t = abs_txn(K, h);
    let log = abs_log(h);
    let w = log[k];
    let reads = model::reads(log, t);
    lemma_rely_all(h);
    lemma_abs_commit_rel(h[k]);
    assert(w == abs_commit(h[k]));
    lemma_has_metadata(K.acts);
    lemma_has_protocol(K.acts);
    // removes
    assert forall|f: int| #[trigger] t.removes.contains_key(f) <==> exists|i: int| 0 <= i < removes_of(c.t).len() && file_id(#[trigger] removes_of(c.t)[i].path) == f by {
        lemma_remove_ids_iff(K.acts, f);
    }
    // app ids
    assert forall|a: int| #[trigger] t.app.contains(a) <==> exists|x: String| #[trigger] c.app_ids.contains(x) && app_int(x) == a by {
        K.app_ids.lemma_map_contains(app_int_fn(), a);
        assert(c.app_ids == K.app_ids);
        assert(t.app == K.app_ids.map(app_int_fn()));
        if t.app.contains(a) {
            let x = choose|x: String| K.app_ids.contains(x) && a == app_int_fn()(x);
            assert(app_int_fn()(x) == app_int(x));
            assert(c.app_ids.contains(x) && app_int(x) == a);
        }
        if exists|x: String| #[trigger] c.app_ids.contains(x) && app_int(x) == a {
            let x = choose|x: String| #[trigger] c.app_ids.contains(x) && app_int(x) == a;
            assert(app_int_fn()(x) == a);
            assert(K.app_ids.contains(x));
        }
    }
    // a file version k adds is not one the transaction removes or names as read: those were live at r0, and Adds
    // are new
    assert forall|f: int| #[trigger] w.adds.contains_key(f) implies !remove_ids(K.acts).contains(f)
        && !(K.rf matches Some(rf) && rf_ids(rf).contains(f)) by {
        let live0 = model::live(log, K.r0 + 1);
        if remove_ids(K.acts).contains(f) || (K.rf matches Some(rf) && rf_ids(rf).contains(f)) {
            if !remove_ids(K.acts).contains(f) {
                let rf = K.rf->0;
                assert(rf_id_seq(rf).contains(f));
                let i = choose|i: int| 0 <= i < rf.len() && #[trigger] rf_id_seq(rf)[i] == f;
                assert(live0.contains(file_id(rf[i].path)));
            }
            assert(live0.contains(f));
            lemma_live_added(log, K.r0 + 1, f);
            let j0 = choose|j0: int| 0 <= j0 < K.r0 + 1 && j0 < log.len() && (#[trigger] log[j0]).adds.contains_key(f);
            assert(entry_ok(log, k));
            assert(!log[j0].adds.contains_key(f));
        }
    }
    // coverage: a read file version k removes with dataChange, and the transaction does not, is among the files
    // the check read
    assert forall|f: int| #[trigger] reads.contains(f) && model::data_change(w.removes).contains(f) && !t.removes.contains_key(f) implies
        exists|j: int| 0 <= j < c.reads.len() && file_id(#[trigger] c.reads[j].path) == f by {
        // version k removes f with dataChange: an action of it
        let i = choose|i: int| 0 <= i < removes_of(c.w).len() && file_id(#[trigger] removes_of(c.w)[i].path) == f && removes_of(c.w)[i].data_change;
        lemma_removes_of_index(c.w, i);
        let jw = choose|jw: int| 0 <= jw < c.w.len() && #[trigger] c.w[jw] == Action::Remove(removes_of(c.w)[i]);
        assert(is_dc_remove_of(c.w[jw], removes_of(c.w)[i].path));
        // so the transaction did not read the whole table (the check would have failed)
        assert(!c.whole);
        assert(!t.removes.contains_key(f));
        assert(!remove_ids(K.acts).contains(f));
        match K.rf {
            Some(rf) => {
                assert(rf_ids(rf).contains(f));
                assert(rf_id_seq(rf).contains(f));
                let j = choose|j: int| 0 <= j < rf.len() && #[trigger] rf_id_seq(rf)[j] == f;
                assert(file_id(c.reads[j].path) == f);
            },
            None => {
                let p = K.pred->0;
                assert(K.pred is Some);
                assert(matched_id(p, h, f));
                let (k2, i2) = choose|k2: int, i2: int| #![trigger adds_of(decode(h[k2]))[i2]]
                    0 <= k2 < h.len() && 0 <= i2 < adds_of(decode(h[k2])).len()
                    && file_id(adds_of(decode(h[k2]))[i2].path) == f && expr_matches(p, adds_of(decode(h[k2]))[i2]);
                // f is still live at s: otherwise version k would remove a file removed before
                if !model::live(log, s + 1).contains(f) {
                    lemma_removed_once(log, K.r0 + 1, s + 1, k, f);
                }
                let hs = h.take(s + 1);
                assert(abs_log(hs) =~= log.take(s + 1));
                lemma_live_take(log, s + 1, s + 1);
                axiom_table_files(hs);
                let tf = table_files(hs);
                let it = choose|it: int| 0 <= it < tf.len() && file_id(#[trigger] tf[it].path) == f;
                let (k3, j3) = choose|k3: int, j3: int| 0 <= k3 < hs.len() && 0 <= j3 < adds_of(decode(hs[k3])).len() && tf[it] == #[trigger] adds_of(decode(hs[k3]))[j3];
                assert(hs[k3] == h[k3]);
                lemma_unique_add(h, k3, j3, k2, i2);
                assert(expr_matches(p, tf[it]));
                axiom_matching_files(tf, p);
                let j = choose|j: int| 0 <= j < matching_files(tf, seq![p]).len() && #[trigger] matching_files(tf, seq![p])[j] == tf[it];
                assert(c.reads == matching_files(tf, seq![p]));
                assert(file_id(c.reads[j].path) == f);
            },
        }
    }
    // the predicate, on version k's adds
    assert forall|i: int| 0 <= i < adds_of(c.w).len() && #[trigger] t.pred.contains(file_id(adds_of(c.w)[i].path)) implies
        (c.pred matches Some(p) && expr_matches(p, adds_of(c.w)[i])) by {
        let f = file_id(adds_of(c.w)[i].path);
        assert(w.adds.contains_key(f));
        assert(!remove_ids(K.acts).contains(f));
        let p = K.pred->0;
        assert(K.rf is None && K.pred is Some);
        assert(matched_id(p, h, f));
        let (k2, i2) = choose|k2: int, i2: int| #![trigger adds_of(decode(h[k2]))[i2]]
            0 <= k2 < h.len() && 0 <= i2 < adds_of(decode(h[k2])).len()
            && file_id(adds_of(decode(h[k2]))[i2].path) == f && expr_matches(p, adds_of(decode(h[k2]))[i2]);
        lemma_unique_add(h, k, i, k2, i2);
    }
    // the supported protocols, on version k's protocols
    assert forall|i: int| 0 <= i < protocols_of(c.w).len() && proto_le(#[trigger] protocols_of(c.w)[i], c.proto) implies
        t.supports.contains(proto_id(protocols_of(c.w)[i])) by {
        lemma_proto_le_trans(protocols_of(c.w)[i], c.proto, K.proto0);
        lemma_hist_proto_ids(h, K.proto0, k, i);
    }
}

/// The landing obligation: every version after r0 passed a check, so none conflicts with the spec transaction.
pub proof fn lemma_landing(K: TxnIn, h: Seq<Bytes>)
    requires
        rely(h),
        prepared_ok(K, h),
        forall|k: int| K.r0 < k < h.len() ==> #[trigger] checked(K, h, k),
    ensures
        model::no_conflict(abs_log(h), abs_txn(K, h)),
{
    let log = abs_log(h);
    let t = abs_txn(K, h);
    assert forall|k: int| t.read + 1 <= k < log.len() implies !model::conflict(log, t, #[trigger] log[k]) by {
        assert(checked(K, h, k));
        let s = choose|s: int| #[trigger] check_ok_at(K, h, s, k);
        lemma_abs_commit_rel(h[k]);
        if decode(h[k]).len() == 0 {
            lemma_empty_commit(h[k]);
        } else {
            lemma_txn_rel_at(K, h, s, k);
            lemma_checker_sound(check_at(K, h, s, k), log, t, log[k]);
        }
    }
}

/// Every version of a history satisfying the rely is `entry_ok`.
pub proof fn lemma_rely_all(h: Seq<Bytes>)
    requires
        rely(h),
    ensures
        forall|i: int| 0 <= i < abs_log(h).len() ==> entry_ok(abs_log(h), i),
{
    assert forall|i: int| 0 <= i < abs_log(h).len() implies entry_ok(abs_log(h), i) by {
        assert(unique_adds(decode(h[i])));
    }
}

/// [3c] The writer's guarantee for bytes `b` at version `hv.len()`: if the versions below satisfy the rely, then `b`
/// there is a landed commit of the spec transaction, with one Add per file, and a Protocol if it is version 0.
pub open spec fn lands(K: TxnIn, hv: Seq<Bytes>, b: Bytes) -> bool {
    rely(hv) ==> {
        &&& crate::protocol::Delta::compose::landed(abs_log(hv.push(b)), hv.len() as int, abs_txn(K, hv))
        &&& unique_adds(decode(b))
        &&& (hv.len() == 0 ==> protocols_of(decode(b)).len() > 0)
    }
}

/// [3c] The bytes of the transaction's commit make its spec commit.
pub proof fn lemma_abs_commit_txn(K: TxnIn, hv: Seq<Bytes>, b: Bytes)
    requires
        views_eq(decode(b), K.acts),
        K.app_ids == app_ids_of(K.acts).to_set(),
    ensures
        abs_commit(b) == model::commit_of(owner(b), abs_txn(K, hv)),
{
    let d = decode(b);
    let w = abs_commit(b);
    let t = abs_txn(K, hv);
    assert(add_ids(d) == add_ids(K.acts));
    assert(remove_ids(d) == remove_ids(K.acts));
    assert(w.adds =~= t.adds);
    assert(w.removes =~= t.removes);
    assert forall|a: int| w.app.contains(a) <==> t.app.contains(a) by {
        let ids = app_ids_of(K.acts);
        K.app_ids.lemma_map_contains(app_int_fn(), a);
        let pids = ids.map_values(|x: String| app_int(x));
        if w.app.contains(a) {
            assert(pids.contains(a));
            let i = choose|i: int| 0 <= i < pids.len() && #[trigger] pids[i] == a;
            assert(K.app_ids.contains(ids[i]));
            assert(app_int_fn()(ids[i]) == a);
        }
        if t.app.contains(a) {
            let x = choose|x: String| K.app_ids.contains(x) && a == app_int_fn()(x);
            assert(ids.contains(x));
            let i = choose|i: int| 0 <= i < ids.len() && ids[i] == x;
            assert(pids[i] == a);
        }
    }
    assert(w.app =~= t.app);
}

/// [3c] The guarantee, proved before the put of bytes `b` at version v: from the loop's facts on history `a`.
pub proof fn lemma_lands(K: TxnIn, a: Seq<Bytes>, v: int, b: Bytes)
    requires
        prepared_ok(K, a),
        K.r0 < v <= a.len(),
        K.r0 == -1 ==> v == 0,
        forall|k: int| K.r0 < k < v ==> #[trigger] checked(K, a, k),
        views_eq(decode(b), K.acts),
        K.app_ids == app_ids_of(K.acts).to_set(),
    ensures
        lands(K, a.take(v), b),
{
    let hv = a.take(v);
    if rely(hv) {
        lemma_take_facts(K, a, v);
        lemma_landing(K, hv);
        let t = abs_txn(K, hv);
        let log = abs_log(hv.push(b));
        assert(log.take(v) =~= abs_log(hv));
        assert(log[v] == abs_commit(b));
        lemma_abs_commit_txn(K, hv, b);
        // its removes are among its reads
        assert forall|f: int| #[trigger] t.removes.contains_key(f) implies model::reads(log.take(v), t).contains(f) by {
            assert(remove_ids(K.acts).contains(f));
            assert(abs_pred(K, hv).contains(f));
        }
        // the protocol at its read version, which it supports
        if K.r0 >= 0 {
            lemma_proto_at_abs(hv, K.r0 + 1);
            lemma_proto_last_some(hv, K.r0 + 1);
            assert(table_proto(hv.take(K.r0 + 1)) == proto_last(hv.take(K.r0 + 1))->0);
            assert(t.supports.contains(proto_id(K.proto0)));
        }
        // its own protocol
        let ps = protocols_of(K.acts);
        if ps.len() > 0 {
            assert(ps.to_set().contains(ps[ps.len() - 1]));
            ps.to_set().lemma_map_contains(|x: Protocol| proto_id(x), proto_id(ps[ps.len() - 1]));
        }
        // a blind claim is true
        if t.blind {
            assert(removes_of(K.acts) =~= Seq::<Remove>::empty());
            assert(remove_ids(K.acts) =~= Set::<int>::empty());
            assert(t.pred =~= Set::<int>::empty());
            let aids = adds_of(K.acts).map_values(|a: Add| file_id(a.path));
            assert forall|f: int| t.adds.dom().contains(f) implies model::data_change(t.adds).contains(f) by {
                assert(aids.contains(f));
                let i = choose|i: int| 0 <= i < aids.len() && #[trigger] aids[i] == f;
                assert(adds_of(K.acts)[i].data_change);
                assert(has_dc_add(K.acts, f));
            }
            assert(model::data_change(t.adds) =~= t.adds.dom());
        }
        assert(crate::protocol::Delta::compose::landed(log, v, t));
    }
}

/// [3c] After the put of `b` at v: the only version that may be the writer's is v, and it carries the guarantee.
pub proof fn lemma_mine_lands(K: TxnIn, a: StoreView, n: StoreView, v: int, b: Bytes)
    requires
        grows_except(a, n, Some((v, b))),
        absent(a.h@@, a.me@),
        0 <= v <= a.h@@.len(),
        lands(K, a.h@@.take(v), b),
    ensures
        forall|k: int| 0 <= k < n.h@@.len() && owner(#[trigger] n.h@@[k]) == n.me@ ==> lands(K, n.h@@.take(k), n.h@@[k]),
{
    assert forall|k: int| 0 <= k < n.h@@.len() && owner(#[trigger] n.h@@[k]) == n.me@ implies lands(K, n.h@@.take(k), n.h@@[k]) by {
        if k < a.h@@.len() {
            assert(n.h@@[k] == a.h@@[k]);
        } else {
            assert(k == v && n.h@@[k] == b);
            assert(n.h@@.take(k) =~= a.h@@.take(v));
        }
    }
}

/// [3c] Growth by others keeps the guarantee of the writer's version.
pub proof fn lemma_mine_lands_grow(K: TxnIn, a: StoreView, n: StoreView)
    requires
        grows_except(a, n, None),
        forall|k: int| 0 <= k < a.h@@.len() && owner(#[trigger] a.h@@[k]) == a.me@ ==> lands(K, a.h@@.take(k), a.h@@[k]),
    ensures
        forall|k: int| 0 <= k < n.h@@.len() && owner(#[trigger] n.h@@[k]) == n.me@ ==> lands(K, n.h@@.take(k), n.h@@[k]),
{
    assert forall|k: int| 0 <= k < n.h@@.len() && owner(#[trigger] n.h@@[k]) == n.me@ implies lands(K, n.h@@.take(k), n.h@@[k]) by {
        assert(k < a.h@@.len());
        assert(n.h@@[k] == a.h@@[k]);
        assert(n.h@@.take(k) =~= a.h@@.take(k));
    }
}

// ---------------------------------------------------------------- the put record (3c, IOMatch)

/// Every put the writer issued carries the guarantee, is the writer's, and was issued on a prefix of the history.
pub open spec fn puts_ok(K: TxnIn, sv: StoreView) -> bool {
    forall|i: int| #![trigger sv.puts@@[i]] 0 <= i < sv.puts@@.len() ==> {
        let (hv, b) = sv.puts@@[i];
        &&& lands(K, hv, b)
        &&& owner(b) == sv.me@
        &&& hv.len() <= sv.h@@.len()
        &&& forall|j: int| 0 <= j < hv.len() ==> #[trigger] sv.h@@[j] == hv[j]
    }
}

/// Put i did not land: its version is another writer's.
pub open spec fn put_lost(sv: StoreView, i: int) -> bool {
    &&& sv.puts@@[i].0.len() < sv.h@@.len()
    &&& owner(sv.h@@[sv.puts@@[i].0.len() as int]) != sv.me@
}

/// Every put is lost.
pub open spec fn puts_lost(sv: StoreView) -> bool {
    forall|i: int| #![trigger sv.puts@@[i]] 0 <= i < sv.puts@@.len() ==> put_lost(sv, i)
}

/// Growth by others keeps the record's facts.
pub proof fn lemma_puts_grow(K: TxnIn, a: StoreView, n: StoreView)
    requires
        grows_except(a, n, None),
        puts_ok(K, a),
    ensures
        puts_ok(K, n),
        forall|i: int| 0 <= i < a.puts@@.len() && put_lost(a, i) ==> #[trigger] put_lost(n, i),
{
    assert forall|i: int| #![trigger n.puts@@[i]] 0 <= i < n.puts@@.len() implies ({
        let (hv, b) = n.puts@@[i];
        &&& lands(K, hv, b)
        &&& owner(b) == n.me@
        &&& hv.len() <= n.h@@.len()
        &&& forall|j: int| 0 <= j < hv.len() ==> #[trigger] n.h@@[j] == hv[j]
    }) by {
        assert(n.puts@@[i] == a.puts@@[i]);
        let (hv, b) = a.puts@@[i];
        assert forall|j: int| 0 <= j < hv.len() implies #[trigger] n.h@@[j] == hv[j] by {
            assert(a.h@@[j] == hv[j]);
        }
    }
    assert forall|i: int| 0 <= i < a.puts@@.len() && put_lost(a, i) implies #[trigger] put_lost(n, i) by {
        assert(n.puts@@[i] == a.puts@@[i]);
    }
}

/// After a put of `b` at v on history `a` with the guarantee: the record's facts hold of the new put too.
pub proof fn lemma_puts_push(K: TxnIn, a: StoreView, n: StoreView, v: int, b: Bytes)
    requires
        grows_except(a, n, Some((v, b))),
        puts_ok(K, a),
        0 <= v <= a.h@@.len(),
        lands(K, a.h@@.take(v), b),
        owner(b) == a.me@,
    ensures
        puts_ok(K, n),
        n.puts@@.len() == a.puts@@.len() + 1,
        n.puts@@.last().0.len() == v,
        forall|i: int| 0 <= i < a.puts@@.len() && put_lost(a, i) ==> #[trigger] put_lost(n, i),
{
    assert forall|i: int| #![trigger n.puts@@[i]] 0 <= i < n.puts@@.len() implies ({
        let (hv, bb) = n.puts@@[i];
        &&& lands(K, hv, bb)
        &&& owner(bb) == n.me@
        &&& hv.len() <= n.h@@.len()
        &&& forall|j: int| 0 <= j < hv.len() ==> #[trigger] n.h@@[j] == hv[j]
    }) by {
        if i < a.puts@@.len() {
            assert(n.puts@@[i] == a.puts@@[i]);
            let (hv, bb) = a.puts@@[i];
            assert forall|j: int| 0 <= j < hv.len() implies #[trigger] n.h@@[j] == hv[j] by {
                assert(a.h@@[j] == hv[j]);
            }
        } else {
            assert(n.puts@@[i] == (a.h@@.take(v), b));
        }
    }
    assert forall|i: int| 0 <= i < a.puts@@.len() && put_lost(a, i) implies #[trigger] put_lost(n, i) by {
        assert(n.puts@@[i] == a.puts@@[i]);
    }
}

/// The fixed inputs depend on the history only through its prefix up to the read version.
pub proof fn lemma_txn_in_of_stable(table_data: Option<&EagerSnapshot>, data: &CommitData, read_files: &Option<Arc<[Add]>>, a: Seq<Bytes>, b: Seq<Bytes>)
    requires
        a.is_prefix_of(b),
        txn_in_of(table_data, data, read_files, a).r0 < a.len(),
    ensures
        txn_in_of(table_data, data, read_files, a) == txn_in_of(table_data, data, read_files, b),
{
    lemma_take_prefix(a, b, txn_in_of(table_data, data, read_files, a).r0 + 1);
}

pub proof fn lemma_prefix_trans(a: Seq<Bytes>, b: Seq<Bytes>, c: Seq<Bytes>)
    requires
        a.is_prefix_of(b),
        b.is_prefix_of(c),
    ensures
        a.is_prefix_of(c),
{
    assert forall|i: int| 0 <= i < a.len() implies a[i] == c[i] by {
        assert(a[i] == b[i]);
    }
    assert(a =~= c.subrange(0, a.len() as int));
}

/// An empty version conflicts with nothing.
pub proof fn lemma_empty_commit(b: Bytes)
    requires
        decode(b).len() == 0,
    ensures
        forall|log: Seq<model::Commit>, t: model::Txn| !model::conflict(log, t, #[trigger] abs_commit(b)),
{
    let acts = decode(b);
    assert(acts =~= Seq::<Action>::empty());
    assert(adds_of(acts) == Seq::<Add>::empty());
    assert(removes_of(acts) == Seq::<Remove>::empty());
    assert(app_ids_of(acts) == Seq::<String>::empty());
    assert(add_ids(acts) =~= Set::<int>::empty());
    assert(remove_ids(acts) =~= Set::<int>::empty());
    assert(abs_commit(b).app =~= Set::<int>::empty());
    assert(model::data_change(abs_commit(b).removes) =~= Set::<int>::empty());
}

} // verus!
