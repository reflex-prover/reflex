//! [DL2] The conflict checker against the spec's conflict rule (coupling.md §1–§3).
//!
//! `facts(c, spark)` is what a passing check establishes, over plain data (`CheckIn`, read off a `ConflictChecker`).
//! The read-vs-remove check covers Removes with `dataChange = true` (#3982, kept; the spec's rule is the same). With
//! `spark = false` the remove-vs-remove check also covers only those: the code at the pin. With `spark = true` it covers
//! every Remove: Spark's checker, and the code after D3's fix (`ConflictChecker::check_conflicts` ensures it).
//! `lemma_checker_sound` derives `!model::conflict` from `facts(c, true)` and the abstraction; `lemma_d3` shows that
//! `facts(c, false)` admits a spec conflict.
use crate::ports::deltars::coupling::views::*;
use crate::ports::deltars::delta_datafusion::expr_matches;
use crate::ports::deltars::kernel::{Action, Add, IsolationLevel, Protocol, Remove};
use crate::ports::deltars::shims::datafusion::logical_expr::Expr;
use crate::ports::deltars::shims::delta_kernel::actions::proto_le;
use crate::protocol::Delta::model;
use vstd::prelude::*;

verus! {

/// The inputs of one conflict check, as data.
pub struct CheckIn {
    /// The winning commit's actions and its `isBlindAppend`.
    pub w: Seq<Action>,
    pub blind: bool,
    /// The transaction's actions, `read_whole_table`, read predicate, read files, app ids, isolation level.
    pub t: Seq<Action>,
    pub whole: bool,
    pub pred: Option<Expr>,
    pub reads: Seq<Add>,
    pub app_ids: Set<String>,
    pub iso: IsolationLevel,
    /// The protocol at the transaction's read snapshot.
    pub proto: Protocol,
}

pub open spec fn has_metadata(acts: Seq<Action>) -> bool {
    exists|k: int| 0 <= k < acts.len() && #[trigger] acts[k] is Metadata
}

pub open spec fn has_protocol(acts: Seq<Action>) -> bool {
    exists|k: int| 0 <= k < acts.len() && #[trigger] acts[k] is Protocol
}

/// Spark's rule for the files of the winning commit the transaction must not have missed.
pub open spec fn added_spec(c: CheckIn) -> Seq<Add> {
    match c.iso {
        IsolationLevel::SnapshotIsolation => Seq::empty(),
        IsolationLevel::WriteSerializable => if !has_metadata(c.t) && c.blind { Seq::empty() } else { adds_of(c.w) },
        IsolationLevel::Serializable => adds_of(c.w),
    }
}

/// `a` is a Remove of `x`, counted by the removal checks: every Remove (`spark`) or those with `dataChange` (the pin).
pub open spec fn counted_remove_of(a: Action, x: String, spark: bool) -> bool {
    a matches Action::Remove(r) && (spark || r.data_change) && r.path == x
}

pub proof fn lemma_has_metadata(acts: Seq<Action>)
    ensures
        has_metadata(acts) <==> metadatas_of(acts).len() > 0,
    decreases acts.len(),
{
    if acts.len() > 0 {
        lemma_has_metadata(acts.drop_last());
        if has_metadata(acts.drop_last()) {
            let k = choose|k: int| 0 <= k < acts.drop_last().len() && #[trigger] acts.drop_last()[k] is Metadata;
            assert(acts[k] is Metadata);
        }
        if has_metadata(acts) && !(acts.last() is Metadata) {
            let k = choose|k: int| 0 <= k < acts.len() && #[trigger] acts[k] is Metadata;
            assert(acts.drop_last()[k] is Metadata);
        }
    }
}

pub proof fn lemma_has_protocol(acts: Seq<Action>)
    ensures
        has_protocol(acts) <==> protocols_of(acts).len() > 0,
    decreases acts.len(),
{
    if acts.len() > 0 {
        lemma_has_protocol(acts.drop_last());
        if has_protocol(acts.drop_last()) {
            let k = choose|k: int| 0 <= k < acts.drop_last().len() && #[trigger] acts.drop_last()[k] is Protocol;
            assert(acts[k] is Protocol);
        }
        if has_protocol(acts) && !(acts.last() is Protocol) {
            let k = choose|k: int| 0 <= k < acts.len() && #[trigger] acts[k] is Protocol;
            assert(acts.drop_last()[k] is Protocol);
        }
    }
}

/// What a passing check establishes.
pub open spec fn facts(c: CheckIn, spark: bool) -> bool {
    let ps = protocols_of(c.w);
    let added = added_spec(c);
    // check_protocol_compatibility
    &&& forall|i: int| 0 <= i < ps.len() ==> proto_le(#[trigger] ps[i], c.proto)
    &&& (ps.len() > 0 ==> !has_protocol(c.t))
    // check_no_metadata_updates
    &&& metadatas_of(c.w).len() == 0
    // check_for_added_files_that_should_have_been_read_by_current_txn
    &&& (c.whole ==> added.len() == 0)
    &&& (c.pred matches Some(p) ==> (!c.whole ==> forall|i: int| 0 <= i < added.len() ==> !expr_matches(p, #[trigger] added[i])))
    // check_for_deleted_files_against_current_txn_read_files (Removes with dataChange)
    &&& forall|j: int, x: String| #![trigger is_dc_remove_of(c.w[j], x)] 0 <= j < c.w.len() && is_dc_remove_of(c.w[j], x)
            ==> !c.whole && !reads_path(c.reads, x)
    // check_for_deleted_files_against_current_txn_deleted_files
    &&& forall|i: int, j: int| #![trigger c.t[i], c.w[j]] 0 <= i < c.t.len() && 0 <= j < c.w.len() ==> !(
            c.t[i] matches Action::Remove(a) && counted_remove_of(c.w[j], a.path, spark))
    // check_for_updated_application_transaction_ids_that_current_txn_depends_on
    &&& forall|j: int| #![trigger c.w[j]] 0 <= j < c.w.len() ==> !(c.w[j] matches Action::Txn(x) && c.app_ids.contains(x.app_id))
}

// ---------------------------------------------------------------- the abstraction

/// A sequence of characters as an integer, one base-`0x11_0001` digit per character (a digit is the character's
/// code plus one, so no digit is zero and sequences of different lengths differ).
pub open spec fn seq_id(s: Seq<char>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { seq_id(s.drop_last()) * 0x11_0001 + (s.last() as int) + 1 }
}

proof fn lemma_seq_id_nonneg(s: Seq<char>)
    ensures seq_id(s) >= 0, s.len() > 0 ==> seq_id(s) >= 1,
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_seq_id_nonneg(s.drop_last());
        assert(seq_id(s.drop_last()) * 0x11_0001 >= 0) by (nonlinear_arith) requires seq_id(s.drop_last()) >= 0;
    }
}

proof fn lemma_digits(x: int, y: int, d: int, e: int)
    requires x * 0x11_0001 + d == y * 0x11_0001 + e, 1 <= d < 0x11_0001, 1 <= e < 0x11_0001,
    ensures x == y, d == e,
{
    assert(x == y) by (nonlinear_arith)
        requires x * 0x11_0001 + d == y * 0x11_0001 + e, 1 <= d < 0x11_0001, 1 <= e < 0x11_0001;
}

/// The encoding is injective.
pub proof fn lemma_seq_id_injective(a: Seq<char>, b: Seq<char>)
    requires seq_id(a) == seq_id(b),
    ensures a == b,
    decreases a.len(),
{
    lemma_seq_id_nonneg(a);
    lemma_seq_id_nonneg(b);
    if a.len() == 0 || b.len() == 0 {
        assert(a.len() == 0 && b.len() == 0);
        assert(a =~= b);
    } else {
        lemma_digits(seq_id(a.drop_last()), seq_id(b.drop_last()), (a.last() as int) + 1, (b.last() as int) + 1);
        lemma_seq_id_injective(a.drop_last(), b.drop_last());
        assert(a =~= a.drop_last().push(a.last()));
        assert(b =~= b.drop_last().push(b.last()));
    }
}

/// A file's identity in the spec: its path, as an integer (one path, one file).
pub closed spec fn file_id(path: String) -> int {
    seq_id(path@)
}

pub closed spec fn app_int(app_id: String) -> int {
    seq_id(app_id@)
}

pub uninterp spec fn proto_id(p: Protocol) -> int;

/// Files with one identity have one path.
pub broadcast proof fn lemma_file_id_injective(a: String, b: String)
    ensures
        #[trigger] file_id(a) == #[trigger] file_id(b) ==> a == b,
{
    if file_id(a) == file_id(b) {
        lemma_seq_id_injective(a@, b@);
        crate::ports::deltars::shims::axiom_string_view_injective(a, b);
    }
}

pub broadcast proof fn lemma_app_int_injective(a: String, b: String)
    ensures
        #[trigger] app_int(a) == #[trigger] app_int(b) ==> a == b,
{
    if app_int(a) == app_int(b) {
        lemma_seq_id_injective(a@, b@);
        crate::ports::deltars::shims::axiom_string_view_injective(a, b);
    }
}

pub open spec fn iso_of(l: IsolationLevel) -> model::Iso {
    match l {
        IsolationLevel::Serializable => model::Iso::Serializable,
        IsolationLevel::WriteSerializable => model::Iso::WriteSerializable,
        IsolationLevel::SnapshotIsolation => model::Iso::SnapshotIsolation,
    }
}

/// `w` is the spec commit of a winning commit with actions `acts` and `isBlindAppend` `blind`.
pub open spec fn commit_rel(acts: Seq<Action>, blind: bool, w: model::Commit) -> bool {
    &&& forall|f: int| #[trigger] w.adds.contains_key(f) <==> exists|i: int| 0 <= i < adds_of(acts).len() && file_id(#[trigger] adds_of(acts)[i].path) == f
    &&& forall|f: int| #[trigger] w.removes.contains_key(f) <==> exists|i: int| 0 <= i < removes_of(acts).len() && file_id(#[trigger] removes_of(acts)[i].path) == f
    &&& forall|f: int| #[trigger] w.removes.contains_key(f) && w.removes[f] ==>
            exists|i: int| 0 <= i < removes_of(acts).len() && file_id(#[trigger] removes_of(acts)[i].path) == f && removes_of(acts)[i].data_change
    &&& (w.meta is Some) == (metadatas_of(acts).len() > 0)
    &&& (w.proto is Some) == (protocols_of(acts).len() > 0)
    &&& (w.proto matches Some(x) ==> exists|i: int| 0 <= i < protocols_of(acts).len() && proto_id(#[trigger] protocols_of(acts)[i]) == x)
    &&& forall|a: int| #[trigger] w.app.contains(a) <==> exists|i: int| 0 <= i < app_ids_of(acts).len() && app_int(#[trigger] app_ids_of(acts)[i]) == a
    &&& w.blind == blind
}

/// `t` is the spec transaction of the check's transaction, given the spec's read set `reads` and winning commit `w`.
/// The predicate and the supported protocols are constrained on the files and protocols of `w` only: the spec's sets
/// are finite.
pub open spec fn txn_rel(c: CheckIn, reads: Set<int>, w: model::Commit, t: model::Txn) -> bool {
    &&& t.whole == c.whole
    &&& t.iso == iso_of(c.iso)
    &&& (t.meta is Some) == has_metadata(c.t)
    &&& (t.proto is Some) == has_protocol(c.t)
    &&& forall|f: int| #[trigger] t.removes.contains_key(f) <==> exists|i: int| 0 <= i < removes_of(c.t).len() && file_id(#[trigger] removes_of(c.t)[i].path) == f
    &&& forall|a: int| #[trigger] t.app.contains(a) <==> exists|s: String| #[trigger] c.app_ids.contains(s) && app_int(s) == a
    // the spec's read files that the winning commit removes with dataChange are among the files the code checks,
    // unless the transaction removes them too (the remove-vs-remove check covers those). Not every read file: with
    // decision B a read file an earlier version removed without dataChange is gone from later checks' read sets
    &&& forall|f: int| #[trigger] reads.contains(f) && model::data_change(w.removes).contains(f) && !t.removes.contains_key(f) ==>
            exists|k: int| 0 <= k < c.reads.len() && file_id(#[trigger] c.reads[k].path) == f
    // the spec's predicate is no wider than DataFusion's matching, on the added files
    &&& forall|i: int| 0 <= i < adds_of(c.w).len() && #[trigger] t.pred.contains(file_id(adds_of(c.w)[i].path)) ==>
            (c.pred matches Some(p) && expr_matches(p, adds_of(c.w)[i]))
    // a protocol of the winning commit no stronger than the read snapshot's is supported
    &&& forall|i: int| 0 <= i < protocols_of(c.w).len() && proto_le(#[trigger] protocols_of(c.w)[i], c.proto) ==>
            t.supports.contains(proto_id(protocols_of(c.w)[i]))
}

// ---------------------------------------------------------------- soundness

/// An element of `removes_of(acts)` is a Remove action of `acts`.
pub proof fn lemma_removes_of_index(acts: Seq<Action>, i: int)
    requires
        0 <= i < removes_of(acts).len(),
    ensures
        exists|j: int| 0 <= j < acts.len() && #[trigger] acts[j] == Action::Remove(removes_of(acts)[i]),
    decreases acts.len(),
{
    let prev = acts.drop_last();
    if i < removes_of(prev).len() {
        lemma_removes_of_index(prev, i);
        let j = choose|j: int| 0 <= j < prev.len() && #[trigger] prev[j] == Action::Remove(removes_of(prev)[i]);
        assert(acts[j] == prev[j]);
        match acts.last() {
            Action::Remove(r) => assert(removes_of(acts)[i] == removes_of(prev)[i]),
            _ => {},
        }
    } else {
        assert(acts[acts.len() - 1] == acts.last());
    }
}

/// An element of `app_ids_of(acts)` is the app id of a `Txn` action of `acts`.
pub proof fn lemma_app_ids_of_index(acts: Seq<Action>, i: int)
    requires
        0 <= i < app_ids_of(acts).len(),
    ensures
        exists|j: int| 0 <= j < acts.len() && (#[trigger] acts[j] matches Action::Txn(x) && x.app_id == app_ids_of(acts)[i]),
    decreases acts.len(),
{
    let prev = acts.drop_last();
    if i < app_ids_of(prev).len() {
        lemma_app_ids_of_index(prev, i);
        let j = choose|j: int| 0 <= j < prev.len() && (#[trigger] prev[j] matches Action::Txn(x) && x.app_id == app_ids_of(prev)[i]);
        assert(acts[j] == prev[j]);
        match acts.last() {
            Action::Txn(x) => assert(app_ids_of(acts)[i] == app_ids_of(prev)[i]),
            _ => {},
        }
    } else {
        assert(acts[acts.len() - 1] == acts.last());
    }
}

/// The checker is sound for the spec's rule when it counts every Remove (Spark's checker; the code after D3's fix).
pub proof fn lemma_checker_sound(c: CheckIn, log: Seq<model::Commit>, t: model::Txn, w: model::Commit)
    requires
        facts(c, true),
        commit_rel(c.w, c.blind, w),
        txn_rel(c, model::reads(log, t), w, t),
    ensures
        !model::conflict(log, t, w),
{
    broadcast use lemma_file_id_injective, lemma_app_int_injective;

    let ps = protocols_of(c.w);
    // protocol
    if w.proto is Some {
        let i = choose|i: int| 0 <= i < ps.len() && proto_id(#[trigger] ps[i]) == w.proto->0;
        assert(proto_le(ps[i], c.proto));
        assert(t.supports.contains(proto_id(ps[i])));
    }
    // added files
    assert forall|f: int| !(#[trigger] model::added_to_check(t, w).contains(f) && (t.whole || t.pred.contains(f))) by {
        if model::added_to_check(t, w).contains(f) {
            assert(w.adds.contains_key(f));
            let i = choose|i: int| 0 <= i < adds_of(c.w).len() && file_id(#[trigger] adds_of(c.w)[i].path) == f;
            assert(added_spec(c) == adds_of(c.w));
            assert(added_spec(c)[i] == adds_of(c.w)[i]);
            if t.pred.contains(f) {
                assert(t.pred.contains(file_id(adds_of(c.w)[i].path)));
            }
        }
    }
    // removes (with dataChange) vs read files
    assert forall|f: int| !(#[trigger] model::data_change(w.removes).contains(f) && (t.whole || model::reads(log, t).contains(f))) by {
        if model::data_change(w.removes).contains(f) {
            assert(w.removes.contains_key(f) && w.removes[f]);
            let i = choose|i: int| 0 <= i < removes_of(c.w).len() && file_id(#[trigger] removes_of(c.w)[i].path) == f && removes_of(c.w)[i].data_change;
            let r = removes_of(c.w)[i];
            lemma_removes_of_index(c.w, i);
            let j = choose|j: int| 0 <= j < c.w.len() && #[trigger] c.w[j] == Action::Remove(r);
            assert(is_dc_remove_of(c.w[j], r.path));
            if model::reads(log, t).contains(f) && t.removes.contains_key(f) {
                // the transaction removes it too: the remove-vs-remove fact
                let i2 = choose|i2: int| 0 <= i2 < removes_of(c.t).len() && file_id(#[trigger] removes_of(c.t)[i2].path) == f;
                let a = removes_of(c.t)[i2];
                lemma_removes_of_index(c.t, i2);
                let j2 = choose|j2: int| 0 <= j2 < c.t.len() && #[trigger] c.t[j2] == Action::Remove(a);
                assert(a.path == r.path);
                assert(counted_remove_of(c.w[j], a.path, true));
                assert(!(c.t[j2] matches Action::Remove(a2) && counted_remove_of(c.w[j], a2.path, true)));
            } else if model::reads(log, t).contains(f) {
                let k = choose|k: int| 0 <= k < c.reads.len() && file_id(#[trigger] c.reads[k].path) == f;
                assert(c.reads[k].path == r.path);
                assert(reads_path(c.reads, r.path));
            }
        }
    }
    // removes vs removes
    assert forall|f: int| !(#[trigger] w.removes.contains_key(f) && t.removes.contains_key(f)) by {
        if w.removes.contains_key(f) && t.removes.contains_key(f) {
            let i = choose|i: int| 0 <= i < removes_of(c.w).len() && file_id(#[trigger] removes_of(c.w)[i].path) == f;
            let r = removes_of(c.w)[i];
            lemma_removes_of_index(c.w, i);
            let j = choose|j: int| 0 <= j < c.w.len() && #[trigger] c.w[j] == Action::Remove(r);
            let i2 = choose|i2: int| 0 <= i2 < removes_of(c.t).len() && file_id(#[trigger] removes_of(c.t)[i2].path) == f;
            let a = removes_of(c.t)[i2];
            lemma_removes_of_index(c.t, i2);
            let j2 = choose|j2: int| 0 <= j2 < c.t.len() && #[trigger] c.t[j2] == Action::Remove(a);
            assert(a.path == r.path);
            assert(counted_remove_of(c.w[j], a.path, true));
            assert(!(c.t[j2] matches Action::Remove(a2) && counted_remove_of(c.w[j], a2.path, true)));
        }
    }
    // app ids
    assert forall|a: int| !(#[trigger] w.app.contains(a) && t.app.contains(a)) by {
        if w.app.contains(a) && t.app.contains(a) {
            let i = choose|i: int| 0 <= i < app_ids_of(c.w).len() && app_int(#[trigger] app_ids_of(c.w)[i]) == a;
            lemma_app_ids_of_index(c.w, i);
            let j = choose|j: int| 0 <= j < c.w.len() && (#[trigger] c.w[j] matches Action::Txn(x) && x.app_id == app_ids_of(c.w)[i]);
            let s = choose|s: String| #[trigger] c.app_ids.contains(s) && app_int(s) == a;
            assert(s == app_ids_of(c.w)[i]);
        }
    }
}

/// D3, as a theorem: the facts a passing check establishes at the pin (`spark = false`) admit a winning commit that the
/// spec's rule makes a conflict. The winning commit removes, with `dataChange = false` (an OPTIMIZE that compacted the
/// file), a file the transaction also removes (a full overwrite or DELETE: W7, W8). The pin's remove-vs-remove check
/// skips it; the spec's rule (Spark's, upstream's #4943) counts it.
pub proof fn lemma_d3(r: Remove, a: Remove, proto: Protocol, w: model::Commit, t: model::Txn, log: Seq<model::Commit>)
    requires
        !r.data_change,
        a.path == r.path,
        // the transaction removes the file and reads nothing by predicate
        t.removes == map![file_id(a.path) => true],
        t.pred.is_empty(),
        !t.whole,
        t.app.is_empty(),
        t.meta is None,
        t.proto is None,
        t.iso == model::Iso::Serializable,
        // the winning commit removes it too, without data change, and nothing else
        w.adds.dom().is_empty(),
        w.removes == map![file_id(r.path) => false],
        w.meta is None,
        w.proto is None,
        w.app.is_empty(),
        !w.blind,
    ensures
        ({
            let c = CheckIn {
                w: seq![Action::Remove(r)],
                blind: false,
                t: seq![Action::Remove(a)],
                whole: false,
                pred: None,
                reads: Seq::empty(),
                app_ids: Set::empty(),
                iso: IsolationLevel::Serializable,
                proto,
            };
            &&& facts(c, false)
            &&& commit_rel(c.w, c.blind, w)
            &&& txn_rel(c, model::reads(log, t), w, t)
            &&& model::conflict(log, t, w)
        }),
{
    let c = CheckIn {
        w: seq![Action::Remove(r)],
        blind: false,
        t: seq![Action::Remove(a)],
        whole: false,
        pred: None,
        reads: Seq::empty(),
        app_ids: Set::empty(),
        iso: IsolationLevel::Serializable,
        proto,
    };
    let f = file_id(a.path);
    // the views of the one-action sequences
    assert(c.w.drop_last() =~= Seq::<Action>::empty());
    assert(c.t.drop_last() =~= Seq::<Action>::empty());
    assert(c.w.last() == Action::Remove(r));
    assert(c.t.last() == Action::Remove(a));
    assert(removes_of(Seq::<Action>::empty()) == Seq::<Remove>::empty());
    assert(adds_of(Seq::<Action>::empty()) == Seq::<Add>::empty());
    assert(metadatas_of(Seq::<Action>::empty()) == Seq::<crate::ports::deltars::kernel::Metadata>::empty());
    assert(protocols_of(Seq::<Action>::empty()) == Seq::<Protocol>::empty());
    assert(app_ids_of(Seq::<Action>::empty()) == Seq::<String>::empty());
    assert(removes_of(c.w) =~= seq![r]);
    assert(removes_of(c.t) =~= seq![a]);
    assert(adds_of(c.w) =~= Seq::<Add>::empty());
    assert(metadatas_of(c.w) =~= Seq::<crate::ports::deltars::kernel::Metadata>::empty());
    assert(protocols_of(c.w) =~= Seq::<Protocol>::empty());
    assert(protocols_of(c.t) =~= Seq::<Protocol>::empty());
    assert(app_ids_of(c.w) =~= Seq::<String>::empty());
    // the pin's facts hold: the winning Remove has no data change, so neither removal check counts it
    assert forall|j: int, x: String| 0 <= j < c.w.len() && is_dc_remove_of(c.w[j], x) implies !c.whole && !reads_path(c.reads, x) by {
        assert(c.w[j] == Action::Remove(r));
    }
    assert forall|i: int, j: int| 0 <= i < c.t.len() && 0 <= j < c.w.len() implies !(
        #[trigger] c.t[i] matches Action::Remove(x) && counted_remove_of(#[trigger] c.w[j], x.path, false)) by {
        assert(c.w[j] == Action::Remove(r));
    }
    assert(!has_protocol(c.t)) by {
        assert forall|k: int| 0 <= k < c.t.len() implies !(#[trigger] c.t[k] is Protocol) by {
            assert(c.t[k] == Action::Remove(a));
        }
    }
    assert(!has_metadata(c.t)) by {
        assert forall|k: int| 0 <= k < c.t.len() implies !(#[trigger] c.t[k] is Metadata) by {
            assert(c.t[k] == Action::Remove(a));
        }
    }
    assert(facts(c, false));
    // the abstraction
    assert forall|g: int| #[trigger] w.removes.contains_key(g) <==> exists|i: int| 0 <= i < removes_of(c.w).len() && file_id(#[trigger] removes_of(c.w)[i].path) == g by {
        if w.removes.contains_key(g) {
            assert(removes_of(c.w)[0] == r);
        }
    }
    assert(commit_rel(c.w, c.blind, w));
    assert forall|g: int| #[trigger] t.removes.contains_key(g) <==> exists|i: int| 0 <= i < removes_of(c.t).len() && file_id(#[trigger] removes_of(c.t)[i].path) == g by {
        if t.removes.contains_key(g) {
            assert(removes_of(c.t)[0] == a);
        }
    }
    assert(model::reads(log, t).is_empty()) by {
        assert(model::reads(log, t).subset_of(t.pred));
    }
    assert(txn_rel(c, model::reads(log, t), w, t));
    // and the spec's rule: both commits remove the file
    assert(w.removes.contains_key(f) && t.removes.contains_key(f));
    assert(model::conflict(log, t, w));
}

} // verus!
