//! [DL2 step 3b] The store's history as a spec log (docs/ghost-log/delta-rs/coupling.md §4). Each version's bytes
//! decode to actions (`decode`, the host's `get_actions`), and the actions abstract to a spec commit (`abs_commit`,
//! which satisfies checker.rs's `commit_rel`). Over this log:
//! - the rely on other writers' versions (`env_ok`): each removes only live files and adds only new ones (P5b and
//!   freshness, which a verified writer guarantees for its own version), with one Add per file;
//! - the snapshot replay (`table_files`, `table_proto`, `table_props`): the table after a prefix of the history.
use crate::ports::deltars::coupling::checker::{app_int, commit_rel, file_id, proto_id, lemma_file_id_injective};
use crate::ports::deltars::coupling::store::owner;
use crate::ports::deltars::coupling::views::*;
use crate::ports::deltars::kernel::{Action, Add, CommitInfo, Metadata, Protocol, Remove};
use crate::ports::deltars::shims::bytes::Bytes;
use crate::ports::deltars::shims::delta_kernel::table_properties::TableProperties;
use crate::protocol::Delta::live::entry_ok;
use crate::protocol::Delta::model;
use vstd::prelude::*;

verus! {

broadcast use vstd::seq_lib::group_seq_lib_default;

/// The actions of a version's bytes (host view; `get_actions` returns them, gate class 2: the JSON codec).
pub uninterp spec fn decode(b: Bytes) -> Seq<Action>;

/// The first CommitInfo action (`WinningCommitSummary::try_new` keeps it).
pub open spec fn first_commit_info(acts: Seq<Action>) -> Option<CommitInfo>
    decreases acts.len(),
{
    if acts.len() == 0 {
        None
    } else {
        match first_commit_info(acts.drop_last()) {
            Some(c) => Some(c),
            None => match acts.last() {
                Action::CommitInfo(c) => Some(c),
                _ => None,
            },
        }
    }
}

/// `commitInfo.isBlindAppend` is set and true.
pub open spec fn blind_of(acts: Seq<Action>) -> bool {
    first_commit_info(acts) matches Some(c) && c.is_blind_append == Some(true)
}

pub open spec fn add_ids(acts: Seq<Action>) -> Set<int> {
    adds_of(acts).map_values(|a: Add| file_id(a.path)).to_set()
}

pub open spec fn remove_ids(acts: Seq<Action>) -> Set<int> {
    removes_of(acts).map_values(|r: Remove| file_id(r.path)).to_set()
}

/// A metadata action's identity in the spec (opaque, as `proto_id`).
pub uninterp spec fn meta_id(m: Metadata) -> int;

pub open spec fn has_dc_add(acts: Seq<Action>, f: int) -> bool {
    exists|i: int| #![trigger adds_of(acts)[i]] 0 <= i < adds_of(acts).len() && file_id(adds_of(acts)[i].path) == f && adds_of(acts)[i].data_change
}

pub open spec fn has_dc_remove(acts: Seq<Action>, f: int) -> bool {
    exists|i: int| #![trigger removes_of(acts)[i]] 0 <= i < removes_of(acts).len() && file_id(removes_of(acts)[i].path) == f && removes_of(acts)[i].data_change
}

/// The spec commit of a version's bytes.
pub open spec fn abs_commit(b: Bytes) -> model::Commit {
    let acts = decode(b);
    let ms = metadatas_of(acts);
    let ps = protocols_of(acts);
    model::Commit {
        txn: owner(b),
        adds: Map::new(add_ids(acts), |f: int| has_dc_add(acts, f)),
        removes: Map::new(remove_ids(acts), |f: int| has_dc_remove(acts, f)),
        meta: if ms.len() > 0 { Some(meta_id(ms.last())) } else { None },
        proto: if ps.len() > 0 { Some(proto_id(ps.last())) } else { None },
        app: app_ids_of(acts).map_values(|s: String| app_int(s)).to_set(),
        blind: blind_of(acts),
    }
}

/// The spec log of a history.
pub open spec fn abs_log(h: Seq<Bytes>) -> Seq<model::Commit> {
    h.map_values(|b: Bytes| abs_commit(b))
}

/// `abs_commit` is a spec commit of the decoded actions, in the sense of the checker's abstraction.
pub proof fn lemma_abs_commit_rel(b: Bytes)
    ensures
        commit_rel(decode(b), blind_of(decode(b)), abs_commit(b)),
{
    broadcast use vstd::map::group_map_lemmas;
    let acts = decode(b);
    let w = abs_commit(b);
    let adds = adds_of(acts);
    let rems = removes_of(acts);
    let apps = app_ids_of(acts);
    let aids = adds.map_values(|a: Add| file_id(a.path));
    let rids = rems.map_values(|r: Remove| file_id(r.path));
    let pids = apps.map_values(|s: String| app_int(s));
    assert(add_ids(acts) == aids.to_set());
    assert(remove_ids(acts) == rids.to_set());
    assert(w.app == pids.to_set());
    assert forall|f: int| #[trigger] w.adds.contains_key(f) <==> exists|i: int| 0 <= i < adds.len() && file_id(#[trigger] adds[i].path) == f by {
        if w.adds.contains_key(f) {
            assert(aids.contains(f));
            let i = choose|i: int| 0 <= i < aids.len() && #[trigger] aids[i] == f;
            assert(file_id(adds[i].path) == f);
        }
        if exists|i: int| 0 <= i < adds.len() && file_id(#[trigger] adds[i].path) == f {
            let i = choose|i: int| 0 <= i < adds.len() && file_id(#[trigger] adds[i].path) == f;
            assert(aids[i] == f);
        }
    }
    assert forall|f: int| #[trigger] w.removes.contains_key(f) <==> exists|i: int| 0 <= i < rems.len() && file_id(#[trigger] rems[i].path) == f by {
        if w.removes.contains_key(f) {
            assert(rids.contains(f));
            let i = choose|i: int| 0 <= i < rids.len() && #[trigger] rids[i] == f;
            assert(file_id(rems[i].path) == f);
        }
        if exists|i: int| 0 <= i < rems.len() && file_id(#[trigger] rems[i].path) == f {
            let i = choose|i: int| 0 <= i < rems.len() && file_id(#[trigger] rems[i].path) == f;
            assert(rids[i] == f);
        }
    }
    assert forall|f: int| #[trigger] w.removes.contains_key(f) && w.removes[f] implies
        exists|i: int| 0 <= i < rems.len() && file_id(#[trigger] rems[i].path) == f && rems[i].data_change by {
        assert(has_dc_remove(acts, f));
    }
    assert forall|a: int| #[trigger] w.app.contains(a) <==> exists|i: int| 0 <= i < apps.len() && app_int(#[trigger] apps[i]) == a by {
        if w.app.contains(a) {
            assert(pids.contains(a));
            let i = choose|i: int| 0 <= i < pids.len() && #[trigger] pids[i] == a;
            assert(app_int(apps[i]) == a);
        }
        if exists|i: int| 0 <= i < apps.len() && app_int(#[trigger] apps[i]) == a {
            let i = choose|i: int| 0 <= i < apps.len() && app_int(#[trigger] apps[i]) == a;
            assert(pids[i] == a);
        }
    }
    let ps = protocols_of(acts);
    if ps.len() > 0 {
        assert(proto_id(ps[ps.len() - 1]) == w.proto->0);
    }
}

/// The file of an Add is among the commit's added ids.
pub proof fn lemma_add_ids(acts: Seq<Action>, i: int)
    requires
        0 <= i < adds_of(acts).len(),
    ensures
        add_ids(acts).contains(file_id(adds_of(acts)[i].path)),
{
    let aids = adds_of(acts).map_values(|a: Add| file_id(a.path));
    assert(aids[i] == file_id(adds_of(acts)[i].path));
}

/// The removed ids are the files of the commit's Removes.
pub proof fn lemma_remove_ids_iff(acts: Seq<Action>, f: int)
    ensures
        remove_ids(acts).contains(f) <==> exists|i: int| 0 <= i < removes_of(acts).len() && file_id(#[trigger] removes_of(acts)[i].path) == f,
{
    let rems = removes_of(acts);
    let rids = rems.map_values(|r: Remove| file_id(r.path));
    if remove_ids(acts).contains(f) {
        assert(rids.contains(f));
        let i = choose|i: int| 0 <= i < rids.len() && #[trigger] rids[i] == f;
        assert(file_id(rems[i].path) == f);
    }
    if exists|i: int| 0 <= i < rems.len() && file_id(#[trigger] rems[i].path) == f {
        let i = choose|i: int| 0 <= i < rems.len() && file_id(#[trigger] rems[i].path) == f;
        assert(rids[i] == f);
    }
}

// ---------------------------------------------------------------- the rely

/// A version has one Add per file (PROTOCOL.md: one reconciling action per file and commit).
pub open spec fn unique_adds(acts: Seq<Action>) -> bool {
    forall|i: int, j: int| 0 <= i < adds_of(acts).len() && 0 <= j < adds_of(acts).len()
        && file_id(#[trigger] adds_of(acts)[i].path) == file_id(#[trigger] adds_of(acts)[j].path) ==> i == j
}

/// Two Adds of the history with the same file are the same Add (one version adds a file, once).
pub proof fn lemma_unique_add(h: Seq<Bytes>, k1: int, i1: int, k2: int, i2: int)
    requires
        rely(h),
        0 <= k1 < h.len(),
        0 <= k2 < h.len(),
        0 <= i1 < adds_of(decode(h[k1])).len(),
        0 <= i2 < adds_of(decode(h[k2])).len(),
        file_id(adds_of(decode(h[k1]))[i1].path) == file_id(adds_of(decode(h[k2]))[i2].path),
    ensures
        adds_of(decode(h[k1]))[i1] == adds_of(decode(h[k2]))[i2],
{
    let log = abs_log(h);
    let f = file_id(adds_of(decode(h[k1]))[i1].path);
    lemma_abs_commit_rel(h[k1]);
    lemma_abs_commit_rel(h[k2]);
    assert(log[k1] == abs_commit(h[k1]));
    assert(log[k2] == abs_commit(h[k2]));
    assert(log[k1].adds.contains_key(f));
    assert(log[k2].adds.contains_key(f));
    if k1 < k2 {
        assert(entry_ok(log, k2));
    } else if k2 < k1 {
        assert(entry_ok(log, k1));
    } else {
        assert(unique_adds(decode(h[k1])));
    }
}

/// The rely, owner-free (step 3c): every version removes only live files and adds only new ones, with one Add per
/// file, and version 0 (the table's creation) carries a Protocol. The composition proves it of every prefix of the
/// store's history from the writers' guarantees (`coupling/compose.rs`).
pub open spec fn rely(h: Seq<Bytes>) -> bool {
    &&& forall|k: int| 0 <= k < h.len() ==> entry_ok(abs_log(h), k) && unique_adds(decode(#[trigger] h[k]))
    &&& (h.len() > 0 ==> protocols_of(decode(h[0])).len() > 0)
}

/// Two action sequences with the same views make the same spec commit (the commit's bytes and the prepared actions:
/// the retry count the loop rewrites is in neither).
pub open spec fn views_eq(a: Seq<Action>, b: Seq<Action>) -> bool {
    &&& adds_of(a) == adds_of(b)
    &&& removes_of(a) == removes_of(b)
    &&& metadatas_of(a) == metadatas_of(b)
    &&& protocols_of(a) == protocols_of(b)
    &&& app_ids_of(a) == app_ids_of(b)
    &&& blind_of(a) == blind_of(b)
}

/// The spec log's protocol after n versions is the replay's.
pub proof fn lemma_proto_at_abs(h: Seq<Bytes>, n: int)
    requires
        0 <= n <= h.len(),
    ensures
        model::proto_at(abs_log(h), n) == (match proto_last(h.take(n)) {
            Some(p) => Some(proto_id(p)),
            None => None,
        }),
    decreases n,
{
    if n > 0 {
        lemma_proto_at_abs(h, n - 1);
        let hn = h.take(n);
        assert(hn.drop_last() =~= h.take(n - 1));
        assert(hn.last() == h[n - 1]);
        let ps = protocols_of(decode(h[n - 1]));
        if ps.len() > 0 {
            assert(abs_log(h)[n - 1].proto == Some(proto_id(ps.last())));
        }
    } else {
        assert(h.take(0) =~= Seq::<Bytes>::empty());
    }
}

/// When version 0 carries a Protocol, the replay of any nonempty prefix has one.
pub proof fn lemma_proto_last_some(h: Seq<Bytes>, n: int)
    requires
        1 <= n <= h.len(),
        protocols_of(decode(h[0])).len() > 0,
    ensures
        proto_last(h.take(n)) is Some,
    decreases n,
{
    let hn = h.take(n);
    assert(hn.drop_last() =~= h.take(n - 1));
    assert(hn.last() == h[n - 1]);
    if n > 1 {
        lemma_proto_last_some(h, n - 1);
    }
}

// ---------------------------------------------------------------- the snapshot replay

/// The live files of the table after the versions `hp`, as their Adds (host: delta-kernel's log replay).
pub uninterp spec fn table_files(hp: Seq<Bytes>) -> Seq<Add>;

/// The replay contract for files (gate class 2): the files are the spec log's live files, each an Add of a version.
pub proof fn axiom_table_files(hp: Seq<Bytes>)
    ensures
        forall|f: int| #[trigger] model::live(abs_log(hp), hp.len() as int).contains(f) <==>
            exists|i: int| 0 <= i < table_files(hp).len() && file_id(#[trigger] table_files(hp)[i].path) == f,
        forall|i: int| #![trigger table_files(hp)[i]] 0 <= i < table_files(hp).len() ==>
            exists|k: int, j: int| 0 <= k < hp.len() && 0 <= j < adds_of(decode(hp[k])).len() && table_files(hp)[i] == #[trigger] adds_of(decode(hp[k]))[j],
{
    admit();
}

/// The last Protocol action of the versions `hp`.
pub open spec fn proto_last(hp: Seq<Bytes>) -> Option<Protocol>
    decreases hp.len(),
{
    if hp.len() == 0 {
        None
    } else {
        let ps = protocols_of(decode(hp.last()));
        if ps.len() > 0 { Some(ps.last()) } else { proto_last(hp.drop_last()) }
    }
}

/// The last Metadata action of the versions `hp`.
pub open spec fn meta_last(hp: Seq<Bytes>) -> Option<Metadata>
    decreases hp.len(),
{
    if hp.len() == 0 {
        None
    } else {
        let ms = metadatas_of(decode(hp.last()));
        if ms.len() > 0 { Some(ms.last()) } else { meta_last(hp.drop_last()) }
    }
}

pub uninterp spec fn no_protocol() -> Protocol;

/// The protocol in force after the versions `hp` (the replay's).
pub open spec fn table_proto(hp: Seq<Bytes>) -> Protocol {
    match proto_last(hp) {
        Some(p) => p,
        None => no_protocol(),
    }
}

/// The table properties a Metadata action configures (host: parsing `configuration`).
pub uninterp spec fn meta_props(m: Option<Metadata>) -> TableProperties;

/// The table properties in force after the versions `hp` (the replay's).
pub open spec fn table_props(hp: Seq<Bytes>) -> TableProperties {
    meta_props(meta_last(hp))
}

/// No version in `a..b` carries Metadata: the metadata in force is unchanged.
pub proof fn lemma_meta_last_same(h: Seq<Bytes>, a: int, b: int)
    requires
        0 <= a <= b <= h.len(),
        forall|k: int| a <= k < b ==> metadatas_of(decode(#[trigger] h[k])).len() == 0,
    ensures
        meta_last(h.take(b)) == meta_last(h.take(a)),
    decreases b - a,
{
    if b > a {
        lemma_meta_last_same(h, a, b - 1);
        assert(h.take(b).drop_last() =~= h.take(b - 1));
        assert(h.take(b).last() == h[b - 1]);
    }
}

} // verus!
