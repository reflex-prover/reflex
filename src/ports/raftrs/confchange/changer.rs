//! Port of raft-rs `src/confchange/changer.rs` (pinned: third_party/raft-rs.lock).
//! Seeded verbatim by scripts/port_seed.py (import re-anchoring only);
//! every further edit is logged in docs/ghost-log/raftrs/port-audit.md §4.
//! Measure against the original with scripts/port_diff.sh.

// Copyright 2020 TiKV Project Authors. Licensed under Apache-2.0.

use crate::ports::raftrs::eraftpb::{ConfChangeSingle, ConfChangeType};
use crate::ports::raftrs::tracker::{Configuration, ProgressMap, ProgressTracker, Progress, last_map_change};
use crate::ports::raftrs::HashSet;
use crate::ports::raftrs::alpha::{gated_singles, adds_of, removes_of, learners_of, last_change, removed_in, ids_of, lemma_adds_removes_disjoint};
use crate::ports::raftrs::{Error, Result};

use vstd::prelude::*;

verus! {

// [A9] The change log's types are visible to the verified region: the
// tracker's `apply_conf` consumes them there.
/// Change log for progress map.
#[derive(Clone, Copy, PartialEq, Eq, Structural)] // [port, T9] compared by the verified `apply_conf`
pub enum MapChangeType {
    Add,
    Remove,
}

/// Changes made by `Changer`.
pub type MapChange = Vec<(u64, MapChangeType)>;

/// [A9] `Changer::new(prs).simple(ccs)` for one gated change, as the verified
/// region sees it (verified since A13: the fold is proved; only `extend_from` and
/// `cc_error` stay trusted, as container and string wrappers). Under the
/// gate's shape (`conf_shape_ok`) it is accepted exactly in a stable configuration
/// and not down to no voters ([A9-2]: a simple change in a joint configuration, or
/// of the last voter, is raft-rs's error, read as the spec's no-op apply).
/// Accepted, an AddNode makes the node a voter (with a fresh progress when it was
/// not tracked, out of the learners when it was one), a RemoveNode drops it from
/// the voters and the learners (and its progress), an AddLearnerNode of a node that
/// is not yet a learner makes it one (out of the voters; a fresh progress when it
/// was not tracked) and of a learner changes nothing.
// [port, T3] the `Changer` methods reached through free functions (a `Changer` borrows the tracker across the match)
pub fn simple_gated(prs: &ProgressTracker, ccs: &[ConfChangeSingle]) -> (r: crate::ports::raftrs::Result<(Configuration, MapChange)>)
    requires
        prs.conf_shape_ok(),
        ccs@.len() == 1,
        ccs@[0].node_id != 0,
    ensures
        r is Ok <==> (prs.conf.voters.outgoing_view() == Set::<u64>::empty()
            && (ccs@[0].change_type != ConfChangeType::AddNode ==>
                prs.conf.voters.incoming_view().remove(ccs@[0].node_id) != Set::<u64>::empty())),
        r is Ok ==> ({
            let cfg = r->Ok_0.0;
            let changes = r->Ok_0.1;
            let id = ccs@[0].node_id;
            let v = prs.conf.voters.incoming_view();
            let l = prs.conf.learners@;
            let tr = prs.progress@.dom();
            &&& cfg.voters.outgoing_view() == Set::<u64>::empty()
            &&& cfg.learners_next@ == Set::<u64>::empty()
            &&& !cfg.auto_leave
            &&& (ccs@[0].change_type == ConfChangeType::AddNode ==>
                    cfg.voters.incoming_view() == v.insert(id) && cfg.learners@ == l.remove(id)
                    && changes@ == (if tr.contains(id) { Seq::<(u64, MapChangeType)>::empty() } else { seq![(id, MapChangeType::Add)] }))
            &&& (ccs@[0].change_type == ConfChangeType::RemoveNode ==>
                    cfg.voters.incoming_view() == v.remove(id) && cfg.learners@ == l.remove(id)
                    && changes@ == (if tr.contains(id) { seq![(id, MapChangeType::Remove)] } else { Seq::<(u64, MapChangeType)>::empty() }))
            &&& (ccs@[0].change_type == ConfChangeType::AddLearnerNode ==>
                    (l.contains(id) ==> cfg.voters.incoming_view() == v && cfg.learners@ == l && changes@ == Seq::<(u64, MapChangeType)>::empty())
                    && (!l.contains(id) ==> cfg.voters.incoming_view() == v.remove(id) && cfg.learners@ == l.insert(id)
                        && changes@ == (if tr.contains(id) { Seq::<(u64, MapChangeType)>::empty() } else { seq![(id, MapChangeType::Add)] })))
        }),
{
    // [A13] a plain call: the Changer is verified
    let c = Changer::new(prs);
    c.simple(ccs)
}

/// [A9-2] `Changer::new(prs).leave_joint()` as the verified region sees it
/// (verified since A13; see `simple_gated`). Under the gate's shape it
/// is accepted exactly in a joint configuration; it keeps the incoming half, drops
/// the outgoing one and `auto_leave`, makes the staged learners learners, and its
/// change log removes the progress of every node of the outgoing half that is
/// neither in the incoming one nor a learner now (an id at most once), and nothing
/// else.
// [port, T3] (as above)
pub fn leave_joint_gated(prs: &ProgressTracker) -> (r: crate::ports::raftrs::Result<(Configuration, MapChange)>)
    requires prs.conf_shape_ok(),
    ensures
        r is Ok <==> prs.conf.voters.outgoing_view() != Set::<u64>::empty(),
        r is Ok ==> ({
            let cfg = r->Ok_0.0;
            let changes = r->Ok_0.1;
            let inc = prs.conf.voters.incoming_view();
            let out = prs.conf.voters.outgoing_view();
            let l1 = prs.conf.learners@.union(prs.conf.learners_next@);
            &&& cfg.voters.incoming_view() == inc
            &&& cfg.voters.outgoing_view() == Set::<u64>::empty()
            &&& cfg.learners@ == l1
            &&& cfg.learners_next@ == Set::<u64>::empty()
            &&& !cfg.auto_leave
            &&& forall|k: int| 0 <= k < changes@.len() ==> (#[trigger] changes@[k]).1 == MapChangeType::Remove
                    && out.contains(changes@[k].0) && !inc.contains(changes@[k].0) && !l1.contains(changes@[k].0)
            &&& forall|id: u64| #[trigger] out.contains(id) && !inc.contains(id) && !l1.contains(id) ==>
                    last_map_change(changes@, id) == Some(MapChangeType::Remove)
        }),
{
    // [A13] a plain call: the Changer is verified
    let mut c = Changer::new(prs);
    c.leave_joint()
}

/// [A9-2] `Changer::new(prs).enter_joint(auto_leave, ccs)` as the verified
/// region sees it (verified since A13; see `simple_gated`), for a batch
/// of changes of non-zero nodes. Under the gate's shape it is accepted exactly in a
/// stable configuration that stays non-empty. The old voters become the outgoing
/// half; the incoming half is the old voters less the removed and demoted nodes
/// plus the added ones (a node's last change decides: `apply` runs the singles in
/// order); the learners are the old ones, less those made voters or removed, plus
/// the nodes demoted or added as learners that are not old voters; an old voter
/// demoted is staged (`learners_next`) until the leave; `auto_leave` is as asked.
/// Its change log: a node outside the old voters ends with a fresh progress (Add)
/// exactly when its last change adds it (as a voter or a learner) and it had no
/// progress or the batch removes it first ([A13 F1] the singles run in order, so an
/// old learner removed and then re-added gets a fresh progress: `Remove(id), Add(id)`);
/// a Remove is only of a node outside the old voters whose last change removes it,
/// and every old learner so removed gets one; an old voter's progress is never
/// touched (it is in the outgoing half).
// [port, T3] (as above)
pub fn enter_joint_gated(prs: &ProgressTracker, auto_leave: bool, ccs: &[ConfChangeSingle]) -> (r: crate::ports::raftrs::Result<(Configuration, MapChange)>)
    requires
        prs.conf_shape_ok(),
        gated_singles(ccs@),
    ensures
        r is Ok <==> (prs.conf.voters.outgoing_view() == Set::<u64>::empty()
            && prs.conf.voters.incoming_view() != Set::<u64>::empty()
            && prs.conf.voters.incoming_view().difference(removes_of(ccs@)).union(adds_of(ccs@)) != Set::<u64>::empty()),
        r is Ok ==> ({
            let cfg = r->Ok_0.0;
            let changes = r->Ok_0.1;
            let v = prs.conf.voters.incoming_view();
            let l = prs.conf.learners@;
            let tr = prs.progress@.dom();
            let cs = ccs@;
            &&& cfg.voters.incoming_view() == v.difference(removes_of(cs)).union(adds_of(cs))
            &&& cfg.voters.outgoing_view() == v
            &&& cfg.learners@ == l.filter(|id: u64| last_change(cs, id) != Some(ConfChangeType::AddNode)
                        && last_change(cs, id) != Some(ConfChangeType::RemoveNode))
                    .union(learners_of(cs).difference(v))
            &&& cfg.learners_next@ == learners_of(cs).intersect(v)
            &&& cfg.auto_leave == auto_leave
            &&& forall|id: u64| #[trigger] last_map_change(changes@, id) == Some(MapChangeType::Add)
                    <==> (!v.contains(id)
                        && (!tr.contains(id) || removed_in(cs, id))
                        && (last_change(cs, id) == Some(ConfChangeType::AddNode) || last_change(cs, id) == Some(ConfChangeType::AddLearnerNode)))
            &&& forall|id: u64| #[trigger] last_map_change(changes@, id) == Some(MapChangeType::Remove)
                    ==> !v.contains(id) && last_change(cs, id) == Some(ConfChangeType::RemoveNode)
            &&& forall|id: u64| #[trigger] l.contains(id) && last_change(cs, id) == Some(ConfChangeType::RemoveNode)
                    ==> last_map_change(changes@, id) == Some(MapChangeType::Remove)
            &&& forall|id: u64| #[trigger] v.contains(id) ==> last_map_change(changes@, id) is None
        }),
{
    // [A13] a plain call: the Changer is verified
    let mut c = Changer::new(prs);
    c.enter_joint(auto_leave, ccs)
}

// ---------------------------------------------------------------
// [A13] The Changer's pieces in the verified region (its fold stays trusted for
// now: `apply` and the three entry points below `verus!`, through the gated
// wrappers above).
// ---------------------------------------------------------------

broadcast use {crate::ports::raftrs::shims::fx::axiom_fx_builds_valid_hashers, crate::ports::hash_wf::group_tables_wf}; // group_tables_wf: [trusted, Verus 0.2026.12] see ports/hash_wf.rs

/// [A13] raft-rs's `ConfChangeError` messages, built outside the verified region
/// (`format!` is outside what Verus compiles): the texts are the originals, by code.
#[verifier::external_body]
fn cc_error(code: u8, id: u64) -> Error {
    Error::ConfChangeError(match code {
        0 => format!("no progress for voter {id}"),
        1 => format!("no progress for learner {id}"),
        2 => format!("{id} is in learners and outgoing voters"),
        3 => format!("{id} is in learners and incoming voters"),
        4 => format!("no progress for learner(next) {id}"),
        5 => format!("{id} is in learners_next and outgoing voters"),
        6 => "learners_next must be empty when not joint".to_owned(),
        7 => "auto_leave must be false when not joint".to_owned(),
        8 => "removed all voters".to_owned(),
        9 => "config is already joint".to_owned(),
        10 => "can't make a zero-voter config joint".to_owned(),
        11 => "can't apply simple config change in joint config".to_owned(),
        12 => "more than one voter changed without entering joint config".to_owned(),
        13 => "can't leave a non-joint config".to_owned(),
        _ => "configuration is not joint".to_owned(), // raft-rs prints the configuration too; unreachable (joint means a non-empty outgoing half)
    })
}

// [port, T3] `IncrChangeMap` and `check_invariants` in the verified region (the
// `rfind` and the `for`s as index loops; the messages by code)
/// A map that stores updates instead of apply them directly.
pub struct IncrChangeMap<'a> {
    changes: MapChange,
    base: &'a ProgressMap,
}

/// `last_map_change` at the last position holding `id`.
pub proof fn lemma_last_map_change_at(cs: Seq<(u64, MapChangeType)>, id: u64, k: int)
    requires 0 <= k < cs.len(), cs[k].0 == id, forall|j: int| k < j < cs.len() ==> (#[trigger] cs[j]).0 != id,
    ensures last_map_change(cs, id) == Some(cs[k].1),
    decreases cs.len(),
{
    if k == 0 {
        lemma_last_map_change_absent(cs.skip(1), id);
    } else {
        assert forall|j: int| k - 1 < j < cs.skip(1).len() implies (#[trigger] cs.skip(1)[j]).0 != id by {
            assert(cs.skip(1)[j] == cs[j + 1]);
        }
        lemma_last_map_change_at(cs.skip(1), id, k - 1);
    }
}

/// `last_map_change` of an absent id.
pub proof fn lemma_last_map_change_absent(cs: Seq<(u64, MapChangeType)>, id: u64)
    requires forall|j: int| 0 <= j < cs.len() ==> (#[trigger] cs[j]).0 != id,
    ensures last_map_change(cs, id) is None,
    decreases cs.len(),
{
    if cs.len() > 0 {
        assert forall|j: int| 0 <= j < cs.skip(1).len() implies (#[trigger] cs.skip(1)[j]).0 != id by {
            assert(cs.skip(1)[j] == cs[j + 1]);
        }
        lemma_last_map_change_absent(cs.skip(1), id);
    }
}

/// Whether `id` has a progress once `changes` are applied over `base`: its last
/// change decides, else the base map.
pub open spec fn tracked_of(changes: Seq<(u64, MapChangeType)>, base: Map<u64, Progress>, id: u64) -> bool {
    match last_map_change(changes, id) {
        Some(MapChangeType::Add) => true,
        Some(MapChangeType::Remove) => false,
        None => base.contains_key(id),
    }
}

impl<'a> IncrChangeMap<'a> {
    /// The change log and the base map it is over (the fields, outside the module).
    pub closed spec fn spec_changes(&self) -> Seq<(u64, MapChangeType)> { self.changes@ }
    pub closed spec fn spec_base(&self) -> Map<u64, Progress> { self.base@ }

    pub open spec fn tracked(&self, id: u64) -> bool {
        tracked_of(self.spec_changes(), self.spec_base(), id)
    }

    // [port, T3] with its contract
    pub fn into_changes(self) -> (r: MapChange)
        ensures r@ == self.spec_changes(),
    {
        self.changes
    }

    // [port, T3] `rfind` as a backward index loop
    fn contains(&self, id: u64) -> (r: bool)
        ensures r == self.tracked(id),
    {
        // [port, T3] `self.changes.iter().rfind(|(i, _)| *i == id)` as a backward index loop
        let mut k = self.changes.len();
        while k > 0
            invariant k <= self.changes.len(),
                forall|j: int| k <= j < self.changes@.len() ==> (#[trigger] self.changes@[j]).0 != id,
            decreases k,
        {
            k -= 1;
            if self.changes[k].0 == id {
                proof { lemma_last_map_change_at(self.changes@, id, k as int); }
                return self.changes[k].1 == MapChangeType::Add;
            }
        }
        proof { lemma_last_map_change_absent(self.changes@, id); }
        self.base.contains_key(&id)
    }
}

/// The invariants raft-rs checks of a configuration against a change log
/// (`check_invariants`): every voter, learner and staged learner has a progress;
/// learners are no voters of either half; staged learners are outgoing voters;
/// a stable configuration stages nothing and leaves nothing.
pub open spec fn cfg_invariants_of(cfg: Configuration, changes: Seq<(u64, MapChangeType)>, base: Map<u64, Progress>) -> bool {
    let inc = cfg.voters.incoming_view();
    let out = cfg.voters.outgoing_view();
    let l = cfg.learners@;
    let ln = cfg.learners_next@;
    &&& forall|id: u64| inc.contains(id) || out.contains(id) ==> #[trigger] tracked_of(changes, base, id)
    &&& forall|id: u64| #[trigger] l.contains(id) ==> tracked_of(changes, base, id) && !out.contains(id) && !inc.contains(id)
    &&& forall|id: u64| #[trigger] ln.contains(id) ==> tracked_of(changes, base, id) && out.contains(id)
    &&& out == Set::<u64>::empty() ==> ln == Set::<u64>::empty() && !cfg.auto_leave
}

pub open spec fn cfg_invariants(cfg: Configuration, prs: IncrChangeMap) -> bool {
    cfg_invariants_of(cfg, prs.spec_changes(), prs.spec_base())
}

/// [A13] Verified: decides `cfg_invariants` (raft-rs returns the first violation).
// [port, T3] each `for` over a set as an index loop over `raw_slice` / `set_to_vec`
fn check_invariants(cfg: &Configuration, prs: &IncrChangeMap) -> (r: Result<()>)
    ensures r is Ok <==> cfg_invariants(*cfg, *prs),
{
    // [port, T3] the sets as vectors, each `for` as an index loop
    proof { cfg.voters.lemma_views(); }
    let inc = cfg.voters.incoming.raw_slice();
    let out = cfg.voters.outgoing.raw_slice();
    let mut k: usize = 0;
    while k < inc.len()
        invariant k <= inc.len(), inc@.to_set() == cfg.voters.incoming_view(),
            forall|j: int| 0 <= j < k ==> prs.tracked(#[trigger] inc@[j]),
        decreases inc.len() - k,
    {
        if !prs.contains(inc[k]) {
            proof { assert(inc@.contains(inc@[k as int])); }
            return Err(cc_error(0, inc[k]));
        }
        k += 1;
    }
    let mut k: usize = 0;
    while k < out.len()
        invariant k <= out.len(), out@.to_set() == cfg.voters.outgoing_view(),
            forall|j: int| 0 <= j < k ==> prs.tracked(#[trigger] out@[j]),
        decreases out.len() - k,
    {
        if !prs.contains(out[k]) {
            proof { assert(out@.contains(out@[k as int])); }
            return Err(cc_error(0, out[k]));
        }
        k += 1;
    }
    let ls = crate::ports::raftrs::shims::set_to_vec(&cfg.learners);
    let mut k: usize = 0;
    while k < ls.len()
        invariant k <= ls.len(), ls@.to_set() == cfg.learners@,
            forall|j: int| 0 <= j < k ==> prs.tracked(#[trigger] ls@[j]) && !cfg.voters.outgoing_view().contains(ls@[j]) && !cfg.voters.incoming_view().contains(ls@[j]),
        decreases ls.len() - k,
    {
        let id = ls[k];
        proof { cfg.voters.lemma_views(); assert(ls@.contains(ls@[k as int])); assert(cfg.learners@.contains(id)); } // (a loop body sees only its invariants)
        if !prs.contains(id) {
            return Err(cc_error(1, id));
        }
        if cfg.voters.outgoing.contains_id(id) {
            return Err(cc_error(2, id));
        }
        if cfg.voters.incoming.contains_id(id) {
            return Err(cc_error(3, id));
        }
        k += 1;
    }
    let lns = crate::ports::raftrs::shims::set_to_vec(&cfg.learners_next);
    let mut k: usize = 0;
    while k < lns.len()
        invariant k <= lns.len(), lns@.to_set() == cfg.learners_next@,
            forall|j: int| 0 <= j < k ==> prs.tracked(#[trigger] lns@[j]) && cfg.voters.outgoing_view().contains(lns@[j]),
        decreases lns.len() - k,
    {
        let id = lns[k];
        proof { cfg.voters.lemma_views(); assert(lns@.contains(lns@[k as int])); assert(cfg.learners_next@.contains(id)); }
        if !prs.contains(id) {
            return Err(cc_error(4, id));
        }
        if !cfg.voters.outgoing.contains_id(id) {
            return Err(cc_error(5, id));
        }
        k += 1;
    }
    if cfg.voters.outgoing_is_empty() {
        if !cfg.learners_next.is_empty() {
            return Err(cc_error(6, 0));
        }
        if cfg.auto_leave {
            return Err(cc_error(7, 0));
        }
    }
    proof {
        assert forall|id: u64| cfg.voters.incoming_view().contains(id) || cfg.voters.outgoing_view().contains(id) implies #[trigger] tracked_of(prs.spec_changes(), prs.spec_base(), id) by {
            if cfg.voters.incoming_view().contains(id) { let j = choose|j: int| 0 <= j < inc@.len() && inc@[j] == id; assert(prs.tracked(inc@[j])); }
            else { let j = choose|j: int| 0 <= j < out@.len() && out@[j] == id; assert(prs.tracked(out@[j])); }
        }
        assert forall|id: u64| #[trigger] cfg.learners@.contains(id) implies tracked_of(prs.spec_changes(), prs.spec_base(), id) && !cfg.voters.outgoing_view().contains(id) && !cfg.voters.incoming_view().contains(id) by {
            let j = choose|j: int| 0 <= j < ls@.len() && ls@[j] == id; assert(prs.tracked(ls@[j]));
        }
        assert forall|id: u64| #[trigger] cfg.learners_next@.contains(id) implies tracked_of(prs.spec_changes(), prs.spec_base(), id) && cfg.voters.outgoing_view().contains(id) by {
            let j = choose|j: int| 0 <= j < lns@.len() && lns@[j] == id; assert(prs.tracked(lns@[j]));
        }
        if cfg.voters.outgoing_view() == Set::<u64>::empty() { cfg.learners_next@.lemma_len0_is_empty(); }
    }
    Ok(())
}

/// [A13] `Configuration::clone` for the verified region (a derived `Clone` has no
/// contract): the four sets copied, the flag kept.
// [port, T3] `self.tracker.conf().clone()` as a field-wise copy
fn clone_cfg(cfg: &Configuration) -> (out: Configuration)
    ensures
        out.voters.incoming_view() == cfg.voters.incoming_view(), out.voters.outgoing_view() == cfg.voters.outgoing_view(),
        out.learners@ == cfg.learners@, out.learners_next@ == cfg.learners_next@, out.auto_leave == cfg.auto_leave,
{
    proof { cfg.voters.lemma_views(); }
    let out = Configuration {
        voters: crate::ports::raftrs::JointConfig {
            incoming: crate::ports::raftrs::MajorityConfig::new(crate::ports::raftrs::shims::clone_id_set(&cfg.voters.incoming)),
            outgoing: crate::ports::raftrs::MajorityConfig::new(crate::ports::raftrs::shims::clone_id_set(&cfg.voters.outgoing)),
        },
        learners: crate::ports::raftrs::shims::clone_id_set(&cfg.learners),
        learners_next: crate::ports::raftrs::shims::clone_id_set(&cfg.learners_next),
        auto_leave: cfg.auto_leave,
    };
    proof { out.voters.lemma_views(); }
    out
}


// ---------------------------------------------------------------
// [A13] The fold `apply`: raft-rs runs the singles in order. The configuration after
// a prefix `p` is a function of the start and of each node's last change in `p`
// (`adds_of` / `removes_of` / `learners_of`, alpha.rs); the change log is, per node,
// the run of a two-state automaton over `p` (`id_log`): a progress is created by the
// first add of an untracked node and dropped by a remove of a tracked one, an old
// voter's never (its id stays in the outgoing half).
// ---------------------------------------------------------------

/// Per node: (the last map change recorded, whether it has a progress now), over `p`.
pub open spec fn id_log(tracked0: bool, p: Seq<ConfChangeSingle>, id: u64) -> (Option<MapChangeType>, bool)
    decreases p.len(),
{
    if p.len() == 0 {
        (None, tracked0)
    } else {
        let (c, t) = id_log(tracked0, p.drop_last(), id);
        let s = p.last();
        if s.node_id != id {
            (c, t)
        } else if s.change_type == ConfChangeType::RemoveNode {
            if t { (Some(MapChangeType::Remove), false) } else { (c, t) }
        } else {
            if t { (c, t) } else { (Some(MapChangeType::Add), true) }
        }
    }
}

/// The change log one single leaves (what `simple_gated` states as a sequence).
pub open spec fn one_change(cfg0: Configuration, base: Map<u64, Progress>, s: ConfChangeSingle) -> Seq<(u64, MapChangeType)> {
    let id = s.node_id;
    if s.change_type == ConfChangeType::RemoveNode {
        if base.contains_key(id) && !cfg0.voters.outgoing_view().contains(id) { seq![(id, MapChangeType::Remove)] } else { Seq::<(u64, MapChangeType)>::empty() }
    } else {
        if base.contains_key(id) { Seq::<(u64, MapChangeType)>::empty() } else { seq![(id, MapChangeType::Add)] }
    }
}

/// A tracker whose shape is right passes raft-rs's invariants against an empty change log.
pub proof fn lemma_shape_invariants(t: ProgressTracker)
    requires t.conf_shape_ok(),
    ensures cfg_invariants_of(t.conf, Seq::<(u64, MapChangeType)>::empty(), t.progress@),
{
    assert forall|x: u64| true implies #[trigger] tracked_of(Seq::<(u64, MapChangeType)>::empty(), t.progress@, x) == t.progress@.contains_key(x) by {}
    assert(t.progress@.dom() == t.tracked_ids());
}

/// The configuration and change log after the fold over `p`, from `cfg0` with the
/// change log empty over `base`.
pub open spec fn fold_ok(cfg0: Configuration, base: Map<u64, Progress>, p: Seq<ConfChangeSingle>, cfg: Configuration, changes: Seq<(u64, MapChangeType)>) -> bool {
    let inc0 = cfg0.voters.incoming_view();
    let out0 = cfg0.voters.outgoing_view();
    let l0 = cfg0.learners@;
    &&& cfg_invariants_of(cfg0, Seq::<(u64, MapChangeType)>::empty(), base) && cfg0.learners_next@ == Set::<u64>::empty()
    &&& cfg.voters.outgoing_view() == out0
    &&& cfg.auto_leave == cfg0.auto_leave
    &&& cfg.voters.incoming_view() == inc0.difference(removes_of(p)).union(adds_of(p))
    &&& cfg.learners@ == l0.filter(|x: u64| last_change(p, x) != Some(ConfChangeType::AddNode) && last_change(p, x) != Some(ConfChangeType::RemoveNode))
            .union(learners_of(p).difference(out0))
    &&& cfg.learners_next@ == learners_of(p).intersect(out0)
    &&& forall|x: u64| out0.contains(x) ==> #[trigger] last_map_change(changes, x) is None
    &&& forall|x: u64| !out0.contains(x) ==> #[trigger] last_map_change(changes, x) == id_log(base.contains_key(x), p, x).0
    &&& forall|x: u64| !out0.contains(x) ==> #[trigger] tracked_of(changes, base, x) == id_log(base.contains_key(x), p, x).1
    &&& forall|x: u64| cfg.voters.incoming_view().contains(x) || cfg.learners@.contains(x) || cfg.learners_next@.contains(x) || out0.contains(x)
            ==> #[trigger] tracked_of(changes, base, x)
}

/// `last_change` over a push: the pushed single decides for its node.
pub proof fn lemma_last_change_push(p: Seq<ConfChangeSingle>, s: ConfChangeSingle, x: u64)
    ensures last_change(p.push(s), x) == (if s.node_id == x { Some(s.change_type) } else { last_change(p, x) }),
{
    assert(p.push(s).drop_last() =~= p);
}

/// `ids_of` over a push.
pub proof fn lemma_ids_of_push(p: Seq<ConfChangeSingle>, s: ConfChangeSingle)
    ensures ids_of(p.push(s)) == ids_of(p).insert(s.node_id),
{
    let m = p.map_values(|c: ConfChangeSingle| c.node_id);
    let m2 = p.push(s).map_values(|c: ConfChangeSingle| c.node_id);
    assert(m2 =~= m.push(s.node_id));
    assert(m.push(s.node_id).to_set() =~= m.to_set().insert(s.node_id)) by {
        assert forall|y: u64| m.push(s.node_id).to_set().contains(y) implies m.to_set().insert(s.node_id).contains(y) by {
            let i = choose|i: int| 0 <= i < m.push(s.node_id).len() && m.push(s.node_id)[i] == y;
            if i < m.len() { assert(m[i] == y); }
        }
        assert forall|y: u64| m.to_set().insert(s.node_id).contains(y) implies m.push(s.node_id).to_set().contains(y) by {
            if m.to_set().contains(y) {
                let i = choose|i: int| 0 <= i < m.len() && m[i] == y;
                assert(m.push(s.node_id)[i] == y);
            } else {
                assert(m.push(s.node_id)[m.len() as int] == s.node_id);
            }
        }
    }
}

/// `removed_in` over a push.
pub proof fn lemma_removed_in_push(p: Seq<ConfChangeSingle>, s: ConfChangeSingle, x: u64)
    ensures removed_in(p.push(s), x) == (removed_in(p, x) || (s.node_id == x && s.change_type == ConfChangeType::RemoveNode)),
{
    if removed_in(p, x) {
        let k = choose|k: int| 0 <= k < p.len() && (#[trigger] p[k]).node_id == x && p[k].change_type == ConfChangeType::RemoveNode;
        assert(p.push(s)[k] == p[k]);
    }
    if s.node_id == x && s.change_type == ConfChangeType::RemoveNode {
        assert(p.push(s)[p.len() as int] == s);
    }
    if removed_in(p.push(s), x) {
        let k = choose|k: int| 0 <= k < p.push(s).len() && (#[trigger] p.push(s)[k]).node_id == x && p.push(s)[k].change_type == ConfChangeType::RemoveNode;
        if k < p.len() { assert(p[k] == p.push(s)[k]); }
    }
}

/// `last_map_change` over a push: the pushed change decides for its node.
pub proof fn lemma_last_map_change_push(cs: Seq<(u64, MapChangeType)>, c: (u64, MapChangeType), x: u64)
    ensures last_map_change(cs.push(c), x) == (if c.0 == x { Some(c.1) } else { last_map_change(cs, x) }),
    decreases cs.len(),
{
    let q = cs.push(c);
    if cs.len() == 0 {
        assert(q.skip(1) =~= Seq::<(u64, MapChangeType)>::empty());
        assert(last_map_change(q.skip(1), x) is None);
        assert(q[0] == c);
    } else {
        assert(q.skip(1) =~= cs.skip(1).push(c));
        lemma_last_map_change_push(cs.skip(1), c, x);
        assert(q[0] == cs[0]);
        if c.0 == x {
            assert(last_map_change(q.skip(1), x) == Some(c.1));
        } else {
            assert(last_map_change(q.skip(1), x) == last_map_change(cs.skip(1), x));
        }
    }
}

/// The last change a remove: `p` removes the node somewhere.
pub proof fn lemma_last_change_removed(p: Seq<ConfChangeSingle>, x: u64)
    requires last_change(p, x) == Some(ConfChangeType::RemoveNode),
    ensures removed_in(p, x),
    decreases p.len(),
{
    if p.last().node_id == x {
        assert(p[p.len() - 1] == p.last());
    } else {
        lemma_last_change_removed(p.drop_last(), x);
        let k = choose|k: int| 0 <= k < p.drop_last().len() && (#[trigger] p.drop_last()[k]).node_id == x && p.drop_last()[k].change_type == ConfChangeType::RemoveNode;
        assert(p[k] == p.drop_last()[k]);
    }
}

/// What `id_log` says of a node, from its last change in `p` and whether `p` removes it.
pub proof fn lemma_id_log_facts(t0: bool, p: Seq<ConfChangeSingle>, x: u64)
    ensures
        (id_log(t0, p, x).0 == Some(MapChangeType::Add)) == ((last_change(p, x) == Some(ConfChangeType::AddNode) || last_change(p, x) == Some(ConfChangeType::AddLearnerNode)) && (!t0 || removed_in(p, x))),
        id_log(t0, p, x).0 == Some(MapChangeType::Remove) ==> last_change(p, x) == Some(ConfChangeType::RemoveNode),
        t0 && last_change(p, x) == Some(ConfChangeType::RemoveNode) ==> id_log(t0, p, x).0 == Some(MapChangeType::Remove),
        (last_change(p, x) == Some(ConfChangeType::AddNode) || last_change(p, x) == Some(ConfChangeType::AddLearnerNode)) ==> id_log(t0, p, x).1,
        last_change(p, x) == Some(ConfChangeType::RemoveNode) ==> !id_log(t0, p, x).1,
        last_change(p, x) is None ==> id_log(t0, p, x) == (None::<MapChangeType>, t0),
        id_log(t0, p, x).0 is None ==> id_log(t0, p, x).1 == t0 && (t0 ==> !removed_in(p, x)),
        id_log(t0, p, x).0 == Some(MapChangeType::Add) ==> id_log(t0, p, x).1,
        id_log(t0, p, x).0 == Some(MapChangeType::Remove) ==> !id_log(t0, p, x).1,
    decreases p.len(),
{
    if p.len() > 0 {
        let q = p.drop_last();
        let s = p.last();
        lemma_id_log_facts(t0, q, x);
        lemma_last_change_push(q, s, x);
        lemma_removed_in_push(q, s, x);
        assert(q.push(s) =~= p);
        let (c, t) = id_log(t0, q, x);
        if c == Some(MapChangeType::Remove) { lemma_last_change_removed(q, x); assert(removed_in(q, x)); }
        let addish = s.change_type == ConfChangeType::AddNode || s.change_type == ConfChangeType::AddLearnerNode;
        if s.node_id != x {
            assert(id_log(t0, p, x) == (c, t));
            assert(last_change(p, x) == last_change(q, x));
            assert(removed_in(p, x) == removed_in(q, x));
        } else if !addish {
            assert(s.change_type == ConfChangeType::RemoveNode);
            assert(last_change(p, x) == Some(ConfChangeType::RemoveNode));
            assert(removed_in(p, x));
            if t { assert(id_log(t0, p, x) == (Some(MapChangeType::Remove), false)); }
            else { assert(id_log(t0, p, x) == (c, t)); assert(c != Some(MapChangeType::Add)); }
            assert(id_log(t0, p, x).0 != Some(MapChangeType::Add));
        } else {
            assert(last_change(p, x) == Some(s.change_type));
            assert(removed_in(p, x) == removed_in(q, x));
            if t {
                assert(id_log(t0, p, x) == (c, t));
                if c == Some(MapChangeType::Add) {
                    assert(!t0 || removed_in(q, x));
                } else {
                    match c {
                        Some(MapChangeType::Remove) => { assert(!t); assert(false); }
                        Some(MapChangeType::Add) => { assert(false); }
                        None => {}
                    }
                    assert(c is None);
                    assert(t0 && !removed_in(q, x));
                }
            } else {
                assert(id_log(t0, p, x) == (Some(MapChangeType::Add), true));
                if t0 {
                    assert(c != Some(MapChangeType::Add));
                    match c {
                        None => { assert(t == t0); assert(false); }
                        Some(MapChangeType::Add) => { assert(false); }
                        Some(MapChangeType::Remove) => {}
                    }
                    assert(c == Some(MapChangeType::Remove));
                    assert(removed_in(q, x));
                }
            }
        }
    }
}


/// The fold's start: the empty prefix leaves the configuration as it is.
pub proof fn lemma_fold_start(cfg0: Configuration, base: Map<u64, Progress>)
    requires
        cfg_invariants_of(cfg0, Seq::<(u64, MapChangeType)>::empty(), base),
        cfg0.learners_next@ == Set::<u64>::empty(),
    ensures fold_ok(cfg0, base, Seq::<ConfChangeSingle>::empty(), cfg0, Seq::<(u64, MapChangeType)>::empty()),
{
    let p = Seq::<ConfChangeSingle>::empty();
    let ch = Seq::<(u64, MapChangeType)>::empty();
    assert(ids_of(p) =~= Set::<u64>::empty());
    assert(adds_of(p) =~= Set::<u64>::empty());
    assert(removes_of(p) =~= Set::<u64>::empty());
    assert(learners_of(p) =~= Set::<u64>::empty());
    assert(cfg0.voters.incoming_view() =~= cfg0.voters.incoming_view().difference(removes_of(p)).union(adds_of(p)));
    assert(cfg0.learners@ =~= cfg0.learners@.filter(|x: u64| last_change(p, x) != Some(ConfChangeType::AddNode) && last_change(p, x) != Some(ConfChangeType::RemoveNode))
        .union(learners_of(p).difference(cfg0.voters.outgoing_view())));
    assert(cfg0.learners_next@ =~= learners_of(p).intersect(cfg0.voters.outgoing_view()));
    assert forall|x: u64| #[trigger] last_map_change(ch, x) is None by {}
}

/// The sets after a push, from the sets before (a node's last change decides).
pub proof fn lemma_sets_push(p: Seq<ConfChangeSingle>, s: ConfChangeSingle)
    ensures
        adds_of(p.push(s)) == (if s.change_type == ConfChangeType::AddNode { adds_of(p).insert(s.node_id) } else { adds_of(p).remove(s.node_id) }),
        removes_of(p.push(s)) == (if s.change_type == ConfChangeType::AddNode { removes_of(p).remove(s.node_id) } else { removes_of(p).insert(s.node_id) }),
        learners_of(p.push(s)) == (if s.change_type == ConfChangeType::AddLearnerNode { learners_of(p).insert(s.node_id) } else { learners_of(p).remove(s.node_id) }),
        forall|x: u64| #[trigger] last_change(p.push(s), x) == (if s.node_id == x { Some(s.change_type) } else { last_change(p, x) }),
{
    lemma_ids_of_push(p, s);
    assert forall|x: u64| #[trigger] last_change(p.push(s), x) == (if s.node_id == x { Some(s.change_type) } else { last_change(p, x) }) by {
        lemma_last_change_push(p, s, x);
    }
    let q = p.push(s);
    if s.change_type == ConfChangeType::AddNode {
        assert(adds_of(q) =~= adds_of(p).insert(s.node_id));
        assert(removes_of(q) =~= removes_of(p).remove(s.node_id));
        assert(learners_of(q) =~= learners_of(p).remove(s.node_id));
    } else if s.change_type == ConfChangeType::AddLearnerNode {
        assert(adds_of(q) =~= adds_of(p).remove(s.node_id));
        assert(removes_of(q) =~= removes_of(p).insert(s.node_id));
        assert(learners_of(q) =~= learners_of(p).insert(s.node_id));
    } else {
        assert(adds_of(q) =~= adds_of(p).remove(s.node_id));
        assert(removes_of(q) =~= removes_of(p).insert(s.node_id));
        assert(learners_of(q) =~= learners_of(p).remove(s.node_id));
    }
}

/// The change log after a push, per node: the automaton's step.
pub proof fn lemma_log_push(cfg0: Configuration, base: Map<u64, Progress>, p: Seq<ConfChangeSingle>, s: ConfChangeSingle, ch: Seq<(u64, MapChangeType)>, ch2: Seq<(u64, MapChangeType)>)
    requires
        s.node_id != 0,
        forall|x: u64| cfg0.voters.outgoing_view().contains(x) ==> #[trigger] last_map_change(ch, x) is None,
        forall|x: u64| !cfg0.voters.outgoing_view().contains(x) ==> #[trigger] last_map_change(ch, x) == id_log(base.contains_key(x), p, x).0,
        forall|x: u64| !cfg0.voters.outgoing_view().contains(x) ==> #[trigger] tracked_of(ch, base, x) == id_log(base.contains_key(x), p, x).1,
        // the step's push: an Add for an untracked node added, a Remove for a tracked
        // node removed outside the outgoing half, nothing otherwise
        ch2 == ({
            let t = tracked_of(ch, base, s.node_id);
            if s.change_type == ConfChangeType::RemoveNode {
                if t && !cfg0.voters.outgoing_view().contains(s.node_id) { ch.push((s.node_id, MapChangeType::Remove)) } else { ch }
            } else {
                if t { ch } else { ch.push((s.node_id, MapChangeType::Add)) }
            }
        }),
        cfg0.voters.outgoing_view().contains(s.node_id) ==> tracked_of(ch, base, s.node_id),
    ensures
        forall|x: u64| cfg0.voters.outgoing_view().contains(x) ==> #[trigger] last_map_change(ch2, x) is None,
        forall|x: u64| !cfg0.voters.outgoing_view().contains(x) ==> #[trigger] last_map_change(ch2, x) == id_log(base.contains_key(x), p.push(s), x).0,
        forall|x: u64| !cfg0.voters.outgoing_view().contains(x) ==> #[trigger] tracked_of(ch2, base, x) == id_log(base.contains_key(x), p.push(s), x).1,
{
    let out0 = cfg0.voters.outgoing_view();
    let id = s.node_id;
    let t = tracked_of(ch, base, id);
    assert(p.push(s).drop_last() =~= p);
    assert forall|x: u64| true implies #[trigger] last_map_change(ch2, x) == (if ch2 == ch { last_map_change(ch, x) } else if x == id { Some(ch2.last().1) } else { last_map_change(ch, x) }) by {
        if ch2 != ch { lemma_last_map_change_push(ch, ch2.last(), x); assert(ch2 == ch.push(ch2.last())); }
    }
    assert forall|x: u64| out0.contains(x) implies #[trigger] last_map_change(ch2, x) is None by {
        if x == id && ch2 != ch { assert(false); }
    }
    let q = p.push(s);
    assert(q.drop_last() =~= p);
    assert(q.last() == s);
    assert forall|x: u64| !out0.contains(x) implies #[trigger] last_map_change(ch2, x) == id_log(base.contains_key(x), q, x).0 by {
        let t0 = base.contains_key(x);
        let (c, t1) = id_log(t0, p, x);
        assert(last_map_change(ch, x) == c);
        if x != id {
            assert(last_map_change(ch2, x) == last_map_change(ch, x));
            assert(id_log(t0, q, x) == (c, t1));
        } else {
            assert(tracked_of(ch, base, x) == t1);
            assert(t1 == t);
            if s.change_type == ConfChangeType::RemoveNode {
                if t {
                    assert(ch2 == ch.push((id, MapChangeType::Remove)));
                    lemma_last_map_change_push(ch, (id, MapChangeType::Remove), x);
                    assert(id_log(t0, q, x) == (Some(MapChangeType::Remove), false));
                } else {
                    assert(ch2 == ch);
                    assert(id_log(t0, q, x) == (c, t1));
                }
            } else {
                if t {
                    assert(ch2 == ch);
                    assert(id_log(t0, q, x) == (c, t1));
                } else {
                    assert(ch2 == ch.push((id, MapChangeType::Add)));
                    lemma_last_map_change_push(ch, (id, MapChangeType::Add), x);
                    assert(id_log(t0, q, x) == (Some(MapChangeType::Add), true));
                }
            }
        }
    }
    assert forall|x: u64| !out0.contains(x) implies #[trigger] tracked_of(ch2, base, x) == id_log(base.contains_key(x), q, x).1 by {
        let t0 = base.contains_key(x);
        let (c, t1) = id_log(t0, p, x);
        assert(last_map_change(ch2, x) == id_log(t0, q, x).0);
        if x != id {
            assert(id_log(t0, q, x) == (c, t1));
            assert(last_map_change(ch2, x) == last_map_change(ch, x));
            assert(tracked_of(ch, base, x) == t1);
        } else {
            assert(tracked_of(ch, base, x) == t1);
            assert(t1 == t);
            if s.change_type == ConfChangeType::RemoveNode {
                if t { assert(id_log(t0, q, x) == (Some(MapChangeType::Remove), false)); }
                else { assert(id_log(t0, q, x) == (c, t1)); assert(ch2 == ch); }
            } else {
                if t { assert(id_log(t0, q, x) == (c, t1)); assert(ch2 == ch); }
                else { assert(id_log(t0, q, x) == (Some(MapChangeType::Add), true)); }
            }
        }
    }
}

/// The halves and the learners stay apart along the fold (from the formulas and the
/// start's invariants).
pub proof fn lemma_fold_disjoint(cfg0: Configuration, base: Map<u64, Progress>, p: Seq<ConfChangeSingle>, cfg: Configuration, ch: Seq<(u64, MapChangeType)>)
    requires fold_ok(cfg0, base, p, cfg, ch),
    ensures
        forall|x: u64| #[trigger] cfg.learners@.contains(x) ==> !cfg.voters.incoming_view().contains(x) && !cfg0.voters.outgoing_view().contains(x),
        forall|x: u64| #[trigger] cfg.learners_next@.contains(x) ==> !cfg.voters.incoming_view().contains(x) && cfg0.voters.outgoing_view().contains(x) && !cfg.learners@.contains(x),
{
    let inc0 = cfg0.voters.incoming_view();
    let out0 = cfg0.voters.outgoing_view();
    let l0 = cfg0.learners@;
    lemma_adds_removes_disjoint(p);
    assert forall|x: u64| #[trigger] cfg.learners@.contains(x) implies !cfg.voters.incoming_view().contains(x) && !out0.contains(x) by {
        if l0.contains(x) {
            assert(!inc0.contains(x) && !out0.contains(x));
            assert(!adds_of(p).contains(x));
        } else {
            assert(learners_of(p).contains(x) && !out0.contains(x));
            assert(removes_of(p).contains(x) && !adds_of(p).contains(x));
        }
    }
    assert forall|x: u64| #[trigger] cfg.learners_next@.contains(x) implies !cfg.voters.incoming_view().contains(x) && out0.contains(x) && !cfg.learners@.contains(x) by {
        assert(learners_of(p).contains(x) && out0.contains(x));
        assert(removes_of(p).contains(x) && !adds_of(p).contains(x));
        assert(!l0.contains(x));
    }
}

/// The fold step for an `AddNode`.
pub proof fn lemma_fold_add_node(cfg0: Configuration, base: Map<u64, Progress>, p: Seq<ConfChangeSingle>, s: ConfChangeSingle,
    cfg: Configuration, ch: Seq<(u64, MapChangeType)>, cfg2: Configuration, ch2: Seq<(u64, MapChangeType)>)
    requires
        fold_ok(cfg0, base, p, cfg, ch), s.node_id != 0, s.change_type == ConfChangeType::AddNode,
        cfg2.voters.outgoing_view() == cfg.voters.outgoing_view(), cfg2.auto_leave == cfg.auto_leave,
        cfg2.voters.incoming_view() == cfg.voters.incoming_view().insert(s.node_id),
        tracked_of(ch, base, s.node_id) ==> cfg2.learners@ == cfg.learners@.remove(s.node_id)
            && cfg2.learners_next@ == cfg.learners_next@.remove(s.node_id) && ch2 == ch,
        !tracked_of(ch, base, s.node_id) ==> cfg2.learners@ == cfg.learners@ && cfg2.learners_next@ == cfg.learners_next@
            && ch2 == ch.push((s.node_id, MapChangeType::Add)),
    ensures fold_ok(cfg0, base, p.push(s), cfg2, ch2),
{
    let id = s.node_id;
    let out0 = cfg0.voters.outgoing_view();
    let q = p.push(s);
    lemma_sets_push(p, s);
    lemma_log_push(cfg0, base, p, s, ch, ch2);
    assert(cfg2.voters.incoming_view() =~= cfg0.voters.incoming_view().difference(removes_of(q)).union(adds_of(q)));
    let t = tracked_of(ch, base, id);
    if t {
        assert(cfg2.learners@ =~= cfg0.learners@.filter(|x: u64| last_change(q, x) != Some(ConfChangeType::AddNode) && last_change(q, x) != Some(ConfChangeType::RemoveNode))
            .union(learners_of(q).difference(out0)));
        assert(cfg2.learners_next@ =~= learners_of(q).intersect(out0));
    } else {
        // an untracked node is no learner and no staged learner
        assert(!cfg.learners@.contains(id) && !cfg.learners_next@.contains(id));
        assert(cfg2.learners@ =~= cfg0.learners@.filter(|x: u64| last_change(q, x) != Some(ConfChangeType::AddNode) && last_change(q, x) != Some(ConfChangeType::RemoveNode))
            .union(learners_of(q).difference(out0)));
        assert(cfg2.learners_next@ =~= learners_of(q).intersect(out0));
    }
    assert forall|x: u64| cfg2.voters.incoming_view().contains(x) || cfg2.learners@.contains(x) || cfg2.learners_next@.contains(x) || out0.contains(x)
        implies #[trigger] tracked_of(ch2, base, x) by {
        if x == id {
            if !out0.contains(x) { lemma_id_log_facts(base.contains_key(x), q, x); }
        } else {
            if !out0.contains(x) { lemma_id_log_facts(base.contains_key(x), p, x); lemma_id_log_facts(base.contains_key(x), q, x); }
            assert(tracked_of(ch2, base, x) == tracked_of(ch, base, x)) by {
                if ch2 != ch { lemma_last_map_change_push(ch, (id, MapChangeType::Add), x); }
            }
        }
    }
}

/// The fold step for an `AddLearnerNode`.
pub proof fn lemma_fold_add_learner(cfg0: Configuration, base: Map<u64, Progress>, p: Seq<ConfChangeSingle>, s: ConfChangeSingle,
    cfg: Configuration, ch: Seq<(u64, MapChangeType)>, cfg2: Configuration, ch2: Seq<(u64, MapChangeType)>)
    requires
        fold_ok(cfg0, base, p, cfg, ch), s.node_id != 0, s.change_type == ConfChangeType::AddLearnerNode,
        cfg2.voters.outgoing_view() == cfg.voters.outgoing_view(), cfg2.auto_leave == cfg.auto_leave,
        !tracked_of(ch, base, s.node_id) ==> cfg2.voters.incoming_view() == cfg.voters.incoming_view()
            && cfg2.learners@ == cfg.learners@.insert(s.node_id) && cfg2.learners_next@ == cfg.learners_next@
            && ch2 == ch.push((s.node_id, MapChangeType::Add)),
        tracked_of(ch, base, s.node_id) && cfg.learners@.contains(s.node_id) ==> cfg2.voters.incoming_view() == cfg.voters.incoming_view()
            && cfg2.learners@ == cfg.learners@ && cfg2.learners_next@ == cfg.learners_next@ && ch2 == ch,
        tracked_of(ch, base, s.node_id) && !cfg.learners@.contains(s.node_id) ==> cfg2.voters.incoming_view() == cfg.voters.incoming_view().remove(s.node_id)
            && ch2 == ch
            && (cfg.voters.outgoing_view().contains(s.node_id) ==>
                    cfg2.learners@ == cfg.learners@.remove(s.node_id) && cfg2.learners_next@ == cfg.learners_next@.remove(s.node_id).insert(s.node_id))
            && (!cfg.voters.outgoing_view().contains(s.node_id) ==>
                    cfg2.learners@ == cfg.learners@.remove(s.node_id).insert(s.node_id) && cfg2.learners_next@ == cfg.learners_next@.remove(s.node_id)),
    ensures fold_ok(cfg0, base, p.push(s), cfg2, ch2),
{
    let id = s.node_id;
    let out0 = cfg0.voters.outgoing_view();
    let q = p.push(s);
    lemma_sets_push(p, s);
    lemma_log_push(cfg0, base, p, s, ch, ch2);
    let t = tracked_of(ch, base, id);
    lemma_fold_disjoint(cfg0, base, p, cfg, ch);
    lemma_adds_removes_disjoint(p);
    if !t {
        assert(!cfg.voters.incoming_view().contains(id) && !cfg.learners@.contains(id) && !cfg.learners_next@.contains(id) && !out0.contains(id));
    }
    if t && cfg.learners@.contains(id) {
        assert(!cfg.voters.incoming_view().contains(id) && !out0.contains(id));
    }
    assert(cfg2.voters.incoming_view() =~= cfg0.voters.incoming_view().difference(removes_of(q)).union(adds_of(q)));
    assert(cfg2.learners@ =~= cfg0.learners@.filter(|x: u64| last_change(q, x) != Some(ConfChangeType::AddNode) && last_change(q, x) != Some(ConfChangeType::RemoveNode))
        .union(learners_of(q).difference(out0)));
    assert(cfg2.learners_next@ =~= learners_of(q).intersect(out0));
    assert forall|x: u64| cfg2.voters.incoming_view().contains(x) || cfg2.learners@.contains(x) || cfg2.learners_next@.contains(x) || out0.contains(x)
        implies #[trigger] tracked_of(ch2, base, x) by {
        if x == id {
            if !out0.contains(x) { lemma_id_log_facts(base.contains_key(x), q, x); }
        } else {
            assert(tracked_of(ch2, base, x) == tracked_of(ch, base, x)) by {
                if ch2 != ch { lemma_last_map_change_push(ch, (id, MapChangeType::Add), x); }
            }
        }
    }
}

/// The fold step for a `RemoveNode`.
pub proof fn lemma_fold_remove(cfg0: Configuration, base: Map<u64, Progress>, p: Seq<ConfChangeSingle>, s: ConfChangeSingle,
    cfg: Configuration, ch: Seq<(u64, MapChangeType)>, cfg2: Configuration, ch2: Seq<(u64, MapChangeType)>)
    requires
        fold_ok(cfg0, base, p, cfg, ch), s.node_id != 0, s.change_type == ConfChangeType::RemoveNode,
        cfg2.voters.outgoing_view() == cfg.voters.outgoing_view(), cfg2.auto_leave == cfg.auto_leave,
        !tracked_of(ch, base, s.node_id) ==> cfg2 == cfg && ch2 == ch,
        tracked_of(ch, base, s.node_id) ==> cfg2.voters.incoming_view() == cfg.voters.incoming_view().remove(s.node_id)
            && cfg2.learners@ == cfg.learners@.remove(s.node_id) && cfg2.learners_next@ == cfg.learners_next@.remove(s.node_id)
            && ch2 == (if cfg.voters.outgoing_view().contains(s.node_id) { ch } else { ch.push((s.node_id, MapChangeType::Remove)) }),
    ensures fold_ok(cfg0, base, p.push(s), cfg2, ch2),
{
    let id = s.node_id;
    let out0 = cfg0.voters.outgoing_view();
    let q = p.push(s);
    lemma_sets_push(p, s);
    lemma_log_push(cfg0, base, p, s, ch, ch2);
    let t = tracked_of(ch, base, id);
    if !t {
        assert(!cfg.voters.incoming_view().contains(id) && !cfg.learners@.contains(id) && !cfg.learners_next@.contains(id) && !out0.contains(id));
    }
    assert(cfg2.voters.incoming_view() =~= cfg0.voters.incoming_view().difference(removes_of(q)).union(adds_of(q)));
    assert(cfg2.learners@ =~= cfg0.learners@.filter(|x: u64| last_change(q, x) != Some(ConfChangeType::AddNode) && last_change(q, x) != Some(ConfChangeType::RemoveNode))
        .union(learners_of(q).difference(out0)));
    assert(cfg2.learners_next@ =~= learners_of(q).intersect(out0));
    assert forall|x: u64| cfg2.voters.incoming_view().contains(x) || cfg2.learners@.contains(x) || cfg2.learners_next@.contains(x) || out0.contains(x)
        implies #[trigger] tracked_of(ch2, base, x) by {
        if x == id {
            assert(out0.contains(x));
        } else {
            assert(tracked_of(ch2, base, x) == tracked_of(ch, base, x)) by {
                if ch2 != ch { lemma_last_map_change_push(ch, (id, MapChangeType::Remove), x); }
            }
        }
    }
}

// [port, T3] `Changer::new` and `check_and_copy` in the verified region
pub struct Changer<'a> {
    tracker: &'a ProgressTracker,
}

impl<'a> Changer<'a> {
    /// The tracker the change is computed against.
    pub closed spec fn spec_tracker(&self) -> ProgressTracker { *self.tracker }

    pub fn new(tracker: &'a ProgressTracker) -> (r: Changer<'a>)
        ensures r.spec_tracker() == *tracker,
    {
        Changer { tracker }
    }

    /// [A13] Verified: the tracker's configuration passes the invariants (against an
    /// empty change log), and is copied together with that empty log.
    // [port, T3] the `?` as a match; the clone through `clone_cfg`
    fn check_and_copy(&self) -> (r: Result<(Configuration, IncrChangeMap<'a>)>)
        ensures
            r is Ok <==> cfg_invariants_of(self.tracker.conf, Seq::<(u64, MapChangeType)>::empty(), self.tracker.progress@),
            r is Ok ==> ({
                let (cfg, prs) = r->Ok_0;
                &&& cfg.voters.incoming_view() == self.tracker.conf.voters.incoming_view()
                &&& cfg.voters.outgoing_view() == self.tracker.conf.voters.outgoing_view()
                &&& cfg.learners@ == self.tracker.conf.learners@ && cfg.learners_next@ == self.tracker.conf.learners_next@
                &&& cfg.auto_leave == self.tracker.conf.auto_leave
                &&& prs.spec_changes() == Seq::<(u64, MapChangeType)>::empty() && prs.spec_base() == self.tracker.progress@
            }),
    {
        let prs = IncrChangeMap { changes: Vec::new(), base: self.tracker.progress() };
        match check_invariants(self.tracker.conf(), &prs) {
            Ok(()) => {}
            Err(e) => { return Err(e); }
        }
        Ok((clone_cfg(self.tracker.conf()), prs))
    }

    /// [A13] Verified: raft-rs's per-single steps, on the views. A node without a
    /// progress gets one (`init_progress`: an `Add` in the change log); an old voter's
    /// progress is never dropped (its id stays in the outgoing half).
    // [port, T3] `make_voter` / `make_learner` / `remove` / `init_progress` with contracts
    fn make_voter(&self, cfg: &mut Configuration, prs: &mut IncrChangeMap, id: u64)
        ensures
            cfg.voters.outgoing_view() == old(cfg).voters.outgoing_view(), cfg.auto_leave == old(cfg).auto_leave,
            prs.spec_base() == old(prs).spec_base(),
            cfg.voters.incoming_view() == old(cfg).voters.incoming_view().insert(id),
            old(prs).tracked(id) ==> cfg.learners@ == old(cfg).learners@.remove(id)
                && cfg.learners_next@ == old(cfg).learners_next@.remove(id)
                && prs.spec_changes() == old(prs).spec_changes(),
            !old(prs).tracked(id) ==> cfg.learners@ == old(cfg).learners@ && cfg.learners_next@ == old(cfg).learners_next@
                && prs.spec_changes() == old(prs).spec_changes().push((id, MapChangeType::Add)),
    {
        proof { old(cfg).voters.lemma_views(); } // the views are closed outside `joint.rs`
        if !prs.contains(id) {
            self.init_progress(cfg, prs, id, false);
            return;
        }
        cfg.voters.incoming.insert_id(id);
        cfg.learners.remove(&id);
        cfg.learners_next.remove(&id);
        proof { cfg.voters.lemma_views(); }
    }

    fn make_learner(&self, cfg: &mut Configuration, prs: &mut IncrChangeMap, id: u64)
        ensures
            cfg.voters.outgoing_view() == old(cfg).voters.outgoing_view(), cfg.auto_leave == old(cfg).auto_leave,
            prs.spec_base() == old(prs).spec_base(),
            !old(prs).tracked(id) ==> cfg.voters.incoming_view() == old(cfg).voters.incoming_view()
                && cfg.learners@ == old(cfg).learners@.insert(id) && cfg.learners_next@ == old(cfg).learners_next@
                && prs.spec_changes() == old(prs).spec_changes().push((id, MapChangeType::Add)),
            old(prs).tracked(id) && old(cfg).learners@.contains(id) ==> cfg.voters.incoming_view() == old(cfg).voters.incoming_view()
                && cfg.learners@ == old(cfg).learners@ && cfg.learners_next@ == old(cfg).learners_next@
                && prs.spec_changes() == old(prs).spec_changes(),
            old(prs).tracked(id) && !old(cfg).learners@.contains(id) ==> cfg.voters.incoming_view() == old(cfg).voters.incoming_view().remove(id)
                && prs.spec_changes() == old(prs).spec_changes()
                && (old(cfg).voters.outgoing_view().contains(id) ==>
                        cfg.learners@ == old(cfg).learners@.remove(id) && cfg.learners_next@ == old(cfg).learners_next@.remove(id).insert(id))
                && (!old(cfg).voters.outgoing_view().contains(id) ==>
                        cfg.learners@ == old(cfg).learners@.remove(id).insert(id) && cfg.learners_next@ == old(cfg).learners_next@.remove(id)),
    {
        proof { old(cfg).voters.lemma_views(); }
        if !prs.contains(id) {
            self.init_progress(cfg, prs, id, true);
            return;
        }
        if cfg.learners.contains(&id) {
            return;
        }
        cfg.voters.incoming.remove_id(id);
        cfg.learners.remove(&id);
        cfg.learners_next.remove(&id);
        if cfg.voters.outgoing.contains_id(id) {
            cfg.learners_next.insert(id);
        } else {
            cfg.learners.insert(id);
        }
        proof { cfg.voters.lemma_views(); }
    }

    fn remove(&self, cfg: &mut Configuration, prs: &mut IncrChangeMap, id: u64)
        ensures
            cfg.voters.outgoing_view() == old(cfg).voters.outgoing_view(), cfg.auto_leave == old(cfg).auto_leave,
            prs.spec_base() == old(prs).spec_base(),
            !old(prs).tracked(id) ==> *cfg == *old(cfg) && prs.spec_changes() == old(prs).spec_changes(),
            old(prs).tracked(id) ==> cfg.voters.incoming_view() == old(cfg).voters.incoming_view().remove(id)
                && cfg.learners@ == old(cfg).learners@.remove(id) && cfg.learners_next@ == old(cfg).learners_next@.remove(id)
                && prs.spec_changes() == (if old(cfg).voters.outgoing_view().contains(id) { old(prs).spec_changes() }
                                          else { old(prs).spec_changes().push((id, MapChangeType::Remove)) }),
    {
        proof { old(cfg).voters.lemma_views(); }
        if !prs.contains(id) {
            return;
        }
        cfg.voters.incoming.remove_id(id);
        cfg.learners.remove(&id);
        cfg.learners_next.remove(&id);
        if !cfg.voters.outgoing.contains_id(id) {
            prs.changes.push((id, MapChangeType::Remove));
        }
        proof { cfg.voters.lemma_views(); }
    }

    fn init_progress(&self, cfg: &mut Configuration, prs: &mut IncrChangeMap, id: u64, is_learner: bool)
        ensures
            cfg.voters.outgoing_view() == old(cfg).voters.outgoing_view(), cfg.auto_leave == old(cfg).auto_leave,
            cfg.learners_next@ == old(cfg).learners_next@,
            prs.spec_base() == old(prs).spec_base(),
            prs.spec_changes() == old(prs).spec_changes().push((id, MapChangeType::Add)),
            !is_learner ==> cfg.voters.incoming_view() == old(cfg).voters.incoming_view().insert(id) && cfg.learners@ == old(cfg).learners@,
            is_learner ==> cfg.voters.incoming_view() == old(cfg).voters.incoming_view() && cfg.learners@ == old(cfg).learners@.insert(id),
    {
        proof { old(cfg).voters.lemma_views(); }
        if !is_learner {
            cfg.voters.incoming.insert_id(id);
        } else {
            cfg.learners.insert(id);
        }
        prs.changes.push((id, MapChangeType::Add));
        proof { cfg.voters.lemma_views(); }
    }

    /// [A13] Verified: the fold (`fold_ok` at the end), then raft-rs's one check.
    // [port, T3] `for cc in ccs` as an index loop; the error by code
    fn apply(&self, cfg: &mut Configuration, prs: &mut IncrChangeMap, ccs: &[ConfChangeSingle]) -> (r: Result<()>)
        requires
            gated_singles(ccs@),
            old(prs).spec_changes() == Seq::<(u64, MapChangeType)>::empty(),
            cfg_invariants_of(*old(cfg), Seq::<(u64, MapChangeType)>::empty(), old(prs).spec_base()),
            old(cfg).learners_next@ == Set::<u64>::empty(),
        ensures
            prs.spec_base() == old(prs).spec_base(),
            fold_ok(*old(cfg), old(prs).spec_base(), ccs@, *cfg, prs.spec_changes()),
            r is Ok <==> cfg.voters.incoming_view() != Set::<u64>::empty(),
            ccs@.len() == 1 ==> prs.spec_changes() == one_change(*old(cfg), old(prs).spec_base(), ccs@[0]),
    {
        let ghost cfg0 = *cfg;
        let ghost base = prs.spec_base();
        proof {
            assert(ccs@.take(0) =~= Seq::<ConfChangeSingle>::empty());
            lemma_fold_start(cfg0, base);
        }
        let mut k: usize = 0;
        while k < ccs.len()
            invariant
                k <= ccs.len(), gated_singles(ccs@), prs.spec_base() == base,
                fold_ok(cfg0, base, ccs@.take(k as int), *cfg, prs.spec_changes()),
                k == 0 ==> prs.spec_changes() == Seq::<(u64, MapChangeType)>::empty(),
                ccs@.len() == 1 && k == 1 ==> prs.spec_changes() == one_change(cfg0, base, ccs@[0]),
            decreases ccs.len() - k,
        {
            let cc = &ccs[k];
            if cc.node_id == 0 {
                proof { assert(false); }
                k += 1;
                continue;
            }
            let ghost p = ccs@.take(k as int);
            let ghost s = ccs@[k as int];
            let ghost pre_cfg = *cfg;
            let ghost pre_ch = prs.spec_changes();
            let ghost t = tracked_of(pre_ch, base, cc.node_id);
            proof { if k == 0 { assert(t == base.contains_key(cc.node_id)); } }
            match cc.get_change_type() {
                ConfChangeType::AddNode => {
                    self.make_voter(cfg, prs, cc.node_id);
                    proof { lemma_fold_add_node(cfg0, base, p, s, pre_cfg, pre_ch, *cfg, prs.spec_changes()); }
                }
                ConfChangeType::AddLearnerNode => {
                    self.make_learner(cfg, prs, cc.node_id);
                    proof { lemma_fold_add_learner(cfg0, base, p, s, pre_cfg, pre_ch, *cfg, prs.spec_changes()); }
                }
                ConfChangeType::RemoveNode => {
                    self.remove(cfg, prs, cc.node_id);
                    proof { lemma_fold_remove(cfg0, base, p, s, pre_cfg, pre_ch, *cfg, prs.spec_changes()); }
                }
            }
            proof { assert(ccs@.take(k as int + 1) =~= p.push(s)); }
            k += 1;
        }
        proof { assert(ccs@.take(ccs@.len() as int) =~= ccs@); }
        if cfg.voters.incoming_is_empty() {
            return Err(cc_error(8, 0));
        }
        Ok(())
    }

    /// [A13] raft-rs's `symmetric_difference(..).count() > 1`: more than one id in one
    /// half and not the other. Verified: a `true` comes with two distinct such ids.
    // [port, T3] the count as two loops over `set_to_vec` with ghost witnesses
    fn sym_diff_gt1(a: &crate::ports::raftrs::MajorityConfig, b: &crate::ports::raftrs::MajorityConfig) -> (r: bool)
        ensures r ==> exists|x: u64, y: u64| x != y
            && (a.voters_view().contains(x) != #[trigger] b.voters_view().contains(x))
            && (a.voters_view().contains(y) != #[trigger] b.voters_view().contains(y)),
    {
        let na = Self::count_not_in(a, b);
        let nb = Self::count_not_in(b, a);
        proof {
            if na + nb > 1 {
                if na >= 1 && nb >= 1 {
                    let x = choose|x: u64| #[trigger] a.voters_view().contains(x) && !b.voters_view().contains(x);
                    let y = choose|y: u64| #[trigger] b.voters_view().contains(y) && !a.voters_view().contains(y);
                    assert(x != y);
                }
            }
        }
        na.saturating_add(nb) > 1 // [port, T3] (`count()` is a usize; the halves are small)
    }

    /// The number of ids of `a` outside `b`, with witnesses: one such id when at least
    /// one, two distinct ones when at least two.
    // [port, T3] (a piece of the count above)
    fn count_not_in(a: &crate::ports::raftrs::MajorityConfig, b: &crate::ports::raftrs::MajorityConfig) -> (n: usize)
        ensures
            n >= 1 ==> exists|x: u64| #[trigger] a.voters_view().contains(x) && !b.voters_view().contains(x),
            n >= 2 ==> exists|x: u64, y: u64| x != y && #[trigger] a.voters_view().contains(x) && !b.voters_view().contains(x)
                && #[trigger] a.voters_view().contains(y) && !b.voters_view().contains(y),
    {
        let av = crate::ports::raftrs::shims::set_to_vec(&a);
        let mut n: usize = 0;
        let ghost mut w: u64 = 0;
        let ghost mut wi: int = 0;
        let mut k: usize = 0;
        while k < av.len()
            invariant k <= av.len(), av@.to_set() == a.voters_view(), av@.no_duplicates(), n <= k,
                n >= 1 ==> 0 <= wi < k && av@[wi] == w && a.voters_view().contains(w) && !b.voters_view().contains(w),
                n >= 2 ==> exists|x: u64, y: u64| x != y && #[trigger] a.voters_view().contains(x) && !b.voters_view().contains(x)
                    && #[trigger] a.voters_view().contains(y) && !b.voters_view().contains(y),
            decreases av.len() - k,
        {
            let id = av[k];
            proof { assert(av@.contains(av@[k as int])); }
            if !b.contains_id(id) {
                proof {
                    if n == 1 {
                        assert(id != w) by { if id == w { assert(av@[wi] == av@[k as int]); } }
                        assert(a.voters_view().contains(id) && !b.voters_view().contains(id));
                    }
                    if n == 0 { w = id; wi = k as int; }
                }
                n = n.saturating_add(1);
            }
            k += 1;
        }
        n
    }

    /// [A13] Verified: raft-rs's `enter_joint`, as `enter_joint_gated` states it.
    // [port, T3] the `?`s as matches; `outgoing.extend(incoming)` through `extend_from`; the errors by code
    pub fn enter_joint(&self, auto_leave: bool, ccs: &[ConfChangeSingle]) -> (r: Result<(Configuration, MapChange)>)
        requires
            self.spec_tracker().conf_shape_ok(),
            gated_singles(ccs@),
        ensures
        r is Ok <==> (self.spec_tracker().conf.voters.outgoing_view() == Set::<u64>::empty()
            && self.spec_tracker().conf.voters.incoming_view() != Set::<u64>::empty()
            && self.spec_tracker().conf.voters.incoming_view().difference(removes_of(ccs@)).union(adds_of(ccs@)) != Set::<u64>::empty()),
        r is Ok ==> ({
            let cfg = r->Ok_0.0;
            let changes = r->Ok_0.1;
            let v = self.spec_tracker().conf.voters.incoming_view();
            let l = self.spec_tracker().conf.learners@;
            let tr = self.spec_tracker().progress@.dom();
            let cs = ccs@;
            &&& cfg.voters.incoming_view() == v.difference(removes_of(cs)).union(adds_of(cs))
            &&& cfg.voters.outgoing_view() == v
            &&& cfg.learners@ == l.filter(|id: u64| last_change(cs, id) != Some(ConfChangeType::AddNode)
                        && last_change(cs, id) != Some(ConfChangeType::RemoveNode))
                    .union(learners_of(cs).difference(v))
            &&& cfg.learners_next@ == learners_of(cs).intersect(v)
            &&& cfg.auto_leave == auto_leave
            &&& forall|id: u64| #[trigger] last_map_change(changes@, id) == Some(MapChangeType::Add)
                    <==> (!v.contains(id)
                        && (!tr.contains(id) || removed_in(cs, id))
                        && (last_change(cs, id) == Some(ConfChangeType::AddNode) || last_change(cs, id) == Some(ConfChangeType::AddLearnerNode)))
            &&& forall|id: u64| #[trigger] last_map_change(changes@, id) == Some(MapChangeType::Remove)
                    ==> !v.contains(id) && last_change(cs, id) == Some(ConfChangeType::RemoveNode)
            &&& forall|id: u64| #[trigger] l.contains(id) && last_change(cs, id) == Some(ConfChangeType::RemoveNode)
                    ==> last_map_change(changes@, id) == Some(MapChangeType::Remove)
            &&& forall|id: u64| #[trigger] v.contains(id) ==> last_map_change(changes@, id) is None
        }),
    {
        let ghost prs0 = self.spec_tracker();
        let ghost v = prs0.conf.voters.incoming_view();
        let ghost l = prs0.conf.learners@;
        let ghost base = prs0.progress@;
        let ghost cs = ccs@;
        if crate::ports::raftrs::confchange::joint_gated(self.tracker.conf()) {
            return Err(cc_error(9, 0));
        }
        proof { lemma_shape_invariants(prs0); }
        let (mut cfg, mut prs) = match self.check_and_copy() {
            Ok(x) => x,
            Err(e) => { proof { assert(false); } return Err(e); }
        };
        if cfg.voters.incoming_is_empty() {
            return Err(cc_error(10, 0));
        }
        proof { cfg.voters.lemma_views(); prs0.conf.voters.lemma_views(); }
        let ghost cfgc = cfg;
        cfg.voters.outgoing.extend_from(&cfg.voters.incoming); // raft-rs's `extend`, kept for the table's layout
        proof {
            cfg.voters.lemma_views();
            assert(cfg.voters.incoming == cfgc.voters.incoming);
            assert(cfg.voters.incoming_view() == v);
            assert(cfg.voters.outgoing_view() =~= v);
        }
        let ghost cfg0 = cfg;
        proof {
            // the copy, with the outgoing half the old voters, passes the invariants
            assert(cfg_invariants_of(cfg0, Seq::<(u64, MapChangeType)>::empty(), base)) by {
                assert forall|x: u64| cfg0.voters.incoming_view().contains(x) || cfg0.voters.outgoing_view().contains(x) implies #[trigger] tracked_of(Seq::<(u64, MapChangeType)>::empty(), base, x) by {
                    assert(tracked_of(Seq::<(u64, MapChangeType)>::empty(), base, x) == base.contains_key(x));
                    assert(prs0.conf.voters.incoming_view().contains(x));
                }
                assert forall|x: u64| #[trigger] cfg0.learners@.contains(x) implies tracked_of(Seq::<(u64, MapChangeType)>::empty(), base, x) && !cfg0.voters.outgoing_view().contains(x) && !cfg0.voters.incoming_view().contains(x) by {
                    assert(tracked_of(Seq::<(u64, MapChangeType)>::empty(), base, x) == base.contains_key(x));
                }
                assert forall|x: u64| #[trigger] cfg0.learners_next@.contains(x) implies tracked_of(Seq::<(u64, MapChangeType)>::empty(), base, x) && cfg0.voters.outgoing_view().contains(x) by {}
            }
            assert(cfg0.learners_next@ =~= Set::<u64>::empty()) by { prs0.conf.learners_next@.lemma_len0_is_empty(); }
        }
        match self.apply(&mut cfg, &mut prs, ccs) {
            Ok(()) => {}
            Err(e) => {
                proof { assert(v.difference(removes_of(cs)).union(adds_of(cs)) == Set::<u64>::empty()); }
                return Err(e);
            }
        }
        proof { lemma_fold_disjoint(cfg0, base, cs, cfg, prs.spec_changes()); }
        let ghost cfg_f = cfg;
        cfg.auto_leave = auto_leave;
        proof {
            assert(cfg.voters == cfg_f.voters && cfg.learners == cfg_f.learners && cfg.learners_next == cfg_f.learners_next);
            assert(cfg_invariants_of(cfg, prs.spec_changes(), base)) by {
                assert forall|x: u64| cfg.voters.incoming_view().contains(x) || cfg.voters.outgoing_view().contains(x) implies #[trigger] tracked_of(prs.spec_changes(), base, x) by {}
                assert(cfg.voters.outgoing_view() != Set::<u64>::empty()) by {
                    assert(cfg.voters.outgoing_view() == v);
                    if v == Set::<u64>::empty() { assert(cfg0.voters.incoming_view() == Set::<u64>::empty()); }
                }
            }
        }
        match check_invariants(&cfg, &prs) {
            Ok(()) => {}
            Err(e) => { proof { assert(false); } return Err(e); }
        }
        proof {
            let ch = prs.spec_changes();
            let tr = base.dom();
            assert forall|id: u64| #[trigger] last_map_change(ch, id) == Some(MapChangeType::Add)
                    <==> (!v.contains(id) && (!tr.contains(id) || removed_in(cs, id))
                        && (last_change(cs, id) == Some(ConfChangeType::AddNode) || last_change(cs, id) == Some(ConfChangeType::AddLearnerNode))) by {
                if !v.contains(id) { lemma_id_log_facts(base.contains_key(id), cs, id); }
            }
            assert forall|id: u64| #[trigger] last_map_change(ch, id) == Some(MapChangeType::Remove)
                    implies !v.contains(id) && last_change(cs, id) == Some(ConfChangeType::RemoveNode) by {
                if !v.contains(id) { lemma_id_log_facts(base.contains_key(id), cs, id); }
            }
            assert forall|id: u64| #[trigger] l.contains(id) && last_change(cs, id) == Some(ConfChangeType::RemoveNode)
                    implies last_map_change(ch, id) == Some(MapChangeType::Remove) by {
                assert(!v.contains(id) && base.contains_key(id));
                lemma_id_log_facts(base.contains_key(id), cs, id);
            }
            assert forall|id: u64| #[trigger] v.contains(id) implies last_map_change(ch, id) is None by {}
        }
        Ok((cfg, prs.into_changes()))
    }

    /// [A13] Verified: raft-rs's `leave_joint`, as `leave_joint_gated` states it.
    // [port, T3] the `?`s as matches; `learners.extend(learners_next.drain())` and the `for` over the
    // outgoing half as index loops; the errors by code
    pub fn leave_joint(&self) -> (r: Result<(Configuration, MapChange)>)
        requires self.spec_tracker().conf_shape_ok(),
        ensures
        r is Ok <==> self.spec_tracker().conf.voters.outgoing_view() != Set::<u64>::empty(),
        r is Ok ==> ({
            let cfg = r->Ok_0.0;
            let changes = r->Ok_0.1;
            let inc = self.spec_tracker().conf.voters.incoming_view();
            let out = self.spec_tracker().conf.voters.outgoing_view();
            let l1 = self.spec_tracker().conf.learners@.union(self.spec_tracker().conf.learners_next@);
            &&& cfg.voters.incoming_view() == inc
            &&& cfg.voters.outgoing_view() == Set::<u64>::empty()
            &&& cfg.learners@ == l1
            &&& cfg.learners_next@ == Set::<u64>::empty()
            &&& !cfg.auto_leave
            &&& forall|k: int| 0 <= k < changes@.len() ==> (#[trigger] changes@[k]).1 == MapChangeType::Remove
                    && out.contains(changes@[k].0) && !inc.contains(changes@[k].0) && !l1.contains(changes@[k].0)
            &&& forall|id: u64| #[trigger] out.contains(id) && !inc.contains(id) && !l1.contains(id) ==>
                    last_map_change(changes@, id) == Some(MapChangeType::Remove)
        }),
    {
        let ghost prs0 = self.spec_tracker();
        let ghost inc = prs0.conf.voters.incoming_view();
        let ghost out = prs0.conf.voters.outgoing_view();
        let ghost l1 = prs0.conf.learners@.union(prs0.conf.learners_next@);
        let ghost base = prs0.progress@;
        if !crate::ports::raftrs::confchange::joint_gated(self.tracker.conf()) {
            return Err(cc_error(13, 0));
        }
        proof { lemma_shape_invariants(prs0); }
        let (mut cfg, mut prs) = match self.check_and_copy() {
            Ok(x) => x,
            Err(e) => { proof { assert(false); } return Err(e); }
        };
        if cfg.voters.outgoing_is_empty() {
            proof { assert(false); }
            return Err(cc_error(14, 0));
        }
        let lns = crate::ports::raftrs::shims::set_to_vec(&cfg.learners_next);
        let ghost l0 = cfg.learners@;
        let mut k: usize = 0;
        while k < lns.len()
            invariant k <= lns.len(), lns@.to_set() == prs0.conf.learners_next@,
                cfg.learners@ == l0.union(lns@.take(k as int).to_set()),
                cfg.voters.incoming_view() == inc, cfg.voters.outgoing_view() == out, cfg.learners_next@ == prs0.conf.learners_next@,
                prs.spec_base() == base, prs.spec_changes() == Seq::<(u64, MapChangeType)>::empty(),
            decreases lns.len() - k,
        {
            cfg.learners.insert(lns[k]);
            proof {
                let q0 = lns@.take(k as int);
                let q1 = lns@.take(k as int + 1);
                let z = lns@[k as int];
                assert(q1 =~= q0.push(z));
                assert(q1.to_set() =~= q0.to_set().insert(z)) by {
                    assert forall|y: u64| #[trigger] q1.to_set().contains(y) implies q0.to_set().insert(z).contains(y) by {
                        let i = choose|i: int| 0 <= i < q1.len() && #[trigger] q1[i] == y;
                        if i < q0.len() { assert(q0[i] == y); }
                    }
                    assert forall|y: u64| #[trigger] q0.to_set().insert(z).contains(y) implies q1.to_set().contains(y) by {
                        if q0.to_set().contains(y) {
                            let i = choose|i: int| 0 <= i < q0.len() && #[trigger] q0[i] == y;
                            assert(q1[i] == y);
                        } else { assert(q1[q0.len() as int] == y); }
                    }
                }
            }
            k += 1;
        }
        proof { assert(lns@.take(lns@.len() as int) =~= lns@); assert(cfg.learners@ =~= l1); }
        cfg.learners_next = HashSet::with_capacity_and_hasher(0, crate::ports::raftrs::DefaultHashBuilder::default()); // [port, T3] `drain()` emptied it
        proof { cfg.voters.lemma_views(); }
        let outs = crate::ports::raftrs::shims::set_to_vec(&cfg.voters.outgoing);
        let ghost ch0 = prs.spec_changes();
        let mut k: usize = 0;
        while k < outs.len()
            invariant k <= outs.len(), outs@.to_set() == out, outs@.no_duplicates(),
                cfg.learners@ == l1, cfg.voters.incoming_view() == inc, cfg.voters.outgoing_view() == out,
                prs.spec_base() == base,
                forall|t: int| 0 <= t < prs.spec_changes().len() ==> (#[trigger] prs.spec_changes()[t]).1 == MapChangeType::Remove
                    && out.contains(prs.spec_changes()[t].0) && !inc.contains(prs.spec_changes()[t].0) && !l1.contains(prs.spec_changes()[t].0),
                forall|j: int| 0 <= j < k && out.contains(#[trigger] outs@[j]) && !inc.contains(outs@[j]) && !l1.contains(outs@[j])
                    ==> last_map_change(prs.spec_changes(), outs@[j]) == Some(MapChangeType::Remove),
            decreases outs.len() - k,
        {
            let id = outs[k];
            proof { cfg.voters.lemma_views(); assert(outs@.contains(outs@[k as int])); }
            if !cfg.voters.incoming.contains_id(id) && !cfg.learners.contains(&id) {
                let ghost ch = prs.spec_changes();
                prs.changes.push((id, MapChangeType::Remove));
                proof {
                    assert forall|x: u64| true implies #[trigger] last_map_change(prs.spec_changes(), x) == (if x == id { Some(MapChangeType::Remove) } else { last_map_change(ch, x) }) by {
                        lemma_last_map_change_push(ch, (id, MapChangeType::Remove), x);
                    }
                }
            }
            k += 1;
        }
        cfg.voters.outgoing.clear();
        cfg.auto_leave = false;
        proof {
            cfg.voters.lemma_views();
            let ch = prs.spec_changes();
            assert forall|id: u64| #[trigger] out.contains(id) && !inc.contains(id) && !l1.contains(id) implies last_map_change(ch, id) == Some(MapChangeType::Remove) by {
                let j = choose|j: int| 0 <= j < outs@.len() && outs@[j] == id;
                assert(outs@[j] == id);
            }
            // every voter and learner keeps its progress: nothing of theirs was removed
            assert forall|x: u64| inc.contains(x) || l1.contains(x) implies #[trigger] tracked_of(ch, base, x) by {
                assert forall|t: int| 0 <= t < ch.len() implies (#[trigger] ch[t]).0 != x by {}
                lemma_last_map_change_absent(ch, x);
                assert(base.contains_key(x));
            }
            assert(cfg_invariants_of(cfg, ch, base)) by {
                assert(cfg.voters.outgoing_view() == Set::<u64>::empty());
                assert(cfg.learners_next@ =~= Set::<u64>::empty());
            }
        }
        match check_invariants(&cfg, &prs) {
            Ok(()) => {}
            Err(e) => { proof { assert(false); } return Err(e); }
        }
        Ok((cfg, prs.into_changes()))
    }

    /// [A13] Verified: raft-rs's `simple`, as `simple_gated` states it.
    // [port, T3] the `?`s as matches; `symmetric_difference(..).count() > 1` as `sym_diff_gt1`; the errors by code
    pub fn simple(&self, ccs: &[ConfChangeSingle]) -> (r: Result<(Configuration, MapChange)>) // [port, T3] `&self` (raft-rs takes `&mut self` and mutates nothing)
        requires
            self.spec_tracker().conf_shape_ok(),
            ccs@.len() == 1,
            ccs@[0].node_id != 0,
        ensures
        r is Ok <==> (self.spec_tracker().conf.voters.outgoing_view() == Set::<u64>::empty()
            && (ccs@[0].change_type != ConfChangeType::AddNode ==>
                self.spec_tracker().conf.voters.incoming_view().remove(ccs@[0].node_id) != Set::<u64>::empty())),
        r is Ok ==> ({
            let cfg = r->Ok_0.0;
            let changes = r->Ok_0.1;
            let id = ccs@[0].node_id;
            let v = self.spec_tracker().conf.voters.incoming_view();
            let l = self.spec_tracker().conf.learners@;
            let tr = self.spec_tracker().progress@.dom();
            &&& cfg.voters.outgoing_view() == Set::<u64>::empty()
            &&& cfg.learners_next@ == Set::<u64>::empty()
            &&& !cfg.auto_leave
            &&& (ccs@[0].change_type == ConfChangeType::AddNode ==>
                    cfg.voters.incoming_view() == v.insert(id) && cfg.learners@ == l.remove(id)
                    && changes@ == (if tr.contains(id) { Seq::<(u64, MapChangeType)>::empty() } else { seq![(id, MapChangeType::Add)] }))
            &&& (ccs@[0].change_type == ConfChangeType::RemoveNode ==>
                    cfg.voters.incoming_view() == v.remove(id) && cfg.learners@ == l.remove(id)
                    && changes@ == (if tr.contains(id) { seq![(id, MapChangeType::Remove)] } else { Seq::<(u64, MapChangeType)>::empty() }))
            &&& (ccs@[0].change_type == ConfChangeType::AddLearnerNode ==>
                    (l.contains(id) ==> cfg.voters.incoming_view() == v && cfg.learners@ == l && changes@ == Seq::<(u64, MapChangeType)>::empty())
                    && (!l.contains(id) ==> cfg.voters.incoming_view() == v.remove(id) && cfg.learners@ == l.insert(id)
                        && changes@ == (if tr.contains(id) { Seq::<(u64, MapChangeType)>::empty() } else { seq![(id, MapChangeType::Add)] })))
        }),
    {
        let ghost prs0 = self.spec_tracker();
        let ghost v = prs0.conf.voters.incoming_view();
        let ghost l = prs0.conf.learners@;
        let ghost base = prs0.progress@;
        let ghost s = ccs@[0];
        let ghost id = s.node_id;
        if crate::ports::raftrs::confchange::joint_gated(self.tracker.conf()) {
            return Err(cc_error(11, 0));
        }
        proof { lemma_shape_invariants(prs0); }
        let (mut cfg, mut prs) = match self.check_and_copy() {
            Ok(x) => x,
            Err(e) => { proof { assert(false); } return Err(e); }
        };
        let ghost cfg0 = cfg;
        proof {
            assert(cfg0.learners_next@ =~= Set::<u64>::empty()) by { prs0.conf.learners_next@.lemma_len0_is_empty(); }
            assert(gated_singles(ccs@));
            cfg0.voters.lemma_views();
            assert(cfg0.voters.outgoing_view() =~= Set::<u64>::empty());
        }
        let r = self.apply(&mut cfg, &mut prs, ccs);
        proof {
            // the singleton's sets
            let cs = ccs@;
            assert(cs =~= Seq::<ConfChangeSingle>::empty().push(s));
            lemma_sets_push(Seq::<ConfChangeSingle>::empty(), s);
            assert(ids_of(Seq::<ConfChangeSingle>::empty()) =~= Set::<u64>::empty());
            assert(adds_of(Seq::<ConfChangeSingle>::empty()) =~= Set::<u64>::empty());
            assert(removes_of(Seq::<ConfChangeSingle>::empty()) =~= Set::<u64>::empty());
            assert(learners_of(Seq::<ConfChangeSingle>::empty()) =~= Set::<u64>::empty());
            assert forall|x: u64| #[trigger] last_change(cs, x) == (if x == id { Some(s.change_type) } else { None::<ConfChangeType> }) by {
                lemma_last_change_push(Seq::<ConfChangeSingle>::empty(), s, x);
            }
            if s.change_type == ConfChangeType::AddNode {
                assert(cfg.voters.incoming_view() =~= v.insert(id));
                assert(cfg.learners@ =~= l.remove(id));
            } else if s.change_type == ConfChangeType::RemoveNode {
                assert(cfg.voters.incoming_view() =~= v.remove(id));
                assert(cfg.learners@ =~= l.remove(id));
            } else {
                assert(cfg.voters.incoming_view() =~= v.remove(id));
                if l.contains(id) { assert(cfg.learners@ =~= l); } else { assert(cfg.learners@ =~= l.insert(id)); }
            }
            assert(cfg.learners_next@ =~= Set::<u64>::empty());
        }
        match r {
            Ok(()) => {}
            Err(e) => { return Err(e); }
        }
        if Self::sym_diff_gt1(&cfg.voters.incoming, &self.tracker.conf().voters.incoming) {
            proof {
                let (x, y) = choose|x: u64, y: u64| x != y
                    && (cfg.voters.incoming.voters_view().contains(x) != #[trigger] prs0.conf.voters.incoming.voters_view().contains(x))
                    && (cfg.voters.incoming.voters_view().contains(y) != #[trigger] prs0.conf.voters.incoming.voters_view().contains(y));
                cfg.voters.lemma_views();
                prs0.conf.voters.lemma_views();
                assert(x == id && y == id);
                assert(false);
            }
            return Err(cc_error(12, 0));
        }
        proof {
            lemma_fold_disjoint(cfg0, base, ccs@, cfg, prs.spec_changes());
            assert(cfg_invariants_of(cfg, prs.spec_changes(), base)) by {
                assert forall|x: u64| cfg.voters.incoming_view().contains(x) || cfg.voters.outgoing_view().contains(x) implies #[trigger] tracked_of(prs.spec_changes(), base, x) by {}
                assert(cfg.voters.outgoing_view() == Set::<u64>::empty());
            }
        }
        match check_invariants(&cfg, &prs) {
            Ok(()) => {}
            Err(e) => { proof { assert(false); } return Err(e); }
        }
        proof {
            // the change log in sequence form
            assert(prs.spec_changes() == one_change(cfg0, base, s));
            if s.change_type == ConfChangeType::AddLearnerNode && l.contains(id) { assert(base.contains_key(id)); }
        }
        Ok((cfg, prs.into_changes()))
    }
}


} // verus!

// [port, T3] `enter_joint`, `leave_joint`, `simple`, `apply`, its steps, `check_and_copy` and
// `check_invariants` are in the verified region above (A13).
