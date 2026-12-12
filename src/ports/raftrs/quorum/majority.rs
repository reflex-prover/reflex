//! Port of raft-rs `src/quorum/majority.rs` (pinned: third_party/raft-rs.lock).
//! Seeded verbatim by scripts/port_seed.py (import re-anchoring only);
//! every further edit is logged in docs/ghost-log/raftrs/port-audit.md §4.
//! Measure against the original with scripts/port_diff.sh.

// Copyright 2020 TiKV Project Authors. Licensed under Apache-2.0.

use super::{AckedIndexer, Index, VoteResult};
use crate::ports::raftrs::{DefaultHashBuilder, HashSet};

use std::collections::hash_set::Iter;
use std::fmt::Formatter;
use std::ops::{Deref, DerefMut};
// [port, T5] `std::mem::MaybeUninit` / `std::slice` imports dropped with the unsafe stack array
use crate::ports::raftrs::shims::cmp;
use crate::ports::raftrs::shims::{set_to_vec, sort_index_desc, sort_u64_asc};
use vstd::prelude::*;

verus! {

broadcast use {crate::ports::raftrs::shims::fx::axiom_fx_builds_valid_hashers, crate::ports::hash_wf::group_tables_wf}; // group_tables_wf: [trusted, Verus 0.2026.12] see ports/hash_wf.rs // [port, T7] the hasher's validity axiom

/// A set of IDs that uses majority quorums to make decisions.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Configuration {
    voters: HashSet<u64>,
}

} // verus!

impl std::fmt::Display for Configuration {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "({})",
            self.voters
                .iter()
                .map(|x| x.to_string())
                .collect::<Vec<String>>()
                .join(" ")
        )
    }
}

verus! {

impl Configuration {
    /// Creates a new configuration using the given IDs.
    pub fn new(voters: HashSet<u64>) -> (out: Configuration)
        ensures out.voters_view() == voters@, // [A13] the Changer's copy
    {
        Configuration { voters }
    }

    /// [A13] Membership, on the view (the `Deref` to the set states it on the
    /// set's own view, closed outside this module).
    // [port, T3] a `contains` with a contract
    pub fn contains_id(&self, id: u64) -> (r: bool)
        ensures r == self.voters_view().contains(id),
    {
        self.voters.contains(&id)
    }

    /// [A13] Insertion and removal, on the view (`DerefMut` is not modelled).
    // [port, T3] `insert` / `remove` with contracts
    pub fn insert_id(&mut self, id: u64)
        ensures self.voters_view() == old(self).voters_view().insert(id),
    {
        self.voters.insert(id);
    }

    pub fn remove_id(&mut self, id: u64)
        ensures self.voters_view() == old(self).voters_view().remove(id),
    {
        self.voters.remove(&id);
    }

    /// [A13] `self.voters.extend(other.voters.iter().cloned())`, raft-rs's own call kept
    /// (its `reserve` fixes the table's layout, hence the iteration order the broadcasts
    /// follow; a copy would differ): a trusted container wrapper, like `clone_id_set`.
    // [port, T3] `extend` with a contract
    #[verifier::external_body]
    pub fn extend_from(&mut self, other: &Configuration)
        ensures self.voters_view() == old(self).voters_view().union(other.voters_view()),
    {
        self.voters.extend(other.voters.iter().cloned());
    }

    /// Creates an empty configuration with given capacity.
    pub fn with_capacity(cap: usize) -> (out: Configuration)
        ensures out.voters_view() == Set::<u64>::empty(), // [A11-2] what a fresh node's constructor relies on
    {
        Configuration {
            // [port, T7] `with_capacity_and_hasher(cap, DefaultHashBuilder::default())`: std hasher
            voters: HashSet::with_capacity_and_hasher(cap, DefaultHashBuilder::default()),
        }
    }

    /// Returns an iterator over voters.
    pub fn ids(&self) -> Iter<'_, u64> {
        self.voters.iter()
    }

    /// Returns the MajorityConfig as a sorted slice.
    pub fn slice(&self) -> Vec<u64> {
        let mut voters = self.raw_slice();
        sort_u64_asc(&mut voters); // [port, T6] `voters.sort_unstable()`
        voters
    }

    /// Returns the MajorityConfig as a slice.
    pub fn raw_slice(&self) -> (out: Vec<u64>)
        ensures out@.to_set() == self.voters_view(), // [A10]
    {
        set_to_vec(&self.voters) // [port, T3] `self.voters.iter().cloned().collect()`
    }

    /// Computes the committed index from those supplied via the
    /// provided AckedIndexer (for the active config).
    ///
    /// The bool flag indicates whether the index is computed by group commit algorithm
    /// successfully.
    ///
    /// Eg. If the matched indexes are `[2,2,2,4,5]`, it will return `2`.
    /// If the matched indexes and groups are `[(1, 1), (2, 2), (3, 2)]`, it will return `1`.
    // [port, A3] The quorum witness: a majority of the voters acknowledge at
    // least the returned index (the spec's replication guard, LAdvanceCommitIndex).
    // [A7-3] With group commit too: every answer of the group branch is at or
    // below the majority position (a `min` with it, or the smallest match).
    pub fn committed_index(&self, use_group_commit: bool, l: &impl AckedIndexer) -> (r: (u64, bool))
        ensures
            self.voters_view().len() == 0 ==> r.0 == u64::MAX,
            self.voters_view().len() > 0 ==>
                exists|w: Set<u64>| #[trigger] w.subset_of(self.voters_view())
                    && w.len() >= self.voters_view().len() / 2 + 1
                    && forall|v: u64| #[trigger] w.contains(v) ==> super::acked_idx(l, v) >= r.0,
    {
        if self.voters.is_empty() {
            // This plays well with joint quorums which, when one half is the zero
            // MajorityConfig, should behave like the other half.
            return (u64::MAX, true);
        }

        // [port, T5+T6+T3] The original fills a MaybeUninit<[Index; 7]> stack array
        // (unsafe) for n <= 7 and a Vec otherwise, then `sort_by`. The port uses a
        // Vec for every n (one small allocation per call for n <= 7 -- noted in the
        // benchmark plan), an explicit loop instead of `iter().enumerate()`, a
        // match instead of `unwrap_or_default`, and the contracted sort shim.
        let mut matched: Vec<Index> = Vec::with_capacity(self.voters.len());
        let ghost mut visited: Seq<u64> = Seq::empty();
        for v in it: self.voters.iter()
            invariant
                matched.len() == it.index(),
                it.seq().len() == self.voters.len(),
                it.seq().no_duplicates(),
                it.seq().unref().to_set() == self.voters_view(),
                visited == it.seq().unref().take(it.index()),
                visited.len() == matched.len(),
                visited.no_duplicates(),
                visited.to_set().subset_of(self.voters_view()),
                forall|k: int| 0 <= k < matched@.len() ==> (#[trigger] matched@[k]).index == super::acked_idx(l, visited[k]),
        {
            let ghost i = it.index();
            proof {
                assert(it.seq().unref().take(i + 1) =~= visited.push(*v));
                assert(!visited.contains(*v)) by {
                    if visited.contains(*v) {
                        let k = choose|k: int| 0 <= k < visited.len() && visited[k] == *v;
                        assert(it.seq()[k] == it.seq()[i]);
                    }
                }
                assert(self.voters_view().contains(*v)) by {
                    assert(it.seq().unref()[i] == *v);
                }
            }
            matched.push(match l.acked_index(*v) { Some(i) => i, None => Index::default() });
            proof {
                let v0 = visited;
                visited = v0.push(*v);
                assert(v0.push(*v) =~= v0 + seq![*v]);
                Seq::<u64>::lemma_to_set_insert_commutes(v0, *v);
                assert(visited.no_duplicates()) by {
                    assert forall|a: int, b: int| 0 <= a < visited.len() && 0 <= b < visited.len() && a != b
                        implies visited[a] != visited[b] by {
                        if a < v0.len() && b < v0.len() {
                            assert(v0[a] != v0[b]);
                        } else if a < v0.len() {
                            assert(visited[b] == *v);
                            assert(visited[a] == v0[a]);
                            assert(v0.contains(v0[a]));
                        } else {
                            assert(visited[a] == *v);
                            assert(visited[b] == v0[b]);
                            assert(v0.contains(v0[b]));
                        }
                    }
                }
            }
        }
        let ghost m0 = matched@;
        sort_index_desc(&mut matched);
        proof {
            // one entry per voter, and the voter set is non-empty (checked above)
            assert(matched.len() == self.voters@.len());
            assert(matched.len() >= 1);
            // every voter was visited exactly once: `visited` is a no-duplicate
            // enumeration of the voter set
            let voters = self.voters_view();
            visited.unique_seq_to_set();
            assert(visited.to_set().len() == voters.len());
            assert(visited.to_set() =~= voters) by {
                if exists|x: u64| #[trigger] voters.contains(x) && !visited.to_set().contains(x) {
                    let x = choose|x: u64| #[trigger] voters.contains(x) && !visited.to_set().contains(x);
                    vstd::set::lemma_set_insert_len(visited.to_set(), x);
                    vstd::set_lib::lemma_len_subset(visited.to_set().insert(x), voters);
                }
            }
            // the permutation behind the sort, and the majority prefix
            let n = m0.len() as int;
            let p = choose|p: Seq<int>| #[trigger] crate::ports::raftrs::shims::is_perm(p, n)
                && forall|i: int| 0 <= i < matched@.len() ==> matched@[i] == m0[#[trigger] p[i]];
            let q = (matched@.len() / 2 + 1) as int;
            let qi = matched@[q - 1].index;
            let ws = Seq::new(q as nat, |i: int| visited[p[i]]);
            assert(ws.no_duplicates()) by {
                assert forall|a: int, b: int| 0 <= a < q && 0 <= b < q && a != b implies ws[a] != ws[b] by {
                    assert(p[a] != p[b]);
                    assert(visited[p[a]] != visited[p[b]]);
                }
            }
            ws.unique_seq_to_set();
            let w = ws.to_set();
            assert(w.subset_of(voters)) by {
                assert forall|x: u64| w.contains(x) implies voters.contains(x) by {
                    let k = choose|k: int| 0 <= k < ws.len() && ws[k] == x;
                    assert(visited.to_set().contains(visited[p[k]]));
                }
            }
            assert forall|x: u64| #[trigger] w.contains(x) implies super::acked_idx(l, x) >= qi by {
                let k = choose|k: int| 0 <= k < ws.len() && ws[k] == x;
                assert(matched@[k] == m0[p[k]]);
                assert(m0[p[k]].index == super::acked_idx(l, visited[p[k]]));
                if k < q - 1 {
                    assert(matched@[k].index >= matched@[q - 1].index);
                }
            }
            assert(w.len() == q);
        }

        let quorum = crate::ports::raftrs::majority(matched.len());
        let quorum_index = matched[quorum - 1];
        // [A7-3] the witness is for the majority position; what follows only lowers it
        let ghost voters = self.voters_view();
        let ghost qci = quorum_index.index;
        proof {
            assert(quorum as int - 1 == matched@.len() as int / 2);
            assert(exists|w: Set<u64>| #[trigger] w.subset_of(voters) && w.len() >= voters.len() / 2 + 1
                && forall|v: u64| #[trigger] w.contains(v) ==> super::acked_idx(l, v) >= qci);
            if matched@.len() as int / 2 < matched@.len() as int - 1 {
                assert(matched@[matched@.len() as int / 2].index >= matched@[matched@.len() as int - 1].index);
            }
        }
        if !use_group_commit {
            return (quorum_index.index, false);
        }
        let (quorum_commit_index, mut checked_group_id) =
            (quorum_index.index, quorum_index.group_id);
        let mut single_group = true;
        // [port, T3] `for m in matched.iter()` with `continue` (Verus for-loops do
        // not support continue yet) as an index loop; body unchanged.
        let mut mi: usize = 0;
        while mi < matched.len()
            invariant mi <= matched.len(), use_group_commit, voters.len() > 0, voters == self.voters_view(),
                quorum_commit_index == qci, matched@.len() >= 1,
                matched@[matched@.len() as int - 1].index <= qci,
                exists|w: Set<u64>| #[trigger] w.subset_of(voters) && w.len() >= voters.len() / 2 + 1
                    && forall|v: u64| #[trigger] w.contains(v) ==> super::acked_idx(l, v) >= qci,
            decreases matched.len() - mi,
        {
            let m = &matched[mi];
            mi += 1;
            if m.group_id == 0 {
                single_group = false;
                continue;
            }
            if checked_group_id == 0 {
                checked_group_id = m.group_id;
                continue;
            }
            if checked_group_id == m.group_id {
                continue;
            }
            // [port, T9] the result named for the proof line between it and the return
            let r0 = cmp::min(m.index, quorum_commit_index);
            proof { lemma_witness_weaken(voters, l, qci, r0); }
            return (r0, true);
        }
        if single_group {
            (quorum_commit_index, false)
        } else {
            // [port, T9] the result named for the proof line between it and the return
            let last = matched.last().unwrap().index;
            proof { lemma_witness_weaken(voters, l, qci, last); }
            (last, false)
        }
    }

    /// Takes a mapping of voters to yes/no (true/false) votes and returns
    /// a result indicating whether the vote is pending (i.e. neither a quorum of
    /// yes/no has been reached), won (a quorum of yes has been reached), or lost (a
    /// quorum of no has been reached).
    // [port, A3] `check`'s answers are pinned by the ghost function `f` (an
    // erased parameter); the result is then a statement about the voter set:
    // Won means the voters answering `Some(true)` are a majority (or the
    // configuration is empty, which wins by convention).
    pub fn vote_result(&self, check: impl Fn(u64) -> Option<bool>, Ghost(f): Ghost<spec_fn(u64) -> Option<bool>>) -> (r: VoteResult)
        requires
            forall|id: u64| #[trigger] check.requires((id,)),
            forall|id: u64, o: Option<bool>| #[trigger] check.ensures((id,), o) ==> o == f(id),
        ensures
            // [A8] exact: Won iff the yes-voters are a majority (or the configuration is empty)
            r == VoteResult::Won <==> (self.voters_view().len() == 0
                || granted_set(self.voters_view(), f).len() >= self.voters_view().len() / 2 + 1),
    {
        if self.voters.is_empty() {
            // By convention, the elections on an empty config win. This comes in
            // handy with joint quorums because it'll make a half-populated joint
            // quorum behave like a majority quorum.
            return VoteResult::Won;
        }

        // [port, T3] `for v in self.voters.iter()` as a snapshot loop: what lets the
        // count be related to the whole voter set once the loop is done (A8: the
        // read quorum needs the exact answer)
        let ids = crate::ports::raftrs::shims::set_to_vec(&self.voters);
        let ghost mut visited: Seq<u64> = Seq::empty();
        let ghost mut yes_set: Set<u64> = Set::empty();
        let (mut yes, mut missing) = (0usize, 0usize); // [port, T9] literal types (needed by the loop invariant)
        let mut i: usize = 0;
        while i < ids.len()
            invariant
                yes + missing <= i, i <= ids.len(),
                ids@.to_set() == self.voters_view(), ids@.no_duplicates(), ids@.len() == self.voters_view().len(),
                forall|id: u64| #[trigger] check.requires((id,)),
                forall|id: u64, o: Option<bool>| #[trigger] check.ensures((id,), o) ==> o == f(id),
                visited == ids@.take(i as int),
                yes_set.subset_of(visited.to_set()),
                yes_set.subset_of(granted_set(self.voters_view(), f)),
                // every visited yes-voter is counted
                forall|id: u64| visited.to_set().contains(id) && f(id) == Some(true) ==> #[trigger] yes_set.contains(id),
                yes as int == yes_set.len(),
            decreases ids.len() - i,
        {
            let v = ids[i];
            proof {
                assert(ids@.take(i as int + 1) =~= visited.push(v));
                assert(!visited.contains(v)) by {
                    if visited.contains(v) {
                        let k = choose|k: int| 0 <= k < visited.len() && visited[k] == v;
                        assert(ids@[k] == ids@[i as int]);
                    }
                }
                assert(!visited.to_set().contains(v));
                assert(self.voters_view().contains(v)) by { assert(ids@.contains(v)); }
            }
            // [port, T3] the closure result bound to a local so its ensures can be asserted
            let o = check(v);
            proof { assert(o == f(v)); }
            match o {
                Some(true) => {
                    yes += 1;
                    proof {
                        assert(f(v) == Some(true));
                        assert(granted_set(self.voters_view(), f).contains(v));
                        vstd::set::lemma_set_insert_len(yes_set, v);
                        yes_set = yes_set.insert(v);
                    }
                }
                None => missing += 1,
                _ => (),
            }
            proof {
                let v0 = visited;
                visited = v0.push(v);
                assert(v0.push(v) =~= v0 + seq![v]);
                Seq::<u64>::lemma_to_set_insert_commutes(v0, v);
                assert(visited.to_set() =~= v0.to_set().insert(v));
            }
            i += 1;
        }
        proof {
            vstd::set_lib::lemma_len_subset(yes_set, granted_set(self.voters_view(), f));
            // all voters visited: the yes-set is the granted set
            assert(visited =~= ids@);
            assert(visited.to_set() == self.voters_view());
            assert(yes_set =~= granted_set(self.voters_view(), f));
        }
        let q = crate::ports::raftrs::majority(self.voters.len());
        if yes >= q {
            VoteResult::Won
        } else if yes + missing >= q {
            VoteResult::Pending
        } else {
            VoteResult::Lost
        }
    }

    /// Describe returns a (multi-line) representation of the commit indexes for the
    /// given lookuper.
    /// Including `Index`,`Id` and the number of smaller index (represented as the bar)
    ///
    /// Print `?` if `Index` is not exist.
    ///
    /// e.g.
    /// ```txt
    ///             idx
    /// x>          100 (id=1)
    /// xx>         101 (id=2)
    /// >            99 (id=3)
    /// 100
    /// ```
    #[cfg(test)]
    pub(crate) fn describe(&self, l: &impl AckedIndexer) -> String {
        use std::fmt::Write;

        let n = self.voters.len();
        if n == 0 {
            return "<empty majority quorum>".to_string();
        }

        struct Tup {
            id: u64,
            idx: Option<Index>,
            // length of bar displayed for this Tup
            bar: usize,
        }

        // Below, populate .bar so that the i-th largest commit index has bar i (we
        // plot this as sort of a progress bar). The actual code is a bit more
        // complicated and also makes sure that equal index => equal bar.

        let mut info = Vec::with_capacity(n);

        for &id in &self.voters {
            let idx = l.acked_index(id);
            info.push(Tup { id, idx, bar: 0 })
        }

        info.sort_by(|a, b| {
            (a.idx.unwrap_or_default().index, a.id).cmp(&(b.idx.unwrap_or_default().index, b.id))
        });

        for i in 0..n {
            if i > 0
                && info[i - 1].idx.unwrap_or_default().index < info[i].idx.unwrap_or_default().index
            {
                info[i].bar = i;
            }
        }

        info.sort_by(|a, b| a.id.cmp(&b.id));

        let mut buf = String::new();
        buf.push_str(" ".repeat(n).as_str());
        buf.push_str("    idx\n");

        for tup in info {
            match tup.idx {
                Some(idx) => {
                    buf.push_str("x".repeat(tup.bar).as_str());
                    buf.push('>');
                    buf.push_str(" ".repeat(n - tup.bar).as_str());
                    writeln!(buf, " {:>5}    (id={})", format!("{}", idx), tup.id)
                        .expect("Error occurred while trying to write in String");
                }
                None => {
                    buf.push('?');
                    buf.push_str(" ".repeat(n).as_str());
                    writeln!(
                        buf,
                        " {:>5}    (id={})",
                        format!("{}", Index::default()),
                        tup.id
                    )
                    .expect("Error occurred while trying to write in String");
                }
            }
        }
        buf
    }
}

/// [port, A3] The voters a check function answers `Some(true)` for.
/// [A7-3] A quorum witness for one index is a witness for every lower index.
pub proof fn lemma_witness_weaken<L: AckedIndexer>(voters: Set<u64>, l: &L, hi: u64, lo: u64)
    requires
        lo <= hi,
        exists|w: Set<u64>| #[trigger] w.subset_of(voters) && w.len() >= voters.len() / 2 + 1
            && forall|v: u64| #[trigger] w.contains(v) ==> super::acked_idx(l, v) >= hi,
    ensures
        exists|w: Set<u64>| #[trigger] w.subset_of(voters) && w.len() >= voters.len() / 2 + 1
            && forall|v: u64| #[trigger] w.contains(v) ==> super::acked_idx(l, v) >= lo,
{
    let w = choose|w: Set<u64>| #[trigger] w.subset_of(voters) && w.len() >= voters.len() / 2 + 1
        && forall|v: u64| #[trigger] w.contains(v) ==> super::acked_idx(l, v) >= hi;
    assert forall|v: u64| #[trigger] w.contains(v) implies super::acked_idx(l, v) >= lo by {}
}

pub open spec fn granted_set(voters: Set<u64>, f: spec_fn(u64) -> Option<bool>) -> Set<u64> {
    voters.filter(|id: u64| f(id) == Some(true))
}

impl Configuration {
    /// [port, A2] The voter set as seen by specifications (the field is private).
    pub closed spec fn voters_view(&self) -> Set<u64> {
        self.voters@
    }

    /// [port, A2] `clear` as an inherent method: verified callers (joint.rs)
    /// reach `HashSet::clear` through `DerefMut`, which Verus does not model.
    pub fn clear(&mut self)
        ensures self.voters_view() == Set::<u64>::empty(),
    {
        self.voters.clear();
    }
}

impl Deref for Configuration {
    type Target = HashSet<u64>;

    #[inline]
    fn deref(&self) -> (out: &HashSet<u64>)
        ensures out@ == self.voters_view(),
    {
        &self.voters
    }
}

} // verus!

// [port, T4-a] DerefMut stays outside the verified region: only the gated
// membership-change code (confchange/, external) mutates through it.
impl DerefMut for Configuration {
    #[inline]
    fn deref_mut(&mut self) -> &mut HashSet<u64> {
        &mut self.voters
    }
}
