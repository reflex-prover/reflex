//! Port of quorum-set 0.2.0 `src/quorum/quorum_set_impl.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use std::collections::BTreeSet;

use crate::ports::openraft::quorum_set::quorum::quorum_set::QuorumSet;
use vstd::prelude::*;

verus! {


broadcast use crate::ports::hash_wf::group_tables_wf; // [trusted, Verus 0.2026.12] see ports/hash_wf.rs
/// Majority quorum implementation for a flat voter set.
///
/// A candidate set is accepted when it contains more than half of the IDs in
/// this [`BTreeSet`]. An empty [`BTreeSet`] accepts no candidate set, unlike
/// an empty joint config ([`Vec<BTreeSet>`]), which accepts every candidate
/// set.
impl<ID> QuorumSet for BTreeSet<ID>
where ID: Ord + Clone
{
    type Id = ID;

    /// [O4-Q] A majority: more than half of this set's ids are among `ids`.
    open spec fn is_quorum_spec(&self, ids: Set<ID>) -> bool { 2 * ids.intersect(self@).len() > self@.len() }

    proof fn lemma_quorum_monotone(&self, a: Set<ID>, b: Set<ID>) {
        vstd::set_lib::lemma_len_intersect::<ID>(self@, b);
        assert(a.intersect(self@).subset_of(b.intersect(self@)));
        vstd::set_lib::lemma_len_subset(a.intersect(self@), b.intersect(self@));
    }

    #[verifier::external_body]   // [O4-Q, trusted] counts over a cloned generic iterator
    #[verifier::exec_allows_no_decreases_clause]
    #[verifier::loop_isolation(false)]
    fn is_quorum<'a, I>(&self, ids: I) -> bool
    where
        ID: 'a,
        I: Iterator<Item = &'a ID> + Clone,
    {
        // [O2, T3] `count` counts the matched voters (the original counted twice and compared with the
        // size; `2c > n` is `c > n / 2`), overflow-free with its loop invariant
        let mut count: usize = 0;
        let limit = self.len();
        let self_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(self);
        for k in 0..self_snap.len()
            invariant count <= k,
        {
            let id = &self_snap[k];
            let mut found = false;
            let mut candidates = ids.clone();
            loop {
                match candidates.next() {
                    Some(candidate) => {
                        if candidate == id {
                            found = true;
                            break;
                        }
                    }
                    None => break,
                }
            }
            if found {
                count += 1;
                if count > limit / 2 {
                    return true;
                }
            }
        }
        false
    }

    open spec fn ids_spec(&self) -> Set<ID> { self@ }   // [contract audit, B row 51]

    #[verifier::prophetic]
    open spec fn ids_cond() -> bool { true }   // [contract audit, B row 51] `clone` keeps the view

    fn ids(&self) -> BTreeSet<ID> {
        self.clone()
    }
}

/// Joint quorum implementation for multiple flat voter sets.
///
/// A candidate set is accepted only when it is a majority quorum in every
/// member config. [`QuorumSet::ids`] returns the deduplicated union of all
/// config IDs. An empty [`Vec`] accepts every candidate set: with no member
/// config, the requirement is vacuously satisfied.
impl<ID> QuorumSet for Vec<BTreeSet<ID>>
where ID: Ord + Clone
{
    type Id = ID;

    /// [O4-Q] A joint quorum: a majority of every config.
    open spec fn is_quorum_spec(&self, ids: Set<ID>) -> bool { forall|i: int| 0 <= i < self.len() ==> (#[trigger] self[i]).is_quorum_spec(ids) }

    proof fn lemma_quorum_monotone(&self, a: Set<ID>, b: Set<ID>) {
        assert forall|i: int| 0 <= i < self.len() implies (#[trigger] self[i]).is_quorum_spec(b) by { self[i].lemma_quorum_monotone(a, b); }
    }

    #[verifier::external_body]   // [O4-Q, trusted] asks every config over a cloned generic iterator
    #[verifier::loop_isolation(false)]
    fn is_quorum<'a, I>(&self, ids: I) -> bool
    where
        ID: 'a,
        I: Iterator<Item = &'a ID> + Clone,
    {
        for config in self {
            if !config.is_quorum(ids.clone()) {
                return false;
            }
        }
        true
    }

    /// [contract audit, B row 51] The union of the configs.
    open spec fn ids_spec(&self) -> Set<ID> { crate::ports::openraft::coupling::quorum::union_upto(self@, self@.len() as int) }

    #[verifier::prophetic]
    open spec fn ids_cond() -> bool { vstd::laws_cmp::obeys_cmp::<ID>() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<ID>() }   // [contract audit, B row 51]

    #[verifier::loop_isolation(false)]
    fn ids(&self) -> BTreeSet<ID> {
        let mut ids = BTreeSet::new();
        proof { crate::ports::openraft::coupling::quorum::lemma_union_zero(self@); }   // [contract audit, B row 51]
        for config in it: self.iter()   // [contract audit, T3] `it:` names the iterator for the invariant (B row 51)
            invariant
                it.history@.len() <= self@.len(),
                forall|k: int| 0 <= k < it.history@.len() ==> #[trigger] it.history@[k] == self@[k],
                Self::ids_cond() ==> ids@ == crate::ports::openraft::coupling::quorum::union_upto(self@, it.history@.len() as int),
        {
            let ghost n = it.history@.len() as int;
            let config_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(config);
            proof { crate::ports::openraft::coupling::quorum::lemma_take_zero_set(ids@, config_snap@); }   // [contract audit, B row 51]
            for id in jt: config_snap.iter()   // [contract audit, T3] `jt:` (B row 51)
                invariant
                    jt.history@.len() <= config_snap@.len(),
                    forall|k: int| 0 <= k < jt.history@.len() ==> #[trigger] jt.history@[k] == config_snap@[k],
                    Self::ids_cond() ==> ids@ == crate::ports::openraft::coupling::quorum::union_upto(self@, n) + config_snap@.take(jt.history@.len() as int).to_set(),
            {
                proof { crate::ports::openraft::coupling::quorum::lemma_take_push_set(crate::ports::openraft::coupling::quorum::union_upto(self@, n), config_snap@, jt.history@.len() as int); }   // [contract audit, B row 51]
                ids.insert(id.clone());
            }
            proof { crate::ports::openraft::coupling::quorum::lemma_union_step(self@, n, config_snap@); }   // [contract audit, B row 51]
        }
        ids
    }
}

} // verus!
