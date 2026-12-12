//! Port of quorum-set 0.2.0 `src/progress/vec_progress.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::error::Error;
use std::fmt::Debug;
use std::fmt::Display;
use std::fmt::Formatter;
use std::slice::Iter;
use std::slice::IterMut;

use crate::ports::openraft::shims::validit::Validate;

use super::VecProgressEntry;
use super::VecProgressEntryData;
use super::display_vec_progress::DisplayVecProgress;
use super::progress_stats::ProgressStats;
use crate::ports::openraft::quorum_set::quorum::QuorumSet;
use vstd::prelude::*;
use crate::ports::openraft::shims::verus_glue::UnwrapGlue;

verus! {


broadcast use crate::ports::hash_wf::group_tables_wf; // [trusted, Verus 0.2026.12] see ports/hash_wf.rs
/// Tracks per-node progress and the greatest value accepted by a quorum.
///
/// `Entry` stores a node ID, an ordered progress value, and optional
/// application-owned data. `QS` decides which node IDs constitute a quorum. In
/// Raft terms, this is a compact map from node ID to replicated log ID plus any
/// follower state the application keeps beside it.
///
/// Internally this type uses a vector and keeps only the voter prefix above the
/// current quorum-accepted value sorted. Normal updates may only keep or
/// increase progress; explicit resets may move an entry backward without
/// lowering the recorded quorum-accepted value. This makes the type a good fit
/// for small consensus memberships.
#[derive(Clone, Debug)]
pub struct VecProgress<Entry, QS>
where
    Entry: VecProgressEntry,
    QS: QuorumSet<Id = Entry::Id>,
{
    /// Quorum set used to decide whether candidate IDs constitute a quorum.
    pub quorum_set: QS,

    /// The greatest value accepted by a quorum.
    pub quorum_accepted: Entry::Progress,

    /// Number of voter entries.
    pub voter_count: usize,

    /// Progress data.
    ///
    /// Elements with values greater than `quorum_accepted` are sorted in descending order.
    /// Others are unsorted.
    ///
    /// The first `voter_count` entries are voters; the rest are learners.
    /// Learners are not reordered by progress updates.
    /// Voters may move within the voter range to maintain the sorted prefix.
    pub entries: Vec<Entry>,

    /// Statistics of how it runs.
    pub stat: ProgressStats,
}

#[verifier::external]
impl<Entry, QS> Display for VecProgress<Entry, QS>
where
    Entry: VecProgressEntry + Display,
    QS: QuorumSet<Id = Entry::Id>,
{
    #[verifier::loop_isolation(false)]
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        write!(f, "{{")?;
        for (i, item) in self.entries.iter().enumerate() {
            if i > 0 {
                write!(f, ", ")?;
            }
            write!(f, "{}", item)?
        }
        write!(f, "}}")?;

        Ok(())
    }
}

impl<Entry, QS> VecProgress<Entry, QS>
where
    Entry: VecProgressEntry,
    Entry::Id: Ord + Clone + Debug,
    Entry::Progress: Debug,
    QS: QuorumSet<Id = Entry::Id>,
{
    /// Create a progress tracker from a quorum set and learner IDs.
    ///
    /// Voters are created from `quorum_set.ids()`. Learners are tracked after
    /// voters and never contribute to quorum acceptance. Every ID is tracked
    /// once: a learner ID that `quorum_set.ids()` also yields is a voter, and
    /// repeated IDs are ignored. `default_entry` builds the initial entry for
    /// every voter and learner ID; entries may start at any progress value, and
    /// the initial quorum-accepted value is computed from the initial voter
    /// progress.
    /// [O2] The voters are a prefix of `entries`.
    pub open spec fn wf(&self) -> bool {
        self.voter_count <= self.entries.len()
    }

    pub fn new(
        quorum_set: QS,
        learner_ids: Vec<Entry::Id>,
        default_entry: impl Fn(Entry::Id) -> Entry,   // [O4-Q, T3] `FnMut` narrowed to `Fn`
    ) -> (r: Self)
        requires forall|id: Entry::Id| default_entry.requires((id,)),
        ensures r.wf(),
            (crate::ports::openraft::shims::verus_glue::total_order::<Entry::Progress>() && crate::ports::openraft::shims::verus_glue::cmp_agrees::<Entry::Progress>() && crate::ports::openraft::coupling::quorum::default_bottom::<Entry::Progress>() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Id>() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Progress>()) ==> r.inv(),   // [O4-Q]
            vstd::laws_cmp::obeys_cmp::<Entry::Id>() ==> crate::ports::openraft::coupling::quorum::all_fresh(default_entry, r.entries@, r.entries@.len() as int),   // [O4-Q] fresh entries ([O8-3d] the learners' too)
            r.quorum_set == quorum_set,   // [O4-3]
            (QS::ids_cond() && vstd::laws_cmp::obeys_cmp::<Entry::Id>() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Id>() && crate::ports::openraft::coupling::quorum::keeps_id::<Entry, _>(default_entry)) ==> r.voters_ok(),   // [contract audit, B row 51]
            (QS::ids_cond() && vstd::laws_cmp::obeys_cmp::<Entry::Id>() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Id>() && crate::ports::openraft::coupling::quorum::keeps_id::<Entry, _>(default_entry)) ==> crate::ports::openraft::coupling::quorum::ids_from(r.entries@, quorum_set.ids_spec(), learner_ids@),   // [contract audit, B row 13]
    {
        let mut no_old_entries = BTreeMap::<Entry::Id, Entry>::new();
        proof { assert(crate::ports::openraft::coupling::quorum::keyed(no_old_entries@)); }   // [contract audit, B row 51] no entries
        let r = Self::new_from(quorum_set, learner_ids, &mut no_old_entries, default_entry);
        proof {   // [O8-3d] nothing is kept from no old entries: every entry is fresh
            if vstd::laws_cmp::obeys_cmp::<Entry::Id>() {
                assert forall|t: int| #![trigger r.entries@[t]] 0 <= t < r.entries@.len() implies crate::ports::openraft::coupling::quorum::is_fresh(default_entry, r.entries@[t]) by {
                    assert(!crate::ports::openraft::coupling::quorum::kept_in(Map::<Entry::Id, Entry>::empty(), r.entries@[t]));
                }
            }
        }
        r
    }

    /// [O2, T3] `new`, with the entries kept from a previous progress passed in (`upgrade_quorum_set`
    /// used to pass them through a closure that mutated its captures, which Verus does not take).
    #[verifier::loop_isolation(false)]
    fn new_from(
        quorum_set: QS,
        learner_ids: Vec<Entry::Id>,
        old_entries: &mut BTreeMap<Entry::Id, Entry>,   // [O4-Q, T3] renamed from `old` (Verus's pre-state function)
        default_entry: impl Fn(Entry::Id) -> Entry,   // [O4-Q, T3] `FnMut` narrowed to `Fn`
    ) -> (r: Self)
        requires forall|id: Entry::Id| default_entry.requires((id,)),
        ensures r.wf(),
            (crate::ports::openraft::shims::verus_glue::total_order::<Entry::Progress>() && crate::ports::openraft::shims::verus_glue::cmp_agrees::<Entry::Progress>() && crate::ports::openraft::coupling::quorum::default_bottom::<Entry::Progress>() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Id>() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Progress>()) ==> r.inv(),   // [O4-Q] sorted voters, and the value a quorum accepts (or the bottom)
            (crate::ports::openraft::shims::verus_glue::total_order::<Entry::Progress>() && crate::ports::openraft::shims::verus_glue::cmp_agrees::<Entry::Progress>() && crate::ports::openraft::coupling::quorum::default_bottom::<Entry::Progress>() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Id>() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Progress>()) ==> ((forall|p: Entry::Progress| #[trigger] crate::ports::openraft::coupling::quorum::p_ge(p, r.quorum_accepted)) || r.qa_of_voter()),   // [O8-3d] the accepted value: the bottom, or a voter's progress
            r.quorum_set == quorum_set,   // [O4-3]
            old(old_entries)@ == Map::<Entry::Id, Entry>::empty() && vstd::laws_cmp::obeys_cmp::<Entry::Id>() ==> crate::ports::openraft::coupling::quorum::all_fresh(default_entry, r.entries@, r.voter_count as int),
            vstd::laws_cmp::obeys_cmp::<Entry::Id>() ==> crate::ports::openraft::coupling::quorum::kept_or_fresh_map(default_entry, old(old_entries)@, r.entries@),   // [O8-3d] the old entries found stay as they were
            (QS::ids_cond() && vstd::laws_cmp::obeys_cmp::<Entry::Id>() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Id>() && crate::ports::openraft::coupling::quorum::keeps_id::<Entry, _>(default_entry) && crate::ports::openraft::coupling::quorum::keyed(old(old_entries)@)) ==> r.voters_ok(),   // [contract audit, B row 51] the voter prefix is the quorum set's voters
            (QS::ids_cond() && vstd::laws_cmp::obeys_cmp::<Entry::Id>() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Id>() && crate::ports::openraft::coupling::quorum::keeps_id::<Entry, _>(default_entry) && crate::ports::openraft::coupling::quorum::keyed(old(old_entries)@)) ==> crate::ports::openraft::coupling::quorum::ids_from(r.entries@, quorum_set.ids_spec(), learner_ids@),   // [contract audit, B row 13] every entry is a voter's or a given learner's
    {
        let ghost cond = crate::ports::openraft::shims::verus_glue::total_order::<Entry::Progress>() && crate::ports::openraft::shims::verus_glue::cmp_agrees::<Entry::Progress>() && crate::ports::openraft::coupling::quorum::default_bottom::<Entry::Progress>() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Id>() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Progress>();   // [O4-Q]
        proof { broadcast use vstd::std_specs::btree::group_btree_axioms; }   // [O4-Q]
        let ghost fresh = old_entries@ == Map::<Entry::Id, Entry>::empty() && vstd::laws_cmp::obeys_cmp::<Entry::Id>();   // [O4-Q]
        let ghost kof = vstd::laws_cmp::obeys_cmp::<Entry::Id>();   // [O8-3d]
        let ghost m0 = old_entries@;   // [O8-3d] the old entries as given
        let ghost vok = (QS::ids_cond() && vstd::laws_cmp::obeys_cmp::<Entry::Id>() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Id>() && crate::ports::openraft::coupling::quorum::keeps_id::<Entry, _>(default_entry) && crate::ports::openraft::coupling::quorum::keyed(m0));   // [contract audit, B row 51]
        let voter_ids = quorum_set.ids();
        let ghost l0 = learner_ids@;   // [contract audit, B row 13] the learners as given
        let mut learner_id_set = BTreeSet::<Entry::Id>::new();
        for id in at: learner_ids.into_iter()   // [contract audit, T3] `at:` names the iterator for the invariant (B row 13)
            invariant
                at.history@.len() <= l0.len(),
                forall|k: int| 0 <= k < at.history@.len() ==> #[trigger] at.history@[k] == l0[k],
                vok ==> forall|x: Entry::Id| #[trigger] learner_id_set@.contains(x) ==> l0.contains(x),
        {
            proof { assert(l0[at.history@.len() as int] == id); }   // [contract audit, B row 13] the next learner given
            if !voter_ids.contains(&id) {
                learner_id_set.insert(id);
            }
        }
        let learner_ids = learner_id_set;

        let mut entries = Vec::<Entry>::new();
        let voter_ids_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(&voter_ids);
        for id in it: voter_ids_snap.iter()   // [contract audit, T3] `it:` names the iterator for the invariant (B row 51)
            invariant forall|id: Entry::Id| default_entry.requires((id,)),
                fresh ==> old_entries@ == Map::<Entry::Id, Entry>::empty() && crate::ports::openraft::coupling::quorum::all_fresh(default_entry, entries@, entries.len() as int),   // [O4-Q]
                kof ==> old_entries@.dom().subset_of(m0.dom()) && (forall|k: Entry::Id| #[trigger] old_entries@.dom().contains(k) ==> old_entries@[k] == m0[k]) && crate::ports::openraft::coupling::quorum::kept_or_fresh_map(default_entry, m0, entries@),   // [O8-3d]
                // [contract audit, B row 51] the entry at `t` is the `t`-th voter's
                it.history@.len() <= voter_ids_snap@.len(),
                forall|k: int| 0 <= k < it.history@.len() ==> #[trigger] it.history@[k] == voter_ids_snap@[k],
                entries@.len() == it.history@.len(),
                vok ==> forall|t: int| 0 <= t < entries@.len() ==> #[trigger] entries@[t].id_spec() == voter_ids_snap@[t],
        {
            entries.push(match old_entries.remove(id) {   // [O4-Q, T3] the renamed parameter
                Some(entry) => entry,
                None => default_entry(id.clone()),
            });
        }

        let voter_count = entries.len();
        proof {   // [contract audit, B row 51] the voters' ids are the quorum set's
            if vok {
                crate::ports::openraft::coupling::quorum::lemma_ids_upto_seq(entries@, voter_ids_snap@);
                assert(voter_ids_snap@.to_set() =~= voter_ids@) by {
                    assert forall|x: Entry::Id| #[trigger] voter_ids@.contains(x) implies voter_ids_snap@.to_set().contains(x) by { assert(voter_ids_snap@.contains(x)); }
                }
            }
        }

        // Initial progress is not necessarily `Progress::default()`: sort voters
        // in descending progress order and find the greatest accepted value.
        let ghost presort = entries@;   // [O4-Q]
        crate::ports::openraft::shims::verus_glue::sort_progress_desc(&mut entries);   // [O4-Q, T6] the sort with its closure, in the glue
        let ghost sorted = entries@;   // [O4-Q]
        proof {   // [contract audit, B row 51] the sort only reorders the voters
            if vok {
                crate::ports::openraft::coupling::quorum::lemma_perm_member(presort, sorted);
                crate::ports::openraft::coupling::quorum::lemma_perm_member(sorted, presort);
                assert(presort.take(voter_count as int) =~= presort);
                assert(sorted.take(voter_count as int) =~= sorted);
                crate::ports::openraft::coupling::quorum::lemma_ids_upto_members(sorted, presort, voter_count as int);
            }
        }
        proof { if fresh { crate::ports::openraft::coupling::quorum::lemma_perm_member(presort, sorted); crate::ports::openraft::coupling::quorum::lemma_fresh_perm(default_entry, presort, sorted); } }   // [O4-Q]
        proof { if kof { crate::ports::openraft::coupling::quorum::lemma_perm_member(presort, sorted); crate::ports::openraft::coupling::quorum::lemma_kept_perm(default_entry, m0, presort, sorted); } }   // [O8-3d]
        proof { if cond { assert forall|i: int, j: int| #![trigger sorted[i], sorted[j]] 0 <= i < j < voter_count implies crate::ports::openraft::coupling::quorum::p_ge(sorted[i].progress_spec(), sorted[j].progress_spec()) by {
            crate::ports::openraft::coupling::quorum::lemma_order(sorted[j].progress_spec(), sorted[i].progress_spec(), sorted[i].progress_spec());
        } } }

        let mut quorum_accepted = Entry::Progress::default();
        let ghost d0 = quorum_accepted;   // [O4-Q]
        let ghost mut hit: int = -1;
        for i in 0..voter_count
            invariant   // [O4-Q]
                entries@ == sorted, voter_count == sorted.len(),
                hit == -1 ==> quorum_accepted == d0,
                cond && hit != -1 ==> 0 <= hit < voter_count && quorum_accepted == sorted[hit].progress_spec() && quorum_set.is_quorum_spec(Set::<int>::range(0, hit + 1).map(|t: int| sorted[t].id_spec())),
        {
            let mut ids: Vec<Entry::Id> = Vec::new();
            for j in 0..i + 1
                invariant cond ==> ids@.len() == j && forall|t: int| 0 <= t < j ==> #[trigger] ids@[t] == sorted[t].id_spec(),   // [O4-Q]
            {
                ids.push(entries[j].id().clone());
            }
            if quorum_set.is_quorum(ids.iter()) {
                quorum_accepted = entries[i].progress().clone();
                proof { if cond { crate::ports::openraft::coupling::quorum::lemma_ids_prefix_seq(sorted, ids@, i as int); } hit = i as int; }   // [O4-Q]
                break;
            }
        }

        let learner_ids_snap = crate::ports::openraft::shims::verus_glue::set_to_vec(&learner_ids);
        for id in lt: learner_ids_snap.iter()   // [contract audit, T3] `lt:` names the iterator for the invariant (B row 13)
            invariant
                lt.history@.len() <= learner_ids_snap@.len(),
                forall|k: int| 0 <= k < lt.history@.len() ==> #[trigger] lt.history@[k] == learner_ids_snap@[k],
                vok ==> forall|t: int| #![trigger entries@[t]] voter_count <= t < entries@.len() ==> learner_ids@.contains(entries@[t].id_spec()),   // [contract audit, B row 13] the learners' entries carry learners' ids
                entries.len() >= voter_count,
                forall|id: Entry::Id| default_entry.requires((id,)),
                entries@.subrange(0, voter_count as int) == sorted, voter_count == sorted.len(),   // [O4-Q]
                kof ==> old_entries@.dom().subset_of(m0.dom()) && (forall|k: Entry::Id| #[trigger] old_entries@.dom().contains(k) ==> old_entries@[k] == m0[k]) && crate::ports::openraft::coupling::quorum::kept_or_fresh_map(default_entry, m0, entries@),   // [O8-3d]
        {
            entries.push(match old_entries.remove(id) {   // [O4-Q, T3] the renamed parameter
                Some(entry) => entry,
                None => default_entry(id.clone()),
            });
        }

        let r = Self {   // [O4-Q, T3] the result named for its proof
            quorum_set,
            quorum_accepted,
            voter_count,
            entries,
            stat: Default::default(),
        };
        proof { if cond {   // [O4-Q]
            assert forall|t: int| 0 <= t < voter_count implies #[trigger] r.entries[t] == sorted[t] by { assert(r.entries@.subrange(0, voter_count as int)[t] == r.entries@[t]); }
            if hit != -1 { assert(r.prefix_ids(hit + 1) =~= Set::<int>::range(0, hit + 1).map(|t: int| sorted[t].id_spec())); }
            crate::ports::openraft::coupling::quorum::lemma_sorted_inv(r, hit);
            if hit != -1 { assert(r.entries@[hit].progress_spec() == r.quorum_accepted); }   // [O8-3d] a voter's
        } }
        proof {   // [contract audit, B row 51] the learners follow the sorted voters
            if vok {
                assert forall|t: int| 0 <= t < voter_count implies #[trigger] r.entries@[t].id_spec() == sorted[t].id_spec() by { assert(r.entries@.subrange(0, voter_count as int)[t] == r.entries@[t]); }
                crate::ports::openraft::coupling::quorum::lemma_ids_upto_pointwise(r.entries@, sorted, voter_count as int);
            }
        }
        proof { if fresh { assert forall|t: int| #![trigger r.entries@[t]] 0 <= t < voter_count implies crate::ports::openraft::coupling::quorum::is_fresh(default_entry, r.entries@[t]) by { assert(r.entries@.subrange(0, voter_count as int)[t] == r.entries@[t]); assert(sorted[t] == r.entries@[t]); } } }   // [O4-Q]
        proof {   // [contract audit, B row 13] a voter's entry carries a voter's id, a learner's a given learner's
            if vok {
                assert forall|t: int| #![trigger r.entries@[t]] 0 <= t < r.entries@.len() implies r.quorum_set.ids_spec().contains(r.entries@[t].id_spec()) || l0.contains(r.entries@[t].id_spec()) by {
                    if t < voter_count {
                        assert(Set::<int>::range(0, voter_count as int).contains(t));
                        assert(crate::ports::openraft::coupling::quorum::ids_upto(r.entries@, voter_count as int).contains(r.entries@[t].id_spec()));
                    } else {
                        assert(learner_ids@.contains(r.entries@[t].id_spec()));
                    }
                }
            }
        }
        r   // [O4-Q, T3]
    }

    /// Find the index of the specified id.
    #[inline(always)]
    #[verifier::loop_isolation(false)]
    pub fn index(&self, target: &Entry::Id) -> (r: Option<usize>)
        requires crate::ports::openraft::shims::verus_glue::eq_is_structural::<Entry::Id>(),
        ensures
            r is Some ==> r.unwrap() < self.entries.len() && self.entries[r.unwrap() as int].id_spec() == *target,
            r is None ==> forall|i: int| 0 <= i < self.entries.len() ==> #[trigger] self.entries[i].id_spec() != *target,
    {
        for i in 0..self.entries.len()
            invariant forall|j: int| 0 <= j < i ==> #[trigger] self.entries[j].id_spec() != *target,
        {
            if self.entries[i].id() == target {
                return Some(i);
            }
        }
        None
    }

    /// Move an element at `index` up so that voters stay sorted.
    #[inline(always)]
    #[verifier::loop_isolation(false)]
    fn move_up(&mut self, index: usize) -> (r: usize)
        requires index < old(self).entries.len(),
        ensures
            self.entries.len() == old(self).entries.len(),
            self.voter_count == old(self).voter_count,
            r <= index,
            // [O4-Q] the entry at `index` moved to `r`, past entries below it, stopping at one not below it
            self.entries@ == crate::ports::openraft::coupling::quorum::rotated(old(self).entries@, r as int, index as int),
            self.quorum_accepted == old(self).quorum_accepted, self.quorum_set == old(self).quorum_set,
            <Entry::Progress as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec() ==> forall|t: int| #![trigger old(self).entries[t]] r <= t < index ==> <Entry::Progress as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&old(self).entries[t].progress_spec(), &old(self).entries[index as int].progress_spec()) == Some(core::cmp::Ordering::Less),
            <Entry::Progress as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec() && r > 0 ==> !(<Entry::Progress as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&old(self).entries[r - 1].progress_spec(), &old(self).entries[index as int].progress_spec()) == Some(core::cmp::Ordering::Less)),
    {
        let ghost mut m: int = index as int;   // [O4-Q] where the moving entry is
        proof { assert(self.entries@ =~= crate::ports::openraft::coupling::quorum::rotated(self.entries@, index as int, index as int)); }
        self.stat.move_count = self.stat.move_count.wrapping_add(1);
        for i in it: (0..index).rev()
            invariant
                self.entries.len() == old(self).entries.len(),
                self.voter_count == old(self).voter_count,
                m == index - it.index@, 0 <= m <= index,   // [O4-Q]
                self.entries@ == crate::ports::openraft::coupling::quorum::rotated(old(self).entries@, m, index as int),
                self.quorum_accepted == old(self).quorum_accepted, self.quorum_set == old(self).quorum_set,
                <Entry::Progress as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec() ==> forall|t: int| #![trigger old(self).entries[t]] m <= t < index ==> <Entry::Progress as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&old(self).entries[t].progress_spec(), &old(self).entries[index as int].progress_spec()) == Some(core::cmp::Ordering::Less),
        {
            if self.entries[i].progress() < self.entries[i + 1].progress() {
                crate::ports::openraft::shims::verus_glue::vec_swap(&mut self.entries, i, i + 1);
                proof { assert(self.entries@ =~= crate::ports::openraft::coupling::quorum::rotated(old(self).entries@, i as int, index as int)); m = i as int; }   // [O4-Q]
            } else {
                return i + 1;
            }
        }

        0
    }

    /// Move a voter element at `index` down so that voters stay sorted
    /// after its progress value is lowered.
    ///
    /// It is the counterpart of [`Self::move_up`], used by [`Self::reset_entry_with()`].
    #[verifier::loop_isolation(false)]
    fn move_down(&mut self, index: usize) -> (r: usize)
        requires index < old(self).entries.len(),
        ensures
            self.entries.len() == old(self).entries.len(),
            self.voter_count == old(self).voter_count,
            r < self.entries.len(),
            crate::ports::openraft::coupling::quorum::members_of(self.entries@, old(self).entries@),   // [contract audit, B row 14] it only reorders
    {
        proof { crate::ports::openraft::coupling::quorum::lemma_members_refl(self.entries@); }
        self.stat.move_count = self.stat.move_count.wrapping_add(1);
        let mut i = index;
        // [O2, T3] `i + 1 < self.entries.len()` holds whenever `i + 1 < self.voter_count` (the voters are a
        // prefix of the entries, kept by construction); the conjunct lets the bound be proved locally
        while i + 1 < self.voter_count
            && i + 1 < self.entries.len()
            && self.entries[i].progress() < self.entries[i + 1].progress()
            invariant
                self.entries.len() == old(self).entries.len(),
                self.voter_count == old(self).voter_count,
                i < self.entries.len(),
                crate::ports::openraft::coupling::quorum::members_of(self.entries@, old(self).entries@),   // [contract audit, B row 14]
            decreases self.entries.len() - i,
        {
            let ghost s0 = self.entries@;   // [contract audit, B row 14]
            crate::ports::openraft::shims::verus_glue::vec_swap(&mut self.entries, i, i + 1);
            proof {   // [contract audit, B row 14] a swap keeps every entry one of the old ones
                assert forall|t: int| #![trigger self.entries@[t]] 0 <= t < self.entries@.len() implies old(self).entries@.contains(self.entries@[t]) by {
                    let u = if t == i as int { i as int + 1 } else if t == i as int + 1 { i as int } else { t };
                    assert(self.entries@[t] == s0[u]);
                }
            }
            i += 1;
        }

        i
    }

    /// Return mutable entries without maintaining the progress ordering.
    ///
    /// Mutating progress values through this iterator can leave the internal
    /// ordering and quorum-accepted value stale. Normal progress updates must
    /// use [`Self::update_progress()`] or [`Self::update_entry_with()`] instead.
    /// Mutating entry IDs can corrupt membership lookup.
    #[verifier::external]
    pub fn iter_mut_without_reorder(&mut self) -> IterMut<'_, Entry> {
        self.entries.iter_mut()
    }

    #[cfg(test)]
    #[verifier::external]
    pub(crate) fn stat(&self) -> &ProgressStats {
        &self.stat
    }

    /// Return a display adapter that formats entries with a caller-provided formatter.
    #[verifier::external]
    pub fn display_with<Fmt>(&self, f: Fmt) -> DisplayVecProgress<'_, Entry, QS, Fmt>
    where Fmt: Fn(&mut Formatter<'_>, &Entry) -> std::fmt::Result {
        DisplayVecProgress { inner: self, f }
    }

    /// Validates progress-update invariants in debug builds.
    fn debug_assert_progress_valid(&self) {
    }
}

impl<Entry, QS> VecProgress<Entry, QS>
where
    Entry: VecProgressEntry,
    Entry::Id: Ord + Clone + Debug,
    Entry::Progress: Debug,
    QS: QuorumSet<Id = Entry::Id>,
{
    /// Update one progress value monotonically and recalculate the quorum-accepted value.
    ///
    /// It returns `None` if the `id` is not found.
    /// Otherwise, it returns the current quorum-accepted value.
    /// Updating with the same value leaves the state unchanged.
    ///
    /// # Algorithm
    ///
    /// Only one case can increase the quorum-accepted value: the **previous value**
    /// is less than or equal to the current quorum-accepted value, and the **new
    /// value** is greater than it.
    ///
    /// This avoids many unnecessary quorum recalculations and sorts. Progress
    /// entries above the quorum-accepted value are kept in descending order, and
    /// entries at or below it do not need to be sorted.
    ///
    /// E.g., given 3 ids with values `1,3,5`, as shown in the figure below:
    ///
    /// ```text
    /// a -----------+-------->
    /// b -------+------------>
    /// c ---+---------------->
    /// ------------------------------
    ///      1   3   5
    /// ```
    ///
    /// the quorum-accepted is `3` and assumes a majority quorum set is used.
    /// Then:
    /// - update_progress(a, 6): nothing to do: quorum-accepted is still 3;
    /// - update_progress(b, 4): re-calc:       quorum-accepted becomes 4;
    /// - update_progress(b, 6): re-calc:       quorum-accepted becomes 5;
    /// - update_progress(c, 2): nothing to do: quorum-accepted is still 3;
    /// - update_progress(c, 3): nothing to do: quorum-accepted is still 3;
    /// - update_progress(c, 4): re-calc:       quorum-accepted becomes 4;
    /// - update_progress(c, 6): re-calc:       quorum-accepted becomes 5;
    // [O2] the closure-taking updates are kept for the tests; the engine's call sites are written out
    #[verifier::external]
    fn update_progress_with<F>(&mut self, id: &Entry::Id, f: F) -> Option<&Entry::Progress>
    where F: FnOnce(&mut Entry::Progress) {
        self.update_entry_with(id, |entry| f(entry.progress_mut()))
    }

    /// Update an entry and recalculate the quorum-accepted value.
    ///
    /// Use this when application-owned fields must change together with the
    /// progress value. The progress update must not lower progress, and the
    /// entry ID must not change.
    ///
    /// It returns `None` if the `id` is not found.
    /// Otherwise, it returns the current quorum-accepted value.
    #[verifier::external]
    pub fn update_entry_with<F>(&mut self, id: &Entry::Id, f: F) -> Option<&Entry::Progress>
    where F: FnOnce(&mut Entry) {
        self.stat.update_count += 1;

        let index = self.index(id)?;

        let prev_progress = self.entries[index].progress().clone();

        f(&mut self.entries[index]);

        crate::ports::openraft::shims::verus_glue::debug_assert!(self.entries[index].id() == id);

        Some(self.update_at(index, prev_progress))
    }

    /// Update application-owned data without recalculating quorum-accepted progress.
    ///
    /// This method only exposes [`VecProgressEntryData::Data`], so it cannot
    /// change progress or invalidate the ordering maintained by [`VecProgress`].
    ///
    /// Returns the updated data when `id` is found, otherwise returns `None`.
    #[verifier::external]
    pub fn update_data_with<F>(&mut self, id: &Entry::Id, f: F) -> Option<&Entry::Data>
    where
        Entry: VecProgressEntryData,
        F: FnOnce(&mut Entry::Data),
    {
        let index = self.index(id)?;

        f(self.entries[index].data_mut());

        Some(self.entries[index].data())
    }

    /// Update an entry whose progress value may move backward, for example when
    /// replication progress is reset upon log reversion.
    ///
    /// If the progress value is lowered, the entry is moved down to keep the
    /// values greater than `quorum_accepted` sorted. The recorded
    /// quorum-accepted value is deliberately not recalculated: a value accepted
    /// by a quorum must never be withdrawn.
    /// The entry ID must not be changed.
    ///
    /// It returns the updated entry if the `id` is found, otherwise returns `None`.
    #[verifier::external]
    pub fn reset_entry_with<F>(&mut self, id: &Entry::Id, f: F) -> Option<&Entry>
    where F: FnOnce(&mut Entry) {
        let index = self.index(id)?;

        let prev_progress = self.entries[index].progress().clone();

        f(&mut self.entries[index]);

        crate::ports::openraft::shims::verus_glue::debug_assert!(self.entries[index].id() == id);
        crate::ports::openraft::shims::verus_glue::debug_assert!(self.entries[index].progress() <= &prev_progress);

        // Learners are never reordered.
        let new_index =
            if index < self.voter_count && self.entries[index].progress() < &prev_progress {
                self.move_down(index)
            } else {
                index
            };

        self.debug_assert_progress_valid();
        Some(&self.entries[new_index])
    }

    /// [O2, T3] The tail of `reset_entry_with` after the caller's own update of the entry (the closure
    /// argument is written out at the call sites, Verus having no contract for a `&mut` closure).
    pub fn reset_at(&mut self, index: usize, prev_progress: Entry::Progress) -> (r: usize)
        requires
            index < old(self).entries.len(),
            // [O3] the entry's progress has not grown past `prev_progress` (the reset moved it back)
            <Entry::Progress as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec(),
            <Entry::Progress as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&old(self).entries[index as int].progress_spec(), &prev_progress) matches Some(core::cmp::Ordering::Less | core::cmp::Ordering::Equal),
        ensures self.entries.len() == old(self).entries.len(), r < self.entries.len(), self.voter_count == old(self).voter_count,
            !(index < old(self).voter_count && <Entry::Progress as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&old(self).entries[index as int].progress_spec(), &prev_progress) == Some(core::cmp::Ordering::Less)) ==> *self == *old(self),   // [O4-7] nothing moved back: nothing moves
            crate::ports::openraft::coupling::quorum::members_of(self.entries@, old(self).entries@),   // [contract audit, B row 14] it only reorders
    {
        proof { crate::ports::openraft::coupling::quorum::lemma_members_refl(self.entries@); }
        crate::ports::openraft::shims::verus_glue::debug_assert!(self.entries[index].progress() <= &prev_progress);

        // Learners are never reordered.
        let new_index =
            if index < self.voter_count && self.entries[index].progress() < &prev_progress {
                self.move_down(index)
            } else {
                index
            };

        self.debug_assert_progress_valid();
        new_index
    }

    /// [O2, T3] The update counter of `update_entry_with`.
    pub fn count_update(&mut self)
        ensures
            self.entries == old(self).entries,
            self.voter_count == old(self).voter_count,
            self.quorum_accepted == old(self).quorum_accepted,
            self.quorum_set == old(self).quorum_set,
    {
        self.stat.update_count = self.stat.update_count.wrapping_add(1);
    }

    #[verifier::loop_isolation(false)]
    pub fn update_at(&mut self, index: usize, prev_progress: Entry::Progress) -> (r: &Entry::Progress)
        requires
            index < old(self).entries.len(),
            // [O3] the entry's progress did not go backwards from `prev_progress`
            <Entry::Progress as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec(),
            <Entry::Progress as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&old(self).entries[index as int].progress_spec(), &prev_progress) matches Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal),
        ensures self.entries.len() == old(self).entries.len(), self.voter_count == old(self).voter_count,
            // [O4-Q] the invariant, given it held with the updated entry read at its previous progress
            (old(self).inv_with(index as int, prev_progress) && crate::ports::openraft::shims::verus_glue::total_order::<Entry::Progress>() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Id>() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Progress>() && crate::ports::openraft::shims::verus_glue::eq_is_structural::<Entry::Progress>()) ==> self.inv(),
            *r == self.quorum_accepted, self.quorum_set == old(self).quorum_set,
            old(self).wf() ==> forall|q: Entry::Progress| #[trigger] self.at_least(q) == old(self).at_least(q),   // it only reorders
            crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Progress>() ==> (self.quorum_accepted == old(self).quorum_accepted || self.qa_of_voter()),   // [O4-3] a new accepted value is a voter's
            old(self).wf() ==> crate::ports::openraft::coupling::quorum::members_of(self.entries@.take(self.voter_count as int), old(self).entries@.take(old(self).voter_count as int)),   // [O4-3] the voters are the old ones, reordered
            forall|t: int| old(self).voter_count <= t < self.entries.len() ==> #[trigger] self.entries@[t] == old(self).entries@[t],   // [O8-3d] the learners stay in place
            crate::ports::openraft::coupling::quorum::members_of(self.entries@, old(self).entries@),   // [O8-3d] every entry is one of the old ones
            old(self).wf() ==> crate::ports::openraft::coupling::quorum::ids_upto(self.entries@, self.voter_count as int) == crate::ports::openraft::coupling::quorum::ids_upto(old(self).entries@, old(self).voter_count as int),   // [contract audit, B row 51] the voters' ids stay
            crate::ports::openraft::coupling::quorum::ids_kept(old(self).entries@, self.entries@),   // [contract audit, S row 22] every id stays
    {
        let ghost pre = *self;   // [O4-Q]
        let ghost cond = pre.inv_with(index as int, prev_progress) && crate::ports::openraft::shims::verus_glue::total_order::<Entry::Progress>() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Id>() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Progress>() && crate::ports::openraft::shims::verus_glue::eq_is_structural::<Entry::Progress>();
        crate::ports::openraft::shims::verus_glue::debug_assert!(self.entries[index].progress() >= &prev_progress,);

        // No change, return early
        if &prev_progress == self.entries[index].progress() {
            self.debug_assert_progress_valid();
            proof { if cond { crate::ports::openraft::coupling::quorum::lemma_inv_same(pre, index as int); } crate::ports::openraft::coupling::quorum::lemma_members_refl(pre.entries@.take(pre.voter_count as int)); crate::ports::openraft::coupling::quorum::lemma_members_refl(pre.entries@); crate::ports::openraft::coupling::quorum::lemma_members_ids_kept(pre.entries@, pre.entries@); }   // [O4-Q]
            return &self.quorum_accepted;
        }

        // Learner does not grant a value.
        // And it won't be moved up to adjust the order.
        if index >= self.voter_count {
            self.debug_assert_progress_valid();
            proof { if cond { crate::ports::openraft::coupling::quorum::lemma_raise_in_place(pre, index as int, prev_progress); } crate::ports::openraft::coupling::quorum::lemma_members_refl(pre.entries@.take(pre.voter_count as int)); crate::ports::openraft::coupling::quorum::lemma_members_refl(pre.entries@); crate::ports::openraft::coupling::quorum::lemma_members_ids_kept(pre.entries@, pre.entries@); }   // [O4-Q]
            return &self.quorum_accepted;
        }

        let prev_le_qa = prev_progress <= self.quorum_accepted;
        let new_gt_qa = self.entries[index].progress() > &self.quorum_accepted;

        // Sort and find the greatest value accepted by a quorum set.

        let ghost mut mid = *self;   // [O4-Q] the state after the move, and where the entry went
        let ghost mut r_g: int = index as int;
        if new_gt_qa {
            let new_index = self.move_up(index);
            proof { if cond { crate::ports::openraft::coupling::quorum::lemma_move_up_inv(pre, *self, index as int, prev_progress, new_index as int); } }   // [O4-Q]
            proof { mid = *self; r_g = new_index as int; }   // [O4-Q]

            if prev_le_qa {
                // From high to low, find the max value that has constituted a quorum.
                // [O2, T3] the bound `min(voter_count, entries.len())` equals `voter_count` (the voters are
                // a prefix of the entries, kept by construction); it lets the index be proved locally
                let voter_end = if self.voter_count < self.entries.len() { self.voter_count } else { self.entries.len() };
                for i in new_index..voter_end
                    invariant
                        self.entries.len() == old(self).entries.len(),
                        self.voter_count == old(self).voter_count,
                        cond ==> self.inv(), self.quorum_set == old(self).quorum_set, voter_end <= self.voter_count,   // [O4-Q]
                        self.quorum_accepted == old(self).quorum_accepted,   // [O4-3]
                        self.entries@ == mid.entries@,
                {
                    let prog = self.entries[i].progress();

                    // No need to recalculate an already quorum-accepted value.
                    if prog <= &self.quorum_accepted {
                        break;
                    }

                    // Ids of the target that has value GE `entries[i]`
                    let mut it: Vec<Entry::Id> = Vec::new();
                    for j in 0..i + 1
                        invariant cond ==> it@.len() == j && forall|t: int| 0 <= t < j ==> #[trigger] it@[t] == self.entries[t].id_spec(),   // [O4-Q]
                    {
                        it.push(self.entries[j].id().clone());
                    }

                    let ghost b0 = *self;   // [O4-Q]
                    self.stat.is_quorum_count = self.stat.is_quorum_count.wrapping_add(1);

                    let ghost before = *self;   // [O4-Q]
                    proof { if cond { crate::ports::openraft::coupling::quorum::lemma_inv_frame(b0, before, -1, b0.quorum_accepted); } }   // [O4-Q]
                    if self.quorum_set.is_quorum(it.iter()) {
                        self.quorum_accepted = prog.clone();
                        proof { if crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Progress>() { assert(self.entries@[i as int].progress_spec() == self.quorum_accepted); } }   // [O4-3]
                        proof { if cond { crate::ports::openraft::coupling::quorum::lemma_prefix_ids_of(before, it@, i as int); crate::ports::openraft::coupling::quorum::lemma_scan_quorum(before, *self, i as int); } }   // [O4-Q]
                        break;
                    }
                }
            }
        }

        proof { if cond && !new_gt_qa { crate::ports::openraft::coupling::quorum::lemma_raise_in_place(pre, index as int, prev_progress); } if new_gt_qa { if pre.wf() { crate::ports::openraft::coupling::quorum::lemma_rotate_at_least(pre, mid, r_g, index as int); } crate::ports::openraft::coupling::quorum::lemma_at_least_frame(*self, mid); } else { crate::ports::openraft::coupling::quorum::lemma_at_least_frame(*self, pre); } }   // [O4-Q]
        proof { if new_gt_qa && pre.wf() { crate::ports::openraft::coupling::quorum::lemma_rotated_members(pre.entries@, r_g, index as int, pre.voter_count as int); } else { crate::ports::openraft::coupling::quorum::lemma_members_refl(pre.entries@.take(pre.voter_count as int)); } }   // [O4-3]
        proof { if new_gt_qa { crate::ports::openraft::coupling::quorum::lemma_rotated_members_all(pre.entries@, r_g, index as int); } else { crate::ports::openraft::coupling::quorum::lemma_members_refl(pre.entries@); } }   // [O8-3d] every entry (a learner's too) is one of the old ones
        proof { if new_gt_qa && pre.wf() { crate::ports::openraft::coupling::quorum::lemma_rotated_ids(pre.entries@, r_g, index as int, pre.voter_count as int); } }   // [contract audit, B row 51] a rotation within the voters
        proof { if new_gt_qa { crate::ports::openraft::coupling::quorum::lemma_rotated_members_all_back(pre.entries@, r_g, index as int); } else { crate::ports::openraft::coupling::quorum::lemma_members_refl(pre.entries@); } crate::ports::openraft::coupling::quorum::lemma_members_ids_kept(pre.entries@, self.entries@); }   // [contract audit, S row 22] every entry stays
        self.debug_assert_progress_valid();
        &self.quorum_accepted
    }

    /// Set one node's progress and recalculate the quorum-accepted value.
    ///
    /// The new value must be greater than or equal to the current progress. Use
    /// [`Self::reset_entry_with()`] for an explicit backward move.
    ///
    /// It returns `None` if the `id` is not found.
    /// Otherwise, it returns the current quorum-accepted value.
    pub fn update_progress(
        &mut self,
        id: &Entry::Id,
        value: Entry::Progress,
    ) -> (r: Option<&Entry::Progress>)
        requires
            // [O3] the new value does not go backwards for the entry of `id`; the progress type's order is
            // specified and its clone is the identity (the previous value is cloned for the reorder)
            crate::ports::openraft::shims::verus_glue::eq_is_structural::<Entry::Id>(),
            <Entry::Progress as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec(),
            crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Progress>(),
            forall|i: int| 0 <= i < self.entries.len() && #[trigger] self.entries[i].id_spec() == *id
                ==> <Entry::Progress as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&value, &self.entries[i].progress_spec()) matches Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal),
        ensures
            r is None ==> forall|i: int| 0 <= i < old(self).entries.len() ==> #[trigger] old(self).entries[i].id_spec() != *id,
            self.voter_count == old(self).voter_count, self.entries.len() == old(self).entries.len(),
            // [O4-Q] the value returned is the quorum-accepted one; the voters at least any value gain at most `id`;
            // the invariant is kept
            r is Some ==> *r.unwrap() == self.quorum_accepted,
            self.quorum_set == old(self).quorum_set,
            old(self).wf() ==> forall|q: Entry::Progress| (#[trigger] self.at_least(q)).subset_of(old(self).at_least(q).insert(*id)),
            (old(self).inv() && crate::ports::openraft::shims::verus_glue::total_order::<Entry::Progress>() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Id>() && crate::ports::openraft::shims::verus_glue::eq_is_structural::<Entry::Progress>()) ==> self.inv(),
    {
        // [O2, T3] `update_progress_with(id, |x| *x = value)` written out
        let ghost p_old = *self;   // [O4-Q]
        self.count_update();
        let ghost p0 = *self;   // [O4-Q]
        proof { crate::ports::openraft::coupling::quorum::lemma_at_least_frame(p0, p_old); if p_old.inv() { crate::ports::openraft::coupling::quorum::lemma_inv_frame(p_old, p0, -1, p_old.quorum_accepted); } }
        let index = self.index(id)?;
        let prev_progress = self.entries[index].progress().clone();
        self.entries[index].set_progress(value);
        proof { if p0.wf() { crate::ports::openraft::coupling::quorum::lemma_set_progress(p0, *self, index as int); } }   // [O4-Q]
        crate::ports::openraft::shims::verus_glue::debug_assert!(self.entries[index].id() == id);
        Some(self.update_at(index, prev_progress))
    }

    /// Increase one node's progress if `value` is greater than its current value.
    ///
    /// It returns `None` if the `id` is not found.
    /// Otherwise, it returns the current quorum-accepted value.
    pub fn increase_to(
        &mut self,
        id: &Entry::Id,
        value: Entry::Progress,
    ) -> (r: Option<&Entry::Progress>)
        requires
            // [O3] the progress type's order is specified and reflexive, its clone the identity
            crate::ports::openraft::shims::verus_glue::eq_is_structural::<Entry::Id>(),
            <Entry::Progress as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec(),
            crate::ports::openraft::shims::verus_glue::order_reflexive::<Entry::Progress>(),
            crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Progress>(),
        ensures
            r is None ==> forall|i: int| 0 <= i < old(self).entries.len() ==> #[trigger] old(self).entries[i].id_spec() != *id,
            self.voter_count == old(self).voter_count, self.entries.len() == old(self).entries.len(), self.quorum_set == old(self).quorum_set,
            // [O4-7] a voter at least `q` after the increase was one before, or is `id`, at least `q` at `value`
            old(self).wf() ==> forall|q: Entry::Progress, x: Entry::Id| #[trigger] self.at_least(q).contains(x) ==>
                old(self).at_least(q).contains(x) || (x == *id && crate::ports::openraft::coupling::quorum::p_ge(value, q)),
            // [O8-3d] every entry after (a learner's too) is one of the old ones, or `id`'s at `value`
            forall|t: int| 0 <= t < self.entries.len() ==> old(self).entries@.contains(#[trigger] self.entries@[t]) || (self.entries@[t].id_spec() == *id && self.entries@[t].progress_spec() == value),
            (old(self).inv() && crate::ports::openraft::shims::verus_glue::total_order::<Entry::Progress>() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Id>() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Progress>() && crate::ports::openraft::shims::verus_glue::eq_is_structural::<Entry::Progress>()) ==> self.inv(),   // [O4-7] the quorum invariant kept (the read clock)
            old(self).wf() ==> crate::ports::openraft::coupling::quorum::ids_upto(self.entries@, self.voter_count as int) == crate::ports::openraft::coupling::quorum::ids_upto(old(self).entries@, old(self).voter_count as int),   // [contract audit, B row 51] the voters' ids stay
            crate::ports::openraft::coupling::quorum::ids_kept(old(self).entries@, self.entries@),   // [contract audit, S row 22] every id stays
    {
        // [O2, T3] `update_progress_with(id, |x| if value > *x { *x = value })` written out
        self.count_update();
        let ghost s0 = *self;   // [O4-7]
        proof { crate::ports::openraft::coupling::quorum::lemma_at_least_frame(*old(self), s0); if old(self).inv() { crate::ports::openraft::coupling::quorum::lemma_inv_frame(*old(self), s0, -1, old(self).quorum_accepted); } }   // [O4-7]
        proof { crate::ports::openraft::coupling::quorum::lemma_ids_kept_refl(s0.entries@); }   // [contract audit, S row 22] no id is lost if `id` is not found
        let index = self.index(id)?;
        let prev_progress = self.entries[index].progress().clone();
        if value > *self.entries[index].progress() {
            self.entries[index].set_progress(value);
        }
        let ghost s1 = *self;   // [O4-7]
        proof {   // [O4-7] only the entry at `index` may have moved, to `value`
            if old(self).wf() { crate::ports::openraft::coupling::quorum::lemma_set_progress(s0, s1, index as int); }
            if s1.entries@ == s0.entries@ { crate::ports::openraft::coupling::quorum::lemma_at_least_frame(s1, s0); } else if old(self).wf() { crate::ports::openraft::coupling::quorum::lemma_set_progress_at(s0, s1, index as int); }
        }
        crate::ports::openraft::shims::verus_glue::debug_assert!(self.entries[index].id() == id);
        proof {   // [contract audit, B row 51] setting the progress keeps every id
            if old(self).wf() {
                assert forall|k: int| 0 <= k < s1.voter_count implies #[trigger] s1.entries@[k].id_spec() == old(self).entries@[k].id_spec() by {
                    if k != index || s1.entries@ == s0.entries@ { assert(s1.entries@[k] == old(self).entries@[k]); }
                }
                crate::ports::openraft::coupling::quorum::lemma_ids_upto_pointwise(s1.entries@, old(self).entries@, s1.voter_count as int);
            }
        }
        proof {   // [O8-3d] every entry of `s1` is one of `s0`'s, or the one at `index`, at `value` (`update_at` then only reorders)
            assert forall|k: int| 0 <= k < s1.entries@.len() implies old(self).entries@.contains(#[trigger] s1.entries@[k]) || (s1.entries@[k].id_spec() == *id && s1.entries@[k].progress_spec() == value) by {
                if k != index || s1.entries@ == s0.entries@ { assert(s1.entries@[k] == old(self).entries@[k]); }
            }
        }
        proof {   // [contract audit, S row 22] setting the progress keeps every id in place (`update_at` then keeps them all)
            assert forall|k: int| #![trigger old(self).entries@[k]] 0 <= k < old(self).entries@.len() implies s1.entries@[k].id_spec() == old(self).entries@[k].id_spec() by {
                if k != index || s1.entries@ == s0.entries@ { assert(s1.entries@[k] == old(self).entries@[k]); }
            }
        }
        proof { crate::ports::openraft::coupling::quorum::lemma_ids_kept_pointwise(old(self).entries@, s1.entries@); }   // [contract audit, S row 22] `update_at` keeps `s1`'s ids, so the old ones
        Some(self.update_at(index, prev_progress))
    }

    /// Return the tracked entry for `id`.
    pub fn try_get(&self, id: &Entry::Id) -> Option<&Entry>
        requires crate::ports::openraft::shims::verus_glue::eq_is_structural::<Entry::Id>(),
    {
        let index = self.index(id)?;
        Some(&self.entries[index])
    }

    /// Return the greatest progress value accepted by the quorum set.
    ///
    /// If no value has been accepted by any quorum, it returns
    /// `Progress::default()`.
    ///
    /// In Raft, this is the replication progress reached by enough voters to be
    /// considered committed once the term-specific commit rule also allows it.
    pub fn quorum_accepted(&self) -> (r: &Entry::Progress)
        ensures *r == self.quorum_accepted,   // [O4-7]
    {
        &self.quorum_accepted
    }

    /// Return the quorum set that decides which entries constitute a quorum.
    pub fn quorum_set(&self) -> &QS {
        &self.quorum_set
    }

    /// Return the number of voter entries.
    ///
    /// [`Self::iter()`] yields these voters first, before the learners.
    pub fn voter_count(&self) -> (r: usize)
        ensures r == self.voter_count,
    {
        self.voter_count
    }

    /// Iterate over all entries, with voters first and learners after them.
    pub fn iter(&self) -> Iter<'_, Entry> {
        self.entries.as_slice().iter()
    }

    /// Map every entry and collect the mapped values.
    #[verifier::external]
    pub fn collect_mapped<F, T, C>(&self, f: F) -> C
    where
        F: Fn(&Entry) -> T,
        C: FromIterator<T>,
    {
        self.iter().map(f).collect()
    }

    /// Build a tracker for a new quorum set while preserving progress for shared IDs.
    ///
    /// Entries whose IDs still exist in the new voter or learner set keep their
    /// previous progress and application data. New IDs are initialized through
    /// `default_entry`. The quorum-accepted value is recomputed for the new
    /// quorum set, so it may be lower than before the upgrade.
    #[verifier::loop_isolation(false)]
    pub fn upgrade_quorum_set(
        self,
        quorum_set: QS,
        learner_ids: Vec<Entry::Id>,
        default_entry: impl Fn(Entry::Id) -> Entry,   // [O4-Q, T3] `FnMut` narrowed to `Fn`
    ) -> (r: Self)
        requires forall|id: Entry::Id| default_entry.requires((id,)),
        ensures r.wf(),
            (crate::ports::openraft::shims::verus_glue::total_order::<Entry::Progress>() && crate::ports::openraft::shims::verus_glue::cmp_agrees::<Entry::Progress>() && crate::ports::openraft::coupling::quorum::default_bottom::<Entry::Progress>() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Id>() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Progress>()) ==> r.inv(),   // [O4-3] as `new_from`'s
            (crate::ports::openraft::shims::verus_glue::total_order::<Entry::Progress>() && crate::ports::openraft::shims::verus_glue::cmp_agrees::<Entry::Progress>() && crate::ports::openraft::coupling::quorum::default_bottom::<Entry::Progress>() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Id>() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Progress>()) ==> ((forall|p: Entry::Progress| #[trigger] crate::ports::openraft::coupling::quorum::p_ge(p, r.quorum_accepted)) || r.qa_of_voter()),   // [O8-3d] the accepted value: the bottom, or a voter's progress
            vstd::laws_cmp::obeys_cmp::<Entry::Id>() ==> crate::ports::openraft::coupling::quorum::kept_or_fresh(default_entry, self.entries@, r.entries@),   // [O8-3d] the entries that stay keep their progress; the new ones start fresh
            r.quorum_set == quorum_set,   // [O8-3d]
            (QS::ids_cond() && vstd::laws_cmp::obeys_cmp::<Entry::Id>() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Id>() && crate::ports::openraft::coupling::quorum::keeps_id::<Entry, _>(default_entry)) ==> r.voters_ok(),   // [contract audit, B row 51] the new voter prefix is the new quorum set's voters
            (QS::ids_cond() && vstd::laws_cmp::obeys_cmp::<Entry::Id>() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Id>() && crate::ports::openraft::coupling::quorum::keeps_id::<Entry, _>(default_entry)) ==> crate::ports::openraft::coupling::quorum::ids_from(r.entries@, quorum_set.ids_spec(), learner_ids@),   // [contract audit, B row 13] every entry is a new voter's or a given learner's
    {
        let ghost es0 = self.entries@;   // [O8-3d]
        let mut old_map = BTreeMap::<Entry::Id, Entry>::new();   // [O8-3d, T3] renamed from `old` (Verus's pre-state function)
        proof { broadcast use vstd::std_specs::btree::group_btree_axioms; }   // [O8-3d]
        for entry in it: self.entries.into_iter()
            invariant   // [O8-3d] every value of the map is one of the entries
                forall|k: int| 0 <= k < it.history@.len() ==> #[trigger] it.history@[k] == es0[k],
                vstd::laws_cmp::obeys_cmp::<Entry::Id>() ==> forall|k: Entry::Id| #[trigger] old_map@.dom().contains(k) ==> es0.contains(old_map@[k]),
                (vstd::laws_cmp::obeys_cmp::<Entry::Id>() && crate::ports::openraft::shims::verus_glue::clone_is_identity::<Entry::Id>()) ==> crate::ports::openraft::coupling::quorum::keyed(old_map@),   // [contract audit, B row 51]
        {
            old_map.insert(entry.id().clone(), entry);
        }

        let ghost m0 = old_map@;   // [O8-3d]
        let mut new_prog = Self::new_from(quorum_set, learner_ids, &mut old_map, default_entry);
        proof { if vstd::laws_cmp::obeys_cmp::<Entry::Id>() {   // [O8-3d] a kept value of the map is one of the entries
            assert forall|t: int| #![trigger new_prog.entries@[t]] 0 <= t < new_prog.entries@.len() implies es0.contains(new_prog.entries@[t]) || crate::ports::openraft::coupling::quorum::is_fresh(default_entry, new_prog.entries@[t]) by {
                if crate::ports::openraft::coupling::quorum::kept_in(m0, new_prog.entries@[t]) { let k = choose|k: Entry::Id| #[trigger] m0.dom().contains(k) && m0[k] == new_prog.entries@[t]; assert(es0.contains(m0[k])); }
            }
        } }
        let ghost r0 = new_prog;   // [O4-3]

        new_prog.stat = self.stat;
        proof { if r0.inv() { crate::ports::openraft::coupling::quorum::lemma_inv_frame(r0, new_prog, -1, r0.quorum_accepted); } }   // [O4-3] the statistics are not in the invariant
        new_prog
    }

    /// Return whether the given ID is a voter.
    ///
    /// A voter is a node in the quorum set that can grant a value.
    /// A learner's progress is also tracked, but it will never grant a value.
    ///
    /// If the given id is not in this [`VecProgress`], it returns `None`.
    pub fn is_voter(&self, id: &Entry::Id) -> Option<bool>
        requires crate::ports::openraft::shims::verus_glue::eq_is_structural::<Entry::Id>(),
    {
        let index = self.index(id)?;
        Some(index < self.voter_count)
    }
}

impl<Entry, QS> IntoIterator for VecProgress<Entry, QS>
where
    Entry: VecProgressEntry,
    QS: QuorumSet<Id = Entry::Id>,
{
    type Item = Entry;
    type IntoIter = std::vec::IntoIter<Entry>;

    fn into_iter(self) -> Self::IntoIter {
        self.entries.into_iter()
    }
}

#[verifier::external]
impl<Entry, QS> Validate for VecProgress<Entry, QS>
where
    Entry: VecProgressEntry,
    Entry::Id: Ord + Clone + Debug,
    Entry::Progress: Debug,
    QS: QuorumSet<Id = Entry::Id>,
{
    /// Validates the voter-order invariant maintained after progress updates.
    fn validate(&self) -> Result<(), Box<dyn Error>> {
        self.validate_voter_order()
    }
}

impl<Entry, QS> VecProgress<Entry, QS>
where
    Entry: VecProgressEntry,
    Entry::Id: Ord + Clone + Debug,
    Entry::Progress: Debug,
    QS: QuorumSet<Id = Entry::Id>,
{
    /// Validates that voter entries whose progress is greater than
    /// `quorum_accepted` form a descending prefix, reporting the first
    /// out-of-order entry with the current voter and learner progress state.
    #[verifier::external_body]
    #[verifier::external]
    fn validate_voter_order(&self) -> Result<(), Box<dyn Error>> {
        let voters = &self.entries[..self.voter_count];
        let progress_state = || {
            let voter_progress = voters
                .iter()
                .map(|entry| (entry.id().clone(), entry.progress().clone()))
                .collect::<Vec<_>>();
            let learner_progress = self.entries[self.voter_count..]
                .iter()
                .map(|entry| (entry.id().clone(), entry.progress().clone()))
                .collect::<Vec<_>>();

            (voter_progress, learner_progress)
        };

        let suffix_start = voters
            .iter()
            .position(|entry| entry.progress() <= &self.quorum_accepted)
            .unwrap_or(voters.len());

        for (previous_index, pair) in voters[..suffix_start].windows(2).enumerate() {
            let previous = &pair[0];
            let item = &pair[1];
            if previous.progress() < item.progress() {
                let (voter_progress, learner_progress) = progress_state();
                return Err(format!(
                    "voter progress above quorum_accepted is not descending: quorum_accepted={:?}, previous_entry={:?}, out_of_order_entry={:?}, voter_progress={voter_progress:?}, learner_progress={learner_progress:?}",
                    self.quorum_accepted,
                    (previous_index, previous.id(), previous.progress()),
                    (previous_index + 1, item.id(), item.progress())
                )
                .into());
            }
        }

        for (suffix_offset, item) in voters[suffix_start..].iter().enumerate() {
            if item.progress() <= &self.quorum_accepted {
                continue;
            }

            let index = suffix_start + suffix_offset;
            let (voter_progress, learner_progress) = progress_state();
            return Err(format!(
                "voter progress above quorum_accepted appears after the unsorted suffix: quorum_accepted={:?}, out_of_order_entry={:?}, voter_progress={voter_progress:?}, learner_progress={learner_progress:?}",
                self.quorum_accepted,
                (index, item.id(), item.progress())
            )
            .into());
        }

        Ok(())
    }
}

#[cfg(test)]
mod vec_progress_test;

} // verus!
