// [port, seeded] quinn-proto `src/range_set/btree_range_set.rs` at the pin (third_party/quinn.lock), by scripts/port_seed_quinn.py.
#[cfg(test)]
use std::cmp::Ordering;
use std::{
    cmp,
    collections::{BTreeMap, btree_map},
    ops::{
        Bound::{Excluded, Included},
        Range,
    },
};

use vstd::prelude::*;

verus! {

broadcast use {vstd::std_specs::btree::group_btree_axioms, crate::ports::hash_wf::group_hash_wf};

// ---- [port, Q2] the specification of a range set (own)

/// The ranges `start..end` a map holds, in normal form: none empty, and between two of them a gap (`insert` and
/// `replace` merge overlapping and adjacent ranges, which is what `Replace::next` relies on).
pub open spec fn rs_wf(m: Map<u64, u64>) -> bool {
    &&& forall|k: u64| #[trigger] m.contains_key(k) ==> k < m[k]
    &&& forall|k1: u64, k2: u64| #[trigger] m.contains_key(k1) && #[trigger] m.contains_key(k2) && k1 < k2 ==> m[k1] < k2
}

/// `x` is in one of the ranges.
pub open spec fn rs_has(m: Map<u64, u64>, x: u64) -> bool {
    exists|k: u64| #[trigger] m.contains_key(k) && k <= x && x < m[k]
}

/// The values the ranges hold, as a (finite) set of integers, for counting.
pub open spec fn rs_set(m: Map<u64, u64>) -> Set<int> {
    vstd::set_lib::set_int_range(0, u64::MAX as int + 1).filter(
        |y: int| exists|k: u64| #[trigger] m.contains_key(k) && k <= y && y < m[k])
}

/// `y` is in one of the ranges or in `s..e`.
pub open spec fn rs_cov(m: Map<u64, u64>, s: u64, e: u64, y: u64) -> bool {
    rs_has(m, y) || (s <= y && y < e)
}

/// A set of u64 values optimized for long runs and random insert/delete/contains
#[derive(Debug, Default, Clone)]
pub(crate) struct RangeSet(BTreeMap<u64, u64>);

impl RangeSet {
    pub(crate) closed spec fn view(&self) -> Map<u64, u64> {
        self.0@
    }

    pub(crate) open spec fn wf(&self) -> bool {
        rs_wf(self@) && self.tree_wf()
    }

    /// [Verus 0.2026.12] the tree itself is well formed (vstd's `btree_map_wf`): `new` gives it and the operations
    /// keep it, and vstd's operation specs speak only of well-formed trees.
    pub(crate) closed spec fn tree_wf(&self) -> bool {
        vstd::std_specs::btree::btree_map_wf(&self.0)
    }

    pub(crate) open spec fn has(&self, x: u64) -> bool {
        rs_has(self@, x)
    }

    // [port, QT4] `Default::default()` (the derived `Default`, an empty `BTreeMap`): trusted for this specification
    #[verifier::external_body]
    pub(crate) fn new() -> (r: Self)
        ensures r@ == Map::<u64, u64>::empty(), r.wf(),
    {
        Default::default()
    }

    #[cfg(test)]
    pub(super) fn contains(&self, x: u64) -> bool {
        self.pred(x).is_some_and(|(_, end)| end > x)
    }

    #[cfg(test)]
    pub(super) fn insert_one(&mut self, x: u64) -> bool {
        if let Some((start, end)) = self.pred(x) {
            match end.cmp(&x) {
                // Wholly contained
                Ordering::Greater => {
                    return false;
                }
                Ordering::Equal => {
                    // Extend existing
                    self.0.remove(&start);
                    let mut new_end = x + 1;
                    // [port, T3, let chain] `if let p = e && c { .. }` -> `if let p = e { if c { .. } }` (no else)
                    if let Some((next_start, next_end)) = self.succ(x) {
                        if next_start == new_end {
                            self.0.remove(&next_start);
                            new_end = next_end;
                        }
                    }
                    self.0.insert(start, new_end);
                    return true;
                }
                _ => {}
            }
        }
        let mut new_end = x + 1;
        // [port, T3, let chain] as above
        if let Some((next_start, next_end)) = self.succ(x) {
            if next_start == new_end {
                self.0.remove(&next_start);
                new_end = next_end;
            }
        }
        self.0.insert(x, new_end);
        true
    }

    pub(crate) fn insert(&mut self, mut x: Range<u64>) -> (r: bool)
        requires old(self).wf(),
        ensures
            self.wf(),
            forall|y: u64| #[trigger] self.has(y) == (old(self).has(y) || (x.start <= y && y < x.end)),
            !r ==> self@ == old(self)@,
    {
        let ghost x0 = x;
        let ghost m0 = self@;
        // [port, T3] `x.is_empty()` -> std's definition, `!(x.start < x.end)` (Verus has no specification of
        // `Range::is_empty` and one cannot be given: its trait bound does not match)
        if !(x.start < x.end) {
            return false;
        }
        if let Some((start, end)) = self.pred(x.start) {
            if end >= x.end {
                // Wholly contained
                proof {
                    assert(self@ == old(self)@);
                    assert(x == x0 && start <= x.start && end == self@[start] && self@.contains_key(start));
                    assert forall|y: u64| #[trigger] self.has(y) == (old(self).has(y) || (x0.start <= y && y < x0.end)) by {
                        if x0.start <= y && y < x0.end {
                    assert(self@.contains_key(start) && start <= y && y < self@[start]);
                    assert(rs_has(self@, y));
                }
                    }
                }
                return false;
            } else if end >= x.start {
                // Extend overlapping predecessor
                let ghost mp = self@;
                self.0.remove(&start);
                proof { lemma_wf_remove(mp, start); }
                x.start = start;
                proof {
                    assert forall|y: u64| #[trigger] rs_cov(self@, x.start, x.end, y) == rs_cov(m0, x0.start, x0.end, y) by {
                        lemma_has_remove(mp, start, y);
                    }
                }
            }
        }
        proof {
            // keys at or below `x.start` end before it
            assert forall|k: u64| #[trigger] self@.contains_key(k) && k <= x.start implies self@[k] < x.start by {
                if !(self@[k] < x.start) {
                    assert(m0.contains_key(k));
                }
            }
        }
        while let Some((next_start, next_end)) = self.succ(x.start)
            invariant
                self.wf(),
                x.start < x.end,
                forall|k: u64| #[trigger] self@.contains_key(k) && k <= x.start ==> self@[k] < x.start,
                forall|y: u64| #[trigger] rs_cov(self@, x.start, x.end, y) == rs_cov(m0, x0.start, x0.end, y),
            ensures
                self.wf(),
                x.start < x.end,
                forall|k: u64| #[trigger] self@.contains_key(k) && k <= x.start ==> self@[k] < x.start,
                forall|y: u64| #[trigger] rs_cov(self@, x.start, x.end, y) == rs_cov(m0, x0.start, x0.end, y),
                // past the loop, every key above `x.start` lies above `x.end`
                forall|k: u64| #[trigger] self@.contains_key(k) && k > x.start ==> k > x.end,
            decreases self@.dom().len(),
        {
            proof { self.lemma_finite(); }
            if next_start > x.end {
                break;
            }
            // Overlaps with successor
            let ghost mp = self@;
            let ghost xe = x.end;
            self.0.remove(&next_start);
            proof { lemma_wf_remove(mp, next_start); }
            x.end = cmp::max(next_end, x.end);
            proof {
                assert forall|y: u64| #[trigger] rs_cov(self@, x.start, x.end, y) == rs_cov(m0, x0.start, x0.end, y) by {
                    lemma_has_remove(mp, next_start, y);
                    assert(rs_cov(mp, x.start, xe, y) == rs_cov(m0, x0.start, x0.end, y));
                }
            }
        }
        let ghost mb = self@;
        proof {
            assert(forall|y: u64| #[trigger] rs_cov(mb, x.start, x.end, y) == rs_cov(m0, x0.start, x0.end, y));
            assert(forall|k: u64| #[trigger] mb.contains_key(k) && k > x.start ==> k > x.end);
        }
        self.0.insert(x.start, x.end);
        proof {
            lemma_wf_insert(mb, x.start, x.end);
            assert(m0 == old(self)@);
            assert forall|y: u64| #[trigger] self.has(y) == (old(self).has(y) || (x0.start <= y && y < x0.end)) by {
                lemma_has_insert(mb, x.start, x.end, y);
                assert(rs_cov(mb, x.start, x.end, y) == rs_cov(m0, x0.start, x0.end, y));
            }
        }
        true
    }

    /// Find closest range to `x` that begins at or before it
    // [port, QT4] the body is one std call chain Verus does not model (`range` with bounds, `next_back`, a closure):
    // kept verbatim and trusted for this specification
    #[verifier::external_body]
    fn pred(&self, x: u64) -> (r: Option<(u64, u64)>)
        ensures
            match r {
                Some((k, v)) => self@.contains_key(k) && k <= x && v == self@[k]
                    && forall|j: u64| #[trigger] self@.contains_key(j) && j <= x ==> j <= k,
                None => forall|j: u64| #[trigger] self@.contains_key(j) ==> j > x,
            },
    {
        self.0
            .range((Included(0), Included(x)))
            .next_back()
            .map(|(&x, &y)| (x, y))
    }

    /// Find the closest range to `x` that begins after it
    // [port, QT4] as `pred`
    #[verifier::external_body]
    fn succ(&self, x: u64) -> (r: Option<(u64, u64)>)
        ensures
            match r {
                Some((k, v)) => self@.contains_key(k) && k > x && v == self@[k]
                    && forall|j: u64| #[trigger] self@.contains_key(j) && j > x ==> j >= k,
                None => forall|j: u64| #[trigger] self@.contains_key(j) ==> j <= x,
            },
    {
        self.0
            .range((Excluded(x), Included(u64::MAX)))
            .next()
            .map(|(&x, &y)| (x, y))
    }

    #[cfg(test)]
    pub(super) fn remove(&mut self, x: Range<u64>) -> bool {
        if x.is_empty() {
            return false;
        }

        let before = match self.pred(x.start) {
            Some((start, end)) if end > x.start => {
                self.0.remove(&start);
                if start < x.start {
                    self.0.insert(start, x.start);
                }
                if end > x.end {
                    self.0.insert(x.end, end);
                }
                // Short-circuit if we cannot possibly overlap with another range
                if end >= x.end {
                    return true;
                }
                true
            }
            Some(_) | None => false,
        };
        let mut after = false;
        while let Some((start, end)) = self.succ(x.start) {
            if start >= x.end {
                break;
            }
            after = true;
            self.0.remove(&start);
            if end > x.end {
                self.0.insert(x.end, end);
                break;
            }
        }
        before || after
    }

    /// Add a range to the set, returning the intersection of current ranges with the new one
    // [port, QT3] returns the iterator's state without the borrow of the set (`Replace` below); its `next` and `Drop`
    // are `replace_next` and `replace_finish`
    pub(crate) fn replace(&mut self, mut range: Range<u64>) -> (r: Replace)
        requires old(self).wf(), range.start <= range.end,
        ensures
            r.ok(self@), r.m0@ == old(self)@, r.r0@ == range, r.seen_ok(self@), r.seen@ == range.start,
            self.tree_wf(),
    {
        let ghost r0 = range;
        let ghost m0 = self@;
        // [port, T3] `if let Some((s, e)) = opt.filter(|&(_, end)| end >= range.start) { A } else { B }` -> a `match`
        // with the same guard (Verus has no specification of `Option::filter` with a closure)
        let pred = match self.pred(range.start) {
            Some((prev_start, prev_end)) if prev_end >= range.start => {
                self.0.remove(&prev_start);
                proof { lemma_wf_remove(m0, prev_start); lemma_seen_merged(m0, r0, prev_start); }
                let replaced_start = range.start;
                range.start = range.start.min(prev_start);
                let replaced_end = range.end.min(prev_end);
                range.end = range.end.max(prev_end);
                proof {
                    assert forall|y: u64| #[trigger] rs_cov(self@, range.start, range.end, y) == rs_cov(m0, r0.start, r0.end, y) by {
                        lemma_has_remove(m0, prev_start, y);
                    }
                }
                if replaced_start != replaced_end {
                    Some(replaced_start..replaced_end)
                } else {
                    None
                }
            }
            _ => {
                proof { lemma_seen_plain(m0, r0); }
                None
            }
        };
        proof {
            assert forall|k: u64| #[trigger] self@.contains_key(k) && k <= range.start implies self@[k] < range.start by {
                assert(m0.contains_key(k));
            }
        }
        Replace {
            range,
            pred,
            m0: Ghost(m0), // [port, QT3] ghost
            r0: Ghost(r0),
            seen: Ghost(r0.start),
        }
    }

    /// `Replace::next`: the next part of the intersection
    // [port, QT3] the body of `impl Iterator for Replace<'_>`'s `next`, with `self.set` as `self` and the iterator as
    // `it`
    pub(crate) fn replace_next(&mut self, it: &mut Replace) -> (r: Option<Range<u64>>)
        requires old(it).ok(old(self)@), old(it).seen_ok(old(self)@), old(self).tree_wf(),
        ensures
            it.ok(self@), it.m0 == old(it).m0, it.r0 == old(it).r0, it.seen_ok(self@),
            self.tree_wf(),
            // what was yielded: the values from the cursor to the part's start are not in the starting set, the
            // part's values are, and the cursor moves to its end; at the end, nothing from the cursor on is
            match r {
                Some(d) => {
                    &&& old(it).seen@ <= d.start && d.start < d.end && d.end <= it.r0@.end && it.seen@ == d.end
                    &&& forall|y: u64| old(it).seen@ <= y && y < d.start ==> !#[trigger] rs_has(it.m0@, y)
                    &&& forall|y: u64| d.start <= y && y < d.end ==> #[trigger] rs_has(it.m0@, y)
                },
                None => it.seen@ == old(it).seen@
                    && forall|y: u64| old(it).seen@ <= y && y < it.r0@.end ==> !#[trigger] rs_has(it.m0@, y),
            },
            it.range.start == old(it).range.start, it.range.end >= old(it).range.end,
            r is None ==> old(it).pred is None && forall|k: u64| #[trigger] self@.contains_key(k) && k > it.range.start ==> k > it.range.end,
            self@.dom().len() + (if it.pred is Some { 1int } else { 0int })
                < old(self)@.dom().len() + (if old(it).pred is Some { 1int } else { 0int }) || r is None,
    {
        if let Some(pred) = it.pred.take() {
            // If a range starting before the inserted range overlapped with it, return the
            // corresponding overlap first
            proof {
                assert(it.range == old(it).range && it.m0 == old(it).m0 && it.r0 == old(it).r0);
                assert(rs_wf(self@));
                assert(forall|k: u64| #[trigger] self@.contains_key(k) && k <= it.range.start ==> self@[k] < it.range.start);
                assert forall|y: u64| #[trigger] rs_cov(self@, it.range.start, it.range.end, y) == rs_cov(it.m0@, it.r0@.start, it.r0@.end, y) by {
                    assert(rs_cov(old(self)@, old(it).range.start, old(it).range.end, y)
                        == rs_cov(old(it).m0@, old(it).r0@.start, old(it).r0@.end, y));
                }
                assert(it.ok(self@));
            }
            it.seen = Ghost(pred.end); // [port, Q2] ghost: the cursor
            proof {
                assert forall|y: u64| #![trigger rs_has(it.m0@, y)] #![trigger rs_has(self@, y)]
                    it.seen@ <= y && y < it.r0@.end implies (rs_has(it.m0@, y) <==> rs_has(self@, y)) by {
                    assert(old(it).seen@ <= y && y < old(it).r0@.end);
                }
            }
            return Some(pred);
        }

        proof {
            assert(it.range == old(it).range && it.m0 == old(it).m0 && it.r0 == old(it).r0 && it.seen == old(it).seen);
            assert(it.ok(self@));
            assert(it.seen_ok(self@));
            lemma_seen_gap(*it, self@, it.r0@.end, true);
        }
        let (next_start, next_end) = self.succ(it.range.start)?;
        proof { lemma_seen_gap(*it, self@, next_start, false); }
        if next_start > it.range.end {
            // If the next successor range starts after the current range ends, there can be no more
            // overlaps. This is sound even when `self.range.end` is increased because `RangeSet` is
            // guaranteed not to contain pairs of ranges that could be simplified.
            return None;
        }
        // Remove the redundant range...
        let ghost mp = self@;
        let ghost re = it.range.end;
        let ghost it0 = *it;
        self.0.remove(&next_start);
        proof { lemma_wf_remove(mp, next_start); self.lemma_finite(); }
        // ...and handle the case where the redundant range ends later than the new range.
        let replaced_end = it.range.end.min(next_end);
        it.range.end = it.range.end.max(next_end);
        if next_start != replaced_end {
            it.seen = Ghost(replaced_end); // [port, Q2] ghost: the cursor
        }
        proof { lemma_seen_succ(it0, mp, next_start, *it, self@); }
        proof {
            assert forall|y: u64| #[trigger] rs_cov(self@, it.range.start, it.range.end, y) == rs_cov(it.m0@, it.r0@.start, it.r0@.end, y) by {
                lemma_has_remove(mp, next_start, y);
                assert(rs_cov(mp, it.range.start, re, y) == rs_cov(it.m0@, it.r0@.start, it.r0@.end, y));
            }
            if next_start == replaced_end {
                // adjacent: every later key lies past the removed range's end, which is now the range's end
                assert forall|k: u64| #[trigger] self@.contains_key(k) && k > it.range.start implies k > it.range.end by {
                    assert(mp.contains_key(k) && mp.contains_key(next_start));
                }
            }
        }
        proof {
            assert(rs_wf(self@));
            assert forall|k: u64| #[trigger] self@.contains_key(k) && k <= it.range.start implies self@[k] < it.range.start by {
                assert(mp.contains_key(k));
            }
            assert(it.ok(self@));
        }
        if next_start == replaced_end {
            // If the redundant range started exactly where the new range ended, there was no
            // overlap with it or any later range.
            None
        } else {
            Some(next_start..replaced_end)
        }
    }

    /// `Replace`'s `Drop`: drain the remaining overlaps and insert the aggregate range
    // [port, QT3] the body of `impl Drop for Replace<'_>`, with `self.set` as `self`; `self.range.is_empty()` is std's
    // definition (T3) and `for _ in &mut *self {}` the same drain as a `while let` (T3)
    pub(crate) fn replace_finish(&mut self, mut it: Replace)
        requires it.ok(old(self)@), it.seen_ok(old(self)@), old(self).tree_wf(),
        ensures
            self.wf(),
            forall|y: u64| #[trigger] self.has(y) == (rs_has(it.m0@, y) || (it.r0@.start <= y && y < it.r0@.end)),
    {
        let ghost it0 = it;
        if !(it.range.start < it.range.end) {
            proof {
                assert forall|y: u64| #[trigger] self.has(y) == (rs_has(it0.m0@, y) || (it0.r0@.start <= y && y < it0.r0@.end)) by {
                    assert(rs_cov(self@, it.range.start, it.range.end, y) == rs_cov(it0.m0@, it0.r0@.start, it0.r0@.end, y));
                }
            }
            return;
        }
        // Ensure we drain all remaining overlapping ranges
        proof { self.lemma_finite(); }
        while let Some(_) = self.replace_next(&mut it)
            invariant
                it.ok(self@), it.m0 == it0.m0, it.r0 == it0.r0, it.seen_ok(self@),
                it.range.start < it.range.end,
                self.tree_wf(),
            ensures
                it.ok(self@), it.m0 == it0.m0, it.r0 == it0.r0,
                it.range.start < it.range.end,
                self.tree_wf(),
                forall|k: u64| #[trigger] self@.contains_key(k) && k > it.range.start ==> k > it.range.end,
            decreases self@.dom().len() + (if it.pred is Some { 1int } else { 0int }),
        {
            proof { self.lemma_finite(); }
        }
        // Insert the final aggregate range
        let ghost mb = self@;
        self.0.insert(it.range.start, it.range.end);
        proof {
            lemma_wf_insert(mb, it.range.start, it.range.end);
            assert forall|y: u64| #[trigger] self.has(y) == (rs_has(it0.m0@, y) || (it0.r0@.start <= y && y < it0.r0@.end)) by {
                lemma_has_insert(mb, it.range.start, it.range.end, y);
                assert(rs_cov(mb, it.range.start, it.range.end, y) == rs_cov(it.m0@, it.r0@.start, it.r0@.end, y));
            }
        }
    }

    pub(crate) fn is_empty(&self) -> (r: bool)
        ensures r == (self@.dom().len() == 0),
    {
        self.0.is_empty()
    }

    // [port, QT4] `first_key_value` and a closure: trusted for this specification
    #[verifier::external_body]
    pub(crate) fn min(&self) -> (r: Option<u64>)
        ensures
            match r {
                Some(k) => self@.contains_key(k) && forall|j: u64| #[trigger] self@.contains_key(j) ==> k <= j,
                None => self@.dom().len() == 0,
            },
    {
        self.0.first_key_value().map(|(&start, _)| start)
    }

    #[cfg(test)]
    pub(super) fn max(&self) -> Option<u64> {
        self.0.last_key_value().map(|(_, &end)| end - 1)
    }

    #[cfg(test)]
    pub(super) fn len(&self) -> usize {
        self.0.len()
    }


    #[cfg(test)]
    pub(super) fn elts(&self) -> EltIter<'_> {
        EltIter {
            inner: self.0.iter(),
            next: 0,
            end: 0,
        }
    }

    // [port, QT4] `iter().next()` and a destructuring `let ... ?`: trusted for this specification
    #[verifier::external_body]
    pub(crate) fn peek_min(&self) -> (r: Option<Range<u64>>)
        ensures
            match r {
                Some(rg) => self@.contains_key(rg.start) && rg.end == self@[rg.start]
                    && forall|j: u64| #[trigger] self@.contains_key(j) ==> rg.start <= j,
                None => self@.dom().len() == 0,
            },
    {
        let (&start, &end) = self.0.iter().next()?;
        Some(start..end)
    }

    pub(crate) fn pop_min(&mut self) -> (r: Option<Range<u64>>)
        requires old(self).wf(),
        ensures
            self.wf(),
            match r {
                Some(rg) => old(self)@.contains_key(rg.start) && rg.end == old(self)@[rg.start]
                    && (forall|j: u64| #[trigger] old(self)@.contains_key(j) ==> rg.start <= j)
                    && self@ == old(self)@.remove(rg.start),
                None => self@ == old(self)@ && old(self)@.dom().len() == 0,
            },
    {
        let result = self.peek_min()?;
        let ghost m = self@;
        self.0.remove(&result.start);
        proof { lemma_wf_remove(m, result.start); }
        Some(result)
    }

    /// The map a `BTreeMap` holds is finite.
    pub(crate) proof fn lemma_finite(&self)
        ensures self@.dom().finite(),
    {
        crate::ports::quinn::shims::axiom_btree_finite(&self.0);
    }
}

/// Iterator returned by `RangeSet::replace`
// [port, QT3] `Replace<'a>` without its `set: &'a mut RangeSet` (the `for` loop's implicit `Drop`, which inserts the
// range, is invisible to Verus); the set is passed to `replace_next` and `replace_finish`
pub(crate) struct Replace {
    /// Portion of the intersection arising from a range beginning at or before the newly inserted
    /// range
    pub(crate) pred: Option<Range<u64>>, // [port, NT5] was private: the specifications below name it
    /// Union of the input range and all ranges that have been visited by the iterator so far
    pub(crate) range: Range<u64>, // [port, NT5]
    /// [port, QT3] ghost: the set and the range the `replace` started from
    pub(crate) m0: Ghost<Map<u64, u64>>,
    pub(crate) r0: Ghost<Range<u64>>,
    /// [port, Q2] ghost: the cursor, the end of the last part yielded (the range's start before the first)
    pub(crate) seen: Ghost<u64>,
}

impl Replace {
    /// [port, Q2] the iterator's state against the set `m`: `m` is in normal form, every key at or below
    /// `range.start` ends before it, and `m` with `range` is the starting set with the starting range
    pub(crate) open spec fn ok(&self, m: Map<u64, u64>) -> bool {
        &&& rs_wf(m)
        &&& forall|k: u64| #[trigger] m.contains_key(k) && k <= self.range.start ==> m[k] < self.range.start
        &&& forall|y: u64| #[trigger] rs_cov(m, self.range.start, self.range.end, y) == rs_cov(self.m0@, self.r0@.start, self.r0@.end, y)
    }

    /// [port, Q2] the cursor against the set `m`: from the cursor to the starting range's end, the starting set is
    /// `m` with the pending overlap; every key above `range.start` lies above the cursor (above the overlap's end
    /// while one is pending) and, once `range` reaches past the starting range, above `range.end`.
    pub(crate) open spec fn seen_ok(&self, m: Map<u64, u64>) -> bool {
        &&& self.range.start <= self.r0@.start <= self.seen@ <= self.r0@.end <= self.range.end
        &&& forall|y: u64| #![trigger rs_has(self.m0@, y)] #![trigger rs_has(m, y)]
            self.seen@ <= y && y < self.r0@.end ==> (rs_has(self.m0@, y) <==> (rs_has(m, y)
                || (self.pred matches Some(p) && p.start <= y && y < p.end)))
        &&& forall|k: u64| #[trigger] m.contains_key(k) && k > self.range.start ==> k > self.seen@
        &&& self.range.end > self.r0@.end ==> forall|k: u64| #[trigger] m.contains_key(k) && k > self.range.start
            ==> k > self.range.end
        &&& self.pred matches Some(p) ==> {
            &&& p.start == self.seen@ && p.start < p.end && p.end <= self.r0@.end
            &&& forall|y: u64| p.start <= y && y < p.end ==> #[trigger] rs_has(self.m0@, y)
            &&& forall|k: u64| #[trigger] m.contains_key(k) && k > self.range.start ==> k > p.end
        }
    }
}

// ---- [port, Q2] lemmas of the specification (own)

/// `replace` with no overlapping predecessor: the cursor at the range's start.
proof fn lemma_seen_plain(m0: Map<u64, u64>, r0: Range<u64>)
    requires r0.start <= r0.end,
    ensures (Replace { range: r0, pred: None, m0: Ghost(m0), r0: Ghost(r0), seen: Ghost(r0.start) }).seen_ok(m0),
{
}

/// `replace` merging its predecessor `ps..m0[ps]` (which reaches the range's start).
proof fn lemma_seen_merged(m0: Map<u64, u64>, r0: Range<u64>, ps: u64)
    requires
        rs_wf(m0), m0.contains_key(ps), ps <= r0.start, r0.start <= m0[ps], r0.start <= r0.end,
    ensures ({
        let pe = m0[ps];
        let re = if r0.end <= pe { r0.end } else { pe };
        (Replace {
            range: Range { start: ps, end: if r0.end >= pe { r0.end } else { pe } },
            pred: if r0.start != re { Some(Range { start: r0.start, end: re }) } else { None },
            m0: Ghost(m0), r0: Ghost(r0), seen: Ghost(r0.start),
        }).seen_ok(m0.remove(ps))
    }),
{
    let pe = m0[ps];
    let re = if r0.end <= pe { r0.end } else { pe };
    let it = Replace {
        range: Range { start: ps, end: if r0.end >= pe { r0.end } else { pe } },
        pred: if r0.start != re { Some(Range { start: r0.start, end: re }) } else { None },
        m0: Ghost(m0), r0: Ghost(r0), seen: Ghost(r0.start),
    };
    let m = m0.remove(ps);
    assert forall|y: u64| #![trigger rs_has(m0, y)] #![trigger rs_has(m, y)]
        it.seen@ <= y && y < r0.end implies (rs_has(m0, y) <==> (rs_has(m, y)
            || (it.pred matches Some(p) && p.start <= y && y < p.end))) by {
        lemma_has_remove(m0, ps, y);
    }
    assert forall|k: u64| #[trigger] m.contains_key(k) && k > it.range.start implies k > pe by {
        assert(m0.contains_key(k) && m0.contains_key(ps));
    }
    if it.pred is Some {
        assert forall|y: u64| r0.start <= y && y < re implies #[trigger] rs_has(m0, y) by {
            assert(m0.contains_key(ps) && ps <= y && y < m0[ps]);
        }
    }
}

/// From the cursor up to `b`, the starting set has nothing, when every key above `range.start` is at least `b`
/// (or, with `none`, when no key is above it).
proof fn lemma_seen_gap(it: Replace, m: Map<u64, u64>, b: u64, none: bool)
    requires it.ok(m), it.seen_ok(m), it.pred is None,
    ensures
        none ==> ((forall|j: u64| #[trigger] m.contains_key(j) ==> j <= it.range.start)
            ==> forall|y: u64| it.seen@ <= y && y < it.r0@.end ==> !#[trigger] rs_has(it.m0@, y)),
        !none ==> ((forall|j: u64| #[trigger] m.contains_key(j) && j > it.range.start ==> j >= b)
            ==> forall|y: u64| it.seen@ <= y && y < b && y < it.r0@.end ==> !#[trigger] rs_has(it.m0@, y)),
{
    assert forall|y: u64| it.seen@ <= y && y < it.r0@.end && rs_has(m, y) && !none
        && (forall|j: u64| #[trigger] m.contains_key(j) && j > it.range.start ==> j >= b) implies y >= b by {
        let k = choose|k: u64| #[trigger] m.contains_key(k) && k <= y && y < m[k];
    }
    assert forall|y: u64| it.seen@ <= y && y < it.r0@.end && rs_has(m, y) && none
        implies !(forall|j: u64| #[trigger] m.contains_key(j) ==> j <= it.range.start) by {
        let k = choose|k: u64| #[trigger] m.contains_key(k) && k <= y && y < m[k];
    }
}

/// `replace_next` past a successor `ns..mp[ns]` (the first key above `range.start`, at most `range.end`), removed
/// from `mp`: the cursor moves to the overlap's end, or stays when the successor only touches the range.
proof fn lemma_seen_succ(it0: Replace, mp: Map<u64, u64>, ns: u64, it1: Replace, m1: Map<u64, u64>)
    requires
        it0.ok(mp), it0.seen_ok(mp), it0.pred is None,
        mp.contains_key(ns), ns > it0.range.start, ns <= it0.range.end,
        forall|j: u64| #[trigger] mp.contains_key(j) && j > it0.range.start ==> j >= ns,
        m1 == mp.remove(ns),
        it1.pred is None, it1.m0 == it0.m0, it1.r0 == it0.r0, it1.range.start == it0.range.start,
        it1.range.end == (if it0.range.end >= mp[ns] { it0.range.end } else { mp[ns] }),
        ({ let re = if it0.range.end <= mp[ns] { it0.range.end } else { mp[ns] };
            it1.seen@ == if ns == re { it0.seen@ } else { re } }),
    ensures
        it1.seen_ok(m1),
        ({ let re = if it0.range.end <= mp[ns] { it0.range.end } else { mp[ns] };
            &&& ns != re ==> it0.seen@ <= ns && ns < re && re <= it0.r0@.end
                && forall|y: u64| ns <= y && y < re ==> #[trigger] rs_has(it0.m0@, y)
            &&& ns == re ==> forall|y: u64| it0.seen@ <= y && y < it0.r0@.end ==> !#[trigger] rs_has(it0.m0@, y)
        }),
{
    let ne = mp[ns];
    let re = if it0.range.end <= ne { it0.range.end } else { ne };
    lemma_seen_gap(it0, mp, ns, false);
    // every remaining key above `range.start` lies past the successor's end
    assert forall|k: u64| #[trigger] m1.contains_key(k) && k > it1.range.start implies k > ne by {
        assert(mp.contains_key(k) && mp.contains_key(ns));
    }
    assert forall|y: u64| #![trigger rs_has(it1.m0@, y)] #![trigger rs_has(m1, y)]
        it1.seen@ <= y && y < it1.r0@.end implies (rs_has(it1.m0@, y) <==> rs_has(m1, y)) by {
        lemma_has_remove(mp, ns, y);
        assert(it0.seen@ <= y);
    }
    if ns != re {
        assert forall|y: u64| ns <= y && y < re implies #[trigger] rs_has(it0.m0@, y) by {
            assert(mp.contains_key(ns) && ns <= y && y < mp[ns]);
            assert(rs_has(mp, y));
        }
    }
}

pub proof fn lemma_has_remove(m: Map<u64, u64>, k: u64, y: u64)
    requires m.contains_key(k),
    ensures rs_has(m.remove(k), y) || (k <= y && y < m[k]) <==> rs_has(m, y),
{
    if rs_has(m, y) {
        let j = choose|j: u64| #[trigger] m.contains_key(j) && j <= y && y < m[j];
        if j != k { assert(m.remove(k).contains_key(j)); }
    }
    if rs_has(m.remove(k), y) {
        let j = choose|j: u64| #[trigger] m.remove(k).contains_key(j) && j <= y && y < m.remove(k)[j];
        assert(m.contains_key(j));
    }
}

pub proof fn lemma_has_insert(m: Map<u64, u64>, s: u64, e: u64, y: u64)
    requires !m.contains_key(s),
    ensures rs_has(m.insert(s, e), y) == (rs_has(m, y) || (s <= y && y < e)),
{
    if rs_has(m, y) {
        let j = choose|j: u64| #[trigger] m.contains_key(j) && j <= y && y < m[j];
        assert(m.insert(s, e).contains_key(j));
    }
    if s <= y && y < e {
        assert(m.insert(s, e).contains_key(s));
    }
    if rs_has(m.insert(s, e), y) {
        let j = choose|j: u64| #[trigger] m.insert(s, e).contains_key(j) && j <= y && y < m.insert(s, e)[j];
        if j != s { assert(m.contains_key(j)); }
    }
}

pub proof fn lemma_wf_remove(m: Map<u64, u64>, k: u64)
    requires rs_wf(m),
    ensures rs_wf(m.remove(k)),
{
    assert forall|k1: u64, k2: u64| #[trigger] m.remove(k).contains_key(k1) && #[trigger] m.remove(k).contains_key(k2)
        && k1 < k2 implies m.remove(k)[k1] < k2 by {
        assert(m.contains_key(k1) && m.contains_key(k2));
    }
}

/// Inserting `s..e` keeps the normal form when it is not empty, no key at or below `s` reaches it, and no key above
/// `s` starts before `e` ends.
pub proof fn lemma_wf_insert(m: Map<u64, u64>, s: u64, e: u64)
    requires
        rs_wf(m), s < e,
        forall|k: u64| #[trigger] m.contains_key(k) && k <= s ==> m[k] < s,
        forall|k: u64| #[trigger] m.contains_key(k) && k > s ==> k > e,
    ensures rs_wf(m.insert(s, e)), !m.contains_key(s),
{
    let m2 = m.insert(s, e);
    assert forall|k1: u64, k2: u64| #[trigger] m2.contains_key(k1) && #[trigger] m2.contains_key(k2) && k1 < k2
        implies m2[k1] < k2 by {
        if k1 == s { assert(m.contains_key(k2)); } else if k2 == s { assert(m.contains_key(k1)); } else {
            assert(m.contains_key(k1) && m.contains_key(k2));
        }
    }
}

} // verus!

impl RangeSet {
    pub(crate) fn iter(&self) -> Iter<'_> {
        Iter(self.0.iter())
    }
}

pub(crate) struct Iter<'a>(btree_map::Iter<'a, u64, u64>);

impl Iterator for Iter<'_> {
    type Item = Range<u64>;
    fn next(&mut self) -> Option<Range<u64>> {
        let (&start, &end) = self.0.next()?;
        Some(start..end)
    }
}

impl DoubleEndedIterator for Iter<'_> {
    fn next_back(&mut self) -> Option<Range<u64>> {
        let (&start, &end) = self.0.next_back()?;
        Some(start..end)
    }
}

impl<'a> IntoIterator for &'a RangeSet {
    type Item = Range<u64>;
    type IntoIter = Iter<'a>;
    fn into_iter(self) -> Iter<'a> {
        self.iter()
    }
}

#[cfg(test)]
pub(crate) struct EltIter<'a> {
    inner: btree_map::Iter<'a, u64, u64>,
    next: u64,
    end: u64,
}

#[cfg(test)]
impl Iterator for EltIter<'_> {
    type Item = u64;
    fn next(&mut self) -> Option<u64> {
        if self.next == self.end {
            let (&start, &end) = self.inner.next()?;
            self.next = start;
            self.end = end;
        }
        let x = self.next;
        self.next += 1;
        Some(x)
    }
}

#[cfg(test)]
impl DoubleEndedIterator for EltIter<'_> {
    fn next_back(&mut self) -> Option<u64> {
        if self.next == self.end {
            let (&start, &end) = self.inner.next_back()?;
            self.next = start;
            self.end = end;
        }
        self.end -= 1;
        Some(self.end)
    }
}
