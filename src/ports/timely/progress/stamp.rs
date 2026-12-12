//! Port of timely-dataflow `timely/src/progress/stamp.rs` (pinned: third_party/timely.lock).
//! Seeded verbatim by scripts/port_seed_timely.py (import re-anchoring and
//! dropping external derive macros only); every further edit is logged in
//! docs/ghost-log/timely/port-audit.md. Measure against the original with
//! scripts/port_diff_timely.sh.

//! The stamp of a message: the multiset of timestamps affixed to it.
//!
//! Each message in timely dataflow carries a stamp: a multiset of timestamps,
//! such that the message may only result in downstream work at times greater
//! or equal to some element. Like postage, the stamp records the capabilities
//! under which the message travels. Multiplicities are significant, as the
//! message is accounted once per element in progress tracking; the order of
//! elements is not, and is maintained sorted so that equal stamps are
//! structurally equal. The common case is a singleton stamp,
//! corresponding to the classic "one capability per message" design, and is
//! represented inline without allocation. Stamps may contain multiple elements
//! (e.g. a batch of updates stamped with its lower antichain, as in differential
//! dataflow) or no elements at all (data that makes no progress claims, and which
//! may be delivered after the frontier has passed all times in its payload).
//!
//! `Stamp` maintains its elements sorted by `Ord`, so that equal stamps are
//! structurally equal and stamps can be used as grouping and sorting keys.
//! Stamps built by insertion are minimal (an antichain), but stamps that have
//! crossed a scope boundary may contain comparable or duplicate elements: the
//! stamp is the multiset of pointstamps at which the message is accounted, and
//! boundary maps must preserve counts element-wise (see [`Stamp::map_pointwise`]).

use crate::ports::timely::shims::serde::{Deserialize, Serialize};
use crate::ports::timely::shims::smallvec::SmallVec;

use crate::ports::timely::order::{PartialOrder, TotalOrder};
use vstd::prelude::*;
use vstd::std_specs::iter::IteratorSpec;

// [port, D2] Inside `verus!` (ledger: docs/ghost-log/timely/port-audit.md §4.3).
verus! {

/// A multiset of timestamps affixed to a message, stored sorted.
///
/// The elements are stored in increasing order under `Ord` so that `Eq`, `Ord`,
/// and `Hash` are structural. Stamps built by insertion are minimal antichains;
/// stamps mapped across scope boundaries may contain comparable or duplicate
/// elements, whose multiplicities are significant for progress accounting.
///
/// As with [`Antichain`](crate::ports::timely::progress::Antichain), the storage holds a single
/// element inline, so the overwhelmingly common zero- and one-element stamps
/// require no allocation.
// [port, D2, T4] `Clone` is written by hand below (Verus does not specify a derived Clone).
#[derive(Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Stamp<T> {
    elements: SmallVec<[T; 1]>,
}

impl<T> View for Stamp<T> {
    type V = Seq<T>;
    closed spec fn view(&self) -> Seq<T> {
        self.elements@
    }
}

impl<T: Clone> Clone for Stamp<T> {
    fn clone(&self) -> (r: Self)
        ensures r@.len() == self@.len(),
    {
        Stamp { elements: self.elements.clone() }
    }
}

impl<T> Stamp<T> {
    /// An empty stamp, making no progress claims.
    pub fn new() -> (r: Self)
        ensures r@.len() == 0,
    {
        Stamp { elements: SmallVec::new() }
    }

    /// A stamp containing a single element.
    pub fn from_elem(element: T) -> (r: Self)
        ensures r@ == seq![element],
    {
        Stamp { elements: SmallVec::from_buf([element]) }
    }

    /// The elements of the stamp, in increasing `Ord` order.
    // [port, D2, T3] `[..]` (a `RangeFull` index) has no vstd spec: the slice itself.
    #[inline]
    pub fn elements(&self) -> (r: &[T])
        ensures r@ == self@,
    {
        &self.elements
    }

    /// An iterator over the elements of the stamp.
    // [port, D2, T3] `'_` in a return type is not accepted by Verus: the lifetime is named.
    #[inline]
    // [D6] The iterator starts at the stamp's first element (what a `for` loop over it needs).
    pub fn iter<'a>(&'a self) -> (r: std::slice::Iter<'a, T>)
        ensures r.remaining() == self@.as_ref(), r.decrease() is Some,
    {
        self.elements.iter()
    }

    /// True iff the stamp contains no elements.
    #[inline]
    pub fn is_empty(&self) -> (r: bool)
        ensures r == (self@.len() == 0),
    {
        self.elements.is_empty()
    }

    /// The number of elements in the stamp.
    #[inline]
    pub fn len(&self) -> (n: usize)
        ensures n == self@.len(),
    {
        self.elements.len()
    }

    /// The elements of the stamp, by value, in increasing `Ord` order.
    #[inline]
    pub fn into_elements(self) -> Vec<T> {
        self.elements.into_vec()
    }

    /// The sole element of the stamp, if the stamp is a singleton.
    #[inline]
    pub fn as_singleton(&self) -> (r: Option<&T>)
        ensures r is Some <==> self@.len() == 1,
    {
        if self.elements.len() == 1 { Some(&self.elements[0]) } else { None }
    }

    /// The sole element of the stamp; panics if the stamp is not a singleton.
    ///
    /// This supports pre-stamp interfaces that insist on a single timestamp per
    /// message; such interfaces cannot be used with multi- or zero-element stamps.
    // [port, D2, T3] `unwrap_or_else` with a panicking closure, as a match; the `panic!` (shadowed,
    // `requires false`) makes "a singleton" the precondition (prove-or-find).
    #[inline]
    pub fn expect_singleton(&self) -> &T where T: std::fmt::Debug
        requires self@.len() == 1,
    {
        match self.as_singleton() {
            Some(x) => x,
            None => panic!("expected a singleton stamp; found {:?} elements: {:?}", self.elements.len(), self.elements()),
        }
    }
}

impl<T: TotalOrder> Stamp<T> {
    /// The least element of the stamp, if the stamp is non-empty.
    ///
    /// Only totally ordered stamps have a least element. A non-empty stamp over a
    /// total order has one however many elements it contains, and it is the time
    /// at which the message may first result in downstream work.
    ///
    /// Elements are stored in `Ord` order, but `TotalOrder` speaks only of `PartialOrder`
    /// and need not agree with `Ord`, so this is a reduction rather than `first()`.
    // [port, D2, T3] `reduce` with a closure has no vstd spec: the same fold as a loop.
    #[inline]
    pub fn least(&self) -> Option<&T> {
        let mut least: Option<&T> = None;
        for b in self.elements.iter() {
            least = match least {
                None => Some(b),
                Some(a) => if b.less_equal(a) { Some(b) } else { Some(a) },
            };
        }
        least
    }
}

impl<T: PartialOrder + Ord> Stamp<T> {
    /// Inserts `element` unless it is redundant, removing elements it dominates.
    ///
    /// Returns true iff the element was inserted.
    // [D6] What the capability layer needs: the stamp afterwards holds `element` (if inserted)
    // and elements it held before, nothing else (a `CapabilitySet`'s stamp is its capabilities'
    // times).
    pub fn insert(&mut self, element: T) -> (r: bool)
        ensures
            forall|i: int| 0 <= i < self@.len() ==> #[trigger] self@[i] == element || old(self)@.contains(self@[i]),
            r ==> self@.contains(element),
            !r ==> self@ == old(self)@,
    {
        if self.elements.iter().any(|x| x.less_equal(&element)) {
            false
        } else {
            self.elements.retain(|x| !element.less_equal(x));
            // [D2] `partition_point` is the shim's method (an index within bounds), the call verbatim.
            let position = self.elements.partition_point(|x| x < &element);
            let ghost kept = self.elements@;
            let ghost e = element;
            self.elements.insert(position, element);
            proof {
                assert(self.elements@ == kept.insert(position as int, e));
                assert forall|i: int| 0 <= i < self@.len() implies #[trigger] self@[i] == e || old(self)@.contains(self@[i]) by {
                    if i < position { assert(self@[i] == kept[i]); }
                    else if i > position { assert(self@[i] == kept[i - 1]); }
                }
                assert(self@[position as int] == e);
            }
            true
        }
    }

    /// True iff some element of the stamp is less or equal to `time`.
    #[inline]
    pub fn less_equal(&self, time: &T) -> bool {
        self.elements.iter().any(|x| x.less_equal(time))
    }

    /// Maps each element through `logic`, discarding `None` results and
    /// restoring minimality and canonical order.
    ///
    /// This is the shape required when timestamps traverse path summaries
    /// (feedback edges), where elements may fail to traverse, or may become
    /// comparable after mapping. It may only be used by operators that account
    /// for their own consumed and produced messages, as it changes the number
    /// of pointstamps a message is accounted at.
    // [port, D2, T3] argument-position `impl FnMut` → a type parameter; the closure's precondition
    // is required of every element (and restated as the loop invariant: Verus drops it in the loop).
    // [D6] Every element of the result is the image of some element (feedback's new stamp is
    // made of times its input stamp's elements advance to).
    // [port, D6, T33] `impl FnMut` → `F: Fn`: every caller passes a pure closure, and only `Fn`'s
    // `ensures` is stable across calls (a contract about the images needs it).
    pub fn map_into<T2: PartialOrder + Ord, F: Fn(&T) -> Option<T2>>(&self, logic: F) -> (r: Stamp<T2>)
        requires forall|x: &T| #[trigger] logic.requires((x,)),
        ensures forall|j: int| 0 <= j < r@.len() ==> mapped_from(logic, self@, #[trigger] r@[j]),
    {
        let mut result = Stamp::new();
        let ghost s0 = self.elements@;
        // [port, D6, T3] the loop's iterator named (its position is what the contract is proved from)
        for element in it: self.elements.iter()
            invariant
                forall|x: &T| #[trigger] logic.requires((x,)),
                it.seq() == s0.as_ref(), s0 == self@,
                forall|j: int| 0 <= j < result@.len() ==> mapped_from(logic, s0, #[trigger] result@[j]),
        {
            let ghost k = it.index();
            let ghost before = result@;
            let out = logic(element);
            proof { assert(*element == s0[k]); }
            if let Some(mapped) = out {
                let ghost m = mapped;
                result.insert(mapped);
                proof {
                    assert forall|j: int| 0 <= j < result@.len() implies mapped_from(logic, s0, #[trigger] result@[j]) by {
                        if result@[j] == m {
                            assert(logic.ensures((&s0[k],), Some(result@[j])));
                        } else {
                            let jj = choose|jj: int| 0 <= jj < before.len() && before[jj] == result@[j];
                            assert(mapped_from(logic, s0, before[jj]));
                        }
                    }
                }
            }
        }
        result
    }

    /// Maps each element through `logic`, preserving the number of elements and
    /// restoring sorted order, but *not* minimality.
    ///
    /// This is the shape required at scope boundaries (enter and leave), whose
    /// produced and consumed accounting is inferred independently at either end
    /// of the channel from the stamp itself: the counts must agree element-wise,
    /// so the map must not collapse elements that become comparable or equal
    /// after mapping (as when leaving a scope projects away a timestamp
    /// coordinate). The resulting stamp may contain comparable or duplicate
    /// elements; this weakens no guarantee, as the stamp promises only that
    /// message contents are greater or equal to *some* element.
    // [port, D2, T3] argument-position `impl FnMut` → a type parameter; `.iter().map(logic).collect()`
    // → a loop of pushes (the same elements in the same order, then sorted as before).
    // [D6] The result is, as a multiset, the elements' images one by one (the scope boundaries'
    // accounting needs the multiplicities: #813's obligation for `map_pointwise`).
    // [port, D6, T33] `impl FnMut` → `F: Fn`, as `map_into`.
    pub fn map_pointwise<T2: Ord, F: Fn(&T) -> T2>(&self, logic: F) -> (r: Stamp<T2>)
        requires forall|x: &T| #[trigger] logic.requires((x,)),
        ensures exists|ys: Seq<T2>| {
            &&& ys.len() == self@.len()
            &&& forall|i: int| 0 <= i < ys.len() ==> #[trigger] logic.ensures((&self@[i],), ys[i])
            &&& r@.to_multiset() == ys.to_multiset()
        },
    {
        let mut elements: SmallVec<[T2; 1]> = SmallVec::new();
        let ghost s0 = self.elements@;
        // [port, D6, T3] the loop's iterator named; the pushed value named
        for element in it: self.elements.iter()
            invariant
                forall|x: &T| #[trigger] logic.requires((x,)),
                it.seq() == s0.as_ref(), s0 == self@,
                elements@.len() == it.index(),
                forall|i: int| 0 <= i < elements@.len() ==> #[trigger] logic.ensures((&s0[i],), elements@[i]),
        {
            let ghost k = it.index();
            proof { assert(*element == s0[k]); }
            let y = logic(element);
            elements.push(y);
        }
        let ghost ys = elements@;
        elements.sort();
        proof { assert(ys.len() == self@.len()); }
        Stamp { elements }
    }
}

/// [D6] `y` is the image of some element of `s` under `f` (`map_into`'s contract).
#[verifier::prophetic] // Verus 0.2026.12: `call_ensures` is prophetic
pub open spec fn mapped_from<T, T2, F: Fn(&T) -> Option<T2>>(f: F, s: Seq<T>, y: T2) -> bool {
    exists|i: int| 0 <= i < s.len() && #[trigger] f.ensures((&s[i],), Some(y))
}

impl<T> Default for Stamp<T> {
    fn default() -> (r: Self) ensures r@.len() == 0 { Self::new() }
}

} // verus!

// [port, D2] The std conversion trait stays outside `verus!`.

impl<T: PartialOrder + Ord> FromIterator<T> for Stamp<T> {
    fn from_iter<I: IntoIterator<Item = T>>(iter: I) -> Self {
        let mut result = Stamp::new();
        for element in iter {
            result.insert(element);
        }
        result
    }
}

impl<'a, T> IntoIterator for &'a Stamp<T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter { self.iter() }
}

impl<T: PartialOrder + Ord + Clone> From<crate::ports::timely::progress::Antichain<T>> for Stamp<T> {
    fn from(antichain: crate::ports::timely::progress::Antichain<T>) -> Self {
        let mut elements: SmallVec<[T; 1]> = antichain.into();
        elements.sort();
        Stamp { elements }
    }
}

impl<T: PartialOrder + Ord + Clone> From<Stamp<T>> for crate::ports::timely::progress::Antichain<T> {
    fn from(stamp: Stamp<T>) -> Self {
        stamp.into_elements().into()
    }
}
