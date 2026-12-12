//! [D1] Dependency shims for the Timely port (roadmap §4 D1, classes T1 /
//! T9 / T10 / T11 / T13 / T14).
//!
//! `timely/src/progress` reaches the external crates `columnar`,
//! `columnation`, `smallvec`, `serde`, `itertools`, `timely_container`,
//! `timely_logging`, and the timely modules `logging`, `communication`,
//! `scheduling` and `worker`. The verified crate is std-only and carries
//! only the progress module, so each is replaced here by the smallest
//! surface the ported sources actually touch, keeping every call site
//! verbatim. Import lines are re-anchored to this module by
//! scripts/port_seed_timely.py (counted per file in the ledger).
//!
//! - `columnar` (T11): `Vecs`, `Slice`, `Index`, `Len`, `IterOwn`
//!   reimplemented with columnar's own layout (a `values` container and a
//!   `bounds` vector of end offsets), so the tracker's four tables keep
//!   their shape and the indexing code its cost; `Columnar` is a marker
//!   (the derive is dropped by the seed script).
//! - `smallvec` (T10): `SmallVec<[T; N]>` over a `Vec<T>`; the inline
//!   storage for small lengths is the one thing lost (measured in D5).
//! - `serde`: marker traits; the derives are dropped by the seed script.
//! - `itertools` (T14): `peeking_take_while` on `Peekable`.
//! - `logging` / `logging_core` / `timely_logging` / `timely_container`
//!   (T1): the event types as in timely, loggers whose `log` does nothing.
//! - `communication` (T13): the `Push` / `Pull` traits as in timely.
//! - `scheduling` (G8): `Schedule`, and an `Activations` that records
//!   activated paths and reports their extensions.
//! - `worker`: the handful of `Worker` methods the progress module calls,
//!   with `broadcast` a single-process loopback channel; `ProgressMode`.
//!
//! None of this is protocol logic: it is the mechanism boundary of
//! docs/ghost-log/timely/roadmap.md §3.2 (G2, G5, G7, G8). The fidelity
//! tests of D5 run the port inside real timely, where the originals of
//! all of these exist.

use std::rc::Rc;
use std::cell::RefCell;
use std::collections::VecDeque;

// ---------------------------------------------------------------------
// crate-level items of timely/src/lib.rs
// ---------------------------------------------------------------------

use vstd::prelude::*;

verus! {

/// timely's `ExchangeData` (data that can cross workers); the progress
/// module uses it only as a bound on timestamps. [D2] Inside `verus!`, as a
/// supertrait of the verified `Timestamp`.
pub trait ExchangeData: 'static + Send {}
impl<T: 'static + Send> ExchangeData for T {}

/// [D2] `core::any::Any` is a supertrait of `Timestamp`; Verus knows an
/// external trait only through a declaration like this one.
#[verifier::external_trait_specification]
pub trait ExAny: 'static {
    type ExternalTraitSpecificationFor: core::any::Any;
}

/// timely's `Bincode<T>`: a payload serialized with bincode for the wire;
/// the progress messages travel in it. [D2] Inside `verus!` (the verified
/// `Progcaster` builds and opens it); the conversions follow outside, and
/// `Clone` is hand-written below (Verus does not specify a derived Clone).
#[derive(Debug, PartialEq, Eq)]
pub struct Bincode<T> {
    /// Bincode contents.
    pub payload: T,
}

impl<T: Clone> Clone for Bincode<T> {
    fn clone(&self) -> (r: Self)
        ensures cloned::<T>(self.payload, r.payload),
    {
        Bincode { payload: self.payload.clone() }
    }
}

} // verus!


impl<T> From<T> for Bincode<T> {
    fn from(payload: T) -> Self {
        Bincode { payload }
    }
}

impl<T> std::ops::Deref for Bincode<T> {
    type Target = T;
    fn deref(&self) -> &T {
        &self.payload
    }
}

impl<T> std::ops::DerefMut for Bincode<T> {
    fn deref_mut(&mut self) -> &mut T {
        &mut self.payload
    }
}

// ---------------------------------------------------------------------
// serde
// ---------------------------------------------------------------------

pub mod serde {
    /// Marker standing in for `serde::Serialize`; the derive is dropped.
    pub trait Serialize {}
    /// Marker standing in for `serde::Deserialize`; the derive is dropped.
    pub trait Deserialize<'de> {}
}

// ---------------------------------------------------------------------
// columnar (T11): the columnar layout, reimplemented
// ---------------------------------------------------------------------

pub mod columnar {
    use vstd::prelude::*;

    /// Marker standing in for `columnar::Columnar`; the derive is dropped.
    pub trait Columnar {}

    // [D2, T11] `Vecs` is inside `verus!`: the tracker's four nested lists
    // (`Vecs<Vecs<Vec<_>>>`) are read by the verified `propagate_all`. The
    // two concrete nestings get their specs and a bounds-checked reader
    // (`get1` / `get2`); the generic `Index` / `Len` / `Slice` / `IterOwn`
    // machinery that builds them stays outside (used by the trusted
    // constructor only).
    verus! {

    /// A list of lists: `values` holds every inner list's elements back to
    /// back, `bounds[i]` is the end offset of list `i` (columnar's `Vecs`).
    pub struct Vecs<TC, BC = Vec<u64>> {
        pub bounds: BC,
        pub values: TC,
    }

    impl<S> Vecs<Vec<S>> {
        /// Offsets are monotone and end inside `values`.
        pub open spec fn wf(&self) -> bool {
            &&& forall|i: int| 0 <= i < self.bounds@.len() ==> #[trigger] self.bounds@[i] as int <= self.values@.len()
            &&& forall|i: int, j: int| 0 <= i < j < self.bounds@.len() ==> #[trigger] self.bounds@[i] <= #[trigger] self.bounds@[j]
        }
        pub open spec fn spec_len(&self) -> int {
            self.bounds@.len() as int
        }
        pub open spec fn spec_lo(&self, i: int) -> int {
            if i == 0 { 0 } else { self.bounds@[i - 1] as int }
        }
        pub open spec fn spec_hi(&self, i: int) -> int {
            self.bounds@[i] as int
        }
        /// The `i`-th inner list.
        pub open spec fn spec_get(&self, i: int) -> Seq<S> {
            self.values@.subrange(self.spec_lo(i), self.spec_hi(i))
        }
        #[inline]
        pub fn get1(&self, i: usize) -> (r: &[S])
            requires self.wf(), i < self.spec_len(),
            ensures r@ == self.spec_get(i as int),
        {
            let lower = if i == 0 { 0 } else { self.bounds[i - 1] as usize };
            let upper = self.bounds[i] as usize;
            &self.values[lower..upper]
        }
    }

    impl<S> Vecs<Vecs<Vec<S>>> {
        pub open spec fn wf(&self) -> bool {
            &&& self.values.wf()
            &&& forall|i: int| 0 <= i < self.bounds@.len() ==> #[trigger] self.bounds@[i] as int <= self.values.spec_len()
            &&& forall|i: int, j: int| 0 <= i < j < self.bounds@.len() ==> #[trigger] self.bounds@[i] <= #[trigger] self.bounds@[j]
        }
        pub open spec fn spec_len(&self) -> int {
            self.bounds@.len() as int
        }
        pub open spec fn spec_lo(&self, n: int) -> int {
            if n == 0 { 0 } else { self.bounds@[n - 1] as int }
        }
        pub open spec fn spec_hi(&self, n: int) -> int {
            self.bounds@[n] as int
        }
        /// The number of inner lists of outer element `n`.
        pub open spec fn spec_ports(&self, n: int) -> int {
            self.spec_hi(n) - self.spec_lo(n)
        }
        /// The `p`-th inner list of outer element `n`.
        pub open spec fn spec_entries(&self, n: int, p: int) -> Seq<S> {
            self.values.spec_get(self.spec_lo(n) + p)
        }
        #[inline]
        pub fn len(&self) -> (r: usize)
            ensures r == self.spec_len(),
        {
            self.bounds.len()
        }
        #[inline]
        pub fn get2(&self, n: usize, p: usize) -> (r: &[S])
            requires self.wf(), n < self.spec_len(), p < self.spec_ports(n as int),
            ensures r@ == self.spec_entries(n as int, p as int),
        {
            let lower = if n == 0 { 0 } else { self.bounds[n - 1] as usize };
            self.values.get1(lower + p)
        }
    }

    } // verus!

    impl<TC: Default, BC: Default> Default for Vecs<TC, BC> {
        fn default() -> Self {
            Vecs { bounds: BC::default(), values: TC::default() }
        }
    }

    impl<TC: Clone, BC: Clone> Clone for Vecs<TC, BC> {
        fn clone(&self) -> Self {
            Vecs { bounds: self.bounds.clone(), values: self.values.clone() }
        }
    }

    impl<TC: std::fmt::Debug, BC: std::fmt::Debug> std::fmt::Debug for Vecs<TC, BC> {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.debug_struct("Vecs").field("bounds", &self.bounds).field("values", &self.values).finish()
        }
    }

    impl<TC: PartialEq, BC: PartialEq> PartialEq for Vecs<TC, BC> {
        fn eq(&self, other: &Self) -> bool {
            self.bounds == other.bounds && self.values == other.values
        }
    }

    /// The number of contained elements (columnar's `Len`).
    pub trait Len {
        fn len(&self) -> usize;
        fn is_empty(&self) -> bool {
            self.len() == 0
        }
    }

    /// Indexing (columnar's `Index`): `get(i)` yields the `i`-th element's
    /// reference type; `into_index_iter` iterates them.
    pub trait Index {
        type Ref;
        fn get(&self, index: usize) -> Self::Ref;
        fn into_index_iter(self) -> IterOwn<Self>
        where
            Self: Sized,
        {
            IterOwn { index: 0, slice: self }
        }
    }

    impl<T> Vecs<Vec<T>> {
        /// Appends one inner list from an iterator (columnar's `push_iter`).
        pub fn push_iter<I>(&mut self, iter: I)
        where
            I: IntoIterator<Item = T>,
        {
            self.values.extend(iter);
            self.bounds.push(self.values.len() as u64);
        }
    }

    impl<TC, BC: Len> Len for Vecs<TC, BC> {
        #[inline(always)]
        fn len(&self) -> usize {
            self.bounds.len()
        }
    }

    impl<T> Len for Vec<T> {
        #[inline(always)]
        fn len(&self) -> usize {
            Vec::len(self)
        }
    }

    impl<'a, T> Len for &'a Vec<T> {
        #[inline(always)]
        fn len(&self) -> usize {
            Vec::len(self)
        }
    }

    impl<'a, T> Index for &'a Vec<T> {
        type Ref = &'a T;
        #[inline(always)]
        fn get(&self, index: usize) -> Self::Ref {
            &self[index]
        }
    }

    impl<'a, TC, BC> Index for &'a Vecs<TC, BC>
    where
        BC: Len + std::ops::Index<usize, Output = u64>,
    {
        type Ref = Slice<&'a TC>;
        #[inline(always)]
        fn get(&self, index: usize) -> Self::Ref {
            let lower = if index == 0 { 0 } else { self.bounds[index - 1] as usize };
            let upper = self.bounds[index] as usize;
            Slice::new(lower, upper, &self.values)
        }
    }

    impl<'a, TC, BC: Len> Len for &'a Vecs<TC, BC> {
        #[inline(always)]
        fn len(&self) -> usize {
            self.bounds.len()
        }
    }

    /// A contiguous range `[lower, upper)` of an indexable container.
    #[derive(Debug, Clone, Copy)]
    pub struct Slice<S> {
        pub lower: usize,
        pub upper: usize,
        pub slice: S,
    }

    impl<S> Slice<S> {
        pub fn new(lower: usize, upper: usize, slice: S) -> Self {
            Slice { lower, upper, slice }
        }
        pub fn len(&self) -> usize {
            self.upper - self.lower
        }
    }

    impl<S> Len for Slice<S> {
        #[inline(always)]
        fn len(&self) -> usize {
            self.upper - self.lower
        }
    }

    impl<S: Index> Index for Slice<S> {
        type Ref = S::Ref;
        #[inline(always)]
        fn get(&self, index: usize) -> Self::Ref {
            assert!(index < self.upper - self.lower);
            self.slice.get(self.lower + index)
        }
    }

    /// Iteration over an indexable container by position (columnar's `IterOwn`).
    pub struct IterOwn<S> {
        index: usize,
        slice: S,
    }

    impl<S: Index + Len> Iterator for IterOwn<S> {
        type Item = S::Ref;
        #[inline(always)]
        fn next(&mut self) -> Option<Self::Item> {
            if self.index < self.slice.len() {
                let result = self.slice.get(self.index);
                self.index += 1;
                Some(result)
            } else {
                None
            }
        }
    }
}

// ---------------------------------------------------------------------
// collections (T12): the worklist's priority queue, and Vec operations
// vstd leaves unspecified
// ---------------------------------------------------------------------

// [D2] `std::collections::BinaryHeap` is unknown to Verus. The shim wraps it
// (opaque) with a sequence view: `push` appends, `pop` / `peek` return some
// element of the view (which one -- the least -- is the ordering's business,
// stated when a proof needs it, D3). `Reverse` is std's, as a plain struct
// Verus can see. The free functions are `Vec` operations with no vstd spec.
pub mod collections {
    use vstd::prelude::*;

    use vstd::std_specs::cmp::{OrdSpec, PartialOrdSpec, PartialEqSpec};
    use vstd::std_specs::iter::IteratorSpec;
    verus! {

    /// `std::cmp::Reverse`.
    #[derive(Copy, Eq, PartialEq, Debug)]
    pub struct Reverse<T>(pub T);
    // [D3] `Reverse`'s `Ord` (outside `verus!`, as std's) reverses the inner order; its spec, so
    // the heap's maximum is the inner minimum. Trusted (G9-like: a one-line derived-style impl).
    impl<T: PartialEq> vstd::std_specs::cmp::PartialEqSpecImpl for Reverse<T> {
        open spec fn obeys_eq_spec() -> bool { <T as PartialEqSpec>::obeys_eq_spec() }
        open spec fn eq_spec(&self, other: &Self) -> bool { self.0.eq_spec(&other.0) }
    }
    #[verifier::assume_external_impl]
    impl<T: PartialOrd> vstd::std_specs::cmp::PartialOrdSpecImpl for Reverse<T> {
        open spec fn obeys_partial_cmp_spec() -> bool { <T as PartialOrdSpec>::obeys_partial_cmp_spec() }
        open spec fn partial_cmp_spec(&self, other: &Self) -> Option<core::cmp::Ordering> { other.0.partial_cmp_spec(&self.0) }
    }
    #[verifier::assume_external_impl]
    impl<T: Ord> vstd::std_specs::cmp::OrdSpecImpl for Reverse<T> {
        open spec fn obeys_cmp_spec() -> bool { <T as OrdSpec>::obeys_cmp_spec() }
        open spec fn cmp_spec(&self, other: &Self) -> core::cmp::Ordering { other.0.cmp_spec(&self.0) }
    }

    impl<T: Clone> Clone for Reverse<T> {
        fn clone(&self) -> (r: Self)
            ensures cloned::<T>(self.0, r.0),
        {
            Reverse(self.0.clone())
        }
    }

    /// `std::collections::BinaryHeap<E>`, opaque; viewed as the sequence of
    /// its elements in insertion order.
    #[verifier::external_body]
    #[verifier::reject_recursive_types(E)]
    pub struct BinaryHeap<E> {
        inner: std::collections::BinaryHeap<E>,
    }

    impl<E> View for BinaryHeap<E> {
        type V = Seq<E>;
        uninterp spec fn view(&self) -> Seq<E>;
    }

    impl<E: Ord> BinaryHeap<E> {
        #[verifier::external_body]
        pub fn new() -> (r: Self)
            ensures r@.len() == 0,
        {
            BinaryHeap { inner: std::collections::BinaryHeap::new() }
        }

        #[verifier::external_body]
        #[inline]
        pub fn push(&mut self, x: E)
            ensures self@ == old(self)@.push(x),
        {
            self.inner.push(x)
        }

        #[verifier::external_body]
        #[inline]
        pub fn pop(&mut self) -> (r: Option<E>)
            ensures
                r is None ==> old(self)@.len() == 0 && self@ == old(self)@,
                r is Some ==> exists|i: int| 0 <= i < old(self)@.len() && #[trigger] old(self)@[i] == r.unwrap() && self@ == old(self)@.remove(i),
                // [D3] the popped element is a maximum by `E`'s order (for `Reverse<X>`: a minimum of `X`)
                r is Some && E::obeys_cmp_spec() ==> forall|i: int| 0 <= i < old(self)@.len()
                    ==> (#[trigger] old(self)@[i]).cmp_spec(&r.unwrap()) != core::cmp::Ordering::Greater,
        {
            self.inner.pop()
        }

        #[verifier::external_body]
        #[inline]
        pub fn peek(&self) -> (r: Option<&E>)
            ensures
                r is None <==> self@.len() == 0,
                r is Some ==> exists|i: int| 0 <= i < self@.len() && #[trigger] self@[i] == *r.unwrap(),
                // [D3] a maximum by `E`'s order
                r is Some && E::obeys_cmp_spec() ==> forall|i: int| 0 <= i < self@.len()
                    ==> (#[trigger] self@[i]).cmp_spec(&*r.unwrap()) != core::cmp::Ordering::Greater,
        {
            self.inner.peek()
        }

        #[verifier::external_body]
        pub fn len(&self) -> (r: usize)
            ensures r == self@.len(),
        {
            self.inner.len()
        }

        #[verifier::external_body]
        pub fn is_empty(&self) -> (r: bool)
            ensures r == (self@.len() == 0),
        {
            self.inner.is_empty()
        }
    }

    /// `Some(x).into_iter()` (`core::option::IntoIter`, unknown to Verus): the
    /// one-element iterator.
    pub struct Once<X> {
        item: Option<X>,
    }

    pub closed spec fn once_remaining<X>(o: &Once<X>) -> Seq<X> {
        match o.item { Some(x) => seq![x], None => Seq::empty() }
    }

    // [D3] The one-element iterator obeys vstd's iterator laws (its `remaining` is the item, then
    // nothing), so `update_iter(once(x))` in `propagate_all` has its functional contract.
    impl<X> vstd::std_specs::iter::IteratorSpecImpl for Once<X> {
        open spec fn obeys_prophetic_iter_laws(&self) -> bool { true }
        open spec fn remaining(&self) -> Seq<Self::Item> { once_remaining(self) }
        // (a prophecy, constant across `next`: this iterator always ends)
        open spec fn produces(&self) -> Seq<bool> { Seq::new(once_remaining(self).len(), |_i: int| true) }
        open spec fn decrease(&self) -> Option<nat> { Some(once_remaining(self).len()) }
        open spec fn peek(&self, index: int) -> Option<Self::Item> {
            if 0 <= index < once_remaining(self).len() { Some(once_remaining(self)[index]) } else { None }
        }
    }

    impl<X> Iterator for Once<X> {
        type Item = X;
        #[inline]
        fn next(&mut self) -> (r: Option<X>) {
            let mut taken: Option<X> = None;
            core::mem::swap(&mut self.item, &mut taken);
            proof {
                if taken is Some {
                    assert(once_remaining(old(self)) =~= seq![taken.unwrap()]);
                    assert(once_remaining(self) =~= Seq::<X>::empty());
                }
            }
            taken
        }
    }

    #[inline]
    pub fn once<X>(x: X) -> (r: Once<X>)
        ensures once_remaining(&r) == seq![x],
    {
        Once { item: Some(x) }
    }

    /// `Vec::sort_unstable` then `dedup` on a list of indices (`maybe_shutdown`): a
    /// set-preserving contraction (every element kept was present, nothing is invented).
    #[verifier::external_body]
    pub fn sort_unstable_dedup(v: &mut Vec<usize>)
        ensures
            v@.len() <= old(v)@.len(),
            forall|i: int| 0 <= i < v@.len() ==> old(v)@.contains(#[trigger] v@[i]),
    {
        v.sort_unstable();
        v.dedup();
    }

    /// `<[T]>::split_last` has no vstd spec.
    pub assume_specification<T>[ <[T]>::split_last ](s: &[T]) -> (r: Option<(&T, &[T])>)
        ensures
            r is Some <==> s@.len() > 0,
            r is Some ==> *r.unwrap().0 == s@[s@.len() - 1] && r.unwrap().1@ == s@.take(s@.len() - 1);

    /// [D4] `sort_unstable()` then `dedup()`: the same set of elements (what `summarize_outputs`'s
    /// reverse-edge list needs; the order is the lookup's business).
    #[verifier::external_body]
    pub fn sort_dedup<X: Ord>(v: &mut Vec<X>)
        ensures v@.to_set() == old(v)@.to_set(),
    {
        v.sort_unstable();
        v.dedup();
    }

    /// `Vec::sort_unstable_by_key`: a permutation.
    #[verifier::external_body]
    pub fn sort_unstable_by_key<X, K: Ord, F: FnMut(&X) -> K>(v: &mut Vec<X>, f: F)
        ensures
            v@.len() == old(v)@.len(),
            v@.to_multiset() == old(v)@.to_multiset(),
    {
        v.sort_unstable_by_key(f);
    }

    /// `binary_search_by_key(&index, |(port, _)| *port).ok()` on a list of
    /// `(port, _)` pairs: a position holding `index`, if any.
    #[verifier::external_body]
    pub fn binary_search_port<X>(v: &Vec<(usize, X)>, index: usize) -> (r: Option<usize>)
        ensures
            r is Some ==> r.unwrap() < v@.len() && v@[r.unwrap() as int].0 == index,
    {
        v.binary_search_by_key(&index, |(port, _)| *port).ok()
    }

    } // verus!

    impl<T: PartialOrd> PartialOrd for Reverse<T> {
        fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
            other.0.partial_cmp(&self.0)
        }
    }

    impl<T: Ord> Ord for Reverse<T> {
        fn cmp(&self, other: &Self) -> std::cmp::Ordering {
            other.0.cmp(&self.0)
        }
    }
}

// ---------------------------------------------------------------------
// columnation (order.rs's Product region, unused by progress tracking)
// ---------------------------------------------------------------------

pub mod columnation {
    /// `columnation::Columnation`: a type with a region allocator.
    pub trait Columnation: Sized {
        type InnerRegion: Region<Item = Self>;
    }

    /// `columnation::Region`: the methods order.rs's `ProductRegion` implements.
    pub trait Region: Default {
        type Item;
        unsafe fn copy(&mut self, item: &Self::Item) -> Self::Item;
        fn clear(&mut self);
        fn reserve_items<'a, I>(&mut self, items: I)
        where
            Self: 'a,
            I: Iterator<Item = &'a Self::Item> + Clone;
        fn reserve_regions<'a, I>(&mut self, regions: I)
        where
            Self: 'a,
            I: Iterator<Item = &'a Self> + Clone;
        fn heap_size(&self, callback: impl FnMut(usize, usize));
    }
}

// ---------------------------------------------------------------------
// panic: the escape hatch for code inside `verus!`
// ---------------------------------------------------------------------

// [D2] Every `assert!` / `debug_assert!` / `panic!` / `unreachable!` of the
// ported sources routes here (the shadow macros in mod.rs). `requires false`:
// the verifier must prove each one unreachable (vstd's `unreached` shape).
pub mod panic {
    use vstd::prelude::*;

    verus! {

    #[verifier::external_body]
    pub fn abort(msg: &str) -> !
        requires false,
    {
        // `std::` explicitly: mod.rs shadows `panic!` for the whole port.
        std::panic!("timely fatal: {}", msg)
    }

    } // verus!
}

// ---------------------------------------------------------------------
// num (T8): integer operations vstd leaves unspecified
// ---------------------------------------------------------------------

// [D2] `i64::wrapping_add`, for the one place the original accumulates
// deltas with `+=` (ChangeBatch::compact): the original wraps in release.
// The contract says nothing when the sum does not fit; a bound that rules
// that out is the coupling's (D3).
// ---------------------------------------------------------------------
// ghost: a sticky exactness flag (D3)
// ---------------------------------------------------------------------

/// [D3] A ghost `bool` that a struct can carry without losing its derives: `Debug` prints
/// nothing, `==` is always true (it is erased at runtime). `ChangeBatch` records in it whether
/// every accumulation so far was within `i64` (finding D2-1); once false it stays false.
pub mod ghost {
    use vstd::prelude::*;

    verus! {

    #[derive(Clone, Copy)]
    pub struct ExactFlag {
        pub flag: Ghost<bool>,
    }

    impl View for ExactFlag {
        type V = bool;
        open spec fn view(&self) -> bool { self.flag@ }
    }

    impl ExactFlag {
        #[inline]
        pub fn set(Ghost(b): Ghost<bool>) -> (r: ExactFlag)
            ensures r@ == b,
        {
            ExactFlag { flag: Ghost(b) }
        }
    }

    } // verus!

    impl core::fmt::Debug for ExactFlag {
        fn fmt(&self, _f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result { Ok(()) }
    }
    impl PartialEq for ExactFlag {
        fn eq(&self, _other: &Self) -> bool { true }
    }
    impl Eq for ExactFlag {}

    /// [D3, G10] `Clone` of a timestamp is the value. Verus's `Clone` has no specification for
    /// a generic `T`; the port calls this in place of `.clone()` where a proof needs the result
    /// (`MutableAntichain::rebuild` / `from_elem`), trusting that every timestamp type's clone
    /// is the identity (the integers and `Product` are `Copy`).
    verus! {
    #[verifier::external_body]
    #[inline]
    pub fn clone_of<T: Clone>(t: &T) -> (r: T)
        ensures r == *t,
    {
        t.clone()
    }

    /// [D4, G10] `Default::default()` of a path summary is the zero summary (`spec_zero`), as the
    /// trait's documentation promises ("`Self::default()` is expected to behave as an empty or
    /// noop summary"); the port calls this where a proof needs the value (`summarize_outputs`).
    #[verifier::external_body]
    pub fn zero_of<T, S: crate::ports::timely::progress::timestamp::PathSummary<T>>() -> (r: S)
        ensures r == S::spec_zero(),
    {
        S::default()
    }

    /// [port, G1] `summary == &Default::default()`: the default is the zero summary (G10), and
    /// `==` is equality on every summary type the port runs with (the integers, `Root`, the
    /// derived `PartialEq` of `Product`).
    #[verifier::external_body]
    pub fn is_zero<T, S: crate::ports::timely::progress::timestamp::PathSummary<T>>(s: &S) -> (r: bool)
        ensures r == (*s == S::spec_zero()),
    {
        *s == S::default()
    }
    } // verus!
}

pub mod num {
    use vstd::prelude::*;

    verus! {

    #[verifier::external_body]
    #[inline]
    pub fn wrapping_add_i64(a: i64, b: i64) -> (r: i64)
        ensures
            i64::MIN <= a + b <= i64::MAX ==> r == a + b,
    {
        a.wrapping_add(b)
    }

    /// `-x` on an `i64` delta (`i64::MIN` has no negation; the original wraps in release).
    #[inline]
    #[verifier::external_body]
    pub fn wrapping_neg_i64(a: i64) -> (r: i64)
        ensures a > i64::MIN ==> r == -a,
            a == i64::MIN ==> r == a, // [IOMatch] `i64::MIN` wraps to itself
    {
        a.wrapping_neg()
    }

    /// `checked_add` for the integer timestamps (timestamp.rs's path
    /// summaries): the sum when it fits, `None` otherwise. One impl per
    /// type because a `macro_rules!` body cannot carry Verus syntax, and
    /// vstd specifies `checked_add` for no integer type.
    pub trait CheckedAdd: Sized {
        fn checked_add_(self, other: Self) -> Option<Self>;
    }

    impl CheckedAdd for usize {
        #[verifier::external_body]
        fn checked_add_(self, other: Self) -> (r: Option<Self>)
            ensures r == (if usize::MIN <= self + other <= usize::MAX { Some((self + other) as usize) } else { None::<usize> }),
        {
            self.checked_add(other)
        }
    }

    impl CheckedAdd for u128 {
        #[verifier::external_body]
        fn checked_add_(self, other: Self) -> (r: Option<Self>)
            ensures r == (if u128::MIN <= self + other <= u128::MAX { Some((self + other) as u128) } else { None::<u128> }),
        {
            self.checked_add(other)
        }
    }

    impl CheckedAdd for u64 {
        #[verifier::external_body]
        fn checked_add_(self, other: Self) -> (r: Option<Self>)
            ensures r == (if u64::MIN <= self + other <= u64::MAX { Some((self + other) as u64) } else { None::<u64> }),
        {
            self.checked_add(other)
        }
    }

    impl CheckedAdd for u32 {
        #[verifier::external_body]
        fn checked_add_(self, other: Self) -> (r: Option<Self>)
            ensures r == (if u32::MIN <= self + other <= u32::MAX { Some((self + other) as u32) } else { None::<u32> }),
        {
            self.checked_add(other)
        }
    }

    impl CheckedAdd for u16 {
        #[verifier::external_body]
        fn checked_add_(self, other: Self) -> (r: Option<Self>)
            ensures r == (if u16::MIN <= self + other <= u16::MAX { Some((self + other) as u16) } else { None::<u16> }),
        {
            self.checked_add(other)
        }
    }

    impl CheckedAdd for u8 {
        #[verifier::external_body]
        fn checked_add_(self, other: Self) -> (r: Option<Self>)
            ensures r == (if u8::MIN <= self + other <= u8::MAX { Some((self + other) as u8) } else { None::<u8> }),
        {
            self.checked_add(other)
        }
    }

    impl CheckedAdd for isize {
        #[verifier::external_body]
        fn checked_add_(self, other: Self) -> (r: Option<Self>)
            ensures r == (if isize::MIN <= self + other <= isize::MAX { Some((self + other) as isize) } else { None::<isize> }),
        {
            self.checked_add(other)
        }
    }

    impl CheckedAdd for i128 {
        #[verifier::external_body]
        fn checked_add_(self, other: Self) -> (r: Option<Self>)
            ensures r == (if i128::MIN <= self + other <= i128::MAX { Some((self + other) as i128) } else { None::<i128> }),
        {
            self.checked_add(other)
        }
    }

    impl CheckedAdd for i64 {
        #[verifier::external_body]
        fn checked_add_(self, other: Self) -> (r: Option<Self>)
            ensures r == (if i64::MIN <= self + other <= i64::MAX { Some((self + other) as i64) } else { None::<i64> }),
        {
            self.checked_add(other)
        }
    }

    impl CheckedAdd for i32 {
        #[verifier::external_body]
        fn checked_add_(self, other: Self) -> (r: Option<Self>)
            ensures r == (if i32::MIN <= self + other <= i32::MAX { Some((self + other) as i32) } else { None::<i32> }),
        {
            self.checked_add(other)
        }
    }

    impl CheckedAdd for i16 {
        #[verifier::external_body]
        fn checked_add_(self, other: Self) -> (r: Option<Self>)
            ensures r == (if i16::MIN <= self + other <= i16::MAX { Some((self + other) as i16) } else { None::<i16> }),
        {
            self.checked_add(other)
        }
    }

    impl CheckedAdd for i8 {
        #[verifier::external_body]
        fn checked_add_(self, other: Self) -> (r: Option<Self>)
            ensures r == (if i8::MIN <= self + other <= i8::MAX { Some((self + other) as i8) } else { None::<i8> }),
        {
            self.checked_add(other)
        }
    }

    } // verus!
}

// ---------------------------------------------------------------------
// smallvec (T10): a Vec behind SmallVec's name and methods
// ---------------------------------------------------------------------

// [D2] The module is inside `verus!`: `SmallVec` is a verified data structure
// of the port (a `Vec` with a `View` to `Seq`), so the modules that use it can
// enter the verified region with their SmallVec calls unchanged. Reads go
// through `Deref` to `Vec` (vstd's specs apply), writes through `DerefMut`
// (final-style contract). The operations vstd does not specify (`drain`,
// `extend` of a generic iterator, `sort_unstable_by`, `retain`, `from_buf`)
// are methods here with the smallest contract the port needs; their bodies
// are the one-line std calls and are trusted (`external_body`), listed in
// docs/ghost-log/timely/port-audit.md §3.2.
pub mod smallvec {
    use std::ops::{Deref, RangeBounds};
    use vstd::prelude::*;
    use vstd::std_specs::iter::IteratorSpec;
    use vstd::std_specs::cmp::OrdSpec;

    verus! {

    /// The array type parameter of `SmallVec<[T; N]>`.
    pub trait Array {
        type Item;
    }

    impl<T, const N: usize> Array for [T; N] {
        type Item = T;
    }

    // [P-2] Two std facts the inline representation reads through (std's own behaviour, stated
    // as vstd states the rest of std): a reference is a one-element slice; an array converts to
    // the vector of its elements.
    pub assume_specification<T>[ core::slice::from_ref ](s: &T) -> (r: &[T])
        ensures r@ == seq![*s];

    pub assume_specification<T, const N: usize>[ <Vec<T> as core::convert::From<[T; N]>>::from ](a: [T; N]) -> (r: Vec<T>)
        ensures r@ == a@;

    /// [P-2] The representation: up to two elements inline (`One`, `Two`, contiguous, so the
    /// vector is a slice without allocating), more on the heap. timely's `SmallVec`s hold one
    /// (`Antichain`, `Stamp`) or two (`ChangeBatch`) elements inline; this one holds two for all.
    pub enum Repr<T> {
        Empty,
        One(T),
        Two([T; 2]),
        Heap(Vec<T>),
    }

    /// `smallvec::SmallVec<A>`. [P-2] Since 2026-10-09 with inline storage for up to two
    /// elements (T10 kept the interface and gave up the inline storage, which cost an allocation
    /// per progress message, finding P-2); the view is the element sequence, as before.
    pub struct SmallVec<A: Array> {
        repr: Repr<A::Item>,
    }

    impl<A: Array> View for SmallVec<A> {
        type V = Seq<A::Item>;
        closed spec fn view(&self) -> Seq<A::Item> {
            match self.repr {
                Repr::Empty => Seq::empty(),
                Repr::One(a) => seq![a],
                Repr::Two(arr) => arr@,
                Repr::Heap(v) => v@,
            }
        }
    }

    /// [P-2] The two elements of an inline pair, moved out (a slice pattern, which Verus does
    /// not accept: trusted, one line).
    #[verifier::external_body]
    pub fn split2<T>(arr: [T; 2]) -> (r: (T, T))
        ensures r.0 == arr@[0], r.1 == arr@[1],
    {
        let [a, b] = arr;
        (a, b)
    }

    /// `smallvec::Drain`: opaque to the verifier; the iterator spec below is what callers see,
    /// and `next` is trusted to follow it (as since D2).
    #[verifier::external_body]
    #[verifier::reject_recursive_types(A)]
    pub struct Drain<'a, A: Array> {
        inner: DrainInner<'a, A::Item>,
    }

    impl<'a, A: Array> vstd::std_specs::iter::IteratorSpecImpl for Drain<'a, A> {
        open spec fn obeys_prophetic_iter_laws(&self) -> bool {
            true
        }
        uninterp spec fn remaining(&self) -> Seq<Self::Item>;
        uninterp spec fn produces(&self) -> Seq<bool>;
        uninterp spec fn decrease(&self) -> Option<nat>;
        open spec fn peek(&self, index: int) -> Option<Self::Item> {
            None
        }
    }

    impl<'a, A: Array> Iterator for Drain<'a, A> {
        type Item = A::Item;
        #[verifier::external_body]
        #[inline]
        fn next(&mut self) -> (ret: Option<A::Item>) {
            self.inner.next()
        }
    }

    /// `smallvec::IntoIter`: as `Drain`.
    #[verifier::external_body]
    #[verifier::reject_recursive_types(A)]
    pub struct IntoIter<A: Array> {
        inner: IntoIterInner<A::Item>,
    }

    impl<A: Array> vstd::std_specs::iter::IteratorSpecImpl for IntoIter<A> {
        open spec fn obeys_prophetic_iter_laws(&self) -> bool {
            true
        }
        uninterp spec fn remaining(&self) -> Seq<Self::Item>;
        uninterp spec fn produces(&self) -> Seq<bool>;
        uninterp spec fn decrease(&self) -> Option<nat>;
        open spec fn peek(&self, index: int) -> Option<Self::Item> {
            None
        }
    }

    impl<A: Array> Iterator for IntoIter<A> {
        type Item = A::Item;
        #[verifier::external_body]
        #[inline]
        fn next(&mut self) -> (ret: Option<A::Item>) {
            self.inner.next()
        }
    }

    /// The predicate `retain_nonzero` keeps (one spec closure, so every use is the same term).
    pub open spec fn nonzero_delta<T>() -> spec_fn((T, i64)) -> bool {
        |x: (T, i64)| x.1 != 0
    }

    impl<A: Array> SmallVec<A> {
        #[inline]
        pub fn new() -> (r: Self)
            ensures r@ == Seq::<A::Item>::empty(),
        {
            SmallVec { repr: Repr::Empty }
        }

        pub fn with_capacity(capacity: usize) -> (r: Self)
            ensures r@ == Seq::<A::Item>::empty(),
        {
            if capacity > 2 { SmallVec { repr: Repr::Heap(Vec::with_capacity(capacity)) } } else { SmallVec { repr: Repr::Empty } }
        }

        /// The number of elements.
        #[inline]
        pub fn len(&self) -> (n: usize)
            ensures n == self@.len(),
        {
            match &self.repr {
                Repr::Empty => 0,
                Repr::One(_) => 1,
                Repr::Two(_) => 2,
                Repr::Heap(v) => v.len(),
            }
        }

        #[inline]
        pub fn is_empty(&self) -> (r: bool)
            ensures r == (self@.len() == 0),
        {
            self.len() == 0
        }

        /// The elements as a slice.
        #[inline]
        pub fn as_slice(&self) -> (r: &[A::Item])
            ensures r@ == self@,
        {
            match &self.repr {
                Repr::Empty => &[],
                Repr::One(a) => core::slice::from_ref(a),
                Repr::Two(arr) => arr.as_slice(),
                Repr::Heap(v) => v.as_slice(),
            }
        }

        /// Appends `x`: inline while there are at most two elements. [perf 2026-11-02] The heap,
        /// empty and one-element cases are inlined at the caller; the spill of two inline elements
        /// to the heap (an allocation) is out of line (`spill`), so that the common cases cost a
        /// few instructions and no call (perf.md §6.6).
        #[inline(always)]
        pub fn push(&mut self, x: A::Item)
            ensures self@ == old(self)@.push(x),
        {
            // in place on the heap (the common case for a longer batch); the representation
            // changes only from empty to one, one to two, two to the heap (spilled once, at
            // smallvec's growth: capacity four)
            if let Repr::Heap(v) = &mut self.repr { v.push(x); return; }
            if let Repr::Empty = &self.repr { self.repr = Repr::One(x); return; }
            if let Repr::One(_) = &self.repr {
                let mut r = Repr::Empty;
                core::mem::swap(&mut self.repr, &mut r);
                if let Repr::One(a) = r {
                    let arr = [a, x];
                    proof { assert(arr@ =~= seq![a].push(x)); }
                    self.repr = Repr::Two(arr);
                }
                return;
            }
            self.spill(x);
        }

        /// [perf 2026-11-02] Two inline elements and `x` move to the heap, at capacity four.
        #[inline(never)]
        fn spill(&mut self, x: A::Item)
            requires old(self).repr is Two,
            ensures self@ == old(self)@.push(x),
        {
            let mut r = Repr::Empty;
            core::mem::swap(&mut self.repr, &mut r);
            if let Repr::Two(arr) = r {
                let ghost a0 = arr@;
                let (a, b) = split2(arr);
                let mut v = Vec::with_capacity(4);
                v.push(a);
                v.push(b);
                v.push(x);
                proof { assert(v@ =~= a0.push(x)); }
                self.repr = Repr::Heap(v);
            }
        }

        /// Empties the vector (a heap buffer keeps its capacity).
        #[inline]
        pub fn clear(&mut self)
            ensures self@ == Seq::<A::Item>::empty(),
        {
            if let Repr::Heap(v) = &mut self.repr { v.clear(); } else { self.repr = Repr::Empty; }
        }

        /// Reserves room (a no-op inline).
        pub fn reserve(&mut self, additional: usize)
            ensures self@ == old(self)@,
        {
            if let Repr::Heap(v) = &mut self.repr { v.reserve(additional); }
        }

        /// The elements as a `Vec` (allocating for the inline cases), leaving the vector empty.
        fn take_vec(&mut self) -> (v: Vec<A::Item>)
            ensures v@ == old(self)@, self@ == Seq::<A::Item>::empty(),
        {
            let mut r = Repr::Empty;
            core::mem::swap(&mut self.repr, &mut r);
            match r {
                Repr::Empty => Vec::new(),
                Repr::One(a) => { let mut v = Vec::new(); v.push(a); proof { assert(v@ =~= seq![a]); } v }
                Repr::Two(arr) => Vec::from(arr),
                Repr::Heap(v) => v,
            }
        }

        pub fn into_vec(self) -> (r: Vec<A::Item>)
            ensures r@ == self@,
        {
            let mut s = self;
            s.take_vec()
        }

        /// `drain(..)`: hands out every element and leaves the vector empty (a heap buffer keeps
        /// its capacity; the inline elements are handed out without allocating).
        #[verifier::external_body]
        pub fn drain<'a>(&'a mut self, range: core::ops::RangeFull) -> (d: Drain<'a, A>)
            ensures
                self@ == Seq::<A::Item>::empty(),
                vstd::std_specs::iter::IteratorSpec::remaining(&d) == old(self)@,
                vstd::std_specs::iter::IteratorSpec::decrease(&d) is Some,
        {
            let inner = match std::mem::replace(&mut self.repr, Repr::Empty) {
                Repr::Empty => DrainInner::Inline(None, None),
                Repr::One(a) => DrainInner::Inline(Some(a), None),
                Repr::Two([a, b]) => DrainInner::Inline(Some(a), Some(b)),
                Repr::Heap(v) => {
                    self.repr = Repr::Heap(v);
                    match &mut self.repr { Repr::Heap(v) => DrainInner::Heap(v.drain(range)), _ => unreachable!() }
                }
            };
            Drain { inner }
        }

        /// `extend` of an arbitrary iterator: appends whatever it yields. For
        /// an iterator that obeys vstd's iterator laws (every iterator of
        /// the port does), the result is the old contents followed by the
        /// iterator's remaining elements.
        #[verifier::exec_allows_no_decreases_clause]
        pub fn extend<I: Iterator<Item = A::Item>>(&mut self, iterator: I)
            ensures
                self@.len() >= old(self)@.len(),
                forall|i: int| 0 <= i < old(self)@.len() ==> self@[i] == old(self)@[i],
                iterator.obeys_prophetic_iter_laws() ==> self@ == old(self)@ + iterator.remaining(),
        {
            let ghost it0 = iterator;
            let mut iterator = iterator;
            loop
                invariant
                    self@.len() >= old(self)@.len(),
                    forall|i: int| 0 <= i < old(self)@.len() ==> self@[i] == old(self)@[i],
                    it0.obeys_prophetic_iter_laws() ==> iterator.obeys_prophetic_iter_laws(),
                    it0.obeys_prophetic_iter_laws() ==> old(self)@ + it0.remaining() == self@ + iterator.remaining(),
                ensures
                    it0.obeys_prophetic_iter_laws() ==> self@ == old(self)@ + it0.remaining(),
            {
                let r = iterator.next();
                match r {
                    Some(x) => { self.push(x); }
                    None => {
                        proof {
                            if it0.obeys_prophetic_iter_laws() {
                                assert(iterator.remaining().len() == 0);
                                assert(self@ + iterator.remaining() =~= self@);
                            }
                        }
                        break;
                    }
                }
            }
        }

        /// `sort_unstable_by`: a permutation (what the comparator orders is
        /// stated in the caller's terms when a proof needs it, D3).
        #[verifier::external_body]
        pub fn sort_unstable_by<F: FnMut(&A::Item, &A::Item) -> core::cmp::Ordering>(&mut self, compare: F)
            ensures
                self@.len() == old(self)@.len(),
                self@.to_multiset() == old(self)@.to_multiset(),
                forall|i: int| 0 <= i < self@.len() ==> old(self)@.contains(#[trigger] self@[i]),
        {
            self.as_mut_slice_ext().sort_unstable_by(compare);
        }

        /// `sort_unstable_by(|x, y| x.0.cmp(&y.0))` on pairs: a permutation, sorted by the
        /// first component (by `Ord`'s `cmp_spec`, for a key type whose `cmp` is specified).
        #[verifier::external_body]
        pub fn sort_by_first_key<K: Ord, U>(&mut self)
            where A: Array<Item = (K, U)>,
            ensures
                self@.len() == old(self)@.len(),
                self@.to_multiset() == old(self)@.to_multiset(),
                forall|i: int| 0 <= i < self@.len() ==> old(self)@.contains(#[trigger] self@[i]),
                K::obeys_cmp_spec() ==> forall|i: int, j: int| 0 <= i < j < self@.len()
                    ==> (#[trigger] self@[i]).0.cmp_spec(&(#[trigger] self@[j]).0) != core::cmp::Ordering::Greater,
        {
            self.as_mut_slice_ext().sort_unstable_by(|x, y| x.0.cmp(&y.0));
        }

        /// `retain(|x| x.1 != 0)` on `(T, i64)` pairs: exactly the non-zero entries, in order.
        #[verifier::external_body]
        pub fn retain_nonzero<T>(&mut self)
            where A: Array<Item = (T, i64)>,
            ensures
                self@ == old(self)@.filter(nonzero_delta::<T>()),
        {
            self.retain_ext(|x| x.1 != 0);
        }

        /// `sort`: a permutation, as above.
        #[verifier::external_body]
        pub fn sort(&mut self)
            where A::Item: Ord,
            ensures
                self@.len() == old(self)@.len(),
                self@.to_multiset() == old(self)@.to_multiset(),
                forall|i: int| 0 <= i < self@.len() ==> old(self)@.contains(#[trigger] self@[i]),
        {
            self.as_mut_slice_ext().sort();
        }

        /// [D4] `retain(|x| !element.less_equal(x))`: exactly the entries the element does not
        /// dominate, in order (the same call, specified; `Antichain::insert`'s pass).
        #[verifier::external_body]
        pub fn retain_not_above(&mut self, element: &A::Item)
            where A::Item: crate::ports::timely::order::PartialOrder,
            ensures
                <A::Item as crate::ports::timely::order::PartialOrder>::obeys_order_spec()
                    ==> self@ == old(self)@.filter(|x: A::Item| !<A::Item as crate::ports::timely::order::PartialOrder>::spec_less_equal(element, &x)),
        {
            self.retain_ext(|x| !crate::ports::timely::order::PartialOrder::less_equal(element, x));
        }

        /// `retain`: keeps a subsequence (which one is the predicate's business).
        #[verifier::external_body]
        pub fn retain<F: FnMut(&A::Item) -> bool>(&mut self, f: F)
            ensures
                self@.len() <= old(self)@.len(),
                forall|i: int| 0 <= i < self@.len() ==> old(self)@.contains(#[trigger] self@[i]),
        {
            self.retain_ext(f);
        }

        /// `partition_point`: an index within bounds (where the predicate
        /// flips is the caller's business).
        #[verifier::external_body]
        pub fn partition_point<F: FnMut(&A::Item) -> bool>(&self, pred: F) -> (r: usize)
            ensures r <= self@.len(),
        {
            self.as_slice().partition_point(pred)
        }

        /// `pop`: the last element, if any.
        pub fn pop(&mut self) -> (r: Option<A::Item>)
            ensures
                old(self)@.len() == 0 ==> r is None && self@ == old(self)@,
                old(self)@.len() > 0 ==> r == Some(old(self)@.last()) && self@ == old(self)@.drop_last(),
        {
            let mut v = self.take_vec();
            let r = v.pop();
            *self = Self::from_vec(v);
            r
        }

        /// `insert(index, x)`: `x` at `index`, the rest shifted.
        pub fn insert(&mut self, index: usize, x: A::Item)
            requires index <= old(self)@.len(),
            ensures self@ == old(self)@.insert(index as int, x),
        {
            let mut v = self.take_vec();
            v.insert(index, x);
            *self = Self::from_vec(v);
        }

        /// The vector holding `v`'s elements (inline when there are at most two).
        pub fn from_vec(v: Vec<A::Item>) -> (r: Self)
            ensures r@ == v@,
        {
            let mut v = v;
            let n = v.len();
            if n == 0 {
                SmallVec { repr: Repr::Empty }
            } else if n == 1 {
                let ghost v0 = v@;
                let a = v.pop().unwrap();
                proof { assert(v0 =~= seq![a]); }
                SmallVec { repr: Repr::One(a) }
            } else if n == 2 {
                let ghost v0 = v@;
                let b = v.pop().unwrap();
                let a = v.pop().unwrap();
                let arr = [a, b];
                proof { assert(arr@ =~= v0); }
                SmallVec { repr: Repr::Two(arr) }
            } else {
                SmallVec { repr: Repr::Heap(v) }
            }
        }

        /// `SmallVec::from(&[T])` (the `From` impl is outside `verus!`).
        #[verifier::external_body]
        pub fn from_slice(s: &[A::Item]) -> (r: Self)
            where A::Item: Clone,
            ensures r@.len() == s@.len(),
        {
            Self::from_vec(s.to_vec())
        }
    }

    /// `Vec::drain(..)` for the plain `Vec`s of the ported sources
    /// (`MutableAntichain::frontier`), as `SmallVec::drain`.
    #[verifier::external_body]
    #[verifier::reject_recursive_types(T)]
    pub struct VecDrain<'a, T> {
        inner: std::vec::Drain<'a, T>,
    }

    impl<'a, T> vstd::std_specs::iter::IteratorSpecImpl for VecDrain<'a, T> {
        open spec fn obeys_prophetic_iter_laws(&self) -> bool {
            true
        }
        uninterp spec fn remaining(&self) -> Seq<Self::Item>;
        uninterp spec fn produces(&self) -> Seq<bool>;
        uninterp spec fn decrease(&self) -> Option<nat>;
        open spec fn peek(&self, index: int) -> Option<Self::Item> {
            None
        }
    }

    impl<'a, T> Iterator for VecDrain<'a, T> {
        type Item = T;
        #[verifier::external_body]
        fn next(&mut self) -> (ret: Option<T>) {
            self.inner.next()
        }
    }

    #[verifier::external_body]
    pub fn drain_vec<'a, T>(v: &'a mut Vec<T>) -> (d: VecDrain<'a, T>)
        ensures
            v@ == Seq::<T>::empty(),
            vstd::std_specs::iter::IteratorSpec::remaining(&d) == old(v)@,
            vstd::std_specs::iter::IteratorSpec::decrease(&d) is Some,
    {
        VecDrain { inner: v.drain(..) }
    }

    impl<T, const N: usize> SmallVec<[T; N]> {
        /// `SmallVec::from_buf(buf)`: the array's elements, in order. [P-2] Inline without a
        /// `Vec` for one or two elements (a message's stamp is built this way, once per
        /// message); trusted, as since D2 (the array is moved out element by element).
        #[verifier::external_body]
        #[inline]
        pub fn from_buf(buf: [T; N]) -> (r: Self)
            ensures r@ == buf@,
        {
            let mut it = buf.into_iter();
            let repr = match N {
                0 => Repr::Empty,
                1 => Repr::One(it.next().unwrap()),
                2 => { let a = it.next().unwrap(); let b = it.next().unwrap(); Repr::Two([a, b]) }
                _ => Repr::Heap(it.collect()),
            };
            SmallVec { repr }
        }
    }

    impl<K, const N: usize> SmallVec<[(K, i64); N]> {
        /// [P-2] `self[i].1 = d` (what `ChangeBatch::compact` wrote through `DerefMut` to the `Vec`).
        #[inline]
        pub fn set_delta(&mut self, i: usize, d: i64)
            requires i < old(self)@.len(),
            ensures self@ == old(self)@.update(i as int, (old(self)@[i as int].0, d)),
        {
            // in place
            match &mut self.repr {
                Repr::Empty => {}
                Repr::One(a) => { a.1 = d; }
                Repr::Two(arr) => { arr[i].1 = d; }
                Repr::Heap(v) => { v[i].1 = d; }
            }
            proof { assert(self@ =~= old(self)@.update(i as int, (old(self)@[i as int].0, d))); }
        }
    }

    impl<A: Array> Deref for SmallVec<A> {
        type Target = [A::Item];
        #[inline]
        fn deref(&self) -> (r: &[A::Item])
            ensures r@ == self@,
        {
            self.as_slice()
        }
    }

    impl<A: Array> Default for SmallVec<A> {
        fn default() -> (r: Self)
            ensures r@ == Seq::<A::Item>::empty(),
        {
            Self::new()
        }
    }

    // Stated over arrays rather than `A::Item: Clone`: Verus does not resolve
    // a bound on an associated-type projection at the call sites.
    impl<T: Clone, const N: usize> Clone for SmallVec<[T; N]> {
        fn clone(&self) -> (r: Self)
            ensures
                r@.len() == self@.len(),
                forall|i: int| 0 <= i < self@.len() ==> cloned::<T>(self@[i], #[trigger] r@[i]),
        {
            match &self.repr {
                Repr::Empty => SmallVec { repr: Repr::Empty },
                Repr::One(a) => {
                    let c = a.clone();
                    let r = SmallVec { repr: Repr::One(c) };
                    proof { assert(r@ =~= seq![c]); }
                    r
                }
                Repr::Two(arr) => {
                    let c0 = arr[0].clone();
                    let c1 = arr[1].clone();
                    let out = [c0, c1];
                    let r = SmallVec { repr: Repr::Two(out) };
                    proof {
                        assert(out@[0] == c0 && out@[1] == c1);
                        assert forall|i: int| 0 <= i < self@.len() implies cloned::<T>(self@[i], #[trigger] r@[i]) by {
                            if i == 0 { assert(r@[0] == c0); } else { assert(r@[1] == c1); }
                        }
                    }
                    r
                }
                // [perf 2026-11-03] at most two elements clone into the inline representation, as the
                // crate's `clone` (from the slice) does: no allocation (perf.md §6.8)
                Repr::Heap(v) => {
                    if v.len() == 0 {
                        SmallVec { repr: Repr::Empty }
                    } else if v.len() == 1 {
                        let c = v[0].clone();
                        let r = SmallVec { repr: Repr::One(c) };
                        proof { assert(r@ =~= seq![c]); }
                        r
                    } else if v.len() == 2 {
                        let c0 = v[0].clone();
                        let c1 = v[1].clone();
                        let out = [c0, c1];
                        let r = SmallVec { repr: Repr::Two(out) };
                        proof {
                            assert(out@[0] == c0 && out@[1] == c1);
                            assert forall|i: int| 0 <= i < self@.len() implies cloned::<T>(self@[i], #[trigger] r@[i]) by {
                                if i == 0 { assert(r@[0] == c0); } else { assert(r@[1] == c1); }
                            }
                        }
                        r
                    } else {
                        SmallVec { repr: Repr::Heap(v.clone()) }
                    }
                }
            }
        }
    }

    } // verus!

    // [P-2] The iterators' runtime state and the in-place helpers the trusted bodies above use.
    enum DrainInner<'a, T> {
        Inline(Option<T>, Option<T>),
        Heap(std::vec::Drain<'a, T>),
    }

    impl<'a, T> DrainInner<'a, T> {
        #[inline]
        fn next(&mut self) -> Option<T> {
            match self {
                DrainInner::Inline(a, b) => if a.is_some() { a.take() } else { b.take() },
                DrainInner::Heap(d) => d.next(),
            }
        }
    }

    enum IntoIterInner<T> {
        Inline(Option<T>, Option<T>),
        Heap(std::vec::IntoIter<T>),
    }

    impl<T> IntoIterInner<T> {
        #[inline]
        fn next(&mut self) -> Option<T> {
            match self {
                IntoIterInner::Inline(a, b) => if a.is_some() { a.take() } else { b.take() },
                IntoIterInner::Heap(d) => d.next(),
            }
        }
    }

    impl<A: Array> SmallVec<A> {
        fn as_mut_slice_ext(&mut self) -> &mut [A::Item] {
            match &mut self.repr {
                Repr::Empty => &mut [],
                Repr::One(a) => core::slice::from_mut(a),
                Repr::Two(arr) => &mut arr[..],
                Repr::Heap(v) => &mut v[..],
            }
        }

        fn retain_ext<F: FnMut(&A::Item) -> bool>(&mut self, mut f: F) {
            // [perf 2026-11-02] the predicate is asked once per element, in order, by reference;
            // the inline representation is rebuilt only when an element goes (perf.md §6.6)
            let (k0, k1) = match &mut self.repr {
                Repr::Heap(v) => { v.retain(|x| f(x)); return; }
                Repr::Empty => return,
                Repr::One(a) => { if f(a) { return; } (false, false) }
                Repr::Two(arr) => {
                    let k0 = f(&arr[0]);
                    let k1 = f(&arr[1]);
                    if k0 && k1 { return; }
                    (k0, k1)
                }
            };
            self.repr = match std::mem::replace(&mut self.repr, Repr::Empty) {
                Repr::Two([a, b]) => match (k0, k1) {
                    (true, false) => Repr::One(a),
                    (false, true) => Repr::One(b),
                    _ => Repr::Empty,
                },
                _ => Repr::Empty,
            };
        }
    }

    // The remaining trait surface the ported sources use outside the
    // verified region (equality, comparison, hashing, construction from
    // iterators and slices, iteration by value). Each compares or hashes
    // the elements as a slice, as `Vec` does.

    impl<A: Array> std::fmt::Debug for SmallVec<A>
    where
        A::Item: std::fmt::Debug,
    {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            self.as_slice().fmt(f)
        }
    }

    impl<A: Array> PartialEq for SmallVec<A>
    where
        A::Item: PartialEq,
    {
        fn eq(&self, other: &Self) -> bool {
            self.as_slice() == other.as_slice()
        }
    }

    impl<A: Array> Eq for SmallVec<A> where A::Item: Eq {}

    impl<A: Array> PartialOrd for SmallVec<A>
    where
        A::Item: PartialOrd,
    {
        fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
            self.as_slice().partial_cmp(other.as_slice())
        }
    }

    impl<A: Array> Ord for SmallVec<A>
    where
        A::Item: Ord,
    {
        fn cmp(&self, other: &Self) -> std::cmp::Ordering {
            self.as_slice().cmp(other.as_slice())
        }
    }

    impl<A: Array> std::hash::Hash for SmallVec<A>
    where
        A::Item: std::hash::Hash,
    {
        fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
            self.as_slice().hash(state)
        }
    }

    impl<A: Array> std::iter::FromIterator<A::Item> for SmallVec<A> {
        fn from_iter<I: IntoIterator<Item = A::Item>>(iter: I) -> Self {
            Self::from_vec(Vec::from_iter(iter))
        }
    }

    impl<'a, A: Array> From<&'a [A::Item]> for SmallVec<A>
    where
        A::Item: Clone,
    {
        fn from(s: &'a [A::Item]) -> Self {
            Self::from_vec(s.to_vec())
        }
    }

    impl<A: Array> IntoIterator for SmallVec<A> {
        type Item = A::Item;
        type IntoIter = IntoIter<A>;
        fn into_iter(self) -> IntoIter<A> {
            let inner = match self.repr {
                Repr::Empty => IntoIterInner::Inline(None, None),
                Repr::One(a) => IntoIterInner::Inline(Some(a), None),
                Repr::Two([a, b]) => IntoIterInner::Inline(Some(a), Some(b)),
                Repr::Heap(v) => IntoIterInner::Heap(v.into_iter()),
            };
            IntoIter { inner }
        }
    }

    impl<'a, A: Array> IntoIterator for &'a SmallVec<A> {
        type Item = &'a A::Item;
        type IntoIter = std::slice::Iter<'a, A::Item>;
        fn into_iter(self) -> Self::IntoIter {
            self.as_slice().iter()
        }
    }
}

// ---------------------------------------------------------------------
// itertools (T14): peeking_take_while on Peekable
// ---------------------------------------------------------------------

pub mod itertools {
    use std::iter::Peekable;

    /// The one `Itertools` method the progress module uses.
    pub trait Itertools: Iterator {
        fn peeking_take_while<F>(&mut self, accept: F) -> PeekingTakeWhile<'_, Self, F>
        where
            Self: Sized,
            F: FnMut(&Self::Item) -> bool;
    }

    impl<I: Iterator> Itertools for Peekable<I> {
        fn peeking_take_while<F>(&mut self, accept: F) -> PeekingTakeWhile<'_, Self, F>
        where
            F: FnMut(&Self::Item) -> bool,
        {
            PeekingTakeWhile { iter: self, accept }
        }
    }

    /// Yields elements while `accept` holds, without consuming the first rejected one.
    pub struct PeekingTakeWhile<'a, I: 'a, F> {
        iter: &'a mut I,
        accept: F,
    }

    impl<'a, I: Iterator, F> Iterator for PeekingTakeWhile<'a, Peekable<I>, F>
    where
        F: FnMut(&I::Item) -> bool,
    {
        type Item = I::Item;
        fn next(&mut self) -> Option<I::Item> {
            let accept = &mut self.accept;
            if self.iter.peek().map(|x| accept(x)).unwrap_or(false) {
                self.iter.next()
            } else {
                None
            }
        }
    }
}

// ---------------------------------------------------------------------
// logging (T1): the event types; loggers that log nothing
// ---------------------------------------------------------------------

pub mod timely_container {
    /// `timely_container::CapacityContainerBuilder`, a type-level tag here.
    #[derive(Debug, Default, Clone, Copy)]
    pub struct CapacityContainerBuilder<C>(pub std::marker::PhantomData<C>);
}

pub mod logging_core {
    /// `timely_logging::Logger<CB>`: `log` does nothing in the port.
    pub struct Logger<CB> {
        _marker: std::marker::PhantomData<CB>,
    }

    impl<CB> Clone for Logger<CB> {
        fn clone(&self) -> Self {
            Logger { _marker: std::marker::PhantomData }
        }
    }

    impl<CB> Logger<CB> {
        pub fn new() -> Self {
            Logger { _marker: std::marker::PhantomData }
        }
        pub fn log<T>(&self, _event: T) {}
        pub fn log_many<I: IntoIterator>(&self, _events: I) {}
        pub fn flush(&self) {}
    }

    /// `timely_logging::TypedLogger<CB, T>`: a `Logger` whose events convert into `T`.
    pub struct TypedLogger<CB, T> {
        inner: Logger<CB>,
        _marker: std::marker::PhantomData<T>,
    }

    impl<CB, T> Clone for TypedLogger<CB, T> {
        fn clone(&self) -> Self {
            TypedLogger { inner: self.inner.clone(), _marker: std::marker::PhantomData }
        }
    }

    impl<CB, T> TypedLogger<CB, T> {
        pub fn log<S: Into<T>>(&self, _event: S) {}
        pub fn log_many<S: Into<T>, I: IntoIterator<Item = S>>(&self, _events: I) {}
        pub fn flush(&self) {}
    }

    impl<CB, T> From<Logger<CB>> for TypedLogger<CB, T> {
        fn from(inner: Logger<CB>) -> Self {
            TypedLogger { inner, _marker: std::marker::PhantomData }
        }
    }
}

pub mod timely_logging {
    pub use super::logging_core::{Logger, TypedLogger};
}

pub mod logging {
    //! Mirrors the parts of timely/src/logging.rs the progress module touches.
    use std::time::Duration;
    use super::timely_container::CapacityContainerBuilder;

    pub type WorkerIdentifier = usize;
    pub type TimelyEventBuilder = CapacityContainerBuilder<Vec<(Duration, TimelyEvent)>>;
    pub type TimelyLogger = super::logging_core::TypedLogger<TimelyEventBuilder, TimelyEvent>;
    pub type TimelyProgressEventBuilder<T> = CapacityContainerBuilder<Vec<(Duration, TimelyProgressEvent<T>)>>;
    pub type TimelyProgressLogger<T> = super::logging_core::Logger<TimelyProgressEventBuilder<T>>;
    pub type TimelySummaryEventBuilder<TS> = CapacityContainerBuilder<Vec<(Duration, OperatesSummaryEvent<TS>)>>;
    pub type TimelySummaryLogger<TS> = super::logging_core::Logger<TimelySummaryEventBuilder<TS>>;

    /// The creation of an `Operate` implementor.
    #[derive(Debug, Clone, Hash, Eq, PartialEq, Ord, PartialOrd)]
    pub struct OperatesEvent {
        pub id: usize,
        pub addr: Vec<usize>,
        pub name: String,
    }

    /// The summary of an operator's internal connectivity.
    #[derive(Debug, Clone, Eq, PartialEq)]
    pub struct OperatesSummaryEvent<TS> {
        pub id: usize,
        pub summary: Vec<crate::ports::timely::progress::operate::PortConnectivity<TS>>,
    }

    /// Send or receive of progress information.
    #[derive(Debug, Clone, Hash, Eq, PartialEq, Ord, PartialOrd)]
    pub struct TimelyProgressEvent<T> {
        pub is_send: bool,
        pub source: usize,
        pub channel: usize,
        pub seq_no: usize,
        pub identifier: usize,
        pub messages: Vec<(usize, usize, T, i64)>,
        pub internal: Vec<(usize, usize, T, i64)>,
    }

    /// Progress pushed to an operator.
    #[derive(Debug, Clone, Hash, Eq, PartialEq, Ord, PartialOrd)]
    pub struct PushProgressEvent {
        pub op_id: usize,
    }

    #[derive(Debug, Clone, Copy, Hash, Eq, PartialEq, Ord, PartialOrd)]
    pub enum StartStop {
        Start,
        Stop,
    }

    /// An operator was scheduled or finished.
    #[derive(Debug, Clone, Hash, Eq, PartialEq, Ord, PartialOrd)]
    pub struct ScheduleEvent {
        pub id: usize,
        pub start_stop: StartStop,
    }

    impl ScheduleEvent {
        pub fn start(id: usize) -> Self {
            ScheduleEvent { id, start_stop: StartStop::Start }
        }
        pub fn stop(id: usize) -> Self {
            ScheduleEvent { id, start_stop: StartStop::Stop }
        }
    }

    /// An operator shut down.
    #[derive(Debug, Clone, Hash, Eq, PartialEq, Ord, PartialOrd)]
    pub struct ShutdownEvent {
        pub id: usize,
    }

    #[derive(Debug, Clone, Copy, Hash, Eq, PartialEq, Ord, PartialOrd)]
    pub enum CommChannelKind {
        Progress,
        Data,
    }

    /// A communication channel was created.
    #[derive(Debug, Clone, Hash, Eq, PartialEq, Ord, PartialOrd)]
    pub struct CommChannelsEvent {
        pub identifier: usize,
        pub kind: CommChannelKind,
    }

    /// The events timely's logger accepts (the variants the progress module produces).
    #[derive(Debug, Clone, Hash, Eq, PartialEq, Ord, PartialOrd)]
    pub enum TimelyEvent {
        Operates(OperatesEvent),
        PushProgress(PushProgressEvent),
        Schedule(ScheduleEvent),
        Shutdown(ShutdownEvent),
        CommChannels(CommChannelsEvent),
    }

    impl From<OperatesEvent> for TimelyEvent {
        fn from(v: OperatesEvent) -> TimelyEvent { TimelyEvent::Operates(v) }
    }
    impl From<PushProgressEvent> for TimelyEvent {
        fn from(v: PushProgressEvent) -> TimelyEvent { TimelyEvent::PushProgress(v) }
    }
    impl From<ScheduleEvent> for TimelyEvent {
        fn from(v: ScheduleEvent) -> TimelyEvent { TimelyEvent::Schedule(v) }
    }
    impl From<ShutdownEvent> for TimelyEvent {
        fn from(v: ShutdownEvent) -> TimelyEvent { TimelyEvent::Shutdown(v) }
    }
    impl From<CommChannelsEvent> for TimelyEvent {
        fn from(v: CommChannelsEvent) -> TimelyEvent { TimelyEvent::CommChannels(v) }
    }
}

// ---------------------------------------------------------------------
// communication (T13 / G2): the Push and Pull traits
// ---------------------------------------------------------------------

pub mod communication {
    use vstd::prelude::*;

    // [D6] Inside `verus!`, so that a verified pusher (`pushers::Counter`) can implement it.
    verus! {
    /// timely_communication's `Push`.
    pub trait Push<T> {
        /// Pushes `element` with the opportunity to take ownership.
        fn push(&mut self, element: &mut Option<T>);
        /// Pushes `element` and drops any resulting resources.
        #[inline]
        fn send(&mut self, element: T) {
            self.push(&mut Some(element));
        }
        /// Pushes `None`, conventionally signalling a flush.
        #[inline]
        fn done(&mut self) {
            self.push(&mut None);
        }
    }
    } // verus!

    /// [D6] timely_communication's `Bytesable` (the message encoding; T30).
    pub trait Bytesable {
        fn from_bytes(bytes: super::bytes::arc::Bytes) -> Self;
        fn length_in_bytes(&self) -> usize;
        fn into_bytes<W: ::std::io::Write>(&self, writer: &mut W);
    }

    /// timely_communication's `Pull`.
    pub trait Pull<T> {
        /// Pulls an element and provides the opportunity to take ownership.
        fn pull(&mut self) -> &mut Option<T>;
        /// Takes an `Option<T>` and leaves `None` behind.
        #[inline]
        fn recv(&mut self) -> Option<T> {
            self.pull().take()
        }
    }
}

// ---------------------------------------------------------------------
// scheduling (G8): Schedule, and an activation tracker
// ---------------------------------------------------------------------

pub mod scheduling {
    use vstd::prelude::*;

    verus! {

    /// timely's `Schedule`: a schedulable unit (an operator or a scope).
    /// [D2, T13] Inside `verus!` so a `Box<dyn Schedule>` child can be held
    /// and called by verified code; the trait carries no contract (a child's
    /// `schedule` is external operator code: the operator contract G5 is
    /// stated at D3).
    pub trait Schedule {
        /// A descriptive name for the operator.
        fn name(&self) -> &str;
        /// An address identifying the operator.
        fn path(&self) -> &[usize];
        /// Schedules the operator, receives `true` if it is incomplete.
        fn schedule(&mut self) -> bool;
    }

    /// [D2, T13] The scope's handle on the worker's `Activations`
    /// (`Rc<RefCell<Activations>>`), opaque to the verifier. `bound()` is the
    /// number of children of the scope at the handle's path: the activations
    /// name children of this scope only (G8, trusted).
    #[verifier::external_body]
    pub struct ActivationsCell {
        inner: std::rc::Rc<std::cell::RefCell<activate::Activations>>,
    }

    impl ActivationsCell {
        pub uninterp spec fn bound(&self) -> int;

        /// `activations.borrow_mut().activate(path)`.
        #[verifier::external_body]
        pub fn activate(&self, path: &[usize]) {
            self.inner.borrow_mut().activate(path)
        }

        /// `activations.borrow_mut().for_extensions(path, |index| heap.push(Reverse(index)))`:
        /// the extensions are children of this scope.
        #[verifier::external_body]
        pub fn for_extensions_into(&self, path: &[usize], heap: &mut super::collections::BinaryHeap<super::collections::Reverse<usize>>)
            ensures
                forall|i: int| 0 <= i < heap@.len() ==> old(heap)@.contains(#[trigger] heap@[i]) || (heap@[i].0 as int) < self.bound(),
        {
            self.inner.borrow_mut().for_extensions(path, |index| heap.push(super::collections::Reverse(index)))
        }
    }

    } // verus!

    verus! {

    /// [D2, T13] A scope's address, `Rc<[usize]>` in timely (an `Rc` of an
    /// unsized slice, which Verus does not model), opaque to the verifier.
    #[verifier::external_body]
    pub struct PathRc {
        inner: std::rc::Rc<[usize]>,
    }

    impl PathRc {
        /// `&path[..]`.
        #[verifier::external_body]
        pub fn as_slice(&self) -> &[usize] {
            &self.inner[..]
        }
    }

    } // verus!

    // (plain Rust: the constructors take the `Rc` types Verus does not know)
    impl ActivationsCell {
        pub fn new(inner: std::rc::Rc<std::cell::RefCell<activate::Activations>>) -> Self {
            ActivationsCell { inner }
        }
    }

    impl PathRc {
        pub fn new(inner: std::rc::Rc<[usize]>) -> Self {
            PathRc { inner }
        }
        pub fn rc(&self) -> std::rc::Rc<[usize]> {
            std::rc::Rc::clone(&self.inner)
        }
    }

    pub use self::activate::Activations;

    pub mod activate {
        /// timely's `Activations` (scheduling/activate.rs) with the same
        /// `activate` / `advance` / `for_extensions` logic, copied verbatim;
        /// only the inter-thread channel and the timer queue (which the
        /// progress module never touches) are left out. The subgraph's
        /// child-scheduling order depends on this logic, so the shim keeps
        /// it rather than approximating it.
        #[derive(Debug, Default)]
        pub struct Activations {
            clean: usize,
            /// `(offset, length)`
            bounds: Vec<(usize, usize)>,
            slices: Vec<usize>,
            buffer: Vec<usize>,
        }

        impl Activations {
            /// Creates a new activation tracker.
            pub fn new() -> Self {
                Self {
                    clean: 0,
                    bounds: Vec::new(),
                    slices: Vec::new(),
                    buffer: Vec::new(),
                }
            }

            /// Activates the task addressed by `path`.
            pub fn activate(&mut self, path: &[usize]) {
                self.bounds.push((self.slices.len(), path.len()));
                self.slices.extend(path);
            }

            /// Discards the current active set and presents the next active set.
            pub fn advance(&mut self) {

                self.bounds.drain(.. self.clean);

                {   // Scoped, to allow borrow to drop.
                    let slices = &self.slices[..];
                    self.bounds.sort_unstable_by_key(|x| &slices[x.0 .. (x.0 + x.1)]);
                    self.bounds.dedup_by_key(|x| &slices[x.0 .. (x.0 + x.1)]);
                }

                // Compact the slices.
                self.buffer.clear();
                for (offset, length) in self.bounds.iter_mut() {
                    self.buffer.extend(&self.slices[*offset .. (*offset + *length)]);
                    *offset = self.buffer.len() - *length;
                }
                ::std::mem::swap(&mut self.buffer, &mut self.slices);

                self.clean = self.bounds.len();
            }

            /// Maps a function across activated paths.
            pub fn map_active(&self, logic: impl Fn(&[usize])) {
                for (offset, length) in self.bounds.iter() {
                    logic(&self.slices[*offset .. (*offset + *length)]);
                }
            }

            /// Sets as active any symbols that follow `path`.
            pub fn for_extensions(&self, path: &[usize], mut action: impl FnMut(usize)) {

                let position =
                self.bounds[..self.clean]
                    .binary_search_by_key(&path, |x| &self.slices[x.0 .. (x.0 + x.1)]);
                let position = match position {
                    Ok(x) => x,
                    Err(x) => x,
                };

                let mut previous = None;
                self.bounds
                    .iter()
                    .cloned()
                    .skip(position)
                    .map(|(offset, length)| &self.slices[offset .. (offset + length)])
                    .take_while(|x| x.starts_with(path))
                    .for_each(|x| {
                        // push non-empty, non-duplicate extensions.
                        if let Some(extension) = x.get(path.len()) {
                            if previous != Some(*extension) {
                                action(*extension);
                                previous = Some(*extension);
                            }
                        }
                    });
            }
        }
    }
}

// ---------------------------------------------------------------------
// sharing (T13): the Rc<RefCell<_>> cells between a scope and its children
// ---------------------------------------------------------------------

// [D2] A subgraph and its children share `SharedProgress` and message-count
// batches through `Rc<RefCell<_>>`. The verified side holds them as opaque
// cells; `borrow_mut` hands out a guard whose `Deref` / `DerefMut` expose
// the contents to the verifier for the borrow's duration, with the cell's
// structural shape (fixed at construction, never resized by anyone: G5,
// trusted) and well-formedness of the batches (every writer keeps it: the
// verified scope by proof, the child operators by G5).
pub mod sharing {
    use std::rc::Rc;
    use std::cell::{RefCell, RefMut};
    use vstd::prelude::*;
    use super::super::progress::ChangeBatch;
    use super::super::progress::operate::SharedProgress;
    use super::super::progress::Timestamp;
    use super::super::alpha::{zmset_of, zmset_step, abs_sum, abs_i64, key_laws};
    use crate::protocol::Timely::zmset::ZMset;

    verus! {

    /// `Rc<RefCell<SharedProgress<T>>>`.
    #[verifier::external_body]
    #[verifier::reject_recursive_types(T)]
    pub struct SharedProgressCell<T: Timestamp> {
        inner: Rc<RefCell<SharedProgress<T>>>,
    }

    /// A `RefMut<SharedProgress<T>>`.
    #[verifier::external_body]
    #[verifier::reject_recursive_types(T)]
    pub struct SharedProgressGuard<'a, T: Timestamp> {
        inner: RefMut<'a, SharedProgress<T>>,
    }

    impl<T: Timestamp> SharedProgressCell<T> {
        /// The number of inputs (frontiers / consumeds) the contents carry.
        pub uninterp spec fn inputs(&self) -> int;
        /// The number of outputs (internals / produceds) the contents carry.
        pub uninterp spec fn outputs(&self) -> int;

        #[verifier::external_body]
        pub fn new(x: SharedProgress<T>) -> (r: Self)
            requires x.wf(), x.consumeds@.len() == x.frontiers@.len(), x.produceds@.len() == x.internals@.len(),
            ensures r.inputs() == x.frontiers@.len(), r.outputs() == x.internals@.len(),
        {
            SharedProgressCell { inner: Rc::new(RefCell::new(x)) }
        }

        /// `Rc::clone`: the same contents.
        #[verifier::external_body]
        pub fn clone_handle(&self) -> (r: Self)
            ensures r.inputs() == self.inputs(), r.outputs() == self.outputs(),
        {
            SharedProgressCell { inner: Rc::clone(&self.inner) }
        }

        /// `borrow_mut()`.
        #[verifier::external_body]
        pub fn borrow_mut<'a>(&'a self) -> (g: SharedProgressGuard<'a, T>)
            ensures g.inputs() == self.inputs(), g.outputs() == self.outputs(),
        {
            SharedProgressGuard { inner: self.inner.borrow_mut() }
        }
    }

    impl<'a, T: Timestamp> SharedProgressGuard<'a, T> {
        pub uninterp spec fn inputs(&self) -> int;
        pub uninterp spec fn outputs(&self) -> int;

        /// What the guard exposes: the shape and the batches' well-formedness.
        pub open spec fn exposes(&self, sp: SharedProgress<T>) -> bool {
            &&& sp.wf()
            &&& sp.frontiers@.len() == self.inputs()
            &&& sp.consumeds@.len() == self.inputs()
            &&& sp.internals@.len() == self.outputs()
            &&& sp.produceds@.len() == self.outputs()
        }
    }

    impl<'a, T: Timestamp> core::ops::Deref for SharedProgressGuard<'a, T> {
        type Target = SharedProgress<T>;
        #[verifier::external_body]
        fn deref(&self) -> (r: &SharedProgress<T>)
            ensures self.exposes(*r),
        {
            &*self.inner
        }
    }

    impl<'a, T: Timestamp> core::ops::DerefMut for SharedProgressGuard<'a, T> {
        #[verifier::deprecated_postcondition_mut_ref_style(false)]
        #[verifier::external_body]
        fn deref_mut(&mut self) -> (r: &mut SharedProgress<T>)
            ensures old(self).exposes(*r), final(self).inputs() == old(self).inputs(), final(self).outputs() == old(self).outputs(),
        {
            &mut *self.inner
        }
    }

    /// `Rc<RefCell<ChangeBatch<T>>>` (the message counts entering a scope).
    #[verifier::external_body]
    #[verifier::reject_recursive_types(T)]
    pub struct SharedBatchCell<T> {
        inner: Rc<RefCell<ChangeBatch<T>>>,
    }

    #[verifier::external_body]
    #[verifier::reject_recursive_types(T)]
    pub struct SharedBatchGuard<'a, T> {
        inner: RefMut<'a, ChangeBatch<T>>,
    }

    impl<T> SharedBatchCell<T> {
        #[verifier::external_body]
        pub fn borrow_mut<'a>(&'a self) -> (g: SharedBatchGuard<'a, T>) {
            SharedBatchGuard { inner: self.inner.borrow_mut() }
        }
    }

    // [D2/D3, G7] The shared batch is only ever touched through `ChangeBatch`'s methods (by the
    // scope and by the operators' input handles), so it carries the type's invariants `wf` and
    // (for a key type) `wf_ord`; stated here, as the cell is trusted.
    impl<'a, T: Ord> core::ops::Deref for SharedBatchGuard<'a, T> {
        type Target = ChangeBatch<T>;
        #[verifier::external_body]
        fn deref(&self) -> (r: &ChangeBatch<T>)
            ensures r.wf(), r.wf_ord(),
        {
            &*self.inner
        }
    }

    impl<'a, T: Ord> core::ops::DerefMut for SharedBatchGuard<'a, T> {
        #[verifier::deprecated_postcondition_mut_ref_style(false)]
        #[verifier::external_body]
        fn deref_mut(&mut self) -> (r: &mut ChangeBatch<T>)
            ensures r.wf(), r.wf_ord(),
        {
            &mut *self.inner
        }
    }


    /// [D6, T32] `Rc<RefCell<ChangeBatch<T>>>` as a push counter's `produced` cell
    /// (`pushers::Counter`), with the semantics of vstd's `InvCell`: the cell carries a ghost
    /// component, `pending` (records forwarded since the last forwarded flush), and a fixed
    /// invariant, `count_inv`, that holds whenever the cell is not borrowed. A borrow yields a
    /// guard satisfying it; `release` ends the borrow and requires it again. Trusted: that the
    /// `RefCell`'s dynamic borrow discipline makes the guard the batch's only writer while it is
    /// live (as for `SharedBatchCell`), and that every writer of the cell goes through a guard.
    #[verifier::external_body]
    #[verifier::reject_recursive_types(T)]
    pub struct CountCell<T> {
        inner: Rc<RefCell<ChangeBatch<T>>>,
    }

    #[verifier::external_body]
    #[verifier::reject_recursive_types(T)]
    pub struct CountGuard<'a, T> {
        inner: RefMut<'a, ChangeBatch<T>>,
    }

    /// [D6] The counter's invariant, the premise of its flush gate ("only propagate `None` if
    /// dirty (indicates flush)"): the counts are non-negative, and while forwarded records await
    /// a flush, some count is positive. Stated under exactness and the key laws, as every
    /// `ChangeBatch` contract is (the headroom story, D3).
    pub open spec fn count_inv<T: Ord>(b: ChangeBatch<T>, pending: bool) -> bool {
        &&& b.wf() && b.wf_ord()
        &&& b.exact() && key_laws::<T>() ==> zmset_of(b@).nonneg()
        &&& pending && b.exact() && key_laws::<T>() ==> exists|t: T| #[trigger] zmset_of(b@).zcount(t) > 0
    }

    impl<T: Ord> CountCell<T> {
        /// A cell holding `batch`, nothing pending.
        #[verifier::external_body]
        pub fn from_batch(batch: ChangeBatch<T>) -> (r: Self)
            requires count_inv(batch, false),
        {
            CountCell { inner: Rc::new(RefCell::new(batch)) }
        }

        /// `borrow_mut()`: the invariant holds of what the guard sees.
        #[verifier::external_body]
        pub fn borrow_mut<'a>(&'a self) -> (g: CountGuard<'a, T>)
            ensures count_inv(g.batch(), g.pending()),
        {
            CountGuard { inner: self.inner.borrow_mut() }
        }

    }

    impl<'a, T: Ord> CountGuard<'a, T> {
        pub uninterp spec fn batch(&self) -> ChangeBatch<T>;
        pub uninterp spec fn pending(&self) -> bool;

        /// `ChangeBatch::update` through the guard (the contract is that method's).
        #[verifier::external_body]
        pub fn update(&mut self, item: T, value: i64)
            requires old(self).batch().wf(), old(self).batch().wf_ord(),
            ensures self.batch().wf(), self.batch().wf_ord(), self.pending() == old(self).pending(),
                self.batch().exact() == (old(self).batch().exact() && abs_sum(old(self).batch()@) + abs_i64(value) <= i64::MAX),
                self.batch().exact() && key_laws::<T>() ==> zmset_of(self.batch()@) == zmset_step(zmset_of(old(self).batch()@), (item, value)),
        {
            self.inner.update(item, value)
        }

        /// `ChangeBatch::is_empty` through the guard (the contract is that method's).
        #[verifier::external_body]
        pub fn is_empty(&mut self) -> (r: bool)
            requires old(self).batch().wf(), old(self).batch().wf_ord(),
            ensures self.batch().wf(), self.batch().wf_ord(), self.pending() == old(self).pending(),
                self.batch().exact() == old(self).batch().exact(),
                self.batch().exact() && key_laws::<T>() ==> zmset_of(self.batch()@) == zmset_of(old(self).batch()@),
                r && self.batch().exact() && key_laws::<T>() ==> zmset_of(old(self).batch()@) == ZMset::<T>::empty(),
        {
            self.inner.is_empty()
        }

        /// [D6] Ghost: set the cell's `pending` component (no runtime effect).
        #[verifier::external_body]
        pub fn set_pending(&mut self, pending: Ghost<bool>)
            ensures self.batch() == old(self).batch(), self.pending() == pending@,
        {
        }

        /// Ends the borrow (the guard's drop, made explicit): the invariant must hold again.
        #[verifier::external_body]
        pub fn release(self)
            requires count_inv(self.batch(), self.pending()),
        {
        }
    }
    } // verus!

    // [D6] `RefCell` in a signature: outside `verus!`.
    impl<T: Ord> CountCell<T> {
        /// The `Rc` itself, for the builders that clone it.
        pub fn rc(&self) -> &Rc<RefCell<ChangeBatch<T>>> {
            &self.inner
        }
    }

    // (plain Rust: conversions to and from the `Rc<RefCell<_>>` Verus does not know;
    // used by the trusted constructors and the child interface)
    impl<T: Timestamp> SharedProgressCell<T> {
        pub fn from_rc(inner: Rc<RefCell<SharedProgress<T>>>) -> Self {
            SharedProgressCell { inner }
        }
        pub fn into_rc(self) -> Rc<RefCell<SharedProgress<T>>> {
            self.inner
        }
        pub fn rc(&self) -> Rc<RefCell<SharedProgress<T>>> {
            Rc::clone(&self.inner)
        }
    }

    impl<T> SharedBatchCell<T> {
        pub fn from_rc(inner: Rc<RefCell<ChangeBatch<T>>>) -> Self {
            SharedBatchCell { inner }
        }
    }
}

// ---------------------------------------------------------------------
// worker: the methods the progress module calls on `Worker`
// ---------------------------------------------------------------------

pub mod worker {
    use std::rc::Rc;
    use std::cell::RefCell;
    use std::collections::VecDeque;
    use super::communication::{Push, Pull};
    use super::scheduling::Activations;

    use vstd::prelude::*;

    verus! {

    /// timely's `ProgressMode`. [D2] Inside `verus!` (the subgraph compares it).
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum ProgressMode {
        /// Eagerly transmit all progress updates produced by a worker.
        Eager,
        /// Delay transmission of progress updates until any could cause a change.
        Demand,
    }

    } // verus!

    /// The configuration the progress module reads.
    #[derive(Debug, Clone)]
    pub struct Config {
        pub progress_mode: ProgressMode,
    }

    /// The slice of timely's `Worker` the progress module touches.
    pub struct Worker {
        index: usize,
        peers: usize,
        config: Config,
        identifiers: Rc<RefCell<usize>>,
        activations: Rc<RefCell<Activations>>,
    }

    impl Worker {
        /// A single worker (index 0 of 1) in the given progress mode.
        pub fn single(progress_mode: ProgressMode) -> Self {
            Worker {
                index: 0,
                peers: 1,
                config: Config { progress_mode },
                identifiers: Rc::new(RefCell::new(0)),
                activations: Rc::new(RefCell::new(Activations::new())),
            }
        }

        pub fn index(&self) -> usize {
            self.index
        }

        pub fn peers(&self) -> usize {
            self.peers
        }

        pub fn config(&self) -> &Config {
            &self.config
        }

        pub fn new_identifier(&self) -> usize {
            *self.identifiers.borrow_mut() += 1;
            *self.identifiers.borrow() - 1
        }

        pub fn activations(&self) -> Rc<RefCell<Activations>> {
            Rc::clone(&self.activations)
        }

        /// Logging is off in the port.
        pub fn logging(&self) -> Option<super::logging::TimelyLogger> {
            None
        }

        /// Logging is off in the port.
        pub fn logger_for<CB>(&self, _name: &str) -> Option<super::logging_core::Logger<CB>> {
            None
        }

        /// A broadcast channel; with one worker, a loopback queue.
        pub fn broadcast<T: 'static>(&self, _identifier: usize, _address: Rc<[usize]>) -> (Box<dyn Push<T>>, Box<dyn Pull<T>>) {
            let queue: Rc<RefCell<VecDeque<T>>> = Rc::new(RefCell::new(VecDeque::new()));
            (
                Box::new(LoopbackPusher { queue: Rc::clone(&queue) }),
                Box::new(LoopbackPuller { queue, current: None }),
            )
        }
    }

    struct LoopbackPusher<T> {
        queue: Rc<RefCell<VecDeque<T>>>,
    }

    impl<T> Push<T> for LoopbackPusher<T> {
        fn push(&mut self, element: &mut Option<T>) {
            if let Some(e) = element.take() {
                self.queue.borrow_mut().push_back(e);
            }
        }
    }

    struct LoopbackPuller<T> {
        queue: Rc<RefCell<VecDeque<T>>>,
        current: Option<T>,
    }

    impl<T> Pull<T> for LoopbackPuller<T> {
        fn pull(&mut self) -> &mut Option<T> {
            self.current = self.queue.borrow_mut().pop_front();
            &mut self.current
        }
    }
}

// ---------------------------------------------------------------------
// [D6] container (T30): the `timely_container` crate, copied whole (the containers a message
// carries, `Accountable::record_count`, the container builders an output session uses)
// ---------------------------------------------------------------------

pub mod container {
    //! Specifications for containers


    use std::collections::VecDeque;
    use vstd::prelude::*;

    /// A type containing a number of records accounted for by progress tracking.
    ///
    /// The object stores a number of updates and thus is able to describe it count
    /// (`update_count()`) and whether it is empty (`is_empty()`). It is empty if the
    /// update count is zero.
    // [D6] Inside `verus!` with a spec member: the counters account a message as its record
    // count at each stamp element, and a count is never negative (an obligation on every impl).
    verus! {
    pub trait Accountable {
        /// [D6] What `record_count` returns.
        spec fn spec_record_count(&self) -> int;

        /// The number of records
        ///
        /// This number is used in progress tracking to confirm the receipt of some number
        /// of outstanding records, and it is highly load bearing. The main restriction is
        /// imposed on the `LengthPreservingContainerBuilder` trait, whose implementors
        /// must preserve the number of records.
        fn record_count(&self) -> (r: i64)
            ensures r as int == self.spec_record_count(), r >= 0;

        /// Determine if this contains any updates, corresponding to `update_count() == 0`.
        /// It is a correctness error for this to be anything other than `self.record_count() == 0`.
        #[inline] fn is_empty(&self) -> bool { self.record_count() == 0 }
    }
    } // verus!

    /// A container that can drain itself.
    ///
    /// Draining the container presents items in an implementation-specific order.
    /// The container is in an undefined state after calling [`drain`]. Dropping
    /// the iterator also leaves the container in an undefined state.
    pub trait DrainContainer {
        /// The type of elements when draining the container.
        type Item<'a> where Self: 'a;
        /// Iterator type when draining the container.
        type DrainIter<'a>: Iterator<Item=Self::Item<'a>> where Self: 'a;
        /// Returns an iterator that drains the contents of this container.
        /// Drain leaves the container in an undefined state.
        fn drain(&mut self) -> Self::DrainIter<'_>;
    }

    /// A container that can be sized and reveals its capacity.
    pub trait SizableContainer {
        /// Indicates that the container is "full" and should be shipped.
        fn at_capacity(&self) -> bool;
        /// Restores `self` to its desired capacity, if it has one.
        ///
        /// The `stash` argument is available, and may have the intended capacity.
        /// However, it may be non-empty, and may be of the wrong capacity. The
        /// method should guard against these cases.
        ///
        /// Assume that the `stash` is in an undefined state, and properly clear it
        /// before re-using it.
        fn ensure_capacity(&mut self, stash: &mut Option<Self>) where Self: Sized;
    }

    /// A container that can absorb items of a specific type.
    pub trait PushInto<T> {
        /// Push item into self.
        fn push_into(&mut self, item: T);
    }

    /// A type that can build containers from items.
    ///
    /// An implementation needs to absorb elements, and later reveal equivalent information
    /// chunked into individual containers, but is free to change the data representation to
    /// better fit the properties of the container.
    ///
    /// Types implementing this trait should provide appropriate [`PushInto`] implementations such
    /// that users can push the expected item types.
    ///
    /// The owner extracts data in two ways. The opportunistic [`Self::extract`] method returns
    /// any ready data, but doesn't need to produce partial outputs. In contrast, [`Self::finish`]
    /// needs to produce all outputs, even partial ones. Caller should repeatedly call the functions
    /// to drain pending or finished data.
    ///
    /// The caller should consume the containers returned by [`Self::extract`] and
    /// [`Self::finish`]. Implementations can recycle buffers, but should ensure that they clear
    /// any remaining elements.
    ///
    /// Implementations are allowed to re-use the contents of the mutable references left by the caller,
    /// but they should ensure that they clear the contents before doing so.
    ///
    /// For example, a consolidating builder can aggregate differences in-place, but it has
    /// to ensure that it preserves the intended information.
    ///
    /// The trait does not prescribe any specific ordering guarantees, and each implementation can
    /// decide to represent a push order for `extract` and `finish`, or not.
    pub trait ContainerBuilder: Default {
        /// The container type we're building.
        // The container is `Clone` because `Tee` requires it, otherwise we need to repeat it
        // all over Timely. `'static` because we don't want lifetimes everywhere.
        type Container;
        /// Extract assembled containers, potentially leaving unfinished data behind. Can
        /// be called repeatedly, for example while the caller can send data.
        ///
        /// Returns a `Some` if there is data ready to be shipped, and `None` otherwise.
        #[must_use]
        fn extract(&mut self) -> Option<&mut Self::Container>;
        /// Extract assembled containers and any unfinished data. Should
        /// be called repeatedly until it returns `None`.
        #[must_use]
        fn finish(&mut self) -> Option<&mut Self::Container>;
        /// Indicates a good moment to release resources.
        ///
        /// By default, does nothing. Callers first needs to drain the contents using [`Self::finish`]
        /// before calling this function. The implementation should not change the contents of the
        /// builder.
        #[inline]
        fn relax(&mut self) { }
    }

    /// A wrapper trait indicating that the container building will preserve the number of records.
    ///
    /// Specifically, the sum of record counts of all extracted and finished containers must equal the
    /// number of accounted records that are pushed into the container builder.
    /// If you have any questions about this trait you are best off not implementing it.
    pub trait LengthPreservingContainerBuilder : ContainerBuilder { }

    pub use noop::NoopBuilder;
    /// A container builder that accepts containers and produces them immediately.
    mod noop {

        /// A container builder that only accepts containers, and produces them as output.
        ///
        /// This exists for operators that have containers ready to go, and haven't the need for a builder.
        pub struct NoopBuilder<C>{ phantom: std::marker::PhantomData<C> }

        impl<C> Default for NoopBuilder<C> { fn default() -> Self { Self { phantom: std::marker::PhantomData } } }
        impl<C> super::ContainerBuilder for NoopBuilder<C> {
            type Container = C;
            #[inline] fn extract(&mut self) -> Option<&mut C> { None }
            #[inline] fn finish(&mut self) -> Option<&mut C> { None }
        }

    }

    /// A default container builder that uses length and preferred capacity to chunk data.
    ///
    /// Maintains a single empty allocation between [`Self::push_into`] and [`Self::extract`], but not
    /// across [`Self::finish`] to maintain a low memory footprint.
    ///
    /// Maintains FIFO order.
    #[derive(Default, Debug)]
    pub struct CapacityContainerBuilder<C>{
        /// Container that we're writing to.
        current: C,
        /// Empty allocation.
        empty: Option<C>,
        /// Completed containers pending to be sent.
        pending: VecDeque<C>,
    }

    impl<T, C: SizableContainer + Default + PushInto<T>> PushInto<T> for CapacityContainerBuilder<C> {
        #[inline]
        fn push_into(&mut self, item: T) {
            // Ensure capacity
            self.current.ensure_capacity(&mut self.empty);

            // Push item
            self.current.push_into(item);

            // Maybe flush
            if self.current.at_capacity() {
                self.pending.push_back(std::mem::take(&mut self.current));
            }
        }
    }

    impl<C: Accountable + Default> ContainerBuilder for CapacityContainerBuilder<C> {
        type Container = C;

        #[inline]
        fn extract(&mut self) -> Option<&mut C> {
            if let Some(container) = self.pending.pop_front() {
                self.empty = Some(container);
                self.empty.as_mut()
            } else {
                None
            }
        }

        #[inline]
        fn finish(&mut self) -> Option<&mut C> {
            if !self.current.is_empty() {
                self.pending.push_back(std::mem::take(&mut self.current));
            }
            self.empty = self.pending.pop_front();
            self.empty.as_mut()
        }
    }

    impl<C: Accountable + SizableContainer + Default> LengthPreservingContainerBuilder for CapacityContainerBuilder<C> { }

    verus! {
    impl<T> Accountable for Vec<T> {
        open spec fn spec_record_count(&self) -> int { self@.len() as int }
        #[verifier::external_body]
        #[inline] fn record_count(&self) -> i64 { i64::try_from(Vec::len(self)).unwrap() }
        #[verifier::external_body]
        #[inline] fn is_empty(&self) -> bool { Vec::is_empty(self) }
    }
    } // verus!

    impl<T> DrainContainer for Vec<T> {
        type Item<'a> = T where T: 'a;
        type DrainIter<'a> = std::vec::Drain<'a, T> where Self: 'a;
        #[inline] fn drain(&mut self) -> Self::DrainIter<'_> {
            self.drain(..)
        }
    }

    impl<T> SizableContainer for Vec<T> {
        #[inline] fn at_capacity(&self) -> bool {
            self.len() == self.capacity()
        }
        #[inline] fn ensure_capacity(&mut self, stash: &mut Option<Self>) {
            if self.capacity() == 0 {
                *self = stash.take().unwrap_or_default();
                self.clear();
            }
            let preferred = buffer::default_capacity::<T>();
            if self.capacity() < preferred {
                self.reserve(preferred - self.capacity());
            }
        }
    }

    impl<T> PushInto<T> for Vec<T> {
        #[inline]
        fn push_into(&mut self, item: T) {
            self.push(item)
        }
    }


    impl<T: Clone> PushInto<&T> for Vec<T> {
        #[inline]
        fn push_into(&mut self, item: &T) {
            self.push(item.clone())
        }
    }

    impl<T: Clone> PushInto<&&T> for Vec<T> {
        #[inline]
        fn push_into(&mut self, item: &&T) {
            self.push_into(*item)
        }
    }

    mod rc {
        use vstd::prelude::*;
        verus! {
        impl<T: super::Accountable> super::Accountable for std::rc::Rc<T> {
            open spec fn spec_record_count(&self) -> int { (**self).spec_record_count() }
            #[verifier::external_body]
            #[inline] fn record_count(&self) -> i64 { self.as_ref().record_count() }
            #[verifier::external_body]
            #[inline] fn is_empty(&self) -> bool { self.as_ref().is_empty() }
        }
        } // verus!
        impl<T> super::DrainContainer for std::rc::Rc<T>
        where
            for<'a> &'a T: IntoIterator
        {
            type Item<'a> = <&'a T as IntoIterator>::Item where Self: 'a;
            type DrainIter<'a> = <&'a T as IntoIterator>::IntoIter where Self: 'a;
            #[inline] fn drain(&mut self) -> Self::DrainIter<'_> { self.into_iter() }
        }
    }

    mod arc {
        use vstd::prelude::*;
        verus! {
        impl<T: super::Accountable> super::Accountable for std::sync::Arc<T> {
            open spec fn spec_record_count(&self) -> int { (**self).spec_record_count() }
            #[verifier::external_body]
            #[inline] fn record_count(&self) -> i64 { self.as_ref().record_count() }
            #[verifier::external_body]
            #[inline] fn is_empty(&self) -> bool { self.as_ref().is_empty() }
        }
        } // verus!
        impl<T> super::DrainContainer for std::sync::Arc<T>
        where
            for<'a> &'a T: IntoIterator
        {
            type Item<'a> = <&'a T as IntoIterator>::Item where Self: 'a;
            type DrainIter<'a> = <&'a T as IntoIterator>::IntoIter where Self: 'a;
            #[inline] fn drain(&mut self) -> Self::DrainIter<'_> { self.into_iter() }
        }
    }

    pub mod buffer {
        //! Functionality related to calculating default buffer sizes

        /// The upper limit for buffers to allocate, size in bytes. [default_capacity] converts
        /// this to size in elements.
        pub const BUFFER_SIZE_BYTES: usize = 1 << 13;

        /// The maximum buffer capacity in elements. Returns a number between [BUFFER_SIZE_BYTES]
        /// and 1, inclusively.
        pub const fn default_capacity<T>() -> usize {
            let size = std::mem::size_of::<T>();
            if size == 0 {
                BUFFER_SIZE_BYTES
            } else if size <= BUFFER_SIZE_BYTES {
                BUFFER_SIZE_BYTES / size
            } else {
                1
            }
        }
    }
}

// ---------------------------------------------------------------------
// [D6] the message encoding's crates (T30): `timely_bytes`, `byteorder`, `bincode`. The byte
// encoding of a `Message` (channels/mod.rs, `Bytesable`) is not on any path the port runs: it
// serializes messages between processes. Signatures only; bincode's bodies fail.
// ---------------------------------------------------------------------

pub mod bytes {
    pub mod arc {
        /// `timely_bytes::arc::Bytes`: a byte slice, here owned.
        pub struct Bytes {
            data: Vec<u8>,
        }
        impl Bytes {
            /// Splits off the first `index` bytes and returns them.
            pub fn extract_to(&mut self, index: usize) -> Bytes {
                let rest = self.data.split_off(index);
                Bytes { data: std::mem::replace(&mut self.data, rest) }
            }
        }
        impl std::ops::Deref for Bytes {
            type Target = [u8];
            fn deref(&self) -> &[u8] { &self.data[..] }
        }
    }
}

pub mod byteorder {
    /// `byteorder::ByteOrder`, a tag here.
    pub trait ByteOrder {}
    /// `byteorder::LittleEndian`.
    pub enum LittleEndian {}
    impl ByteOrder for LittleEndian {}
    /// `byteorder::ReadBytesExt`, the one method used (little-endian only).
    pub trait ReadBytesExt: std::io::Read {
        fn read_u64<B: ByteOrder>(&mut self) -> std::io::Result<u64> {
            let mut buf = [0u8; 8];
            self.read_exact(&mut buf)?;
            Ok(u64::from_le_bytes(buf))
        }
    }
    impl<R: std::io::Read + ?Sized> ReadBytesExt for R {}
    /// `byteorder::WriteBytesExt`, the one method used (little-endian only).
    pub trait WriteBytesExt: std::io::Write {
        fn write_u64<B: ByteOrder>(&mut self, n: u64) -> std::io::Result<()> {
            self.write_all(&n.to_le_bytes())
        }
    }
    impl<W: std::io::Write + ?Sized> WriteBytesExt for W {}
}

pub mod bincode {
    /// `bincode::Error`, a message here.
    pub type Error = &'static str;
    const ABSENT: &str = "bincode is not part of the port";
    pub fn deserialize_from<R: std::io::Read, T>(_reader: R) -> Result<T, Error> { Err(ABSENT) }
    pub fn deserialize<T>(_bytes: &[u8]) -> Result<T, Error> { Err(ABSENT) }
    pub fn serialized_size<T: ?Sized>(_value: &T) -> Result<u64, Error> { Err(ABSENT) }
    pub fn serialize_into<W: std::io::Write, T: ?Sized>(_writer: W, _value: &T) -> Result<(), Error> { Err(ABSENT) }
}

// ---------------------------------------------------------------------
// [D6] dataflow construction (T30): timely's `Scope`, `OperatorSlot` (scope.rs), `Stream`
// (stream.rs) and the parallelization contracts (pact.rs), as the surface `builder_raw` /
// `builder_rc` call. Not run in the crate: the D5 fork runs the ported files against timely's
// own construction code. Every body fails.
// ---------------------------------------------------------------------

pub mod dataflow {
    use std::rc::Rc;
    use std::cell::RefCell;
    use crate::ports::timely::progress::{Timestamp, Operate, Source, Target};
    use crate::ports::timely::dataflow::channels::Message;
    use crate::ports::timely::dataflow::channels::pushers::TeeHelper;
    use super::communication::Push;
    use super::scheduling::Activations;
    use super::worker::Worker;

    const ABSENT: &str = "dataflow construction is not part of the port (D5 runs the fork)";

    /// timely's `Scope<'scope, T>`.
    pub struct Scope<'scope, T: Timestamp> {
        worker: &'scope Worker,
        marker: std::marker::PhantomData<T>,
    }
    impl<'scope, T: Timestamp> Copy for Scope<'scope, T> {}
    impl<'scope, T: Timestamp> Clone for Scope<'scope, T> { fn clone(&self) -> Self { *self } }
    impl<'scope, T: Timestamp> std::fmt::Debug for Scope<'scope, T> {
        fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { f.write_str("Scope") }
    }
    impl<'scope, T: Timestamp> Scope<'scope, T> {
        pub fn worker(&self) -> &'scope Worker { self.worker }
        pub fn peers(&self) -> usize { self.worker.peers() }
        pub fn activations(&self) -> Rc<RefCell<Activations>> { self.worker.activations() }
        pub fn reserve_operator(&self) -> OperatorSlot<'scope, T> { panic!("{}", ABSENT) }
    }

    /// timely's `OperatorSlot<'scope, T>`.
    #[derive(Debug)]
    pub struct OperatorSlot<'scope, T: Timestamp> {
        marker: std::marker::PhantomData<&'scope T>,
    }
    impl<'scope, T: Timestamp> OperatorSlot<'scope, T> {
        pub fn index(&self) -> usize { panic!("{}", ABSENT) }
        pub fn identifier(&self) -> usize { panic!("{}", ABSENT) }
        pub fn addr(&self) -> Rc<[usize]> { panic!("{}", ABSENT) }
        pub fn install(self, _operator: Box<dyn Operate<T>>) { panic!("{}", ABSENT) }
    }

    /// timely's `Stream<'scope, T, C>`.
    pub struct Stream<'scope, T: Timestamp, C> {
        marker: std::marker::PhantomData<(Scope<'scope, T>, C)>,
    }
    impl<'scope, T: Timestamp, C> Stream<'scope, T, C> {
        pub fn new(_source: Source, _output: TeeHelper<T, C>, _scope: Scope<'scope, T>) -> Self { panic!("{}", ABSENT) }
        pub fn connect_to<P: Push<Message<T, C>> + 'static>(self, _target: Target, _pusher: P, _identifier: usize) where C: 'static { panic!("{}", ABSENT) }
        pub fn scope(&self) -> Scope<'scope, T> { panic!("{}", ABSENT) }
    }

    pub mod pact {
        use std::rc::Rc;
        use crate::ports::timely::dataflow::channels::Message;
        use super::super::communication::{Push, Pull};
        use super::super::worker::Worker;
        use super::super::logging::TimelyLogger as Logger;
        /// timely's `ParallelizationContract<T, C>`.
        pub trait ParallelizationContract<T, C> {
            type Pusher: Push<Message<T, C>>+'static;
            type Puller: Pull<Message<T, C>>+'static;
            fn connect(self, worker: &Worker, identifier: usize, address: Rc<[usize]>, logging: Option<Logger>) -> (Self::Pusher, Self::Puller);
        }
    }
}

impl<T> std::fmt::Debug for sharing::CountCell<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { f.write_str("CountCell") }
}
