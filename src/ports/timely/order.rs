//! Port of timely-dataflow `timely/src/order.rs` (pinned: third_party/timely.lock).
//! Seeded verbatim by scripts/port_seed_timely.py (import re-anchoring and
//! dropping external derive macros only); every further edit is logged in
//! docs/ghost-log/timely/port-audit.md. Measure against the original with
//! scripts/port_diff_timely.sh.

//! Traits and types for partially ordered sets.

use vstd::prelude::*;

// [port, D2] Inside `verus!`: the orders are the bounds every progress type
// carries (ledger: docs/ghost-log/timely/port-audit.md §4.3).
verus! {

/// A type that is partially ordered.
///
/// This trait is distinct from Rust's `PartialOrd` trait, because the implementation
/// of that trait precludes a distinct `Ord` implementation. We need an independent
/// trait if we want to have a partially ordered type that can also be sorted.
///
/// The partial order should be consistent with [Eq], in the sense that if `a == b` then
/// `a.less_equal(b)` and `b.less_equal(a)`.
pub trait PartialOrder<Rhs: ?Sized = Self>: PartialEq<Rhs> {
    /// [D3] The order as a specification: what `less_equal` computes, for the types that
    /// obey it (`obeys_order_spec`). The coupling's partial order `PO<T>` is this function.
    spec fn spec_less_equal(&self, other: &Rhs) -> bool;
    /// [D3] What `less_than` computes (`less_equal && !=`, as the original's default body; the
    /// coupling's `PO::lt` once equality is `==`, `alpha::order_laws`).
    spec fn spec_less_than(&self, other: &Rhs) -> bool;
    /// [D3] Whether `less_equal` is specified by `spec_less_equal`: the timestamps are, the
    /// antichains (whose `less_equal` runs iterator closures) are not.
    spec fn obeys_order_spec() -> bool;

    /// Returns true iff one element is strictly less than the other.
    // [port, D3, T3] The default body (`self.less_equal(other) && self != other`) is copied
    // into the impls that relied on it: with a provided method in the trait, Verus fails the
    // trait's conditional contract on every generic impl (probe, 2026-10-04).
    #[must_use]
    // [D3] For a type that obeys its order spec, `less_than` is the spec's strict order
    // (`le && !=`; the coupling's `PO::lt`).
    fn less_than(&self, other: &Rhs) -> (r: bool)
        ensures <Self as PartialOrder<Rhs>>::obeys_order_spec() ==> r == self.spec_less_than(other);

    /// Returns true iff one element is less than or equal to the other.
    #[must_use]
    fn less_equal(&self, other: &Rhs) -> (r: bool)
        ensures <Self as PartialOrder<Rhs>>::obeys_order_spec() ==> r == self.spec_less_equal(other);
}

/// A type that is totally ordered.
///
/// This trait is a "carrier trait", in the sense that it adds no additional functionality
/// over `PartialOrder`, but instead indicates that the `less_than` and `less_equal` methods
/// are total, meaning that `x.less_than(&y)` is equivalent to `!y.less_equal(&x)`.
///
/// This trait is distinct from Rust's `Ord` trait, because several implementors of
/// `PartialOrd` also implement `Ord` for efficient canonicalization, deduplication,
/// and other sanity-maintaining operations.
pub trait TotalOrder : PartialOrder { }

/// A type that does not affect total orderedness.
///
/// This trait is not useful, but must be made public and documented or else Rust
/// complains about its existence in the constraints on the implementation of
/// public traits for public types.
pub trait Empty : PartialOrder { }

impl Empty for () { }

// [port, D3] The integer orders, written out (a `macro_rules!` body cannot carry the
// trait's `spec fn` items); each is the original `implement_partial!` instance plus its spec.
impl PartialOrder for u8 {
    open spec fn spec_less_equal(&self, other: &Self) -> bool { *self <= *other }
    open spec fn spec_less_than(&self, other: &Self) -> bool { *self < *other }
    open spec fn obeys_order_spec() -> bool { true }
    #[inline] fn less_than(&self, other: &Self) -> bool { self < other }
    #[inline] fn less_equal(&self, other: &Self) -> bool { self <= other }
}
impl PartialOrder for u16 {
    open spec fn spec_less_equal(&self, other: &Self) -> bool { *self <= *other }
    open spec fn spec_less_than(&self, other: &Self) -> bool { *self < *other }
    open spec fn obeys_order_spec() -> bool { true }
    #[inline] fn less_than(&self, other: &Self) -> bool { self < other }
    #[inline] fn less_equal(&self, other: &Self) -> bool { self <= other }
}
impl PartialOrder for u32 {
    open spec fn spec_less_equal(&self, other: &Self) -> bool { *self <= *other }
    open spec fn spec_less_than(&self, other: &Self) -> bool { *self < *other }
    open spec fn obeys_order_spec() -> bool { true }
    #[inline] fn less_than(&self, other: &Self) -> bool { self < other }
    #[inline] fn less_equal(&self, other: &Self) -> bool { self <= other }
}
impl PartialOrder for u64 {
    open spec fn spec_less_equal(&self, other: &Self) -> bool { *self <= *other }
    open spec fn spec_less_than(&self, other: &Self) -> bool { *self < *other }
    open spec fn obeys_order_spec() -> bool { true }
    #[inline] fn less_than(&self, other: &Self) -> bool { self < other }
    #[inline] fn less_equal(&self, other: &Self) -> bool { self <= other }
}
impl PartialOrder for u128 {
    open spec fn spec_less_equal(&self, other: &Self) -> bool { *self <= *other }
    open spec fn spec_less_than(&self, other: &Self) -> bool { *self < *other }
    open spec fn obeys_order_spec() -> bool { true }
    #[inline] fn less_than(&self, other: &Self) -> bool { self < other }
    #[inline] fn less_equal(&self, other: &Self) -> bool { self <= other }
}
impl PartialOrder for usize {
    open spec fn spec_less_equal(&self, other: &Self) -> bool { *self <= *other }
    open spec fn spec_less_than(&self, other: &Self) -> bool { *self < *other }
    open spec fn obeys_order_spec() -> bool { true }
    #[inline] fn less_than(&self, other: &Self) -> bool { self < other }
    #[inline] fn less_equal(&self, other: &Self) -> bool { self <= other }
}
impl PartialOrder for i8 {
    open spec fn spec_less_equal(&self, other: &Self) -> bool { *self <= *other }
    open spec fn spec_less_than(&self, other: &Self) -> bool { *self < *other }
    open spec fn obeys_order_spec() -> bool { true }
    #[inline] fn less_than(&self, other: &Self) -> bool { self < other }
    #[inline] fn less_equal(&self, other: &Self) -> bool { self <= other }
}
impl PartialOrder for i16 {
    open spec fn spec_less_equal(&self, other: &Self) -> bool { *self <= *other }
    open spec fn spec_less_than(&self, other: &Self) -> bool { *self < *other }
    open spec fn obeys_order_spec() -> bool { true }
    #[inline] fn less_than(&self, other: &Self) -> bool { self < other }
    #[inline] fn less_equal(&self, other: &Self) -> bool { self <= other }
}
impl PartialOrder for i32 {
    open spec fn spec_less_equal(&self, other: &Self) -> bool { *self <= *other }
    open spec fn spec_less_than(&self, other: &Self) -> bool { *self < *other }
    open spec fn obeys_order_spec() -> bool { true }
    #[inline] fn less_than(&self, other: &Self) -> bool { self < other }
    #[inline] fn less_equal(&self, other: &Self) -> bool { self <= other }
}
impl PartialOrder for i64 {
    open spec fn spec_less_equal(&self, other: &Self) -> bool { *self <= *other }
    open spec fn spec_less_than(&self, other: &Self) -> bool { *self < *other }
    open spec fn obeys_order_spec() -> bool { true }
    #[inline] fn less_than(&self, other: &Self) -> bool { self < other }
    #[inline] fn less_equal(&self, other: &Self) -> bool { self <= other }
}
impl PartialOrder for i128 {
    open spec fn spec_less_equal(&self, other: &Self) -> bool { *self <= *other }
    open spec fn spec_less_than(&self, other: &Self) -> bool { *self < *other }
    open spec fn obeys_order_spec() -> bool { true }
    #[inline] fn less_than(&self, other: &Self) -> bool { self < other }
    #[inline] fn less_equal(&self, other: &Self) -> bool { self <= other }
}
impl PartialOrder for isize {
    open spec fn spec_less_equal(&self, other: &Self) -> bool { *self <= *other }
    open spec fn spec_less_than(&self, other: &Self) -> bool { *self < *other }
    open spec fn obeys_order_spec() -> bool { true }
    #[inline] fn less_than(&self, other: &Self) -> bool { self < other }
    #[inline] fn less_equal(&self, other: &Self) -> bool { self <= other }
}
impl PartialOrder for () {
    // (vstd has no spec for `<=` on the unit type; the impl does not claim to obey)
    open spec fn spec_less_equal(&self, other: &Self) -> bool { true }
    open spec fn spec_less_than(&self, other: &Self) -> bool { false }
    open spec fn obeys_order_spec() -> bool { false }
    #[inline] fn less_than(&self, other: &Self) -> bool { self < other }
    #[inline] fn less_equal(&self, other: &Self) -> bool { self <= other }
}

macro_rules! implement_total {
    ($($index_type:ty,)*) => (
        $(
            verus! { impl TotalOrder for $index_type { } }
        )*
    )
}

// [port, D3, T15] `Duration` is no longer in the list: an impl outside `verus!` cannot carry the
// trait's `spec fn` items, and `Duration` cannot be inside it (Verus knows neither its `Clone`
// nor its arithmetic). timely uses `Duration` timestamps in examples and logging only.
implement_total!(u8, u16, u32, u64, u128, usize, i8, i16, i32, i64, i128, isize, (),);

} // verus!

pub use product::Product;
/// A pair of timestamps, partially ordered by the product order.
mod product {
    use std::fmt::{Formatter, Error, Debug};
    use crate::ports::timely::shims::columnar::Columnar;
    use crate::ports::timely::shims::serde::{Deserialize, Serialize};

    use crate::ports::timely::shims::columnation::{Columnation, Region};
    use crate::ports::timely::order::{Empty, TotalOrder};
    use crate::ports::timely::progress::Timestamp;
    use crate::ports::timely::progress::timestamp::PathSummary;
    use crate::ports::timely::progress::timestamp::Refines;
    use vstd::prelude::*;
    use vstd::std_specs::cmp::{PartialEqSpec, PartialOrdSpec, OrdSpec};

    verus! {

    /// A nested pair of timestamps, one outer and one inner.
    ///
    /// We use `Product` rather than `(TOuter, TInner)` so that we can derive our own `PartialOrder`,
    /// because Rust just uses the lexicographic total order.
    // [port, D2, T4] `Clone` is written by hand below (Verus does not specify a derived Clone).
    #[derive(Copy, Hash, Eq, PartialEq, Default, Ord, PartialOrd)]
    pub struct Product<TOuter, TInner> {
        /// Outer timestamp.
        pub outer: TOuter,
        /// Inner timestamp.
        pub inner: TInner,
    }

    // [D3, G9] The derived `PartialEq`/`PartialOrd`/`Ord` are not analysed by Verus; their specs
    // are stated: fieldwise equality and the lexicographic order (what `derive` generates).
    // Trusted; row G9 of docs/ghost-log/timely/port-audit.md §3.3.
    impl<TOuter: PartialEq, TInner: PartialEq> vstd::std_specs::cmp::PartialEqSpecImpl for Product<TOuter, TInner> {
        open spec fn obeys_eq_spec() -> bool {
            <TOuter as PartialEqSpec>::obeys_eq_spec() && <TInner as PartialEqSpec>::obeys_eq_spec()
        }
        open spec fn eq_spec(&self, other: &Self) -> bool {
            self.outer.eq_spec(&other.outer) && self.inner.eq_spec(&other.inner)
        }
    }

    impl<TOuter: PartialOrd, TInner: PartialOrd> vstd::std_specs::cmp::PartialOrdSpecImpl for Product<TOuter, TInner> {
        open spec fn obeys_partial_cmp_spec() -> bool {
            <TOuter as PartialOrdSpec>::obeys_partial_cmp_spec() && <TInner as PartialOrdSpec>::obeys_partial_cmp_spec()
        }
        open spec fn partial_cmp_spec(&self, other: &Self) -> Option<core::cmp::Ordering> {
            match self.outer.partial_cmp_spec(&other.outer) {
                Some(core::cmp::Ordering::Equal) => self.inner.partial_cmp_spec(&other.inner),
                o => o,
            }
        }
    }

    impl<TOuter: Ord, TInner: Ord> vstd::std_specs::cmp::OrdSpecImpl for Product<TOuter, TInner> {
        open spec fn obeys_cmp_spec() -> bool {
            <TOuter as OrdSpec>::obeys_cmp_spec() && <TInner as OrdSpec>::obeys_cmp_spec()
        }
        open spec fn cmp_spec(&self, other: &Self) -> core::cmp::Ordering {
            match self.outer.cmp_spec(&other.outer) {
                core::cmp::Ordering::Equal => self.inner.cmp_spec(&other.inner),
                o => o,
            }
        }
    }

    impl<TOuter, TInner> Product<TOuter, TInner> {
        /// Creates a new product from outer and inner coordinates.
        pub fn new(outer: TOuter, inner: TInner) -> (r: Self)
            ensures r.outer == outer, r.inner == inner,
        {
            Product {
                outer,
                inner,
            }
        }
    }

    impl<TOuter: Clone, TInner: Clone> Clone for Product<TOuter, TInner> {
        fn clone(&self) -> (r: Self)
            ensures cloned::<TOuter>(self.outer, r.outer), cloned::<TInner>(self.inner, r.inner),
        {
            Product { outer: self.outer.clone(), inner: self.inner.clone() }
        }
    }

    } // verus!

    // Debug implementation to avoid seeing fully qualified path names.
    // [port, D2] outside `verus!` (formatting is not verified code).
    impl<TOuter: Debug, TInner: Debug> Debug for Product<TOuter, TInner> {
        fn fmt(&self, f: &mut Formatter) -> Result<(), Error> {
            f.write_str(&format!("({:?}, {:?})", self.outer, self.inner))
        }
    }

    verus! {

    use super::PartialOrder;
    impl<TOuter, TOuter2, TInner, TInner2> PartialOrder<Product<TOuter2, TInner2>> for Product<TOuter, TInner>
    where
        TOuter: PartialOrder<TOuter2>,
        TInner: PartialOrder<TInner2>,
        Self: PartialEq<Product<TOuter2, TInner2>>,
    {
        open spec fn spec_less_equal(&self, other: &Product<TOuter2, TInner2>) -> bool {
            self.outer.spec_less_equal(&other.outer) && self.inner.spec_less_equal(&other.inner)
        }
        // [D3] obeying the order spec includes `!=` (the derived `PartialEq`, G9) being its spec
        open spec fn obeys_order_spec() -> bool {
            &&& <TOuter as PartialOrder<TOuter2>>::obeys_order_spec() && <TInner as PartialOrder<TInner2>>::obeys_order_spec()
            &&& <Product<TOuter, TInner> as PartialEqSpec<Product<TOuter2, TInner2>>>::obeys_eq_spec()
        }
        // [D3] the body below, with `!=` as its spec: `le && !eq_spec`
        open spec fn spec_less_than(&self, other: &Product<TOuter2, TInner2>) -> bool {
            self.spec_less_equal(other) && !self.eq_spec(other)
        }
        // [port, D3, T3] the trait's default body
        fn less_than(&self, other: &Product<TOuter2, TInner2>) -> bool {
            self.less_equal(other) && self != other
        }
        #[inline]
        fn less_equal(&self, other: &Product<TOuter2, TInner2>) -> bool {
            self.outer.less_equal(&other.outer) && self.inner.less_equal(&other.inner)
        }
    }

    impl<TOuter: Timestamp, TInner: Timestamp> Timestamp for Product<TOuter, TInner> {
        type Summary = Product<TOuter::Summary, TInner::Summary>;
        open spec fn spec_minimum() -> Self { Self { outer: TOuter::spec_minimum(), inner: TInner::spec_minimum() } }
        fn minimum() -> Self { Self { outer: TOuter::minimum(), inner: TInner::minimum() }}
    }

    impl<TOuter: Timestamp, TInner: Timestamp> PathSummary<Product<TOuter, TInner>> for Product<TOuter::Summary, TInner::Summary> {
        open spec fn spec_results_in(&self, src: Product<TOuter, TInner>) -> Product<TOuter, TInner> {
            Product { outer: self.outer.spec_results_in(src.outer), inner: self.inner.spec_results_in(src.inner) }
        }
        open spec fn spec_followed_by(&self, other: &Self) -> Self {
            Product { outer: self.outer.spec_followed_by(&other.outer), inner: self.inner.spec_followed_by(&other.inner) }
        }
        open spec fn spec_zero() -> Self {
            Product { outer: TOuter::Summary::spec_zero(), inner: TInner::Summary::spec_zero() }
        }
        open spec fn obeys_summary_spec() -> bool {
            TOuter::Summary::obeys_summary_spec() && TInner::Summary::obeys_summary_spec()
        }
        #[inline]
        fn results_in(&self, product: &Product<TOuter, TInner>) -> Option<Product<TOuter, TInner>> {
            // [port, D2, T3] `and_then` / `map` with closures, as a match.
            match self.outer.results_in(&product.outer) {
                Some(outer) => match self.inner.results_in(&product.inner) {
                    Some(inner) => Some(Product::new(outer, inner)),
                    None => None,
                },
                None => None,
            }
        }
        #[inline]
        fn followed_by(&self, other: &Self) -> Option<Self> {
            // [port, D2, T3] `and_then` / `map` with closures, as a match.
            match self.outer.followed_by(&other.outer) {
                Some(outer) => match self.inner.followed_by(&other.inner) {
                    Some(inner) => Some(Product::new(outer, inner)),
                    None => None,
                },
                None => None,
            }
        }
    }

    impl<TOuter: Timestamp, TInner: Timestamp> Refines<TOuter> for Product<TOuter, TInner> {
        open spec fn spec_to_outer(self) -> TOuter { self.outer }
        open spec fn spec_to_inner(other: TOuter) -> Self { Product { outer: other, inner: TInner::spec_minimum() } }
        open spec fn spec_summarize(path: <Self as Timestamp>::Summary) -> <TOuter as Timestamp>::Summary { path.outer }
        open spec fn obeys_refines_spec() -> bool { true }
        fn to_inner(other: TOuter) -> Self {
            Product::new(other, TInner::minimum())
        }
        fn to_outer(self: Product<TOuter, TInner>) -> TOuter {
            self.outer
        }
        fn summarize(path: <Self as Timestamp>::Summary) -> <TOuter as Timestamp>::Summary {
            path.outer
        }
    }

    impl<T1: Empty, T2: Empty> Empty for Product<T1, T2> { }
    impl<T1, T2> TotalOrder for Product<T1, T2> where T1: Empty, T2: TotalOrder { }

    } // verus!

    // [port, D2] The columnation region stays outside `verus!` (unsafe
    // copying into a region; unused by the port, §3 of the audit).
    impl<T1: Columnation, T2: Columnation> Columnation for Product<T1, T2> {
        type InnerRegion = ProductRegion<T1::InnerRegion, T2::InnerRegion>;
    }

    #[derive(Default)]
    pub struct ProductRegion<T1, T2> {
        outer_region: T1,
        inner_region: T2,
    }

    impl<T1: Region, T2: Region> Region for ProductRegion<T1, T2> {
        type Item = Product<T1::Item, T2::Item>;

        #[inline]
        unsafe fn copy(&mut self, item: &Self::Item) -> Self::Item {
            Product { outer: self.outer_region.copy(&item.outer), inner: self.inner_region.copy(&item.inner) }
        }

        fn clear(&mut self) {
            self.outer_region.clear();
            self.inner_region.clear();
        }

        fn reserve_items<'a, I>(&mut self, items1: I) where Self: 'a, I: Iterator<Item=&'a Self::Item> + Clone {
            let items2 = items1.clone();
            self.outer_region.reserve_items(items1.map(|x| &x.outer));
            self.inner_region.reserve_items(items2.map(|x| &x.inner))
        }

        fn reserve_regions<'a, I>(&mut self, regions1: I) where Self: 'a, I: Iterator<Item=&'a Self> + Clone {
            let regions2 = regions1.clone();
            self.outer_region.reserve_regions(regions1.map(|r| &r.outer_region));
            self.inner_region.reserve_regions(regions2.map(|r| &r.inner_region));
        }

        fn heap_size(&self, mut callback: impl FnMut(usize, usize)) {
            self.outer_region.heap_size(&mut callback);
            self.inner_region.heap_size(callback);
        }
    }
}

/// Rust tuple ordered by the lexicographic order.
mod tuple {

    use super::PartialOrder;
    use vstd::prelude::*;

    verus! {
    impl<TOuter, TOuter2, TInner, TInner2> PartialOrder<(TOuter2, TInner2)> for (TOuter, TInner)
    where
        TOuter: PartialOrder<TOuter2>,
        TInner: PartialOrder<TInner2>,
        (TOuter, TInner): PartialEq<(TOuter2, TInner2)>,
    {
        // [D3] No specification: the lexicographic order mixes `less_than` and `eq`, which carry
        // none (and equality across the two type parameters is not expressible); the impl does not obey.
        open spec fn spec_less_equal(&self, other: &(TOuter2, TInner2)) -> bool { false }
        open spec fn spec_less_than(&self, other: &(TOuter2, TInner2)) -> bool { false }
        open spec fn obeys_order_spec() -> bool { false }
        // [port, D3, T3] the trait's default body
        fn less_than(&self, other: &(TOuter2, TInner2)) -> bool {
            self.less_equal(other) && self != other
        }
        #[inline]
        fn less_equal(&self, other: &(TOuter2, TInner2)) -> bool {
            // We avoid Rust's `PartialOrd` implementation, for reasons of correctness.
            self.0.less_than(&other.0) || (self.0.eq(&other.0) && self.1.less_equal(&other.1))
        }
    }

    use super::TotalOrder;
    impl<T1, T2> TotalOrder for (T1, T2) where T1: TotalOrder, T2: TotalOrder { }

    // [port, D2, T15] The original also makes a pair `(TOuter, TInner)` a
    // `Timestamp` (lexicographic), with its `PathSummary` and `Refines<TOuter>`.
    // Verus's trait checker knows no `Clone` for tuples (a built-in impl that
    // `assume_specification` cannot name), so a tuple cannot implement a trait
    // with a `Clone` supertrait: the three impls are left out of the port
    // (46 lines; `Product` is the pair timestamp the progress module uses).

    use super::Empty;
    impl<T1: Empty, T2: Empty> Empty for (T1, T2) { }

    } // verus!
}
