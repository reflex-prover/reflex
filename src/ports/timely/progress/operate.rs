//! Port of timely-dataflow `timely/src/progress/operate.rs` (pinned: third_party/timely.lock).
//! Seeded verbatim by scripts/port_seed_timely.py (import re-anchoring and
//! dropping external derive macros only); every further edit is logged in
//! docs/ghost-log/timely/port-audit.md. Measure against the original with
//! scripts/port_diff_timely.sh.

//! Methods which describe an operators topology, and the progress it makes.

use std::rc::Rc;
use std::cell::RefCell;

use crate::ports::timely::shims::scheduling::Schedule;
use crate::ports::timely::progress::{Timestamp, ChangeBatch, Antichain};
use vstd::prelude::*;

// [port, D2] The connectivity types (`PortConnectivity`, its builder, the
// `Connectivity` alias), `FrontierInterest` and `SharedProgress` are inside
// `verus!` (reachability.rs reads them). The `Operate` trait (`Box<Self>`,
// `Box<dyn Schedule>`, `Rc<RefCell<_>>`: the child interface, T13) stays
// outside until subgraph.rs; so do the `FromIterator` / `IntoIterator` impls.

/// A dataflow operator that progress with a specific timestamp type.
///
/// This trait describes the methods necessary to present as a dataflow operator.
/// This trait is a "builder" for operators, in that it reveals the structure of the operator
/// and its requirements, but then (through `initialize`) consumes itself to produce a boxed
/// schedulable object. At the moment of initialization, the values of the other methods are
/// captured and frozen.
pub trait Operate<T: Timestamp> {

    /// Indicates if the operator is strictly local to this worker.
    ///
    /// A parent scope must understand whether the progress information returned by the worker
    /// reflects only this worker's progress, so that it knows whether to send and receive the
    /// corresponding progress messages to its peers. If the operator is strictly local, it must
    /// exchange this information, whereas if the operator is itself implemented by the same set
    /// of workers, the parent scope understands that progress information already reflects the
    /// aggregate information among the workers.
    ///
    /// This is a coarse approximation to refined worker sets. In a future better world, operators
    /// would explain how their implementations are partitioned, so that a parent scope knows what
    /// progress information to exchange with which peers. Right now the two choices are either
    /// "all" or "none", but it could be more detailed. In the more detailed case, this method
    /// should / could return a pair (index, peers), indicating the group id of the worker out of
    /// how many groups. This becomes complicated, as a full all-to-all exchange would result in
    /// multiple copies of the same progress messages (but aggregated variously) arriving at
    /// arbitrary times.
    fn local(&self) -> bool { true }

    /// The number of inputs.
    fn inputs(&self) -> usize;
    /// The number of outputs.
    fn outputs(&self) -> usize;

    /// Initializes the operator, converting the operator builder to a schedulable object.
    ///
    /// In addition, initialization produces internal connectivity, and a shared progress conduit
    /// which must contain any initial output capabilities the operator would like to hold.
    ///
    /// The internal connectivity summarizes the operator by a map from pairs `(input, output)`
    /// to an antichain of timestamp summaries, indicating how a timestamp on any of its inputs may
    /// be transformed to timestamps on any of its outputs. The conservative and most common result
    /// is full connectivity between all inputs and outputs, each with the identity summary.
    ///
    /// The shared progress object allows information to move between the host and the schedulable.
    /// Importantly, it also indicates the initial internal capabilities for all of its outputs.
    /// This must happen at this moment, as it is the only moment where an operator is allowed to
    /// safely "create" capabilities without basing them on other, prior capabilities.
    fn initialize(self: Box<Self>) -> (Connectivity<T::Summary>, Rc<RefCell<SharedProgress<T>>>, Box<dyn Schedule>);

    /// Indicates for each input whether the operator should be invoked when that input's frontier changes.
    ///
    /// Returns a `Vec<FrontierInterest>` with one entry per input. Each entry describes whether
    /// frontier changes on that input should cause the operator to be scheduled. The conservative
    /// default is `Always` for each input.
    fn notify_me(&self) -> &[FrontierInterest];// { &vec![FrontierInterest::Always; self.inputs()] }
}

/// The ways in which an operator can express interest in activation when an input frontier changes.
verus! {

#[derive(Ord, PartialOrd, Eq, PartialEq, Copy, Clone, Debug)]
pub enum FrontierInterest {
    /// Never interested in frontier changes, as for example the `map()` and `filter()` operators.
    Never,
    /// Interested when the operator holds capabilities.
    IfCapability,
    /// Always interested in frontier changes, as for example the `probe()` and `capture()` operators.
    Always,
}

/// Operator internal connectivity, from inputs to outputs.
pub type Connectivity<TS> = Vec<PortConnectivity<TS>>;

/// Append-only accumulation of port summaries, prior to canonicalization.
///
/// Summaries may be introduced in any order, and repeatedly for the same port.
/// The `freeze` method canonicalizes the accumulation into a `PortConnectivity`,
/// which is the only way to read the contents back out.
// [port, D2, T4] `Clone` is written by hand below (Verus does not specify a derived Clone).
#[derive(Debug)]
pub struct PortConnectivityBuilder<TS> {
    /// Pairs of port and path summary antichain, in insertion order.
    entries: Vec<(usize, Antichain<TS>)>,
}

impl<TS> PortConnectivityBuilder<TS> {
    /// [D2] The number of entries, for contracts (the field is private).
    pub closed spec fn spec_len(&self) -> int {
        self.entries@.len() as int
    }
    /// [D4] The entries, for contracts.
    pub closed spec fn spec_entries(&self) -> Seq<(usize, Antichain<TS>)> {
        self.entries@
    }
}

/// [D4] `s` is listed under `port` in the entries `t`.
pub open spec fn listed<TS>(t: Seq<(usize, Antichain<TS>)>, port: usize, s: TS) -> bool {
    exists|i: int, m: int| 0 <= i < t.len() && 0 <= m < t[i].1@.len() && t[i].0 == port && #[trigger] t[i].1@[m] == s
}

/// [D4] Some summary listed under `port` in `t` is at or below `s`.
pub open spec fn dominated<TS: crate::ports::timely::order::PartialOrder>(t: Seq<(usize, Antichain<TS>)>, port: usize, s: TS) -> bool {
    exists|i: int, m: int| 0 <= i < t.len() && 0 <= m < t[i].1@.len() && t[i].0 == port && (#[trigger] t[i].1@[m]).spec_less_equal(&s)
}

/// [D4] `b` lists every element of `a`'s entries under the same port, and dominates each: what
/// `freeze` keeps of what was added (soundness and completeness of the merge). The inner
/// existentials are the functions above, so that the triggers are ground.
pub open spec fn conn_refines<TS: crate::ports::timely::order::PartialOrder>(a: Seq<(usize, Antichain<TS>)>, b: Seq<(usize, Antichain<TS>)>) -> bool {
    &&& forall|j: int, k: int| #![trigger b[j].1@[k]] 0 <= j < b.len() && 0 <= k < b[j].1@.len() ==> listed(a, b[j].0, b[j].1@[k])
    &&& forall|i: int, m: int| #![trigger a[i].1@[m]] 0 <= i < a.len() && 0 <= m < a[i].1@.len() ==> dominated(b, a[i].0, a[i].1@[m])
}

impl<TS: Clone> Clone for PortConnectivityBuilder<TS> {
    fn clone(&self) -> (r: Self)
        ensures r.spec_len() == self.spec_len(),
    {
        Self { entries: self.entries.clone() }
    }
}

impl<TS> Default for PortConnectivityBuilder<TS> {
    fn default() -> Self {
        Self { entries: Vec::new() }
    }
}

impl<TS> PortConnectivityBuilder<TS> {
    /// [D4] `Default::default()`, specified (the derived `Default` has no contract).
    pub fn empty() -> (r: Self)
        ensures r.spec_entries().len() == 0,
    {
        Self { entries: Vec::new() }
    }
    /// Inserts a summary element for `index`.
    ///
    /// Equivalent to `add_port` with a single-element antichain.
    pub fn insert(&mut self, index: usize, element: TS) {
        self.add_port(index, Antichain::from_elem(element));
    }
    /// Introduces a summary for `port`, which `freeze` will merge with any other
    /// summaries for the same port.
    ///
    /// Summaries for the same port are merged by antichain insertion, and describe the
    /// union of the claimed paths. Empty summaries are discarded.
    pub fn add_port(&mut self, port: usize, summary: Antichain<TS>)
        ensures
            summary@.len() > 0 ==> self.spec_entries() == old(self).spec_entries().push((port, summary)),
            summary@.len() == 0 ==> self.spec_entries() == old(self).spec_entries(),
    {
        if !summary.is_empty() {
            self.entries.push((port, summary));
        }
    }
    /// Canonicalizes the accumulated summaries into a readable `PortConnectivity`.
    ///
    /// Duplicate ports are merged by antichain insertion, whose result is independent of
    /// the order in which elements were introduced.
    // [port, D2, T3] `mut self` → a local; `sort_unstable_by_key` → the shim's (a permutation) with a
    // plain-identifier closure parameter; the `Some((last, antichain)) if ..` pattern on a `&mut` pair
    // → a binding; `for element in summary` (the `IntoIterator` impl is outside `verus!`) → `drain()`.
    // [port, D4, T3 / T16] the consuming `for` over `this.entries` as an index loop that swaps each
    // entry out; `entries.last_mut()` as an index; `for element in summary.drain()` as an index loop
    // over `elements()` with `clone_of` (G10): the same merge, so that it carries its contract
    // (`conn_refines`: nothing invented, nothing lost up to domination). `TS: Clone` is what every
    // summary type has (`PathSummary: Clone`).
    pub fn freeze(self) -> (r: PortConnectivity<TS>) where TS : crate::ports::timely::order::PartialOrder + Clone
        ensures crate::ports::timely::progress::frontier::order_po::<TS>() ==> conn_refines(self.spec_entries(), r.spec_entries()),
    {
        let mut this = self;
        let ghost e0 = this.entries@;
        crate::ports::timely::shims::collections::sort_unstable_by_key(&mut this.entries, |e| e.0);
        let ghost sorted = this.entries@;
        let n = this.entries.len();
        let mut entries: Vec<(usize, Antichain<TS>)> = Vec::with_capacity(n);
        let ghost ord = crate::ports::timely::progress::frontier::order_po::<TS>();
        let mut i: usize = 0;
        while i < n
            invariant
                i <= n, n == this.entries@.len(), this.entries@.len() == sorted.len(),
                forall|j: int| i <= j < n ==> #[trigger] this.entries@[j] == sorted[j],
                ord == crate::ports::timely::progress::frontier::order_po::<TS>(),
                ord ==> conn_refines(sorted.take(i as int), entries@),
            decreases n - i,
        {
            let mut taken: (usize, Antichain<TS>) = (0, Antichain::new());
            core::mem::swap(&mut taken, &mut this.entries[i]);
            let (port, summary) = taken;
            let ghost before = entries@;
            let m = entries.len();
            if m > 0 && entries[m - 1].0 == port {
                let last = &mut entries[m - 1];
                let ghost base = before[m - 1].1@;
                let elems = summary.elements();
                let k_end = elems.len();
                let mut k: usize = 0;
                proof {
                    if ord {
                        reveal(crate::ports::timely::progress::frontier::order_po);
                        assert forall|x: int| 0 <= x < base.len() implies crate::ports::timely::progress::frontier::dom_in(last.1@, #[trigger] base[x]) by {
                            assert(last.1@[x].spec_less_equal(&base[x]));
                        }
                        assert(summary@.take(0) =~= Seq::<TS>::empty());
                    }
                }
                while k < k_end
                    invariant
                        k <= k_end, k_end == summary@.len(), elems@ == summary@, last.0 == port,
                        ord == crate::ports::timely::progress::frontier::order_po::<TS>(),
                        // what the antichain held is kept up to domination, and nothing but the
                        // old elements and the ones merged so far is in it
                        base == before[m - 1].1@,
                        ord ==> Self::merged(base, summary@, k as int, last.1@),
                    decreases k_end - k,
                {
                    let ghost prev = last.1@;
                    let element = crate::ports::timely::shims::ghost::clone_of(&elems[k]);
                    let inserted = last.1.insert(element);
                    proof {
                        if ord {
                            reveal(crate::ports::timely::progress::frontier::order_po);
                            Self::lemma_merge_iter(base, summary@, k as int, prev, last.1@, inserted);
                        }
                    }
                    k += 1;
                }
                proof {
                    if ord {
                        assert(summary@.take(k_end as int) =~= summary@);
                        assert(sorted.take(i + 1) =~= sorted.take(i as int).push(sorted[i as int]));
                        Self::lemma_merge_step(sorted.take(i as int), before, entries@, port, summary, m - 1);
                    }
                }
            } else {
                entries.push((port, summary));
                proof {
                    if ord {
                        assert(sorted.take(i + 1) =~= sorted.take(i as int).push(sorted[i as int]));
                        Self::lemma_push_step(sorted.take(i as int), before, port, summary);
                    }
                }
            }
            i += 1;
        }
        proof {
            if ord {
                assert(sorted.take(n as int) =~= sorted);
                Self::lemma_refines_perm(e0, sorted, entries@);
            }
        }
        PortConnectivity { entries }
    }

    /// [D4] `conn_refines` from a permutation of the left side: the same elements under the same
    /// ports, so the same statements.
    proof fn lemma_refines_perm(a: Seq<(usize, Antichain<TS>)>, b: Seq<(usize, Antichain<TS>)>, c: Seq<(usize, Antichain<TS>)>)
        where TS: crate::ports::timely::order::PartialOrder
        requires a.to_multiset() == b.to_multiset(), conn_refines(b, c),
        ensures conn_refines(a, c),
    {
        assert forall|j: int, k: int| #![trigger c[j].1@[k]] 0 <= j < c.len() && 0 <= k < c[j].1@.len() implies listed(a, c[j].0, c[j].1@[k]) by {
            assert(listed(b, c[j].0, c[j].1@[k]));
            let (ib, mb) = choose|ib: int, mb: int| 0 <= ib < b.len() && 0 <= mb < b[ib].1@.len() && b[ib].0 == c[j].0 && #[trigger] b[ib].1@[mb] == c[j].1@[k];
            vstd::seq_lib::to_multiset_contains(a, b[ib]);
            vstd::seq_lib::to_multiset_contains(b, b[ib]);
            assert(b.contains(b[ib]));
            assert(a.contains(b[ib]));
            let ia = choose|ia: int| 0 <= ia < a.len() && a[ia] == b[ib];
            assert(a[ia].1@[mb] == c[j].1@[k]);
        }
        assert forall|i: int, m: int| #![trigger a[i].1@[m]] 0 <= i < a.len() && 0 <= m < a[i].1@.len() implies dominated(c, a[i].0, a[i].1@[m]) by {
            vstd::seq_lib::to_multiset_contains(a, a[i]);
            vstd::seq_lib::to_multiset_contains(b, a[i]);
            assert(a.contains(a[i]));
            assert(b.contains(a[i]));
            let ib = choose|ib: int| 0 <= ib < b.len() && b[ib] == a[i];
            assert(b[ib].1@[m] == a[i].1@[m]);
            assert(dominated(c, b[ib].0, b[ib].1@[m]));
        }
    }

    /// [D4] Appending an entry to the input and the output together keeps `conn_refines`.
    proof fn lemma_push_step(a: Seq<(usize, Antichain<TS>)>, b: Seq<(usize, Antichain<TS>)>, port: usize, summary: Antichain<TS>)
        where TS: crate::ports::timely::order::PartialOrder
        requires crate::ports::timely::progress::frontier::order_po::<TS>(), conn_refines(a, b),
        ensures conn_refines(a.push((port, summary)), b.push((port, summary))),
    {
        reveal(crate::ports::timely::progress::frontier::order_po);
        let a2 = a.push((port, summary));
        let b2 = b.push((port, summary));
        let na = a.len() as int;
        let nb = b.len() as int;
        assert forall|j: int, k: int| #![trigger b2[j].1@[k]] 0 <= j < b2.len() && 0 <= k < b2[j].1@.len() implies listed(a2, b2[j].0, b2[j].1@[k]) by {
            if j < nb {
                assert(b2[j] == b[j]);
                assert(listed(a, b[j].0, b[j].1@[k]));
                let (i, m) = choose|i: int, m: int| 0 <= i < a.len() && 0 <= m < a[i].1@.len() && a[i].0 == b[j].0 && #[trigger] a[i].1@[m] == b[j].1@[k];
                assert(a2[i] == a[i]);
                assert(a2[i].1@[m] == b2[j].1@[k]);
            } else {
                assert(b2[j] == (port, summary));
                assert(a2[na] == (port, summary));
                assert(a2[na].1@[k] == b2[j].1@[k]);
            }
        }
        assert forall|i: int, m: int| #![trigger a2[i].1@[m]] 0 <= i < a2.len() && 0 <= m < a2[i].1@.len() implies dominated(b2, a2[i].0, a2[i].1@[m]) by {
            if i < na {
                assert(a2[i] == a[i]);
                assert(dominated(b, a[i].0, a[i].1@[m]));
                let (j, k) = choose|j: int, k: int| 0 <= j < b.len() && 0 <= k < b[j].1@.len() && b[j].0 == a[i].0 && (#[trigger] b[j].1@[k]).spec_less_equal(&a[i].1@[m]);
                assert(b2[j] == b[j]);
                assert(b2[j].1@[k].spec_less_equal(&a2[i].1@[m]));
            } else {
                assert(a2[i] == (port, summary));
                assert(b2[nb] == (port, summary));
                assert(b2[nb].1@[m].spec_less_equal(&a2[i].1@[m]));
            }
        }
    }

    /// [D4] The state of one antichain while `freeze` merges `items` into it, `k` merged so far:
    /// what it held (`base`) and the items merged are dominated, and nothing else is in it.
    pub open spec fn merged(base: Seq<TS>, items: Seq<TS>, k: int, cur: Seq<TS>) -> bool
        where TS: crate::ports::timely::order::PartialOrder
    {
        &&& forall|x: int| 0 <= x < base.len() ==> crate::ports::timely::progress::frontier::dom_in(cur, #[trigger] base[x])
        &&& forall|x: int| 0 <= x < k ==> crate::ports::timely::progress::frontier::dom_in(cur, #[trigger] items[x])
        &&& forall|y: int| 0 <= y < cur.len() ==> base.contains(#[trigger] cur[y]) || items.take(k).contains(cur[y])
    }

    /// [D4] One `insert` of `items[k]` keeps `merged`, now with `k + 1`.
    proof fn lemma_merge_iter(base: Seq<TS>, items: Seq<TS>, k: int, prev: Seq<TS>, after: Seq<TS>, inserted: bool)
        where TS: crate::ports::timely::order::PartialOrder
        requires
            crate::ports::timely::progress::frontier::order_po::<TS>(),
            0 <= k < items.len(),
            Self::merged(base, items, k, prev),
            !inserted ==> after == prev && crate::ports::timely::progress::frontier::dom_in(prev, items[k]),
            inserted ==> after == prev.filter(|x: TS| !items[k].spec_less_equal(&x)).push(items[k]),
        ensures Self::merged(base, items, k + 1, after),
    {
        reveal(crate::ports::timely::progress::frontier::order_po);
        Antichain::<TS>::lemma_insert_dominates(prev, after, items[k], inserted);
        assert(items.take(k + 1) =~= items.take(k).push(items[k]));
        assert forall|x: int| 0 <= x < base.len() implies crate::ports::timely::progress::frontier::dom_in(after, #[trigger] base[x]) by {
            let y0 = choose|y0: int| 0 <= y0 < prev.len() && (#[trigger] prev[y0]).spec_less_equal(&base[x]);
            assert(crate::ports::timely::progress::frontier::dom_in(after, prev[y0]));
            let y = choose|y: int| 0 <= y < after.len() && (#[trigger] after[y]).spec_less_equal(&prev[y0]);
            assert(after[y].spec_less_equal(&base[x]));
        }
        assert forall|x: int| 0 <= x < k + 1 implies crate::ports::timely::progress::frontier::dom_in(after, #[trigger] items[x]) by {
            if x < k {
                let y0 = choose|y0: int| 0 <= y0 < prev.len() && (#[trigger] prev[y0]).spec_less_equal(&items[x]);
                assert(crate::ports::timely::progress::frontier::dom_in(after, prev[y0]));
                let y = choose|y: int| 0 <= y < after.len() && (#[trigger] after[y]).spec_less_equal(&prev[y0]);
                assert(after[y].spec_less_equal(&items[x]));
            }
        }
        assert forall|y: int| 0 <= y < after.len() implies base.contains(#[trigger] after[y]) || items.take(k + 1).contains(after[y]) by {
            if prev.contains(after[y]) {
                let z = choose|z: int| 0 <= z < prev.len() && prev[z] == after[y];
                if items.take(k).contains(prev[z]) {
                    let w = choose|w: int| 0 <= w < items.take(k).len() && items.take(k)[w] == prev[z];
                    assert(items.take(k + 1)[w] == after[y]);
                }
            } else {
                assert(after[y] == items[k]);
                assert(items.take(k + 1)[k] == items[k]);
            }
        }
    }

    /// [D4] Merging an entry into the output's antichain `j` (same port) keeps `conn_refines`,
    /// given `merged` for that antichain (what the inner loop leaves).
    proof fn lemma_merge_step(a: Seq<(usize, Antichain<TS>)>, b: Seq<(usize, Antichain<TS>)>, b2: Seq<(usize, Antichain<TS>)>, port: usize, summary: Antichain<TS>, j: int)
        where TS: crate::ports::timely::order::PartialOrder
        requires
            conn_refines(a, b), 0 <= j < b.len(), b[j].0 == port,
            b2.len() == b.len(), forall|x: int| 0 <= x < b.len() && x != j ==> b2[x] == b[x], b2[j].0 == port,
            Self::merged(b[j].1@, summary@, summary@.len() as int, b2[j].1@),
            crate::ports::timely::progress::frontier::order_po::<TS>(),
        ensures conn_refines(a.push((port, summary)), b2),
    {
        reveal(crate::ports::timely::progress::frontier::order_po);
        assert(summary@.take(summary@.len() as int) =~= summary@);
        let a2 = a.push((port, summary));
        let na = a.len() as int;
        assert forall|j2: int, k: int| #![trigger b2[j2].1@[k]] 0 <= j2 < b2.len() && 0 <= k < b2[j2].1@.len() implies listed(a2, b2[j2].0, b2[j2].1@[k]) by {
            if j2 != j {
                assert(b2[j2] == b[j2]);
                assert(listed(a, b[j2].0, b[j2].1@[k]));
                let (i, m) = choose|i: int, m: int| 0 <= i < a.len() && 0 <= m < a[i].1@.len() && a[i].0 == b[j2].0 && #[trigger] a[i].1@[m] == b[j2].1@[k];
                assert(a2[i] == a[i]);
                assert(a2[i].1@[m] == b2[j2].1@[k]);
            } else {
                let e = b2[j].1@[k];
                if b[j].1@.contains(e) {
                    let x = choose|x: int| 0 <= x < b[j].1@.len() && b[j].1@[x] == e;
                    assert(listed(a, b[j].0, b[j].1@[x]));
                    let (i, m) = choose|i: int, m: int| 0 <= i < a.len() && 0 <= m < a[i].1@.len() && a[i].0 == b[j].0 && #[trigger] a[i].1@[m] == b[j].1@[x];
                    assert(a2[i] == a[i]);
                    assert(a2[i].1@[m] == b2[j].1@[k]);
                } else {
                    let x = choose|x: int| 0 <= x < summary@.len() && summary@[x] == e;
                    assert(a2[na] == (port, summary));
                    assert(a2[na].1@[x] == b2[j].1@[k]);
                }
            }
        }
        assert forall|i: int, m: int| #![trigger a2[i].1@[m]] 0 <= i < a2.len() && 0 <= m < a2[i].1@.len() implies dominated(b2, a2[i].0, a2[i].1@[m]) by {
            if i < na {
                assert(a2[i] == a[i]);
                assert(dominated(b, a[i].0, a[i].1@[m]));
                let (j1, k1) = choose|j1: int, k1: int| 0 <= j1 < b.len() && 0 <= k1 < b[j1].1@.len() && b[j1].0 == a[i].0 && (#[trigger] b[j1].1@[k1]).spec_less_equal(&a[i].1@[m]);
                if j1 != j {
                    assert(b2[j1] == b[j1]);
                    assert(b2[j1].1@[k1].spec_less_equal(&a2[i].1@[m]));
                } else {
                    assert(crate::ports::timely::progress::frontier::dom_in(b2[j].1@, b[j].1@[k1]));
                    let y = choose|y: int| 0 <= y < b2[j].1@.len() && (#[trigger] b2[j].1@[y]).spec_less_equal(&b[j].1@[k1]);
                    assert(b2[j].1@[y].spec_less_equal(&a2[i].1@[m]));
                }
            } else {
                assert(a2[i] == (port, summary));
                assert(crate::ports::timely::progress::frontier::dom_in(b2[j].1@, summary@[m]));
                let y = choose|y: int| 0 <= y < b2[j].1@.len() && (#[trigger] b2[j].1@[y]).spec_less_equal(&summary@[m]);
                assert(b2[j].1@[y].spec_less_equal(&a2[i].1@[m]));
            }
        }
    }
}

} // verus!

impl<TS> FromIterator<(usize, Antichain<TS>)> for PortConnectivityBuilder<TS> {
    fn from_iter<T>(iter: T) -> Self where T: IntoIterator<Item = (usize, Antichain<TS>)> {
        Self { entries: iter.into_iter().filter(|(_,p)| !p.is_empty()).collect() }
    }
}

/// Internal connectivity from one port to any number of opposing ports.
///
/// Always in canonical form: ports sorted and distinct, antichains non-empty.
/// Values are constructed by `PortConnectivityBuilder::freeze` (or collected from
/// an iterator), and offer no mutation.
verus! {

// [port, D2, T4] `Clone` is written by hand below (Verus does not specify a derived Clone).
#[derive(Debug, Eq, PartialEq)]
pub struct PortConnectivity<TS> {
    /// Pairs of port and path summary antichain, sorted by distinct port.
    entries: Vec<(usize, Antichain<TS>)>,
}

impl<TS> PortConnectivity<TS> {
    /// [D2] The entries, for contracts (the field is private).
    pub closed spec fn spec_entries(&self) -> Seq<(usize, Antichain<TS>)> {
        self.entries@
    }
}

impl<TS: Clone> Clone for PortConnectivity<TS> {
    fn clone(&self) -> (r: Self)
        ensures r.spec_entries().len() == self.spec_entries().len(),
    {
        Self { entries: self.entries.clone() }
    }
}

/// [port, D2, T3] The iterator `iter_ports` returns (`impl Iterator` with a
/// `map` closure in the original): the same items, `(port, &antichain)`.
pub struct PortIter<'a, TS> {
    entries: &'a [(usize, Antichain<TS>)],
    pos: usize,
}

impl<'a, TS> vstd::std_specs::iter::IteratorSpecImpl for PortIter<'a, TS> {
    open spec fn obeys_prophetic_iter_laws(&self) -> bool { false }
    uninterp spec fn remaining(&self) -> Seq<Self::Item>;
    uninterp spec fn produces(&self) -> Seq<bool>;
    open spec fn decrease(&self) -> Option<nat> { None }
    open spec fn peek(&self, index: int) -> Option<Self::Item> { None }
}

impl<'a, TS> Iterator for PortIter<'a, TS> {
    type Item = (usize, &'a Antichain<TS>);
    fn next(&mut self) -> (r: Option<(usize, &'a Antichain<TS>)>) {
        if self.pos < self.entries.len() {
            let e = &self.entries[self.pos];
            self.pos = self.pos + 1;
            Some((e.0, &e.1))
        } else {
            None
        }
    }
}

impl<TS> Default for PortConnectivity<TS> {
    fn default() -> (r: Self)
        ensures r.spec_entries().len() == 0,
    {
        Self { entries: Vec::new() }
    }
}

} // verus!

impl<TS> IntoIterator for PortConnectivity<TS> {
    type Item = (usize, Antichain<TS>);
    type IntoIter = std::vec::IntoIter<(usize, Antichain<TS>)>;
    /// Consumes the connectivity, yielding each port and its antichain.
    fn into_iter(self) -> Self::IntoIter { self.entries.into_iter() }
}

verus! {

impl<TS> PortConnectivity<TS> {
    /// Borrowing iterator of port identifiers and antichains.
    // [port, D2, T3] `impl Iterator` with a `map` closure → the `PortIter` above (the same items).
    pub fn iter_ports<'a>(&'a self) -> PortIter<'a, TS> {
        PortIter { entries: &self.entries, pos: 0 }
    }
    /// [D4] The entries as a slice, for verified callers (`summarize_outputs`).
    pub fn entries(&self) -> (r: &[(usize, Antichain<TS>)])
        ensures r@ == self.spec_entries(),
    {
        &self.entries
    }
    /// Returns the associated path summary, if it exists.
    // [port, D2, T3] `binary_search_by_key(..).ok().map(..)` → the shim's search and a match.
    pub fn get(&self, index: usize) -> Option<&Antichain<TS>> {
        match crate::ports::timely::shims::collections::binary_search_port(&self.entries, index) {
            Some(position) => Some(&self.entries[position].1),
            None => None,
        }
    }
}

} // verus!

// [port, D4] `TS: Clone` added with `freeze`'s bound (every summary type is `Clone`).
impl<TS: crate::ports::timely::order::PartialOrder + Clone> FromIterator<(usize, Antichain<TS>)> for PortConnectivity<TS> {
    fn from_iter<T>(iter: T) -> Self where T: IntoIterator<Item = (usize, Antichain<TS>)> {
        iter.into_iter().collect::<PortConnectivityBuilder<TS>>().freeze()
    }
}

/// Progress information shared between parent and child.
verus! {

#[derive(Debug)]
pub struct SharedProgress<T: Timestamp> {
    /// Frontier capability changes reported by the parent scope.
    pub frontiers: Vec<ChangeBatch<T>>,
    /// Consumed message changes reported by the child operator.
    pub consumeds: Vec<ChangeBatch<T>>,
    /// Internal capability changes reported by the child operator.
    pub internals: Vec<ChangeBatch<T>>,
    /// Produced message changes reported by the child operator.
    pub produceds: Vec<ChangeBatch<T>>,
}

impl<T: Timestamp> SharedProgress<T> {
    /// Allocates a new shared progress structure.
    // [port, D2, T3] `vec![ChangeBatch::new(); n]` clones a fresh batch `n` times; vstd's `vec![x; n]`
    // spec says only that the elements are clones, so the batches are pushed one by one (the same
    // values) and are known well-formed.
    pub fn new(inputs: usize, outputs: usize) -> (r: Self)
        ensures r.wf(), r.frontiers@.len() == inputs, r.consumeds@.len() == inputs,
            r.internals@.len() == outputs, r.produceds@.len() == outputs,
    {
        SharedProgress {
            frontiers: new_batches(inputs),
            consumeds: new_batches(inputs),
            internals: new_batches(outputs),
            produceds: new_batches(outputs),
        }
    }
}

impl<T: Timestamp> SharedProgress<T> {
    /// [D2] Every batch is well-formed.
    pub open spec fn wf(&self) -> bool {
        &&& forall|i: int| 0 <= i < self.frontiers@.len() ==> #[trigger] self.frontiers@[i].wf()
        &&& forall|i: int| 0 <= i < self.frontiers@.len() ==> #[trigger] self.frontiers@[i].wf_ord()
        &&& forall|i: int| 0 <= i < self.consumeds@.len() ==> #[trigger] self.consumeds@[i].wf()
        &&& forall|i: int| 0 <= i < self.consumeds@.len() ==> #[trigger] self.consumeds@[i].wf_ord()
        &&& forall|i: int| 0 <= i < self.internals@.len() ==> #[trigger] self.internals@[i].wf()
        &&& forall|i: int| 0 <= i < self.internals@.len() ==> #[trigger] self.internals@[i].wf_ord()
        &&& forall|i: int| 0 <= i < self.produceds@.len() ==> #[trigger] self.produceds@[i].wf()
        &&& forall|i: int| 0 <= i < self.produceds@.len() ==> #[trigger] self.produceds@[i].wf_ord()
    }
}

/// [D2] `n` fresh change batches (what `vec![ChangeBatch::new(); n]` builds).
pub fn new_batches<T: Ord>(n: usize) -> (r: Vec<ChangeBatch<T>>)
    ensures r@.len() == n,
        forall|i: int| 0 <= i < n ==> #[trigger] r@[i].wf() && r@[i]@.len() == 0,
        forall|i: int| 0 <= i < n ==> #[trigger] r@[i].wf_ord(),
{
    let mut r: Vec<ChangeBatch<T>> = Vec::with_capacity(n);
    for k in 0..n
        invariant r@.len() == k,
            forall|i: int| 0 <= i < k ==> (#[trigger] r@[i]).wf() && r@[i]@.len() == 0,
            forall|i: int| 0 <= i < k ==> (#[trigger] r@[i]).wf_ord(),
    {
        let b = ChangeBatch::new();
        proof { b.lemma_fresh_wf_ord(); }
        r.push(b);
        assert(r@[k as int] == b);
    }
    r
}

} // verus!
