# Timely port audit (diff-1 ledger)

> Started 2026-10-03 at D1 (`roadmap.md` §4). Subject: timely-dataflow at
> `9efd010790a4368c30be6d803f1e4066187179e2` (`timely` 0.31.0, 2026-09-22), pinned in
> `third_party/timely.lock`; `scripts/fetch_timely.sh` fetches the reference copy,
> `scripts/port_seed_timely.py` seeds the port from it and `scripts/port_diff_timely.sh` measures every
> entry of this ledger module by module. Sections: §1 discipline · §2 allowed transformations (with the
> pre-port probe's measurements) · §3 what is ported and what is a shim · §4 diff-1 ledger · §5 compile
> status · §6 the fidelity and performance plan.

This document is the static chain of evidence for the claim "the port = the original". As for raft-rs
(`../raftrs/port-audit.md`), the two diffs are recorded in separate ledgers: **diff-1**, the port diff
(original source → compilable version, no ghost code; this document), and **diff-2**, the
instrumentation diff (pure additions; from D3 on).

## 1. Porting discipline

The rules are raft-rs's (`../raftrs/port-audit.md` §1), restated as the user set them for this port
(2026-10-03): change the original as little as possible; never change code logic, only rewrite
constructs the Verus subset does not support into supported ones; record every change; after the
port, analyze consistency with the original, including performance.

1. **Porting ≠ rewriting.** Structure, decomposition, call graph and statement order are kept as they
   are. Functions are not merged, split or reordered; control flow is not rewritten.
2. **Transform only where the Verus subset rejects the code**, and only with a transformation from
   the §2 list. A need the list does not cover means extending the list first, with its performance
   argument, and only then touching the code.
3. **Every category must be performance-equivalent or demonstrably better**, or its cost measured
   (§6).
4. **Module layout and public type shapes follow timely closely**: `src/ports/timely/progress/`
   mirrors `timely/src/progress/` file by file, and the public API keeps its names and shapes, so the
   port can replace the module inside a timely fork (`roadmap.md` §4 D5, §6).
5. **Mechanisms are shims, not rewrites.** The timely modules the port does not carry (logging,
   communication, scheduling, worker) and the external crates it depends on are supplied by
   `shims.rs` with the smallest surface the ported sources touch, so that every call site stays
   verbatim. A shim is a mechanism under a contract (`roadmap.md` §3.2: G2, G5, G7, G8), never
   protocol logic.
6. **License and attribution.** timely-dataflow is MIT. Every ported file keeps its original text
   with the `//!` port header placed before it; the NOTICE next to this repository's LICENSE is to be
   extended when D1 wraps up.

## 2. Allowed transformations (diff-1 categories, with measurements)

The categories T1–T9 are raft-rs's (`../raftrs/port-audit.md` §2) and keep their numbers; T10–T14 are
new for this port (`roadmap.md` §4 D1). The "measured" column is the pre-port probe below; the
"applied at D1" column is what the seed actually changed. Everything else waits for D2, when the
modules enter `verus!` and the subset restrictions bite (as T3–T6 did for raft-rs at A2).

| Category | No. | Transformation | Measured (probe) | Applied at D1 | Performance argument |
|---|---|---|---|---|---|
| logging | T1 | the logging calls stay in the source; the loggers are shims whose `log` does nothing | 14 `l.log(..)` sites in `broadcast.rs` / `subgraph.rs`, 2 in `reachability::logging` | 0 lines changed (shim) | zero cost: logging is off in the original unless a logger is registered |
| combinators | T3 | iterator chains → explicit loops; closures inlined | 281 chain hits / 125 closures | 0 | equivalent (rustc generates equivalent code), with one exception found 2026-11-02: `propagate_pointstamps`'s `maybe_shutdown.drain(..)` became a swap with a fresh `Vec` and an index loop, which freed the buffer at every call (one `malloc`, `realloc` and `free` per scheduling of a scope, a third of the fork's extra instructions on `barrier`, `perf.md` §6.5); since then the emptied buffer is swapped back, as `drain(..)` keeps it |
| generics / traits | T4 | `T: Timestamp`, `S: PathSummary` stay generic; `Box<dyn Operate>` / `Box<dyn Schedule>` (8 sites) become the child interface of T13 | 120 generic sites, 8 `dyn` | 0 | — |
| unsafe removal | T5 | `order.rs`'s `unsafe fn copy` in the columnation region (unused by progress tracking) | 1 site (`order.rs`) | 0 | not on any path the port exercises |
| sorting | T6 | `sort_unstable_by` / `sort` / `sort_unstable` with a specification | 14 sort/search sites (`change_batch::compact`, `Antichain::sort`, `BinaryRuns`, `summarize_outputs`, `subgraph::maybe_shutdown`) | 0 | equivalent |
| collection types | T7 | `HashMap` / `BTreeMap`: none in `progress/` | 0 | 0 | — |
| strings / formatting | T8 | `format!` in `Subgraph::build` (logger names), `println!` + `panic!` in `PerOperatorState::schedule`, `Debug` for `Antichain` | 3 `format!`, 3 `println!` | 0 | not on the hot path |
| other | T9 | one-off rewrites (`mem::take` ×5, `Option` combinators) | 5 | 0 | recorded item by item |
| T9-import | | import re-anchoring: `crate::` → `crate::ports::timely::`, and the modules / crates the port does not carry → `shims::` | — | 55 lines (table in §4) | none |
| external derives | T9-derive | `#[derive(Serialize, Deserialize, Columnar)]` and `#[columnar(..)]` dropped: proc-macro derives of external crates, which no shim can supply; the marker traits exist in `shims::serde` / `shims::columnar` so the `use` lines stay | 22 `Serialize` / `Deserialize` hits, 4 `Columnar` | 10 derive lists edited, 1 attribute dropped | none: the derives generate serialization code the progress module itself never calls (the `Bincode` wrapper is the wire format; the port's transport is the fork's) |
| SmallVec | T10 | `SmallVec<[T; N]>` → `shims::smallvec::SmallVec<A>`, a `Vec<A::Item>` behind SmallVec's name, constructors (`new`, `with_capacity`, `from_buf`) and the methods used (`drain` returning a `smallvec::Drain`, `into_vec`, `IntoIterator`, `From<&[T]>`, the comparison / hash traits); the rest through `Deref<Target = Vec<_>>` | 18 sites (`change_batch.rs` 6, `frontier.rs` 6, `stamp.rs` 6) | 0 lines of ported code changed (shim) | the inline storage for ≤ N elements is lost: one heap allocation per non-empty `Antichain` / `Stamp` / `ChangeBatch` (N = 1, 1, 2). Measured in §6; raft-rs's T5 (a `Vec` for a stack array) cost tens of nanoseconds **Revised 2026-10-09 (P-2 fix, §6.4):** the shim holds up to two elements inline (`Repr::{Empty, One, Two, Heap}`), its `Deref` target is the slice; the interface and the view are unchanged |
| columnar | T11 | `columnar::{Vecs, Index, Len}` reimplemented in `shims::columnar` **with columnar's own layout** (`values` back to back, `bounds` the end offsets; `Slice<&TC>` for `get`, `IterOwn` for `into_index_iter`), so the tracker's four tables keep their shape and the indexing code its cost | 21 sites (`reachability.rs` 13, `mod.rs` 4, `operate.rs` 2, `stamp.rs` 2) | 0 lines of ported code changed (shim) | equivalent: the same data layout and the same index arithmetic, without the generic `Columnar` machinery |
| worklist heap | T12 | `BinaryHeap<Reverse<_>>` → a port-owned heap with a specification | 7 sites (`subgraph.rs` 4, `reachability.rs` 3) | 0 (D2) | the worklist is `propagate_all`'s hot loop; measured when it lands |
| child interface | T13 | `Rc<RefCell<SharedProgress<T>>>` between a `Subgraph` and its children, and `Box<dyn Schedule>` / `Box<dyn Operate>` → a trusted child interface with the operator contract (G5) as its specification | 22 `Rc<RefCell` / `borrow` sites, 8 `dyn` | 0 (D2/D3; at D1 the originals compile as external code) | none: the same objects, behind a trait |
| peekable iteration | T14 | `itertools::peeking_take_while` in `propagate_all` step 1 → `shims::itertools::Itertools` (the same method on `Peekable`) at D1; index loops at D2 | 1 site, 2 uses | 0 (shim) | equivalent |
| types Verus cannot see as `Clone` | T15 | `()` → `Root` as the root timestamp; `Duration` timestamp impls external; no tuple `Timestamp` impl | 3 impl groups | D2 (2026-10-04) | the same values and orders; §4.3 |
| a generic `.clone()` the spec needs | T16 | `t.clone()` on a `T: Clone` whose result a proof must name → `shims::ghost::clone_of(&t)` (the same call inside; trusted: the clone is the value, G10). Verus's `Clone` has no contract for a generic `T` | 3 sites (`MutableAntichain::rebuild` ×2, `from_elem`); 2026-11-01 (R10): `extract_progress`'s non-last edge targets | D3 (2026-10-04) | the same call, `#[inline]`; §4.4 |
| `summarize_outputs` and `BinaryRuns` into `verus!` | T19 | the construction-time summary computation (trusted since D2) moved inside `verus!` and specified: the builder is passed instead of its two tables (the spec reads its shape); iterator chains → index loops (T3); the two pre-sorted reverse indexes (`binary_search_by_key` on the reverse-edge list, `partition_point` + `take_while` on the reverse-internal list) → at D4 a linear scan of the reverse-edge list and a direct scan of the connectivity rows (O(n) per visit: quadratic in a scope's ports, finding P-1, §6.4); **since 2026-10-07 (P-1 fix)** two arrays indexed by location built once (`src_of[n][p]`, the source of the edge into `Target(n, p)`; `rev_conn[n][q]`, the `(input, entry)` pairs naming output `q`, in input-then-entry order), each lookup O(1), the same proposals in the same order; `drain(..).peekable()` → an index loop over the sorted proposals; `mem::take` → a swap; `.clone()` → `clone_of`, `Default::default()` → `zero_of` (G10); `results.last_mut()` → an index; `into_iter().map(freeze).collect()` → a loop; (at D4) the reverse-edge scan stopped through its condition instead of a `break`, the index lookup has none | 1 function (`summarize_outputs`), ~250 lines | D4 (2026-10-05) | same rounds, same proposals, same merges; §4.5 |
| `BinaryRuns` (the sorted-runs map) | T20 | kept as is, its three methods trusted under a map contract (`position` finds a present key or none, `insert_batch` adds the batch, `into_sorted` is a permutation); `get_mut` → `position` + an index into `entries`, since a `&mut` return cannot carry the contract | 3 methods | D4 (2026-10-05) | the run structure is the structure's own invariant; the proof never needs the keys distinct (`freeze` merges duplicates anyway) |
| `Antichain::insert` / `insert_ref` | T21 | `self.elements.iter().any(|x| x.less_equal(&element))` → the helper loop `any_less_equal`; `retain(|x| !element.less_equal(x))` → the shim's `retain_not_above` (the same call, specified); `element.clone()` → `clone_of` | 2 methods | D4 (2026-10-05) | the same tests; the methods now carry their contract (what `summarize_outputs` and `freeze` need) |
| `PortConnectivityBuilder::freeze` | T22 | the consuming `for` → an index loop with swaps; `last_mut()` → an index; `for element in summary.drain()` → an index loop over `elements()` with `clone_of`; `TS: Clone` added to the bound (every summary type is `Clone`) | 1 method | D4 (2026-10-05) | the same merge; contract `conn_refines` (nothing invented, nothing lost up to domination) |
| `Builder::is_acyclic` into `verus!` | T23 | the zero-cycle check (a trusted diagnostic since D2) inside `verus!` with a contract: `true` means no cycle of zero summaries in the builder's graph (`no_zero_path`); iterator chains → index loops (T3); the `index_of` closure → the method `index_of`; `vec![0; n]` → pushes; `Location::from` → `new_target`; `summary == &Default::default()` → the shim `is_zero` (G10); `iter().filter(..).count()` → a loop; `while let Some(..) = pop()` → `while len > 0` with `pop().unwrap()`; the two `+= 1` → `checked_add`, and an in-degree that would overflow a `usize` answers `false` (the original panics in debug builds, wraps in release) | 1 function, ~90 lines | G1 (2026-10-05) | the same counts in the same order, the same answer; §4.7 |
| `Builder::build` gated | T24 | verified (trusted at D2): a graph that fails the check is refused (`refuse_zero_cycle`, a trusted diverging function that prints the original's two lines and aborts) where the original printed and proceeded; the tracker's ghost `acyclic` flag is set after the check and tied to the graph by `Tracker::wf` (`acyclic_flag_ok`: opaque, a function of the tables, so every method keeps it for free) | 1 function | G1 (2026-10-05) | the port's one behavioural change: a refusal instead of a warning (roadmap G1); §4.7 |
| `implement_refines_empty!` written out | T25 | the macro's twelve `Refines<Root>` impls (integers) written out per type, each with the trait's new `spec fn spec_to_outer` (a `macro_rules!` body cannot carry a `spec fn`, as for the integer timestamps at D3); `Duration`'s instance stays out (T15) | 1 macro, 12 impls | D7 (2026-10-07) | the same impls; §4.10 |
| `MutableAntichainFilter` supertrait | T26 | the trait gains `: Iterator<Item = (T, i64)> + Sized`, so `filter_through`'s contract can carry `update_iter`'s (the updates gain the filtered entries); the only impl is the blanket one over exactly such iterators | 1 trait header | D7 (2026-10-07) | no use changes; §4.10 |
| `Refines` bound on the scope's spec block and `build` | T27 | the port's own `impl Subgraph` block (its specs, proofs and the trusted `assemble`) and `SubgraphBuilder::build` carry `TInner: Refines<TOuter>`, as the original's method block does: the scope's invariant speaks of `to_outer` | 1 impl header, 1 signature | D7 (2026-10-07) | every caller builds a child scope, whose timestamp refines its parent's; §4.10 |
| `allocate_from` split | T28 | the call `summarize_outputs(&builder)` made in a verified `allocate_from`, the rest of the constructor (the iterator chains) the trusted `allocate_with`, which receives the table and states how it distributes the rows (a child's port gets its row flattened into the output tables, a scope input its row as the scope summary's); `build_tracker` returns the resulting ghost flag, `build` hands it to `assemble` | 1 function split, 1 call moved | D7 (2026-10-07) | the same call, the same order (the summaries were computed first in the original too); §4.11 |
| `implement_timestamp!` written out | T29 | the macro's twelve `Timestamp` impls (integers) written out per type, each with the trait's new `spec fn spec_minimum` (a `macro_rules!` body cannot carry it); `minimum` gains `ensures r == spec_minimum()`; `Refines` gains `spec_to_inner` / `spec_summarize` / `obeys_refines_spec` (the identity and `Product` obey, the integers refining `Root` do not claim to) | 1 macro, 12 impls | D7 (2026-10-07) | the same impls; the `Refines` laws (`outview::refines_laws`) proved for the identity and `Product` |
| the dataflow-construction surface and the D6 crates as shims | T30 | timely's `Scope` / `OperatorSlot` / `Stream` / pacts (`shims::dataflow`, the methods `builder_raw` calls, every body failing: not run in the crate), the `timely_container` crate copied whole (`shims::container`), the message encoding's crates (`shims::bytes` / `byteorder` / `bincode`, signatures only), `Bytesable`; the port's own module files for `dataflow/`, `dataflow/operators/`, `dataflow/operators/generic/` (the original's minus the operator library) and the not-ported `channels/pact.rs` (a re-export) | 4 module files, 6 shim modules | D6 (2026-10-07) | none on the ported code; §4.13 |
| `Capability` declared inside `verus!` | T31 | the struct opaque (`external_body`) inside `verus!`, its `PartialOrder` impl inside `verus!` with the D3 trait's spec members (claiming nothing: `obeys_order_spec` false) and the default `less_than` copied in (T3) | 1 struct, 1 impl | D6 (2026-10-07) | the same order; §4.13 |
| the push counter verified: its cell, its traits, its temporaries | T32 | `pushers::Counter`'s `Rc<RefCell<ChangeBatch<T>>>` as `shims::sharing::CountCell` (InvCell semantics: a ghost `pending` component and the invariant `count_inv`, a guard per borrow, `release` the guard's drop made explicit), constructed by `CountCell::from_batch(ChangeBatch::new())`; `produced()` outside `verus!` (`RefCell` in its signature); in `push`: the loop's iterator named, `update`'s two arguments named, the gate's temporary borrow named and `a \|\| { b }` written `if a { true } else { b }` (Verus rejects ghost code in that block); `Message` declared inside `verus!`; `Push` and `Accountable` inside `verus!` (`Accountable` gains `spec_record_count` and `record_count` ensures `r >= 0`); `Stamp::iter` states its iterator | 1 struct field, 1 constructor, 1 method moved, 5 temporaries / rewrites in `push`, 1 struct and 2 traits declared in `verus!` | D6 (2026-10-07) | the same calls in the same order; §4.15 |
| `Stamp::map_into` / `map_pointwise` take `F: Fn` | T33 | `impl FnMut(&T) -> _` → a type parameter `F: Fn(&T) -> _`: Verus re-reads an `FnMut` closure's state after every call, so a contract about the images (`logic.ensures`) is stable only for `Fn`. Every caller in timely passes a pure closure (`feedback.rs:134`, `enterleave.rs:171`, `enterleave.rs:200`, `tests/stamps.rs`) | 2 signatures | D6 (2026-10-07) | none: no caller is rejected; §4.16 |
| `compact`'s in-place writes as `set_delta` | T34 | `self.updates[k].1 = d` (an `IndexMut` through `DerefMut` to the `Vec`) → `self.updates.set_delta(k, d)`: the inline `SmallVec` derefs to a slice only (P-2); the sum is computed into a local first | 2 statements (`change_batch.rs`) | P-2 (2026-10-09) | the same writes; §6.4 |
| `extract_progress` carries the scope's log | T35 | `fn extract_progress(&self, pointstamps, temp_active)` → the same plus two ghost arguments (`Ghost(shape)`, `Ghost(log0)`) and a ghost result (`Ghost<Seq<Entry>>`): the R5 hook records one `RecvCap` mark per consumed message in the log the caller passes in and takes back (`activate_child`, `inject_initial`). Since R10 (2026-11-01) the ghost result also carries the report drained (`Ghost<(Seq<Entry>, ChildReport)>`). Ghost only: the exec body is unchanged, the signature erases to the original's | 2026-10-16 (R5b) |
| `initialize`'s injection loop | T18 | `for child in self.children.iter_mut() { child.extract_progress(&mut self.final_pointstamp, &mut self.temp_active); }` → the method `inject_initial` (an index loop inside `verus!`), which also starts the ghost log (G15) | 1 site (`initialize`) | D4 (2026-10-05) | the same loop; `initialize` stays plain Rust (T13) and calls it; §4.5 |
| the builder-filling lines of `SubgraphBuilder::build` | T17 | the statements that create the reachability builder, add child 0 and the children's summaries, push the stashed edges into the children and the builder, and call `builder.build` → one function `build_tracker` inside `verus!` (the `(0..outputs).map(..).collect()` as a push loop, `iter_mut().enumerate().skip(1)` as an index loop, `mem::take` as a swap with a fresh list; the reachability logger is created before the call instead of after the loops, no dependence either way) | 1 site (`build`) | D3 (2026-10-04) | the same statements in the same order; the function carries the constructors' contract (§4.4); its preconditions are G14 |
| `implement_total!` output wrapped | T36 | `impl TotalOrder for $index_type { }` → `verus! { impl TotalOrder for $index_type { } }` inside the macro body: Verus 0.2026.12.16 rejects an item that a macro call inside `verus!` produces without marking it for verification | 1 macro, 13 impls | 2026-12-16 | the same impls |

**Pre-port probe (2026-10-03, `scripts/raftrs_compat_probe.py third_party/timely/timely/src/progress`,
`cfg(test)` excluded)**: the progress module is 2,141 lines of code (3,981 physical). Iterator chains
281, closures 125, generic sites 120, `dyn` 8, `unwrap` / `panic` / `assert` 20, sort / search 14,
`mem::` 5, `format!` / `String` 3, `unsafe` 0 (the one in `order.rs` is outside `progress/`), `SmallVec`
18, columnar 21, `Rc<RefCell>` / `borrow` 22, `BinaryHeap` 7, `Serialize` / `Deserialize` 22. The
incompatible constructs sit inside the core functions (`propagate_all` is 115 chain hits in one
file), so, as for raft-rs, "mark it external wholesale" is not an option and the transformations are
statement by statement. Two differences from raft-rs: there is no protobuf boundary and no logging
macro to hoist (timely logs through method calls on an optional logger, which the shim makes inert),
and there are two external data-structure crates (`smallvec`, `columnar`) whose replacement is the
one place the port's representation differs from the original's (T10; T11 keeps the layout).

**D1 measurements (2026-10-03)**: getting the port to compile needed only T9-import and T9-derive. Every
other category stays at zero lines changed, because the external crates and the missing timely modules
are behind shims and Verus treats code outside `verus!` as external (rustc compiles it as it is).

## 3. What is ported, what is a shim, what is left out

### 3.1 File-level disposition

| timely file | Lines (physical) | Disposition |
|---|---|---|
| `progress/{mod,timestamp,stamp,operate,broadcast,change_batch,frontier,reachability,subgraph}.rs` | 3,981 | ported, file by file |
| `order.rs` (`PartialOrder`, `TotalOrder`, `Product`, tuple orders) | 263 | ported (the progress module's bounds); its `columnation` region impls compile against a shim and are unused |
| `dataflow/operators/capability.rs`, `generic/{builder_raw,builder_rc,handles,operator_info}.rs`, `channels/mod.rs`, `channels/{pushers,pullers}/{mod,counter}.rs`, `channels/pushers/{progress,tee,exchange}.rs` | 2,242 | **D6 (2026-10-07)**: ported, seeded verbatim (§4.13); the capability discipline (the operator side of G5) |
| `dataflow/{scope,stream}.rs`, `channels/pact.rs`, `operators/generic/operator.rs`, `operators/{core,vec}/` | — | **shims** at D6 (T30): construction surface only; the operator library is not ported |
| `logging.rs`, `logging_core`, `communication/`, `scheduling/`, `worker.rs` | — | **shims** (`shims.rs`, 941 lines): mechanisms under contract, §3.2 |
| `columnar`, `columnation`, `smallvec`, `serde`, `itertools`, `timely_container`, `timely_logging` | — | **shims** (`shims.rs`) |
| `*/tests`, doc tests | — | `cfg(test)` modules are carried verbatim inside the files but not compiled; doc tests are not carried |

### 3.2 The shims and their contracts

| Shim | Stands for | What it does | Contract / trust (roadmap §3.2) |
|---|---|---|---|
| `shims::columnar` | `columnar::{Vecs, Slice, Index, Len, IterOwn, Columnar}` | the same layout and index arithmetic as columnar 0.13.2; **D2: `Vecs` inside `verus!`** with specs for the two nestings the tracker uses (`wf`: monotone offsets inside `values`; `spec_len` / `spec_ports` / `spec_entries`) and the verified readers `get1` / `get2` (bounds-checked index arithmetic). The `Index` / `Len` / `Slice` / `IterOwn` machinery that builds the lists stays outside, used by the trusted constructor only | a data structure of the port (T11) |
| `shims::collections` | `std::collections::BinaryHeap`, `std::cmp::Reverse`, `Some(x).into_iter()`, `Vec::sort_unstable_by_key`, `binary_search_by_key(..).ok()` | **D2 (T12)**: `BinaryHeap` opaque with a sequence view (`push` appends; `pop` / `peek` return some element — **D3**: a maximum by the element type's `cmp_spec`, i.e. for `Reverse<X>` a minimum of `X`, the worklist's minimality guard); `Reverse` as a plain struct Verus can see (its `Ord` outside; **D3**: its `Eq` / `Ord` spec impls reverse the inner order); `Once` (the one-element iterator; **D3**: obeys vstd's iterator laws, `remaining` = the item then nothing, so `update_iter(once(x))` has its contract); the two `Vec` operations with permutation / position contracts | trusted one-liners, each the original std call; the heap's maximum and `Reverse`'s order are std's documented behaviour |
| `shims::smallvec` | `smallvec::{SmallVec, Drain, IntoIter}` | a `Vec` behind SmallVec's interface; **D2: inside `verus!`** with `View` to `Seq`, reads through `Deref` to `Vec` (vstd's specs), writes through `DerefMut` (final-style contract); `Drain` / `IntoIter` are opaque wrappers of std's with vstd's iterator spec (`remaining`, `decrease`) and a trusted `next` | a data structure of the port (T10). Trusted one-liners (`external_body`, each the original std call): `from_buf`, `drain(..)`, `sort_unstable_by` (a permutation), `sort_by_first_key` (D3: `sort_unstable_by(|x, y| x.0.cmp(&y.0))` with its order stated: a permutation, sorted by `Ord`'s `cmp_spec` when the key type obeys it), `retain_nonzero` (D3: `retain(|x| x.1 != 0)` = `filter(nonzero_delta())`), `Drain::next` / `IntoIter::next`; `extend` of a generic iterator is verified (`exec_allows_no_decreases_clause`: a generic iterator has no measure) **Since 2026-10-09 (P-2):** inline storage for up to two elements in a safe enum (`One(T)`, `Two([T; 2])`, `Heap(Vec<T>)`), `Deref` to the slice through `slice::from_ref` / the array's slice; verified now: `new`, `with_capacity`, `len`, `is_empty`, `as_slice`, `deref`, `push`, `clear`, `reserve`, `insert`, `pop`, `into_vec`, `from_vec`, `set_delta`, `extend`, `clone`; trusted as before (same contracts, bodies over the enum with inline fast paths): `drain` / `Drain::next`, `IntoIter`, `sort*`, `retain*`, `partition_point`, `from_slice`, `from_buf`; new trusted facts: `split2` (a slice pattern, one line) and two std specifications (`slice::from_ref`, `Vec::from([T; N])`) **2026-11-02 (perf):** `push` inlines the heap, empty and one-element cases and spills two to the heap out of line (`spill`, verified); `retain_ext` asks the predicate by reference and rebuilds an inline representation only when an element goes; the iterators' `next` carry `#[inline]`: `barrier` 1.137 → 1.075 of the original's instructions (`perf.md` §6.6) **2026-11-03 (perf):** `clone` of a spilled vector of at most two elements gives the inline representation, as the crate's `clone` (from the slice) does; the progress broadcast clones every message once per further worker, and a compacted batch stays spilled, so each clone allocated and the receiving worker freed it: `openloop` at 16 workers 1.45-1.72 → 1.00-1.08 of the original's latency (`perf.md` §6.8) |
| `shims::ghost` | — | **D3**: `ExactFlag`, a `Ghost<bool>` wrapped so a struct keeping it keeps its derives (`Debug` prints nothing, `==` is true; erased at runtime): `ChangeBatch`'s sticky "every accumulation was within `i64`" flag; `clone_of` (T16); **G1**: `is_zero` (`summary == &Default::default()`, T23) | `ExactFlag` is ghost (no trust); `clone_of` and `is_zero` are G10 (trusted: a timestamp's clone is the value; the default is the zero summary and `==` is equality on the summary types the port runs with) |
| `Tracker::allocate_from` (trusted constructor, `reachability.rs`) | the original's constructor | builds the four nested tables and the per-operator antichains by iterator chains; **D3**: its postcondition states `refines` with a one-configuration trace, `exact`, `guarded`, and (the constructors' contract) `tables_of`: the shape is the builder's, each `nodes` row is the input's connectivity flattened in order (`conn_flat`, what the `flat_map` builds), each `edges` row is the output's target list; `Builder::build` passes the same contract on | **G11**: the initial configuration (empty antichains, empty worklist) is the spec's `init_config`; the tables are duplicate-free (the builder's antichains, one stream per input) and the shape indexable (`structural`); the tables are the builder's |
| `shims::num` | — | `wrapping_add_i64` / `wrapping_neg_i64`: `i64::wrapping_add` / `wrapping_neg` with the contract "the result when it fits" (`wrapping_neg_i64` also states that `i64::MIN` wraps to itself, R10); `CheckedAdd` (`checked_add` per integer type) | T8 (D2): the accumulations the original does with `+=` / `-x` on deltas; see §4.3 |
| `shims::sharing` | `Rc<RefCell<SharedProgress<T>>>`, `Rc<RefCell<ChangeBatch<T>>>` | **D2 (T13)**: opaque cells whose `borrow_mut` hands out a guard; the guard's `Deref` / `DerefMut` expose the contents to the verifier for the borrow's duration with the cell's structural shape (`inputs()` / `outputs()`: the batch lists' lengths, fixed at construction) and the batches' well-formedness (D3: `wf` and `wf_ord`, the canonical compacted prefix) | G5-structural: nobody resizes the lists; every writer keeps the batches well-formed (the verified scope by proof, the child operators by G5) |
| `shims::scheduling` (D2 additions) | `Rc<RefCell<Activations>>`, `Rc<[usize]>` | `ActivationsCell`: `activate(path)` and `for_extensions_into(path, heap)` (the original's closure pushing into `temp_active`), with `bound()` = the scope's children count; `PathRc`: the scope address, opaque, `as_slice()` | G8: the activations name children of this scope only (trusted) |
| `broadcast::ProgressChannel`, `broadcast::ProgressLogging`, `subgraph::ChildLogger`, `reachability::logging::TrackerLogger` | `Box<dyn Push>` + `Box<dyn Pull>`; the optional loggers | opaque; `push(msg)` returns what the pusher left, `pull()` takes the message out of the slot (its batch well-formed and naming locations of the channel's dataflow, `shape()`); the loggers' methods are the original's logging closures verbatim | G2 (the transport delivers this dataflow's messages), G7 (logging outside the proof) |
| `shims::serde` | `Serialize`, `Deserialize` | marker traits | none (no code is generated) |
| `shims::itertools` | `Itertools::peeking_take_while` on `Peekable` | the same semantics | a data structure of the port (T14); gone at D2 |
| `shims::columnation` | `Columnation`, `Region` | the trait signatures `order.rs` implements | unused by the port |
| `shims::logging`, `logging_core`, `timely_logging`, `timely_container` | timely's event types, `Logger`, `TypedLogger` | the event types as in timely; `log` and `flush` do nothing | G7: logging is outside the proof |
| `shims::communication` | `Push`, `Pull` | the traits as in timely_communication | G2: the transport is a mechanism (FIFO per pair, no loss, no duplication); the fork's real channel in D5 |
| `shims::scheduling` | `Schedule`, `Activations` | `Schedule` as in timely; `Activations` is a verbatim subset of timely's (`activate` / `advance` / `for_extensions` / `map_active`, the same `bounds` / `slices` logic; the timer queue and the inter-thread channel left out). The subgraph's child-scheduling order depends on this logic, so the shim keeps it rather than approximating it (2026-10-04; the first cut consumed activations on read and the subgraph trace showed it) | G8: scheduling policy, not protocol state |
| `shims::worker` | `Worker` (`index`, `peers`, `config`, `new_identifier`, `activations`, `logging`, `logger_for`, `broadcast`), `ProgressMode` | a single worker; `broadcast` is a loopback queue | the host; D5 runs the port in real timely |
| `ExchangeData`, `Bincode` | `timely::{ExchangeData, Bincode}` | a bound (blanket) and a payload wrapper with `Deref` | none |

### 3.3 Gate

No configuration gate yet: D1 compiles everything in `progress/`. The gate of `roadmap.md` §3.1
(root scope only, all children local leaf operators, one dataflow per worker) is D3's, stated as the
coupling's `gate` predicate and checked by a gated constructor.

## 4. diff-1 ledger (one row per transformation)

The port is seeded by `scripts/port_seed_timely.py`; the table is its output, re-measured by
`scripts/port_diff_timely.sh` (header lines excluded). "Verbatim" counts the original's lines that
appear unchanged in the port.

### 4.1 Seed: import re-anchoring and external derives (2026-10-03)

| Module | Original lines | Rewrites | Of which | Verbatim |
|---|---|---|---|---|
| `order.rs` | 261 | 12 | crate re-anchor 7, `columnar` → shim 1, `columnation` → shim 1, `serde` → shim 1, derive dropped 1 (`Serialize, Deserialize, Columnar` on `Product`), `#[columnar]` dropped 1 | 95.4% |
| `progress/mod.rs` | 106 | 4 | `columnar` → shim 1, `serde` → shim 1, derive dropped 2 (`Location`, `Port`) | 96.2% |
| `progress/timestamp.rs` | 175 | 3 | crate re-anchor 2, `ExchangeData` → shim 1 | 98.3% |
| `progress/stamp.rs` | 184 | 8 | crate re-anchor 5, `serde` → shim 1, `smallvec` → shim 1, derive dropped 1 (`Stamp`) | 95.7% |
| `progress/operate.rs` | 204 | 5 | crate re-anchor 1, `PartialOrder` re-anchor 2, `scheduling` → shim 1, derive dropped 1 (`PortConnectivity`) | 97.5% |
| `progress/broadcast.rs` | 151 | 11 | crate re-anchor 2, `logging` → shim 6, `communication` → shim 1, `worker` → shim 1, `Bincode` → shim 1 | 92.7% |
| `progress/change_batch.rs` | 319 | 4 | `serde` → shim 1, `smallvec` → shim 2, derive dropped 1 (`ChangeBatch`) | 98.7% |
| `progress/frontier.rs` | 867 | 11 | crate re-anchor 2, `serde` → shim 1, `smallvec` → shim 6, derive dropped 2 (`Antichain`, `MutableAntichain`) | 98.7% |
| `progress/reachability.rs` | 1,040 | 12 | crate re-anchor 7, `columnar` → shim 1, `itertools` → shim 1, `logging_core` / `timely_logging` / `timely_container` → shim 3 | 98.8% |
| `progress/subgraph.rs` | 818 | 21 | crate re-anchor 9, `logging` → shim 8, `scheduling` → shim 2, `worker` → shim 2 | 97.4% |
| **Total** | **4,125** | **91** | 55 import re-anchors, 25 crate / module redirections, 10 derive lists, 1 attribute | **97.8%** |

Every rewrite is on a `use` line, a path inside a type or expression (`crate::…`, `smallvec::Drain`,
`columnar::Vecs`), or a `#[derive]` list. No statement of the original changed.

### 4.2 The port's own files (no counterpart in the original)

> Since A16 (2026-10-17) the audit surface `src/ports/timely/surface/` is port-own too: `views.rs`, `views_gen.rs`,
> `scope.rs`, `scope_gen.rs`, `couple.rs`, `bindings.rs`, `view_schema.json`, `gate_schema.json`, `trusted.txt` (§4.17).

| File | Lines | Role |
|---|---|---|
| `mod.rs` | 31 | the module tree and the two crate-level items (`ExchangeData`, `Bincode`) of timely's `lib.rs` the progress module reaches |
| `shims.rs` | 941 | §3.2 |

### 4.3 D2: modules into `verus!` (exec-layer obligations; started 2026-10-04)

D2 = move the modules into `verus!` one by one and discharge the exec obligations (overflow /
out-of-bounds / unwrap / panic), with no protocol ghost code (the raft-rs A2 shape, `../raftrs/port-audit.md`
§5). Every edit carries a `[port, D2, T<n>]` comment at the site. Contracts added are the smallest that
let the module and its callers verify: a `View` (the batch as its sequence of pairs), a `wf` (the clean
prefix is a prefix), and `requires`/`ensures` on `wf` and lengths. Functional specifications (what
`compact` computes) are D3's, when the coupling needs them.

**Mechanism decisions**, each backed by a probe on the pinned Verus (scratch files, not in the repo):

- The shim's `SmallVec` methods that stand in for unspecified `Vec` ones keep the original names and
  signatures (`sort_unstable_by(f)`, `sort()`, `retain(f)`, `drain(..)`, `extend(it)`), so the call
  sites stay verbatim; their contracts are the weakest useful ones (a permutation; a subsequence;
  emptied; a longer vector). The one exception is `Vec::drain(..)` on a plain `Vec` (`drain_vec`).
- `SmallVec` enters `verus!` as a `Vec` with a `View`; a type outside `verus!` could not be reasoned
  about, and an alias to `Vec` would break `SmallVec::new()` inference at every construction site.
  Reads through `Deref` verify against vstd's `Vec` specs unchanged (`self.updates[i]`, `.len()`,
  `.is_empty()`, `.iter()`); element writes (`self.updates[i].1 = 0`) go through a `DerefMut` whose
  contract is in the final style (`#[verifier::deprecated_postcondition_mut_ref_style(false)]` on that
  one function; the crate is otherwise in the old style).
- vstd has no `Vec::drain`, `retain`, `sort_unstable_by`, `extend<I>` or `Vec::from([T; N])`; each is a
  shim method with a one-line trusted body (§3.2). The iterator types are our own wrappers because the
  orphan rule forbids implementing vstd's `IteratorSpecImpl` for std's `Drain`; a wrapper struct holding
  an external type is `#[verifier::external_body]` (opaque) with `reject_recursive_types`.
- `#[derive(Clone)]` gets no specification from Verus (warning `autoderive_clone_without_spec`): `Clone` is
  hand-written with vstd's `cloned` per element. `Debug`, `Eq`, `PartialEq` derives are fine on a struct
  whose fields implement them, but on `SmallVec<A>` the derive would bound `A` rather than `A::Item`, so
  those three are hand-written outside `verus!` (as they were).
- A bound on an associated-type projection (`A::Item: Clone`) is not resolved by Verus at call sites
  ("does not recognize this trait bound"): `Clone for SmallVec<[T; N]>` is stated over arrays.
- `#[verifier::truncate]` applies to the cast only, not to the addition inside it, so a wrapping `+=` needs
  `wrapping_add`; vstd specifies it for unsigned types only, hence `shims::num::wrapping_add_i64`.
- A private field cannot appear in a `pub` contract: `spec_clean()` exposes `clean`.
- Verus rejects `'_` in return types and `mut self` receivers (both seen in raft-rs A2 as well).
- **T15 (new class): types Verus cannot see as `Clone`.** Verus's trait-conflict checker knows `Clone`
  only for types vstd specifies; the built-in impls for `()`, tuples and `Duration` are not among them and
  `assume_specification` cannot name a built-in impl ("verus_builtin impl 'Misc'"). A trait with a `Clone`
  supertrait (`Timestamp`) therefore cannot be implemented for them anywhere in the crate, `#[verifier::
  external]` included. Consequences, each a few lines: the root scope's timestamp is the unit struct
  `Root` (one value, prints `()`), `Duration` timestamps are `external` impls, and the pair timestamp
  `(TOuter, TInner)` has no `Timestamp` impl in the port (`Product` is the pair the progress module
  uses). The fork (D5) spells `Root` where timely spells `()`.
- `Any` as a supertrait makes Verus panic (`compute_dyn_compatibility: missing trait Any`) until the trait
  is declared with `external_trait_specification` (`ExAny: 'static`).
- A `macro_rules!` body cannot carry Verus syntax (`-> (r: T)`, `ensures`): the twelve `CheckedAdd` impls
  are written out.
- **`IntoIterator` bounds become `Iterator`** (`extend`, `update_iter`, the `MutableAntichainFilter` blanket):
  Verus does not resolve `<I as IntoIterator>::IntoIter`, and a `for` over a generic iterator fails its
  implicit invariant, so the loops are `while let Some(x) = it.next()` under `exec_allows_no_decreases_clause`
  (a generic iterator has no measure). Callers add `.into_iter()` (4 sites); `Some(x).into_iter()` has no
  vstd spec at all (`core::option::IntoIter`), hence the shim's `once(x)`.
- A `for` over our own iterator types needs `IteratorSpec::decrease(&it) is Some` in the producing function's
  contract (`Drain`, `VecDrain`, `ChangeBatch::iter`); iterators without a measure (`PortIter`, `Run`, `Once`)
  declare `obeys_prophetic_iter_laws = false` and are consumed by `while let` only.
- Verified `for` loops over a slice read each element by index (`for k in 0..entries.len()`, `&entries[k]`):
  the index is what relates the element to the list's specification (`spec_entries(n, p)[k]`). The
  original's `for entry in slice.iter()` is the same traversal.
- A loop invariant that mentions `self` while a field of `self` is mutably borrowed is rejected by the borrow
  checker ("cannot borrow `(Verus spec self)`"). `propagate_all` holds `&mut per_operator[n].targets[p]`
  across its inner loops, so the tracker's frame is a spec function over the other fields
  (`frame_parts(shape, nodes, edges, ..., worklist)`), and the operator shape is snapshotted in a ghost
  variable (`shape_of(per_operator@)`) before the borrow.
- Facts about a closure parameter are lost inside a loop body: the closure's precondition is restated as the
  loop invariant (`map_into`, `map_pointwise`); a `FnOnce` argument needs `requires f.requires((x,))`.
- Implementing `From` inside `verus!` requires `FromSpecImpl` (vstd's `From` contract: `ret == from_spec(v)`).
- `clone_from` is not supported inside `verus!`: `Antichain`'s override is `external_body` (it reuses the buffer).
- `vec![x; n]` gives only `cloned(x, v[i])` (which admits `strictly_cloned`, an uninterpreted relation), so
  well-formedness of the elements is not derivable: the sites that need it push `n` fresh values instead.
- **T13, the child interface.** `Rc<RefCell<_>>` is unknown to Verus and `assume_specification` cannot
  name a type it does not know, so the shared state between a scope and its children is held as opaque
  cells with guards (§3.2 `shims::sharing`): the verifier sees the contents only through the guard's
  `Deref` / `DerefMut` contracts (the lists' lengths, the batches' well-formedness), which is exactly the
  structural half of the operator contract G5; the counting half (what a child may report) is D3's.
  `Box<dyn Schedule>` works inside `verus!` once the trait is in `verus!` (an external operator can still
  implement it); `Box<dyn Operate>` stays outside (its `initialize(self: Box<Self>)` returns the cell).
  A trait method cannot carry `requires` in Verus, so `Schedule::schedule` is a trusted shell around the
  verified `step(&mut self) requires wf ensures wf`: the host contract "schedule only scopes you built".
- A constructor whose arguments include types Verus does not know (`Worker`, the trait objects, the
  `Rc`s) is plain Rust; its last step (`assemble`, `ProgressChannel::new`, …) is a trusted `external_body`
  function inside `verus!` whose postcondition is the invariant (`Subgraph::assemble ensures r.wf()`),
  the same shape as raft-rs's trusted `new` (A2).
- A `while let Some(x) = it.next()` loop loses the fact "`next` returned `None`" at exit; a `loop` with an
  explicit `match` and `break`, plus a loop `ensures`, keeps it (`SmallVec::extend`'s contract).
- A `&mut` borrow of one field plus a method call on `self` (`child.schedule()` then `self.note_incomplete`)
  is rejected by the borrow checker when the borrow is used later: the child is re-borrowed after the call.

| Module | Status | Items | Edits (site-tagged) | Verbatim |
|---|---|---|---|---|
| `shims::smallvec`, `shims::num` | verified 2026-10-04 | 16 | the shim's own file (§3.2) | — |
| `progress/change_batch.rs` | **verified 2026-10-04** | 13 fns, 0 errors, 0 trigger notes | `verus!` wrapper; `View`, `wf`, `spec_clean`, hand-written `Clone` (T4); `iter` / `drain` lifetimes named (T3); `into_inner(mut self)` → `let mut this = self` (T3); `sort_unstable_by` and `retain` are the shim's methods, the calls verbatim (T6 / T3; D3 names them `sort_by_first_key` / `retain_nonzero`, the same calls inside, §4.4); `+=` on the delta → `wrapping_add_i64` (T8, below); `maintain_bounds` requires `wf` | see the table below |
| `order.rs` | **verified 2026-10-04** | 0 errors | three `verus!` blocks (the traits and integer orders; `Product`; the tuple order), `Debug for Product` and the columnation region outside; hand-written `Clone for Product` (T4); `and_then` / `map` closures → `match` (T3, 4 sites); tuple-pattern parameters → bindings (T3, 2 sites); the tuple `Timestamp` / `PathSummary` / `Refines` impls left out (T15, 46 lines) | |
| `progress/timestamp.rs` | **verified 2026-10-04** | 0 errors | `verus!`; `()` → `Root` (T15); `checked_add` → `shims::num::CheckedAdd` (T8, 2 sites in the macro); `_` parameters named (T3); `Duration` impls outside `verus!` (`#[verifier::external]`, T15); `Any` declared to Verus (`shims::ExAny`); `ExchangeData` into `verus!` | |
| `progress/frontier.rs` | **verified 2026-10-04** | 0 errors | six `verus!` blocks (equality, hashing, the std conversion traits and `IntoIterator` outside); `View`s for `Antichain` / `AntichainRef` (the element sequence), `wf` for `MutableAntichain` (its two batches); hand-written `Clone` (T4; `clone_from` kept as a trusted override); `IntoIterator` bounds → `Iterator` on `extend`, `update_iter` and the `MutableAntichainFilter` blanket, with `.into_iter()` at the callers (T3; 2 sites in reachability.rs, the `From` / `FromIterator` impls); generic-iterator `for` → `while let` (T3, 2); `'_` and `impl Iterator` return types named / made concrete (T3, 5); `&self[..]` → the slice, `vec![x]` → a push, `.into()` → `from_slice`, `.filter()` → a test in the loop, the `count_for` chain → a loop with `wrapping_add_i64` (T3/T8); `Vec::drain(..)` → `drain_vec` (T3); `insert_with` requires its closure's precondition; `into_option` / `as_option`: the `debug_assert!(len <= 1)` is now the precondition (below) | |
| `progress/mod.rs` | **verified 2026-10-04** | 0 errors | `Location` / `Port` / `Source` / `Target` and their `From` conversions in `verus!`; constructors get `ensures`; `FromSpecImpl` for the two conversions (vstd's `From` contract asks for the conversion's spec) | |
| `progress/operate.rs` | **verified 2026-10-04** (connectivity types, `FrontierInterest`, `SharedProgress`; the `Operate` trait stays outside until subgraph.rs, T13) | 0 errors | hand-written `Clone`s (T4); `freeze`: `mut self` → a local, `sort_unstable_by_key(|(port, _)| *port)` → the shim's with `|e| e.0`, the `Some((last, antichain)) if ..` pattern on a `&mut` pair → a binding, `for element in summary` → `summary.drain()` (T3); `iter_ports`'s `impl Iterator` + `map` → the `PortIter` struct (the same items); `get`'s `binary_search_by_key(..).ok().map(..)` → the shim's search + match; `SharedProgress::new`'s `vec![ChangeBatch::new(); n]` → `new_batches` (pushes; vstd's `vec![x; n]` spec knows only "clones"); `spec_entries` / `spec_len` accessors; `SharedProgress::wf` | |
| `progress/reachability.rs` | **verified 2026-10-04** (`Builder`, `PerOperator`, `PortInformation`, `Tracker`, **`propagate_all`**); **2026-10-05**: `summarize_outputs` (T19, §4.5), `is_acyclic` and the gated `build` (T23/T24, §4.7) verified; trusted: `Tracker::allocate_from`, `log_changes`, `connectivity_ports_below`, `refuse_zero_cycle`, `BinaryRuns`' three methods (T20); outside `verus!`: `build_nested_vecs`, `logging`, `Drop` | 37 items, 0 errors | `BinaryHeap` / `Reverse` → the shim's (T12); `peekable()` + `peeking_take_while(..).map(..)` → the runs read in place from the compacted batch (`compact`, `unstable_internal_updates`, `clear`: what `drain` does) with the `Run` iterator yielding the `(time, diff)` pairs (T14); columnar's `(&x).get(n).get(p).into_index_iter()` → `get2(n, p)` + index loops (T11 / T3); `+=` on `total_counts` / `cap_counts` / `diff` → `wrapping_add_i64` (T8, finding D2-1); `peek().map(..).unwrap_or(false)` → a match; `Some(x).into_iter()` → `once(x)`; `&mut v[..]` → `as_mut_slice`; `vec![PortInformation::new(); n]` → pushes; the `debug_assert`s of `add_node` / `add_edge` → preconditions (the runtime checks stay; the connectivity check through a trusted helper); `Tracker::wf` (below), `Builder::wf`, `PerOperator::wf`, `PortInformation::wf`; `update_*` require the location in range | |
| `progress/stamp.rs` | **verified 2026-10-04** | 0 errors | `verus!` (the `FromIterator` impl outside); `View`; hand-written `Clone` (T4); `[..]` → the slice, `'_` named, `reduce` → a loop, `unwrap_or_else(|| panic!)` → a match whose `panic!` makes "a singleton" the precondition, argument-position `impl FnMut` → type parameters whose precondition is required of every element and restated as the loop invariant, `.iter().map().collect()` → a loop of pushes (T3); `partition_point` is the shim's method, the call verbatim | |
| `progress/broadcast.rs` | **verified 2026-10-04** (`send`, `recv`: the SendUpd / RecvUpd actions); trusted: `ProgressChannel::push` / `pull`, the two logging helpers; `new` outside | 0 errors | the `pusher` / `puller` fields → one opaque `ProgressChannel` (T13); `Option<ProgressLogger>` → opaque `ProgressLogging` whose two methods are the logging closures verbatim (G7); `std::mem::take(changes)` → the swap it performs (T3); `counter += 1` → `wrapping_add` (T8); `while let Some(message) = self.puller.pull()` with the message taken out and `.payload` instead of `Deref` (T13); `recv` ensures every key is an old key or a location of the channel's dataflow (proved from `extend`'s and `drain`'s key contracts and the channel's) | |
| `progress/subgraph.rs` | **verified 2026-10-04** (`step` = the body of `Schedule::schedule`, `accept_frontier`, `harvest_inputs`, `propagate_pointstamps`, `send_progress`, `activate_child`, `note_incomplete`, `PerOperatorState::extract_progress`) under `Subgraph::wf`; trusted (T13): `Schedule::schedule` (the host's entry: a trait method carries no precondition, so it is the shell around `step`), `name` / `path`, `Subgraph::assemble` (the constructor's last step, `ensures wf`), `PerOperatorState::schedule` / `shut_down` (the child calls, structural fields unchanged), `validate_progress` (the debug validator); outside `verus!`: `SubgraphBuilder` and `build`, `initialize` (the `Operate` impl), `PerOperatorState::new` / `empty`, `Drop` | 0 errors | the cells (T13: `activations`, `input_messages`, `shared_progress`, children's `shared_progress`, `path`, `logging`); `BinaryHeap` / `Reverse` → the shim's (T12); `iter_mut().enumerate()` over the cells' batch lists and `for target in &edges[..]` / `for target in rest` → index loops (T3); `final_pointstamp.drain()` and `pushed().0.drain()` → read in place through the tracker's accessors, then cleared (T14); `sort_unstable()` + `dedup()` → the shim's, `drain(..)` → a swap (T3 / T6); the `map` / `filter_through` / `for_each` chain → the `ToOuter` iterator and a loop; `iter().any(closure)` in `send_progress` → a loop calling the tracker directly (`is_global` has a precondition); `-delta` → `wrapping_neg_i64` (T8, 3 sites); `incomplete_count ± 1` under `count_true` (proved); `#[cfg(debug_assertions)] { .. }` → `if cfg!(debug_assertions)` | |

Verbatim after D2 (`scripts/port_diff_timely.sh`; header lines excluded; "added" lines are contracts,
invariants, proofs, the `verus!` wrappers and the site comments; a line counts as changed when its text or
indentation changed):

| Module | Verbatim | Changed / added |
|---|---|---|
| `order.rs` | 72.0% | 73 of 261 lines changed, 257 added (46 of the changed lines are the tuple `Timestamp` impls left out, T15; D3 added the trait specs, `Product`'s law and `Eq` / `Ord` spec impls, and made `less_than` a required method, 15 more changed lines) |
| `progress/mod.rs` | 92.5% | 8 of 106 lines changed, 39 added |
| `progress/timestamp.rs` | 84.0% | 28 of 175 lines changed, 223 added (D3: the `PathSummary` specs; the integer impls spelled out with their saturating specs) |
| `progress/change_batch.rs` | 91.8% | 26 of 319 lines changed, 345 added (D3: the multiset contracts, the exactness flag and the `compact` proof are 175 of the added lines) |
| `progress/frontier.rs` | 89.7% | 89 of 867 lines changed, 731 added (D4: `Antichain::insert` contracts, T21; D3: `tracks`, the `update_iter` / `rebuild` / `requires_rebuild` contracts and proofs, the `any_*` helpers; the 19 changed lines are the `while let` → `loop`, the `break` → guard, the five `any` sites, the split `iter()`, three `clone_of`) |
| `progress/stamp.rs` | 85.9% | 26 of 184 lines changed, 93 added |
| `progress/operate.rs` | 87.3% | 26 of 204 lines changed, 451 added (D4: `freeze`'s contract and its lemmas, T22) |
| `progress/reachability.rs` | 75.6% | 254 of 1040 lines changed, 3365 added (G1: `is_acyclic` into `verus!` and the gated `build`, T23/T24, 46 lines changed and some 500 of proof added; D4: `summarize_outputs` and `BinaryRuns` into `verus!`, T19/T20, 81 lines changed and some 900 of contract and proof added, soundness and completeness; D4: the pushed-changes accounting, some 130 lines; `propagate_all` rewritten around the in-place runs and index loops, then as three refined passes; D3's ghost trace and flags, `refines`, the frame lemmas, the proofs and the Combined-model view are some 1,200 of the added lines) |
| `progress/broadcast.rs` | 32.5% | 102 of 151 lines changed, 300 added (the two logging closures moved verbatim into the trusted logger's methods, at a different indentation; the channel and logger shims are 90 of the added lines; D3: `recv` returns the ghost records of the messages received) |
| `progress/subgraph.rs` | 66.0% | 278 of 818 lines changed, 1705 added (D4: `inject_initial` (T18), the initial view in `logs`, the `told` accounting of the output coupling; the iterator-chain sites became index loops; `Subgraph::wf`, `PerOperatorState::wf_at` and the four lemmas are 180 of the added lines; `assemble` repeats the 20-field literal; D3: the ghost log, the view, the gate and the bookkeeping of `step` and its helpers are 430 of the added lines; the builder-filling lines moved into `build_tracker` (T17, 16 lines moved, some 200 lines of contract and proof added)) |
| **All ten files** | **77.9%** (79.1% before G1's `is_acyclic` port; 83.2% at the end of D2; D3's trait specs and `Product` impls in `order.rs` / `timestamp.rs`, the `frontier.rs` loop rewrites, the pass split of `propagate_all` and the `build_tracker` extraction (T17) are the difference) | |

raft-rs's A2 ended at 91% on the same measure; the Timely port's last two files are the child interface
(T13), where every `Rc<RefCell<_>>` access and iterator chain had to change form, which raft-rs did not
have.

**The tracker's well-formedness (D2).** `Tracker::wf` is: the four nested lists (`nodes`, `edges`,
`target_summaries`, `source_summaries`) have the operators' shape (one inner list per port, offsets
monotone), every index they hold is in range (an output port below the operator's output count, a scope
output below `output_changes.len()`, an edge target in range), every batch and every port's two
antichains are well-formed, and every pending change and every worklist entry names a location in range.
`propagate_all` requires and ensures it; the obligations it discharges are the indexings of the original
(`per_operator[node].targets[port]`, `output_changes[output]`, the nested lists) and the `unwrap` after a
successful `peek`. The constructor `allocate_from` ensures it and is **trusted at D2** (with `build`,
`is_acyclic` and the summary computation `summarize_outputs` / `BinaryRuns`, all construction-time code
written as iterator chains): the trusted-base rows this adds are listed in §3.2 and are what D3 must
either verify or state as the constructor's contract (the dataflow's path summaries).

**Obligation D2-3 (the premature-shutdown panic).** `PerOperatorState::schedule` panics when a child
whose operator was shut down still receives frontier changes ("Operator prematurely shut down"). The
method is the child call itself (it runs the operator's own `schedule`, external code), so it is trusted
at D2 and its `panic!` is the one assertion of the module that is not an obligation yet; the condition
("a shut-down child receives no frontier change") is a progress invariant that D3 states.

**The scope's well-formedness (D2).** `Subgraph::wf`: the tracker is well-formed and has one row per
child, node 0 mirroring the scope (as many "inputs" as the scope has outputs and vice versa); every
child's `index`, port counts, per-input interests, per-output edge lists (targets in range) and shared
cell agree with its row; the vectors indexed by input, output and child have those lengths;
`incomplete_count` counts the flags (`count_true`, with its update lemma); every pending pointstamp
(local and final), every queued child and every shutdown candidate names a location or child of this
scope; the channel's dataflow is the tracker's; the activations handle is this scope's. `step` requires
and ensures it; the obligations discharged are the original's indexings (`children[node].notify[port]`,
the cells' batch lists, `edges[input]`, `output_capabilities[output]`), the `usize` counter arithmetic,
and `is_global`'s precondition.

**Obligation D2-2 (Antichain::into_option / as_option, AntichainRef::as_option).** The original's
`debug_assert!(self.len() <= 1)` ("an antichain of a total order has at most one element") is the
method's precondition in the port: a caller must show the antichain it hands over has at most one
element. Inside the port that fact follows from the antichain invariant (pairwise incomparable
elements) and the total-order law, neither of which is stated at D2; the callers (reachability /
subgraph, when they enter `verus!`) will carry the obligation until D3 states the invariant. Not a bug
finding; a debug check turned into a proof obligation, as D2 intends.

**Finding D2-1 (ChangeBatch::compact).** `self.updates[i+1].1 += self.updates[i].1` accumulates
`i64` deltas with no bound: with 2^63 outstanding counts at one time the sum overflows. The original
wraps in release and panics in debug; the port calls `wrapping_add_i64`, so its release behaviour is
the original's and the verifier sees exactly what is known (the sum, when it fits). Nothing in this
module bounds the counts; the bound is the coupling's (D3: a count is the number of messages or
capabilities at a pointstamp, finite and small in any run the spec describes). Not a bug of the
original in practice; recorded because the verifier made the missing bound explicit.

### 4.4 D3: the abstraction (started 2026-10-04)

D3 = couple the verified port to the D0 spec. Its first deliverable is the abstraction vocabulary,
`src/ports/timely/alpha.rs` (port-owned; the raft-rs counterpart is `alpha.rs` there), in two parts.

**The timestamp laws.** The spec's dataflow carries a partial order on timestamps, a partially ordered
monoid of summaries and the action `results_in`, with laws (`Dataflow::wf`). The port's traits now carry
specifications of their exec methods: `PartialOrder::spec_less_equal` with `less_equal` ensuring
`obeys_order_spec() ==> r == spec_less_equal`, and `PathSummary::{spec_results_in, spec_followed_by,
spec_zero}` with `results_in` / `followed_by` ensuring `obeys_summary_spec() && r is Some ==> r ==
spec` (the vstd `obeys_eq_spec` idiom: an impl whose exec runs iterator closures, the antichains, or
whose order is lexicographic through unspecified methods, the tuples, declares that it does not obey).
The integer action is specified as the **saturating** sum, total where `checked_add` returns `None`
(G3; the `None` branch of the code is the overflow the coupling will have to exclude or treat as a
boundary). `TimestampLaws: Timestamp` is the trait whose single `proof fn lemma_laws()` delivers all
fifteen laws (`laws_hold`, opaque); it is implemented and proved for `u32`, `u64`, `usize`, `Root` and
`Product` of two law-abiding types (componentwise, one lemma per clause). The other integer widths and
the signed types do not claim the laws (a negative summary breaks "zero is least"); `Duration` leaves
the port as a timestamp (T15: an impl outside `verus!` cannot carry the traits' `spec fn` items).
`lemma_laws_dataflow` turns the laws into the law half of `Dataflow::wf` for a dataflow whose order,
monoid and action are the type's (`po_of`, `sm_of`, `results_in_of`).

**The views.** Locations are numbered `0..nl` by operator, each operator's targets then its sources
(the order `Builder::is_acyclic` uses): `loc_index` / `loc_of_index` with the two inverse lemmas. A
`ChangeBatch` is the signed multiset its entries fold to (`zmset_of`; compaction is representation), a
`MutableAntichain` the multiset of its `updates`, a batch of pointstamp changes a multiset over
`(location index, time)`. A tracker's per-port `pointstamps` / `implications` are the spec's `pts` /
`imp` (`glob_at`, `imp_at`), its worklist entries at a location the spec's `work` (`work_at`), the
whole a `PConfig` (`pconfig_of`). The tracker's connectivity entries are the spec's `summary`: inside
an operator from an input to an output the entries' summaries, along an edge from an output to the
input it feeds the zero summary (`summary_between`), the whole a `Dataflow` (`dataflow_of`) whose
well-formedness `lemma_dataflow_wf` proves from the laws and "no location has a summary to itself".

Mechanism notes added by D3 so far:

- **A trait with a provided method makes Verus fail the trait's conditional contract on every
  generic impl** (probe 2026-10-04: the same impls verify once the default body is removed). The
  original's default `less_than` is therefore a required method, its body copied into the four impls
  that relied on it (T3).
- **Method syntax on `PathSummary<T>` items is ambiguous for rustc** (the trait is generic in `T`), so
  the pair's law proofs use fully qualified calls (`<PS<A, B> as PathSummary<PT<A, B>>>::…`).
- **Monotonicity laws must not be triggered on `spec_less_equal`**: the conclusion is itself a
  `spec_less_equal` term, the solver loops, and every proof carrying the law exhausts its limit. Both
  monotonicity laws are triggered on the composed terms (`s1.spec_followed_by(&s3), s2.spec_followed_by(&s4)`;
  `s1.spec_results_in(t1), s2.spec_results_in(t2)`), the fifteen-clause predicate is opaque, and a proof
  takes the one clause it needs through an accessor lemma.
- A trait method's `ensures` that mentions a static trait spec fn must name the instantiation
  (`<Self as PartialOrder<Rhs>>::obeys_order_spec()`), or for an impl with `Rhs != Self` it refers to a
  different instance.

**`ChangeBatch` as a multiset (2026-10-04).** The view `zmset_of` is a `fold_left` of
`zmset_step(acc, (k, d)) = acc.add(single(k, d))`, so vstd's `lemma_fold_left_permutation` (with the
step's commutativity, proved from `lemma_zcount_add` and `lemma_ext`) gives `lemma_zmset_of_perm`:
sorting is representation. Beside it `key_sum(s, t)` (the count of `t`), `abs_sum(s)` (the total
magnitude) and their algebra (`push`, `+`, `update`, the pair bound `|s[i]| + |s[j]| ≤ abs_sum`, the
`filter` of the zero entries keeping both). The contracts, all in `change_batch.rs`:

- **The exactness flag.** The `i64` bound would otherwise be a hypothesis of every caller, up to
  `Subgraph::step`. Instead the batch carries a ghost `exact: ExactFlag` (§3.2), set by `new` /
  `clear`, cleared for good by the first `update` / `extend` / `drain_into` whose magnitudes would not
  fit (`update`: `self.exact() == (old.exact() && abs_sum(old@) + |value| ≤ i64::MAX)`; `extend`
  under the iterator's laws likewise; `drain_into` makes both flags the conjunction), copied by the
  readers, and `false` for a `clone` (whose contents `Clone` does not specify). `wf` adds `exact ==>
  abs_sum(self@) ≤ i64::MAX`. Every functional clause is then conditional on `self.exact()` instead of
  a bound, and the coupling's headroom assumption is "the flags stay set" (finding D2-1 is a theorem
  under it: the accumulation is exact whenever the batch's total magnitude fits an `i64`).
- `compact`: `self.wf_ord()`; `self.exact() == old.exact()`; `key_laws::<T>() ==> canonical(self@)`;
  `self.exact() && key_laws::<T>() ==> zmset_of(self@) == zmset_of(old@)`; `self.exact() ==>
  abs_sum(self@) ≤ abs_sum(old@)`. The proof: the sort is a permutation (counts and magnitude kept),
  the merge loop keeps every count and never grows the magnitude while the pair bound makes
  `wrapping_add_i64` exact, and the `retain` is `filter`. Canonical form (`canonical`: keys strictly
  sorted by `cmp_spec`, hence distinct; `lemma_canonical_exact`: each entry is its key's count) comes
  from `sorted_le` after the sort, the loop's "the first of two adjacent equal keys is zeroed"
  (`lemma_sorted_only_last` lifts it to whole runs), and `lemma_filter_canonical`.
- `update` / `extend` / `drain_into`: the multiset gains the entry / the yielded entries / the other
  batch (while exact); `drain` / `iter` / `len` / `into_inner` yield the old multiset in canonical
  form; `is_empty` keeps the multiset and `true` means it is empty.
- The invariant gained a clause, `wf_ord` = `clean_canonical(self@, clean)`: for a lawful key type the
  compacted prefix is canonical (what `compact`'s early exit relies on). `ChangeBatch<T>`'s `wf` lives
  in the unbounded impl and cannot name `cmp_spec`, so `wf_ord` is a second predicate in the `T: Ord`
  impl; fresh batches (`new`, `clear`, `new_batches`) ensure `spec_clean() == 0`, from which
  `lemma_fresh_wf_ord` gives it, and `MutableAntichain` carries the same split (`wf`, `fresh`, `wf_ord`).
  Every container's invariant (`SharedProgress`, `PortInformation`, `Tracker::frame_parts`,
  `Subgraph::wf`) and the shared-batch guard (G7 row, §3.2) state `wf_ord` beside `wf`.

**`MutableAntichain`'s functional contract (2026-10-04).** The view is the multiset of its `updates`
(`antichain_view`); the invariant `tracks` says that, for a lawful element type (`antichain_laws`:
`key_laws`, the order laws of `spec_less_equal` / `spec_less_than`, and `Ord` as a linear extension of
the partial order, roadmap G4) and while the updates are exact, `frontier` lists once each the frontier
of that multiset: its minimal elements with positive count (`alpha::is_frontier_of`, provably the
spec's `frontier`, `lemma_in_frontier_iff`). `tracks` is in a `T: PartialOrder + Ord` impl; fresh
antichains give it by `lemma_fresh_tracks`; `PortInformation::wf` and `Subgraph::wf` carry it for every
antichain they hold. The contracts:

- `update_iter(updates)`: keeps `wf` / `wf_ord` / `tracks`; drains `changes`; under the iterator's
  laws and exactness, `antichain_view(self) == antichain_view(old) + zmset_of(remaining)` and the
  drained changes are `zmset_of(old changes) + frontier_changes(po, new view, old view)` (the spec's
  `frontier_changes`, i.e. `frontier_mset(new) - frontier_mset(old)`). The proof follows the code: while
  no rebuild is required, the frontier still lists the multiset's frontier (`lemma_frontier_keeps_dominated`
  when some frontier element is strictly below the update's time, `lemma_frontier_keeps_outside` for a
  removal at a time no frontier element is below — the two cases of `requires_rebuild`, whose contract
  states exactly its two flags); if one was required, `rebuild`'s contract gives the new frontier and
  the `±1` entries, and `lemma_units_frontier_mset` turns a frontier listing's unit entries into the
  spec's `frontier_mset`. Without a rebuild the two multisets have the same frontier, so
  `frontier_changes` is empty (`lemma_frontier_mset_same`).
- `rebuild`: `tracks` from scratch, the updates' multiset kept, `changes` gaining `-1` per old frontier
  element and `+1` per new one. The greedy pass over the compacted (canonical) updates keeps
  `is_frontier_of(frontier, zmset_of(processed prefix))`: a non-positive entry changes nothing
  (`lemma_frontier_keeps_nonpos`), a positive time some frontier element is below is dominated
  (`lemma_frontier_skip`), otherwise it joins the frontier (`lemma_frontier_insert`), which needs that
  the listed elements are earlier keys (`keys_among`) and hence below it by `Ord` — the one place G4 is
  used: a time strictly below an earlier frontier element would be below it by `Ord` too, against the
  sort. This is the original's comment "as the times are sorted, we don't need to worry that we might
  displace frontier elements", made a theorem.
- `updates()`: `rebuild` then the canonical entries, the frontier deltas left pending in `changes`.
- `frontier()` is the listing; `Antichain` / `AntichainRef` `less_than` / `less_equal` (and the
  `MutableAntichain` methods over them) return `exists` an element below the time, for a type that
  obeys its order spec.

Code edits for this (T3, logged in §4.3's spirit): the `while let` over the generic iterator as a
`loop` with an `ensures` (Verus keeps no exit knowledge from a `while let`); the early `break` of
`requires_rebuild` as a guard (once both flags are set neither can change; same result, no exit
knowledge from a `break` out of a `for`); `xs.iter().any(|x| x.less_equal(t))` (five sites) as the
helpers `any_less_equal` / `any_less_than` (the slice iterator's `any` is std's own override, so
vstd's `Iterator::any` contract does not apply to it); `self.updates.iter()` in `rebuild` as `compact`
followed by the compacted list's iterator, so the invariant can name the list; T16 for the three clones.

Trusted additions: G10 (`clone_of`: a timestamp's clone is the value) and the `tracks` / `wf_ord`
clauses of the shared-batch guard (G7). `count_for` and `Antichain::insert*` keep their D2 contracts
(not on the proof's path yet).

`key_laws::<K>()` is what the compaction proof assumes of the key type: `==` and `cmp` are their vstd
specs (`obeys_eq_spec`, `obeys_cmp_spec`), `eq_spec` is `==`, `cmp_spec` is `Equal` exactly on equal
keys and antisymmetric. The integers have it from vstd; `Product` has it from its own `PartialEqSpecImpl`
/ `PartialOrdSpecImpl` / `OrdSpecImpl` (fieldwise, lexicographic: the derived impls' meaning, which Verus
does not analyse — **G9**, trusted, `order.rs`), by `lemma_key_laws_product`. `(Location, T)` keys will
need the same for `Location` / `Port` (next). The contracts are conditional on `key_laws` rather than
requiring it, so a batch over an unspecified key type still verifies its exec layer.

Mechanism notes:

- **A filter predicate must be one spec term.** Two syntactically equal spec closures are different
  terms to the solver; `nonzero_delta::<T>()` (a spec fn returning the closure) is used by the
  `retain_nonzero` shim's `ensures` and every lemma about it.
- **vstd's `Seq::filter` is opaque**; the lemmas about it `reveal(Seq::filter)` and recurse on
  `drop_last`, as `filter` itself does (`lemma_filter_contains_rev` / `lemma_filter_pred` for membership).
- **A quantified invariant over a `Vec` of batches needs one quantifier per fact.** `forall|i| ... ==>
  #[trigger] v@[i].wf() && v@[i].wf_ord()` verified each conjunct on its own under `--expand-errors` and
  failed as a whole after an element was drained through `vec_index_mut`; two quantifiers with their own
  triggers (`v@[i].wf()`, `v@[i].wf_ord()`) verify. The same split in the helper's `ensures`.
- **The ordering is three-valued by case analysis.** `o != Greater && o != Equal ==> o == Less` needs a
  `match` (`lemma_ordering_third`); the solver does not do it from the datatype axioms alone.
- **A `Ghost<T>` field breaks `derive`** (`Debug`, `PartialEq`, `Eq` are not implemented for `Ghost`):
  wrap it (`ExactFlag`, §3.2) with inert impls outside `verus!`.
- **A prophetic spec value cannot be stored in a `Ghost`** (`iterator.remaining()` of a generic
  iterator): `extend` sets its flag from the extended list after the call, and states the equivalence
  with the prophecy under the iterator's laws.
- **The `for` loop's named iterator is a wrapper**: `for x in it: e` gives `it.index()` (elements
  before the current one; in the body `x == it.seq()[it.index()]`), `it.seq()` (the whole sequence,
  prophetic but usable in invariants), `it.history()`; the plain `it.remaining()` is `it.iter.remaining()`.
  A slice iterator's `seq()` is `s@.as_ref()` (references), so invariants over it dereference.
- **No exit knowledge from `break` / `while let`**: after a `for` with a `break` or a `while let`, only
  the invariants are known (not "the iterator is exhausted"); a `loop` with `ensures`, or a guard in
  place of the `break`, where the proof needs the exit.
- **`slice::Iter::any` is std's override** of the default method, so vstd's `default_ensures` for
  `Iterator::any` says nothing about it (D2's uses verified only because nothing depended on the result);
  spelled out as helper loops.
- **A quantifier that is the goal has no ground trigger term**: proving `forall|j| … fr[j] …` from an
  identical hypothesis fails when the trigger is the bare `fr[j]`; a helper predicate applied to `fr[j]`
  (`positive_key(ups, k, fr[j])`) is a ground term in the skolemized goal and triggers.
- **A lemma over a `Vec`'s view needs the view equality asserted** before its quantified fact carries
  over (`assert(xs@ == self@)` in the four `less_*` methods): the closed `view` is otherwise not unfolded.

**Finding D3-1 (`ChangeBatch::compact` leaves a lone zero).** `compact` does nothing when the batch has
one entry (`self.updates.len() > 1` guards the pass), so `ChangeBatch::new_from(k, 0)` is "clean" with
the entry `(k, 0)`, `is_empty()` returns `false` for an empty multiset, and `drain` / `iter` yield a zero
entry. Harmless to every consumer in `progress/` (`rebuild` filters `delta > 0`, the tracker applies the
zero delta), so `canonical` does not claim non-zero deltas and `is_empty`'s contract is one-sided (`true`
means empty). Not a bug; a fidelity note for the spec's `is_empty` tests (`Subgraph::step` calls
`is_empty` on the pointstamp batches to decide whether to broadcast).

**Keys of the pointstamp batches (2026-10-04).** `Location` and `Port` carry their derived
`PartialEq` / `PartialOrd` / `Ord` as spec impls (G9; `progress/mod.rs`: fieldwise equality, the
lexicographic order with a `Target` before a `Source`), and `lemma_key_laws_port` /
`lemma_key_laws_location` / `lemma_key_laws_pair` give `key_laws` for `(Location, T)` from a lawful
`T` through vstd's lexicographic tuple specs. (A `partial_cmp_spec` defined through `cmp_spec` of the
same type is a "cyclic self-reference" for Verus; both go through one standalone spec fn.)

**The Propagate refinement, planned (2026-10-04).** `propagate_all` is three passes, each a chain of
spec steps: pass 1 (per target run) and pass 2 (per source run) are `next_cm` steps, one per `(time,
diff)` entry of the run (the spec's `work` gains `frontier_changes(pts1, pts0)` per step; the chain
telescopes to what one `update_iter` of the run returns, and the code pushes exactly those changes into
the worklist); pass 3 pops a run of equal `(time, location)` entries — the heap's minimum, which by G4
is the spec's minimality guard `forall l2, t2. work[l2](t2) ≠ 0 ⇒ ¬(t2 < t)` — sums their diffs to the
spec's `k = work[loc](t)`, moves `(t, k)` into the implications (`update_iter(once(..))`, whose
changes are the spec's `fc`), and pushes `fc` through the summaries: for a target, each node entry
`(o, s)` contributes `image(results_in(·, s), fc)` at `Source(o)`; for a source, each edge contributes
`fc` itself (summary zero) at the target — the spec's `after_summary(g, fc, summary(loc, l2))`, provided
the entry lists have no duplicate `(o, s)` pairs / targets (the builder's antichains and one stream per
input: a structural clause for `Tracker::wf`, delivered by the trusted constructor). A `results_in`
returning `None` (G3) and a batch flag going false are the two ways the tracker leaves exactness: a
ghost `exact` on the tracker, as on the batches. The ghost log is a `Ghost<Seq<PConfig<T>>>` on the
tracker (its segments: one `next` per step above), so the ensures of `propagate_all` is "the trace was
extended by `next` steps to `pconfig_of(self)`", and `theorem_propagate_safe` applies to it. The
`next_cm` guard (a frontier element of the implications below the changed time) is the operator
contract's half (G5), a hypothesis on the batches `propagate_all` consumes.

**The Propagate refinement, done (2026-10-04).** `src/ports/timely/refine.rs` (port-owned) holds the
lemmas, `reachability.rs` the ghost state and the wiring.

- *Ghost state.* `Tracker` carries `trace: Ghost<Seq<PConfig<T>>>` (the spec behavior followed so
  far), `exact: Ghost<bool>` (every accumulation within `i64`, every `results_in` total, every batch
  exact) and `guarded: Ghost<bool>` (every pointstamp change at a time the location's implications
  cover: the operator contract, G5). The invariant `refines` = `structural` (an indexable shape,
  duplicate-free connectivity tables) ∧ (`laws_hold::<T>() && exact && guarded ==>
  propagate_behavior(dataflow_of(self), trace) && trace.last() == pconfig_of(self)`). The trusted
  constructor delivers it with a one-configuration trace (**G11**: the spec's initial configuration,
  with the structure the tables have by construction); every method keeps it (`same_view` for the
  batch-only methods through `lemma_batches_only`; `drain_output_at`, which returns a borrow into the
  tracker, states its frame through accessors and its caller in `Subgraph` re-establishes `refines`
  with `lemma_view_frame`). Both flags are sticky-false; the coupling's assumption is that they stay
  set, and D0's `theorem_propagate_safe` then applies to the trace.
- *`propagate_all` is three methods* (T3: `drain_target_changes`, `drain_source_changes`,
  `propagate_worklist`, each with `old(self)` at its pass's start), each ensuring `refines`, flag
  monotonicity and that the old trace is a prefix of the new one.
- *Passes 1 and 2 (`lemma_cm_run`, `lemma_cm_chain`).* A run of changes at one location (the
  compacted batch's entries with that key, what `Run` yields) is `cm_chain`: one `cm_result` per
  entry, a zero entry a stutter. The chain's end has the run folded into the location's pointstamps
  and `frontier_changes(pts_end, pts_start)` added to its worklist (the frontier changes telescope,
  proved on counts). `update_iter`'s contract gives both: the pointstamps' multiset gains the run,
  the drained changes are that frontier change (the port's `MutableAntichain` contract, §4.4 above),
  and the loop pushes exactly them at the location (`cm_contrib`). The guard of each step is
  `cm_guard` on the implications' frontier: evaluated in ghost code per run (`ok`) and conjoined into
  `guarded`. The spec's `next_cm` gained a named result half (`cm_result`), as `next_propagate` had
  (`propagate_result`): a pure split of the D0 definitions.
- *Pass 3 (`lemma_propagate_step`, `lemma_close_run`).* A worklist run is the popped minimum and
  every further pop with the same `(time, location)`: the heap's `pop` / `peek` deliver a minimum by
  `Reverse`'s order, so the first pop is the spec's minimality guard (`lemma_min_minimality`, by G4:
  a time strictly below it in the partial order would be below it by `Ord`), and the peek that stops
  the run witnesses that no entry of its key remains (`lemma_run_exhausted`: between two entries of
  one key, by the lexicographic order, lie only entries of that key). The run's total is the spec's
  `k`; `update_iter(once((time, k)))` on the implications gives `imp1` and the drained `fc`; the
  pushes through the node entries / along the edges are `after_summary(fc, summary(loc, l2))`
  (`entries_contrib` / `edges_contrib`, equal to the spec's set-indexed sums for duplicate-free
  tables; the edges' zero summary acts as the identity by the laws). A run whose total is zero is a
  stutter (the counts are unchanged). `results_in` returning `None` (G3) and an `i64` overflow of
  the run's total clear `exact`.
- *Verified:* `drain_target_changes`, `drain_source_changes`, `propagate_worklist`, `propagate_all`
  (390 items in the port, 0 errors); the differential harness is unchanged (40/40). The generic
  `T: Timestamp` is kept throughout: the laws enter as the hypothesis `laws_hold::<T>()` of
  `refines`'s implication, discharged by `TimestampLaws::lemma_laws` for the instances.

Mechanism notes from the refinement:

- **Loop isolation hides outer facts.** A loop body knows its invariants and nothing established
  before the loop, even about variables the loop never writes (`let ghost r = (time, location, diff0)`
  had to be restated as an invariant). `loop_isolation(false)` makes the whole function one query, which
  exceeded the resource limit here; invariants it is.
- **A ghost field write invalidates the whole-struct views.** `pconfig_of(tr)` closes over the tracker
  value; after `self.trace = Ghost(..)` the terms `pconfig_of(before)` and `pconfig_of(after)` differ
  syntactically although every field they read is equal. The frame lemmas (`lemma_pconfig_frame`,
  `lemma_structural_frame`) re-establish them; writing the ghost fields first and taking the snapshot
  the lemmas compare against after that keeps the proof short.
- **A prophetic value cannot be stored or passed in a `Ghost`** (`Drain::remaining()` of the changes),
  so the per-run bookkeeping is a `proof fn` over two tracker states (`lemma_close_run`,
  `lemma_close_cm_run`) with the sequence as a proof argument, and the exec code only writes the trace.
- **`&mut self` returning a borrow forbids `*self` in ghost code afterwards**, including proof blocks
  (`drain_output_at`): the method states the frame through accessors and the caller proves the
  invariant after the borrow ends.
- **Two minima of a total order are equal.** The heap shim's `peek` and `pop` each return *a* maximum;
  that the popped entry is the peeked one is `lemma_tuple_antisym` on the lexicographic tuple order
  (which needs `key_laws` for the timestamp and for `Location`).
- **A `Seq::new` length as `nat`**: `Seq::new(nl as nat, ..)` with `nl: int` is indexed up to `nl as
  nat`, which for a negative `nl` is unspecified; quantify the per-index proof over `.len()`, not `nl`.
- **`frontier` / `cm_result` / `propagate_result`**: a refinement proof wants the spec's result
  configuration as a named term to compare field by field; a `let`-bound struct literal inside the
  action predicate is not addressable from outside.

**The Combined model's worker, and the ghost log (2026-10-04, later).** The Propagate-layer trace
above is the tracker's own; the Combined model (`combined.rs`) is what D4 composes, and its worker
has four actions on three local components. The port's view and log:

- *The tracker's Combined view.* Besides `refines`, `propagate_all` ensures (while exact) that the
  new configuration is the spec's `propagate_all` (a chain of `propagate_step`s to empty worklists)
  from `cm_all(pconfig_of(old), pending_view(old))`: the pending batches applied at once, as the
  spec's RecvUpd applies a received message (`cm_all`). Passes 1 and 2 deliver `cm_all` of their
  batch (`lemma_cm_chain_is_cm_all`: a run's `next_cm` chain ends where `cm_all` of the run injected
  at its location ends; `lemma_cm_all_add`: `cm_all` is additive, the frontier changes telescope;
  the operator-contract guard is not needed for this, so the chain lemmas state it as an
  implication), pass 3 the propagate chain (`pchain`, a ghost sequence local to the pass) and the
  empty worklists (`lemma_all_work_empty`). The relocation of batch keys to the spec's `(location,
  time)` is an `image` (`reloc_target` / `reloc_source` / `reloc_loc`), so compaction is invisible
  to it. `Location` / `Port` / `Target` / `Source` carry their derived `Eq` / `Ord` specs (G9).
- *The worker's view* (`Subgraph::lview`): `temp` = the pre-exchange buffer `local_pointstamp`
  (relocated); `prop` = the tracker's configuration with everything received but not yet applied
  (the tracker's pending batches and the post-exchange buffer `final_pointstamp`) folded in by
  `cm_all` — the spec applies a received message at once, the code defers it to the next
  `propagate_pointstamps`, which is therefore a no-op on `prop` until its `propagate_all`.
- *The ghost log* (`LAction`: `PerformOp {child, delta}`, `SendUpd {msg}`, `RecvUpd {from, seq,
  msg}`, `Propagate`; `local_step` = each action's effect on the view; `local_run` = the views along
  a log). `Subgraph` carries `log`, `views`, `seg_ends` (the log length at the end of each
  `schedule()`: the segments) and a sticky `exact`. The invariant `logs`: for a lawful type, inside
  the gate, while exact, `local_run(dataflow, views, log) && views.last() == lview()`. Established
  by the trusted constructor (**G13**: the empty log at the initial view), kept by `step`, which
  appends one segment: the `RecvUpd` of every message `Progcaster::recv` reports (it returns the
  ghost records; `recs_sum`; the receive-side logging compacts, its trusted contract now says the
  multiset is kept), the `Propagate` of `propagate_pointstamps`, a `PerformOp` per child scheduled
  (`activate_child`: `delta` = the buffer's view after minus before — its legality is G5, left to
  the composition), the `SendUpd` of `send_progress` when it sends (the whole buffer: the spec's
  `gamma` is all of `temp`, so `justified(caps, temp - gamma)` is vacuous; an empty message is a
  stutter at both ends). `accept_frontier` / `harvest_inputs` are no-ops inside the gate (a root
  scope has no inputs). Verified: `step` and its five helpers (480 items in the port, 0 errors).
- *The gate* (`Subgraph::gate`, roadmap §3.1): a root scope (`inputs == outputs == 0`: child 0 has
  no ports, so no pointstamp leaves for a parent, G6) whose children are all local (every child's
  progress goes through the pre-exchange buffer). Outside it the view is not tracked (`logs` is
  conditional); the code is unchanged.
- *Exactness, once more.* The Subgraph's `exact` is conjoined with a buffer's flag just before the
  buffer is emptied (`final_pointstamp.clear()`, `send`), since a fresh buffer is exact again; the
  tracker's `exact` absorbs its pending batches' flags at the start of each pass (`propagate_all`
  ensures `exact ==> old.pending_exact()`); a delivered batch is exact by **G12** (the wire carries
  the entries; the sender's flag is the sender's business — a composition-side assumption).

What D4 takes from here: per worker, `seg_ends` splits `log` into the segments of its `schedule()`
calls; the `RecvUpd` entries name sender and sequence number, the `SendUpd` entries the message; the
transport's FIFO delivery (G2) matches them across workers; `PerformOp`'s `delta` is the exchange
model's `timestamps(mint_msg) + mint_self - neg` (G5 supplies the decomposition and the capability
conditions); `Propagate` is `c_next_propagate` through the tracker's contract; the initial view is
`c_init` through G11 / G13.

Mechanism notes from this part:

- **A `while let` loop over a trusted `pull()`** records its ghost findings in a `let ghost mut`
  accumulator and returns it as `Ghost<Seq<..>>` (`Progcaster::recv`): the caller gets the list of
  messages without the exec code changing.
- **A ghost flag that a reset would revive** (a cleared batch is exact) is captured into a sticky
  flag *before* the reset; the view's exactness is then the conjunction of the sticky flag and the
  live flags.
- **A quantified `gate` over the children** needs both directions proved by instantiation after a
  child changed (`same_shape` keeps `local`; the solver does not lift the per-child equality to the
  quantifier on its own).
- **`loop_isolation`** again: every `let ghost` definition a loop body uses is restated in the
  invariant (`shape == old(self).shape()`, `g == dataflow_of(*old(self))`, `f == reloc_..`).
- **The `tracking_anything` frame is at the multiset level**: `is_empty` compacts the batches, so
  the batches' sequences change but the pending view does not.

#### The constructors' contracts (2026-10-04, late): the tracker's dataflow is the built graph

The last D3 item. Before it, `dataflow_of(tracker)` was a value read off the tracker's private
tables with no statement of where the tables came from; `logs` and `refines` were about *some*
graph. Now the graph is named at construction:

- **The builder's contracts** (`reachability::Builder`, verified). `wf` also says that every
  operator's connectivity has one row per input naming only its outputs. `add_node` ensures what it
  recorded: the summary at `index`, the edge lists (kept when their number already matched, fresh
  otherwise), every other operator as before, the filler operators empty. `add_edge` ensures the
  target appended to the source's list and nothing else.
- **The builder's graph** (`alpha.rs`): `builder_shape`, `builder_summary` (inside an operator the
  declared connectivity's summaries for the output, `conn_summaries`; along a stashed edge the zero
  summary), `builder_dataflow` (the spec's `Dataflow` from them), and `tables_of(tracker, builder)`:
  the tracker's shape is the builder's, each `nodes` row the input's connectivity flattened in order
  (`conn_flat`), each `edges` row the output's target list. `lemma_builder_dataflow` proves
  `dataflow_of(tracker) == builder_dataflow(builder)` from `tables_of` (the rows' `summaries_to` is the
  connectivity's `conn_summaries`: `lemma_summaries_to_flat`, by induction over the entries through a
  concatenation lemma and a lemma for one tagged antichain).
- **The trusted constructor states its tables** (`allocate_from`, `Builder::build`; G11 extended):
  `tables_of(r.0, builder)` joins `refines` in the postcondition. The claim is what the body's
  `flat_map` / `build_nested_vecs` compute, checkable by reading it.
- **`build_tracker`** (`subgraph.rs`, T17, verified): the builder-filling lines of
  `SubgraphBuilder::build` as one function, with the contract that the tracker refines the spec from
  its initial configuration and that `dataflow_of(tracker) == builder_dataflow(b)` for the ghost
  builder `b` it returns, whose tables are: child 0 with `outputs` empty connectivity rows, each
  child's declared `internal_summary` (taken, as before), and the stashed edges per output in stash
  order (`stash_edges`), which are also appended to the children's own edge lists (`wired`).
  Preconditions (**G14**): the children's declared summaries have one row per input naming only
  their outputs (the two runtime `assert!`s in `PerOperatorState::new`), the stashed edges name
  existing ports (the builder's two `debug_assert!`s), child 0's shape is `(outputs, inputs)`
  (`PerOperatorState::empty(outputs, inputs)`), and each child's edge list has one entry per output
  (`vec![vec![]; outputs]`); all four hold where `build` calls it, in plain Rust.
- **`assemble`** also ensures `r.dataflow() == dataflow_of(pointstamp_tracker)` (the field is stored
  as given).

So the chain is: `Subgraph::dataflow()` = `dataflow_of` of the tracker `assemble` was given =
`builder_dataflow(b)` where `b`'s tables are the children's declared summaries and the `connect`
calls. The two verified pieces (`build_tracker`, `assemble`) meet in the plain-Rust `build` (T13),
which passes one's result to the other three lines later.

One definitional change for this: `dataflow_of_parts`'s summary closure now returns the empty set
outside the location range, so that the dataflow is a function of the shape and the in-range
summaries alone and two trackers with the same tables have *equal* dataflows (spec-function
extensionality, `=~=` on the closure, which this Verus supports). The existing proofs read the
closure only in range (one site, `lemma_propagate_step`) and were unaffected.

Mechanism notes: a nested `children[n].edges[o].push(t)` through `&mut Vec<_>` is accepted and
yields the element-wise update facts directly; the loop invariants restate the function's `requires`
(loop isolation) and keep the two snapshots (`c1`, `b1`: the children and the builder after the
summaries were taken) to split the final `wired` into `summary_taken` then `edges_added`.

What D3 still owes: nothing on its list. Deferred to D4, where they are needed: the dormant parts
of the view (`glob` as the sum of the pointstamps, `caps` under G5); `Progcaster::send` recording
the messages sent (the labels carry them already); a ghost field on the `Subgraph` for the built
graph, if the composition wants `dataflow()` tied to the builder inside the invariant rather than
at the call site.

### 4.5 D4: the composition (started 2026-10-05)

`src/ports/timely/compose.rs` (port-owned, no original; since R7, 2026-10-16, `src/protocol/Timely/ghost_log_compose.rs` on the protocol side, with `glog.rs` the port's bridge). The composition theorem for `N` workers,
in the shape of raft-rs's (`../raftrs/composition.md`): certificates in, a schedule in, a spec
behavior out.

**The inputs** (`Comp<T>`): the dataflow `g`, the worker count `n`, each worker's `views` and
`log` (what `Subgraph::logs` delivers), the initial capabilities `caps0[p]`, the schedule (a sequence
of events: `Local { p }`, worker `p` performs its next logged action; `RecvCap { p, x }`, the
capability `x` carried by a data message arrives at `p`: the host's event, which the progress core
never sees), and the decompositions `decomp(k)` of the `PerformOp`s (G5: dropped / minted into
messages with receivers / minted for itself).

**The global configuration after `k` events** (`cconfig_at`): `pos(p, k)` counts `p`'s local events
and indexes its views and log; `temp[p]` and `prop[p]` are `p`'s view at that position; the queue
from `p` to `q` is what `p` has sent (the `SendUpd` entries of its prefix) with what `q` has received
from `p` (its `RecvUpd { from: p }` entries) dropped from the front (`drop_seq`); `glob[p]`, `caps[p]`
and the data pool are replayed along the schedule (the initial records plus the messages received;
`caps0` plus mints minus drops plus arrivals; mints into messages minus arrivals); `init[p]` is
"`p` has performed an action". The dormant parts of the view are thus not carried by the port's
certificate but defined by the composition from what the certificate and the schedule say, which is
where the spec has them.

**The hypotheses.** `certs_ok`: `n > 0`, the dataflow lawful and without zero cycles, each worker's
views a `local_run` along its log, its first action `initialize`'s Propagate, its first view the
initial view with the records `Σ_q caps0[q]` (**G15**), `caps0` non-negative. `fifo` (**G2**): what
`q` received from `p` is a prefix of what `p` sent. `sched_ok`: every event names a worker with an
action left; a `RecvUpd` from `p` happens after `p`'s corresponding `SendUpd` (causality: the
received count is below the sent count); a `PerformOp` is `legal_performop` (**G5**: the decomposition
is non-negative, names workers as receivers, drops only held capabilities, mints at or above / strictly
above a held one in the could-result-in order, and sums to the change logged); a `RecvCap` finds its
capability in the pool. The `seq` field of `RecvUpd` is not used (G2 says the channel is FIFO; the
counter is the sender's bookkeeping).

**The theorems.** `lemma_init`: `cconfig_at(0)` is `c_init` (the exchange's initial configuration,
each worker's propagation `init_config`, `pts = glob`); `lemma_step`: event `k` is a `c_next`, one lemma
per action (`PerformOp` ⇒ `c_next_performop` with the decomposition, the `temp` update by two
associativity steps; `SendUpd` ⇒ `c_next_sendupd` with `tt` the buffer's support, `γ = temp`, the
remainder `justified` vacuously, every outgoing queue gains the message (`lemma_drop_seq_push` under
the received-count ≤ sent-count invariant `lemma_counts`); `RecvUpd` ⇒ `c_next_recvupd`, the head of
the queue is the message received (prefix of the sends, FIFO, prefix of the receives), the queue drops
its head, `glob` and `prop` gain the message; `Propagate` ⇒ `c_next_propagate`; `RecvCap` ⇒
`c_next_recvcap`). `theorem_compose`: `c_behavior(g, behavior_of(c))`. `theorem_compose_safety`:
`safe_combined(g, cconfig_at(k))` after every event, through `theorem_combined_safe`. 36 items.

**Port side.** `Subgraph::logs` gains the clause `views[0] == init_view(dataflow, records)`, with
`records` a new ghost field (the pointstamps `initialize` injected); every method keeps it (the views
only grow). `initialize`'s injection loop is the verified `inject_initial` (**T18**): with no action
logged yet it resets the one view to the initial view with the records now in the post-exchange
buffer (the tracker is untouched and fresh: `pconfig_of(tracker) == init_pconfig(dataflow)`, stated by
G11 for `allocate_from`; the pre-exchange buffer is empty: `init_ready`, stated by G13 for `assemble`).
`lemma_worker_cert` hands the per-worker clauses of `certs_ok` over (inside the gate, lawful type,
exact). What remains host-level and is **not** discharged by the port: that every worker injects the
same records and that they are the sum of the workers' initial capabilities (G15, `builder_raw`), the
decompositions and their legality (G5), the arrivals of data messages (`RecvCap`), the transport (G2),
and the schedule itself (a linearization of the workers' actions, which the host observes).

**Spec widening.** `next_performop` no longer requires a non-empty change and `next_sendupd` no
longer requires `γ ≠ 0`: the code logs a `PerformOp` for a child that reported nothing and can send an
empty batch (D3-1), and the composition would otherwise have had to filter both out of the queues.
No proof used either guard (`spec/timely-spec.md` §5 row 9); the D0 proof re-verified unchanged.

Mechanism notes: `Set::full()` is an `Option` in this vstd (sets are finite), so the send set is the
buffer's support (`restrict(m, m.support()) == m` for canonical `m`); nested sequences compare with
`=~~=`; a `seq![..]` cannot be written inside `Ghost(..)` (bind it with `let ghost` first);
`is_prefix_of` needs the `subrange` index spelled out to transfer an element.

**The output coupling (2026-10-05): `theorem_frontier_output`.** Roadmap §2.4 asked that the output
handed to the host, the frontier changes pushed into `children[n].shared_progress.frontiers[port]`, be
coupled to the spec from day one. It now is, at three levels.

- *Tracker.* `propagate_worklist` (and so `propagate_all`) ensures `pushes_since(old, self)`: for every
  location, the pushed changes (`pushed_view`, the `pushed_changes` batch in the spec's coordinates) grew by
  exactly the frontier change of the implications there (`frontier_changes(imp_after, imp_before)`),
  while exact (the tracker's flag and the batch's own `pushed_exact`). The proof follows the worklist
  loop: each run's drained frontier changes `chs` are pushed one by one (`tag_loc(location, chs)`,
  invariant over the drain), `lemma_close_run` now also says `zmset_of(chs)` is the implications' frontier
  delta at the run's location and that no other port moved, `lemma_pushes_run` turns the run into one
  `pushes_since` step, and the steps compose (`lemma_pushes_since_trans`, telescoping frontier changes);
  pops, empty pops and the trace write move nothing (`lemma_pushes_since_same`, `lemma_imp_same`). The
  drains, `update`, `update_source`, `tracking_anything`, `drain_output_at` state that they leave the
  pushed changes alone; `pushed_compact` keeps their multiset; `pushed_clear` empties them. G11 adds that
  a fresh tracker has pushed nothing.
- *Scope.* A ghost `told: Seq<ZMset<T>>` per location index accumulates every change handed to a
  child's input. `outputs_ok` (now part of `logs`, inside the gate): nothing pushed is pending between
  calls, and for every input location `told[i] == frontier_mset(lview().prop.imp[i])`, the frontier of
  the view's implications there, while exact for a lawful type. `propagate_pointstamps` re-establishes
  it: before the hand-out `told` is the old frontier (`s0`), the hand-out adds the pushed slice at each
  input (`lemma_msg_at_add` / `lemma_msg_at_single`, by induction over the compacted batch), the pushed
  slice is the frontier change since the pass began (`pushes_since`, with nothing pushed before), and
  old frontier + frontier change = new frontier (`lemma_add_sub_round`). The pushed batch's exactness
  joins the scope's sticky flag right after `propagate_all`, before the batch is cleared. Every other
  method keeps `outputs_ok` through the frame (`view_frame` now also fixes `told` and the pushed
  changes). `Subgraph::lemma_frontier_told` hands the statement over.
- *Composition.* `compose::theorem_frontier_output`: after any event of a valid schedule, for an
  initialized worker `p`, a record `(loc1, t)` and a path summary `s` to `loc2`, the frontier `p`'s
  view implies at `loc2` (a 0/1 multiset, what `told[loc2]` equals by the scope lemma) has an element
  at or below `results_in(t, s)`: no operator is ever told a frontier the system's pointstamps could
  still undercut. It is `theorem_compose_safety` read through `lemma_frontier_told`.

Trusted additions: G11 (fresh tracker: nothing pushed), G13 (`assemble`'s `logs` now includes
`outputs_ok`: `told` empty-consistent with empty implications). Three functions needed
`#[verifier::rlimit(40)]` (the two drains and `propagate_worklist`) once their loop invariants carried
the pushed changes.

Mechanism notes: a `&mut` element borrow (`&mut self.children[i]`) is treated as a write even when
only `&self` methods are called through it, so a loop that needs `children` unchanged borrows `&`; a
ghost `Seq::update` out of range is unspecified, so an accumulation invariant over a sequence of
unknown length is conditioned on the fact that fixes the length; a ghost write inside one branch of
an `if let` is reasoned about in the following proof block by matching on the same scrutinee.

D4 is complete: `theorem_compose`, `theorem_compose_safety`, `theorem_frontier_output`, and the
scope-side lemmas that feed them (`lemma_worker_cert`, `lemma_frontier_told`).

**The output-summary contract and the first re-injection (2026-10-05, T-E1 of `historical-bugs.md`).**
The summaries from each location to the scope's outputs (`target_summaries` / `source_summaries`,
computed once by `summarize_outputs` and read by nested scopes) were trusted construction-time code.
They are where the progress core's two historical bugs lived (#654 in 2025, #383 in 2021), and the
abstract model takes them as given. `outputs.rs` states the contract against the spec's graph
(`builder_dataflow`): `table_sound`, every summary listed for `(location, o)` is `is_path_sum` from
the location to child 0's input `o` (`output_loc`); `table_complete`, every path's summary is
dominated by a listed one. `summarize_outputs` moved into `verus!` (T19–T22) and is **verified for
soundness**: the seeds are the empty path at each output; a proposal along a reverse edge is one
zero-summary edge in front of a path sum (`lemma_edge_in_graph`, `lemma_is_path_sum_step`); a proposal
through an operator is its recorded summary composed in front (`lemma_internal_in_graph`,
`lemma_conn_summaries_mem`, `followed_by`'s contract); the antichain merges keep only proposals
(`lemma_insert_dominates`), the map's batches and sorts are permutations (`lemma_acc_ok_add`,
`lemma_acc_ok_perm`), the final `freeze` lists only what was added (`conn_refines`,
`lemma_table_sound_from_rows`).

**Completeness (2026-10-05, later the same day).** `summarize_outputs` is also **verified for
completeness**: `laws_hold ∧ single_source(b) ∧ node0_blank(b) ∧ exact ⟹ table_complete(b, table)`.
The three hypotheses: `single_source`, every input is fed by one edge (what `connect` builds; the
algorithm walks "the (unique) edge leading to" an input, so a second edge would be missed);
`node0_blank`, the scope's own node has no internal connectivity (what `Subgraph::build` gives it);
`exact`, the ghost flag "every `followed_by` returned `Some`" (G3: a composition without headroom
drops a proposal, and completeness is genuinely lost there). The argument is the semi-naive closure
invariant, stated in `outputs.rs`: a triple `(l, o, s)` is *expanded* into a relation once every
one-step predecessor of `l` is in it (the source of every edge into an input, with the same `s`; every
input of an output's operator, with its recorded summary composed in front: `expanded`); at every
round boundary each accumulated triple is expanded into the accumulated antichains, or expanded into
this round's proposals, or on `todo` (`acc_closed`), and the source of every edge into an output is
accumulated with zero, proposed with zero, or its seed is on `todo` (`seeds_closed`). The walk of one
`todo` triple establishes `expanded` into the proposals (three nested prefix predicates
`inputs_walked` / `entries_walked` / `elems_walked` for the operator case, `single_source` plus the
reverse-edge list's completeness `rev_complete` for the edge case); the merge keeps the facts because
an `Antichain::insert` covers what it removes (`lemma_insert_covered`), a novel element goes on
`todo` (`lemma_insert_provenance`), and the runs and the final sort are permutations
(`lemma_acc_perm_facts`, `lemma_closed_transfer`). With `todo` empty the accumulated antichains satisfy
`closure_ok` (`lemma_closure_from_closed`), `lemma_complete_from_closure` gives domination of every
path sum, and the grouping into rows plus `freeze`'s `conn_refines` carry it to the table
(`rows_cover`, `lemma_table_complete_from_rows`). The `allocate_from` link (the frozen rows are the
tracker's two tables) is still trusted glue.

Two mechanism notes from this half. A ghost flag that only ever falls (`exact`) is havocked by every
loop that may clear it, so a fact established under the flag before such a loop is unusable after it
unless the loop's invariant carries `exact ⟹ exact_before` (a snapshot taken before the loop); this
cost one round of "precondition not satisfied" on facts that were plainly true. And a `break` out of a
scan leaves no knowledge of the elements not seen, so the reverse-edge scan (T19) now stops through its
loop condition (`idx < nr && found.is_none()`): a miss is then known to have seen every entry, which
the edge case of completeness needs.

*T-E1, run.* With PR #651's line injected (`summary.followed_by(&summary)` in place of
`op_summary.followed_by(&summary)`: the inner loop variable shadowing the path summary), the proof of
`summarize_outputs` fails at one assertion, `combined == ops[m].spec_followed_by(&summary)`: the
proposed summary is no longer the operator's summary composed with the path's, so it cannot be shown
to be a path sum. The original passes (19 items). This is the historical bug the Materialize debug
validator caught by accident in 2025, rejected by the contract before any dataflow runs. Reported as
"the proof obligation rejects the historical version", not as a finding of ours.

*T-E2, run (2026-10-05, after completeness).* #383's shape (a pre-allocation that left the reported
summary with too few elements) no longer exists in the pinned algorithm, so the re-injection is the
synthetic drop the survey planned: a novel element merged into a present key's antichain is recorded
but not scheduled for the next round (the `if inserted { todo.push(..) }` removed). Soundness is
untouched (18 items pass); completeness fails at exactly one obligation, the provenance precondition
of `lemma_insert_provenance` (`inserted ⟹ todo' == todo.push((key, element))`): the element's
predecessors are never walked, so some path's summary is no longer dominated. The original passes
(19 items).

*What kind of finding this is (2026-10-05).* Not, as it stands, a refinement finding. A refinement
finding has the shape "a step of the code, mapped through the coupling, is not a step of the spec, or
the ghost log does not prove the property". `summarize_outputs` is construction-time code whose tables
the abstract model takes as given (the Isabelle `graph` locale's `summary` relation is a premise), so
it implements no spec action, and the root scope's composition theorem never reads these tables. What
is proved is a correctness contract stated in the refinement's vocabulary: the table agrees with the
spec's graph `builder_dataflow` (every listed summary is a path sum, every path sum is dominated). It
sits on the coupling side, with `tables_of` and the constructors' contracts, and it is a premise the
refinement needs. T-E1 is the stronger of the two runs (the historical line itself is rejected); T-E2
rejects a synthetic analogue of #383, since the 2021 shape no longer exists after #651's rewrite. It
becomes a refinement finding once D7 brings nested scopes into the model: the parent's `propagate`
then consumes a child's reported summaries, a wrong one shifts the frontier told to an operator away
from `frontier(imp)`, and `outputs_ok` / `theorem_frontier_output` fail; that is where Materialize's
validator caught #654. The paper may say the contract is a premise of the refinement, stated and proved
against the refinement's spec objects, and that both historical bugs fail it; it should not say the
refinement theorem caught them. D7 before that claim.

Mechanism notes: the function's `requires` have to be restated in every loop invariant (18 loops:
`builder_pre`), as every `let ghost` does; an outer quantifier whose trigger term appears only inside
an inner `exists` never fires after skolemization, so inner existentials are their own spec functions
(`dom_in`, `listed`, `dominated`, `table_dominates`) applied to the trigger term; a reflexive-transitive
order hypothesis (`order_po`) is opaque and revealed per lemma, or transitivity loops; an `assert
forall` with a `#![trigger ..]` attribute proves a quantified fact in the same shape as the definition.

### 4.6 The findings, assessed against the proof (2026-10-05)

No code-level bug against the protocol was found inside the gate: every step of the progress core
refines the spec. Four places where the code and the model disagree were recorded along the way
(D2-1, D3-1, G1, G3). Asked whether each is certainly harmless, the honest answers differ, and they are
recorded here so that the evaluation does not overstate them.

| Finding | What the code does | Harmless? | Status of the argument | What would close it |
|---|---|---|---|---|
| D3-1 | `is_empty` is one-sided (a lone zero entry survives `compact`), so an empty progress message can be sent, and a child can be activated once more than needed | **yes, proved** | the spec was widened at D4 (no non-emptiness guards) and the D0 safety proof re-verified unchanged: an empty message is a legal action that changes nothing; the extra activation is performance only | closed |
| D2-1 | `compact` accumulates `i64` deltas with no bound; on overflow the batch's multiset, and everything downstream, is wrong | **in practice yes, not proved** | the net change at one pointstamp is bounded by the records produced meanwhile; 2^63 is out of reach. The proof is conditional on the `exact` flags (the headroom assumption) and does not bound anything | a host assumption "the records produced between two sends are bounded" and a lemma that it keeps `exact` set; not done |
| G3 | when `results_in` has no headroom (`None`) the tracker drops the implication, so a downstream frontier may stand further than the model's | **argued yes, not proved** | a dropped implication concerns a time beyond the timestamp type's range; no representable record can arrive along that path, so the frontier is right for every representable time. The port marks exactness lost on that path: the proof says nothing there | a partial `results_in` in the spec (roadmap G3, the option not taken at D0) and a proof that the dropped implication is sound; not done |
| G1 | a cycle of zero summaries only prints a warning in `Builder::build`; the graph is built and run | **safety held in the witness; liveness fails; not proved** | Witness run 2026-10-05 (`scripts/bench/timely/g1witness`, against the pinned original): a root-scope dataflow whose feedback edge has summary 0, records looping `rounds` times then exiting to a probe, on 1–4 workers, 1–6 rounds, 5–20 times. Every record exited, **no frontier-safety violation** (no record at `t` ever arrived after the probe reported `t` done), but the probe's frontier stayed at `[0]` from the first step and never advanced, and `execute` never returns (the dataflow never completes). The warning is the only guard. The proof needs `no_zero_cycle` (antisymmetry of could-result-in) and says nothing without it; `is_acyclic` is still trusted (`external_body`) | the gated constructor of roadmap G1: a verified acyclicity check of the zero-summary edges (Kahn's algorithm or a Warshall closure) plus a trait law "a non-zero summary strictly advances every timestamp" (G4), giving `no_zero_cycle`; refuse the graph otherwise. Designed, not done |

Reading: one closed, two "not proved but a concrete host assumption or spec change would close them",
one open in the proof but, by the witness, a liveness failure rather than a safety one (a user can build
it; the frontier then never moves). The last is the first thing to do after D4 if the
evaluation is to claim that the port enforces the protocol's assumptions; the two middle ones are the
headroom story of the paper (the proof is exact while the flags hold; what keeps them holding is the
host's business, stated, not proved).

### 4.7 G1, the zero-cycle gate (2026-10-05)

The model assumes `no_zero_cycle`: every proper cycle strictly advances every timestamp (without it
could-result-in is not antisymmetric and the exchange proof does not apply). Timely only warns.
`acyclic.rs` splits the assumption in two. `no_zero_path`: no proper cycle sums to zero, a property
of the finite graph that `Builder::is_acyclic` decides. `advance_law`: a non-zero summary moves every
timestamp strictly, a property of the timestamp type: vacuous for `Root` (`lemma_advance_root`),
inherited by `Product` from its components (`lemma_advance_product`), and for the integers **the
headroom hypothesis of G3** (`usize::MAX + 1` saturates, so the law is false at the top; it is stated,
not proved, exactly where the spec's total `results_in` already is). `lemma_no_zero_cycle` composes
the two into the model's assumption for a graph over the trait specs.

`is_acyclic` is Kahn's algorithm on the zero-summary edges, now inside `verus!` (T23) with the
contract `laws ∧ true ⟹ no_zero_path(builder_dataflow)`. The proof counts *slots*: one per stashed
edge into an input, one per zero element of a connectivity entry into an output, grouped by their
source location (`slots_from`). Loading: the in-degree of every location is the number of slots from
the locations loaded so far (`degrees_ok` over a selection `sel`, characterised by membership,
`sel_is`, since this vstd's `Set::new` returns an `Option`). Draining: a popped location joins
`done` with the next number; its slots are charged one by one (`degrees_minus`, exact), so an
in-degree reaches zero only when every slot into it came from a popped location, and the pop order
increases along every slot (`slots_ordered_done`); the worklist holds exactly the unpopped
zero-in-degree locations, once each (`wl_ok`, `zeros_covered`); `remaining` is the number of positive
in-degrees (`pos_count`). With nothing remaining and the worklist empty every location was popped
(`lemma_all_done`), and an order that increases along every slot leaves no zero cycle
(`lemma_order_no_zero_path`: a zero path sum has zero labels by zero-least and monotonicity, each
zero label is a slot). The three transfer lemmas of a charge (`lemma_charge`, `lemma_charge_wl`,
`lemma_pop`) mirror the completeness proof's split by conclusion. 55 items in `acyclic.rs`, 18 in
`is_acyclic`.

The gate (T24): `build` is verified, refuses a failing graph (`refuse_zero_cycle`, trusted: it prints
the original's two lines and aborts, `-> !` with `ensures false`), and sets the tracker's ghost
`acyclic` flag, which `Tracker::wf` ties to the graph (`acyclic_flag_ok`, opaque and a function of the
tables, so the hundred-odd tracker methods keep it without a proof change). `build_tracker` passes it
on (its G14 preconditions gain "the locations are countable in a `usize`"), `assemble` stores it
(`Subgraph::acyclic`, trusted as the tracker is stored as given), and `lemma_scope_no_zero_cycle`
delivers `self.dataflow().no_zero_cycle()` from `wf`, `acyclic`, the laws and `advance_law`: the
clause of `compose::certs_ok` that was a bare hypothesis in §4.5 is now the gate plus the advance law.
What stays open of G1 is only the advance law for integer timestamps, which is G3.

Mechanism notes: a `Set` comprehension is unavailable here (`Set::new` is an `Option`), so a ghost
set is built by `insert` / `remove` and characterised by a membership predicate; counting through
`Seq::filter` did not unfold under `==` on sequences, so the counters are their own recursions over
`drop_last`; a ghost field assignment is exec code (`tracker.acyclic = Ghost(true)`), not proof
code; and a frame across a ghost-field update needs the existing frame lemmas (`lemma_batches_only`,
`lemma_structural_frame`), since a quantified fact about the old value has no trigger term for the
new one.

### 4.8 D7 step 1, the port half: scope inputs (2026-10-05)

The ghost log speaks the nested model (`exchange_ext.rs` / `combined_ext.rs`, roadmap §3.3.1).
`refine.rs`: the ghost action `Accept { d }`; `local_step` and `local_run` take the scope's external
classes `e` (`ext_of(shape)`: child 0's sources and targets by index; both empty at the root), a
`RecvUpd` applies the message's inner part (`inner_part(e, msg)`), an `Accept` applies `d` as a
received message is applied; `recv_views` / `lemma_recv_run` likewise; the inner part's algebra
(`lemma_inner_part_add`, `_single`, `_empty`, `_id` with no external pointstamps, `lemma_ext_of_loc`).

`subgraph.rs`: the gate keeps `outputs == 0` and local children and drops `inputs == 0`. The view's
`prop` applies the inner part of the post-exchange buffer (its child-0 entries are reported to the
parent when drained, never applied), and `propagate_pointstamps`'s drain invariant says exactly that:
the pending view gains the inner part of the entries processed, a child-0 entry contributing nothing;
the old `root` flag and its "a node-0 entry cannot occur" assertions are gone. `accept_frontier` logs
one `Accept { d }` per call (`d` = what the tracker's pending view gained from the parent's frontier
changes: the view's `prop` becomes `cm_all(prop, d)`, its implications untouched, so `told` and
`outputs_ok` are as before); `harvest_inputs` logs one `PerformOp { child: 0, delta }` per call
(`delta` = what the pre-exchange buffer gained: `+δ` at every target of the input's edges, `−δ` at
the input). Both push only when the scope has inputs, so a root scope's log is as before. The
guards and premises of both actions (`next_accept`, the delivered capabilities a harvest draws on
as `RecvCap × δ`) are the host's, to be stated in `compose::sched_ok` when the composition is
generalised (next). `compose.rs` meanwhile instantiates the flat case: `local_run` with `no_ext`,
`Accept` excluded by `sched_ok`, the received message's inner part equal to the message
(`lemma_sends_wf`: every sent message is a sender's buffer, canonical).

No executable line changed (one local copy of `self.inputs` for the ghost branch). refine 88,
compose 38, subgraph 50 items.

### 4.9 D7 step 1, the composition over the nested model (2026-10-07)

`compose.rs` now states the D4 composition over the nested model, so the worker logs of §4.8 meet the
spec half's theorem. The inputs gain the scope's external classes (`Comp.e`, `Subgraph::ext`) and a
third global event, `Deliver { p, x }` (the parent's record put on `p`'s scope input, the spec's
`next_deliver`). The replayed view `glob_at` adds a received message's inner part and an accepted
`d` whole; `pool_at` adds a delivered record. The hypotheses:

- `certs_ok`: `local_run` over `e`; `e.wf(cri_po(g))`; no initial capability at an external
  pointstamp.
- `legal_performop` (G5) gains the scope guards of `next_performop_ext`: nothing minted at a scope
  input, nothing dropped at a scope output.
- `sched_ok`: an `Accept { d }` meets `accept_ok` (the guards and the environment premise of
  `next_accept`, stated against the replayed configuration); a `RecvCap` takes nothing at a scope
  output; a `Deliver` meets `deliver_ok` (at a scope input, dominated by every worker's view).

`theorem_compose` derives `c_behavior_ext(g, e, ·)`, and `theorem_compose_safety` derives
`safe_combined_ext` (every record not at a scope output) through `theorem_combined_safe_ext`.
`theorem_frontier_output` takes the record off the scope outputs. The D4 statement is the corollary
`theorem_compose_safety_flat` (`e == no_ext`, a root scope). Two new step lemmas cover `Accept` and
`Deliver`. The `RecvUpd` step no longer needs the canonical-message argument of §4.8, since the
nested model applies the inner part itself. compose: 42 items.

**The instance lemma.** `refine::lemma_ext_of_wf` proves `Ext::wf` for `ext_of(shape)` over
`dataflow_of_parts(shape, nodes, edges)` when node 0's rows in the tracker's tables are empty
(`node0_rows_empty`). With node 0 blank, no summary leaves a node-0 target and none enters a node-0
source (`lemma_node0_no_summary`), so every path from a scope output and every path into a scope
input is empty (`lemma_no_path_from_n0_target`, `lemma_no_path_into_n0_source`). `build_tracker`
now ensures `node0_rows_empty` for the tracker it builds, from the builder's empty node-0
connectivity and `tables_of`. `Subgraph::wf` carries it, with the location-count bound of G14, and
`Subgraph::lemma_scope_ext_wf` hands `certs_ok` the clause. `assemble` stays the trusted
constructor (G13); the new wf clause is what `build_tracker` verifies for the tracker it hands
over, as with G1's flag. refine +5 items, subgraph 51.

**What is still a hypothesis** (roadmap §3.2, G16 and G17):

- The environment premises (`accept_ok`'s domination clause, `deliver_ok`): step 3 discharges them
  from the parent's safety at the scope's input.
- `accept_ok`'s guards: `d` lies at child 0's sources (a port fact: `accept_frontier` updates only
  `Source(0, i)`, not yet carried by the certificate), the view only advances and stays
  non-negative (the parent's frontier is a frontier).
- The scope guards on `PerformOp` / `RecvCap` and the empty initial capabilities at child 0: how the
  scope is wired (inner operators' ports are not node 0's, a harvest drops at the input and mints at
  the edges' targets, child 0 is `PerOperatorState::empty`). They sit beside G5 and G15.

No executable line changed.

### 4.10 D7 step 2, part 1: the scope's output report (2026-10-07)

Roadmap §3.3.3 restates step 2: a scope is a non-local child of its parent, so what it owes the
parent is a safe output report (`internals`), not a `PerformOp` of the parent's exchange. This part
proves the report safe at the scope, under one premise still open (the table's completeness, below).

**The model half** (`protocol/Timely/scope_out.rs`, 1 item). `lemma_scope_out`: for a worker of a
reachable nested configuration, a record `(l, u)` not at a scope output and a path of summary `s` from
`l` to output `o`, a complete table `sum_to` gives a pointstamp frontier element `u2` of the worker at
some location `l2` (not a scope output) and a listed summary `s2` from `l2` to `o` with
`results_in(u2, s2) ≤ results_in(u, s)`. The proof is the vacancy chain (a positive view entry below
the record), the frontier below it, and the table's completeness on the path through it.

**The table** (`outputs.rs`). `table_complete` now covers every location that is not a scope output:
the children's ports and, new, the scope's inputs (node 0's sources). The closure argument already
walked an edge from any source, node 0's included; only node 0's targets (the outputs) are left out.

**A fact the code fixes.** `allocate_from` puts a scope input's row of `summarize_outputs`'s table into
the scope summary it hands to the parent (`builder_summary`), not into the tracker's `output_changes`
tables. So the scope's `internals` deliberately do not cover the pointstamps at its own inputs (the
parent's frontier there): the parent covers those through its own frontier and the scope's summary.
The scope's table, as the theorem reads it (`Subgraph::sum_to_scope`), is the tracker's rows for the
children's ports and the scope summary's rows for the inputs.

**The tracker's output side** (`outview.rs`, 22 items; `reachability.rs`). `out_view(tr, o)`: the
images, at output `o`, of every location's pointstamp frontier under its table entries.
`outs_since(a, b)`: from `a` to `b` each output's pending batch grew by the change of the output
view (pointwise counts). `drain_target_changes` / `drain_source_changes` establish it run by run (the
inner loop over a location's table entries accounts each `output_changes[o].update`; a `None` from
`results_in` clears `exact`, G3); `propagate_worklist` moves no pointstamp (the spec's propagation
keeps `pts`); `propagate_all` composes them. `drain_output_at` hands a batch out whole and leaves it
empty. `Tracker::same_view` now includes the output batches and the tables, so every frame that keeps
the view keeps the output side.

**The scope's side** (`subgraph.rs`). `Refines` gains `spec_to_outer` (T25 for the integer instances);
`ToOuter` yields the drained entries mapped by it (a real iterator spec, prophetic, over the drain's);
`filter_through` carries `update_iter`'s contract (T26). `out_pending`: each output capability plus
the tracker's output batch is the output view's image under `to_outer`; `scope_out_ok` (in `logs`):
between calls the batches are empty, so each capability is that image. `propagate_pointstamps` keeps
it: the propagation moves the batches in step with the view (`lemma_out_propagate`), and the internals
loop moves each batch into its capability (`lemma_out_drain_step`). The flags (`out_flags`): lawful
types at both levels, the tracker exact with exact output batches, the capabilities' accumulations
exact. `assemble` (G13) now also delivers `scope_out_ok` for the fresh scope (empty batches,
fresh capabilities, no pointstamps).

**The theorem** (`Subgraph::lemma_scope_output`). For a worker whose view's `pts` is the tracker's
(after its `Propagate`), any reachable nested configuration, any record not at a scope output and any
path of summary `s` from it to output `o`: either the scope's output capability at `o` has a frontier
element at or below `to_outer(results_in(u, s))`, or a pointstamp at a scope input with a
scope-summary row to `o` lands at or below `results_in(u, s)`. Premises: `out_flags`, `to_outer`
monotone (`to_outer_mono`), and `scope_tables_complete` (the scope's table complete for its graph).

**Open in step 2.** (1) `scope_tables_complete` is a premise: it follows from `summarize_outputs`'s
completeness (§4.5) once `allocate_from`'s distribution of the rows is stated (today the whole
constructor is trusted, G11), the next part; it needs the table's rows to have distinct locations
(`allocate_from` distributes them last-write-wins), which the grouping of `summarize_outputs`'s sorted
entries gives once `into_sorted`'s contract states the sort. (2) The T-E1 / T-E2 reruns against the
theorem. (3) Lifting `outputs == 0` from the gate. Done here: `to_outer_mono` for a timestamp refining
itself, `u32` / `u64` / `usize` refining `Root`, and `Product`'s outer projection (`outview.rs`).
Verbatim after this part: 77.8% (T25 writes a macro out, T26 and T27 are headers).

### 4.11 D7 step 2, part 2: the table's completeness carried to the scope (2026-10-07)

Part 1 took the scope's table as complete. It now follows from what §4.5 proved, through a chain
whose only trusted link is the distribution of rows.

- **One row per location.** `allocate_from` distributes the rows last-write-wins, so the table must
  have one row per location. `summarize_outputs` now ensures it: `into_sorted`'s trusted contract states
  the sort (by `(location, output)`), a location's entries are then contiguous
  (`lemma_sorted_contiguous`: lexicographic order and antisymmetry suffice), and the grouping loop keeps
  `rows_locs_ok` (opaque, two step lemmas).
- **The split (T28).** `allocate_from` is verified: it calls `summarize_outputs` and passes the table
  and its exactness flag to the trusted `allocate_with`, whose contract is `rows_dist` (a child's port
  gets its row flattened, a scope input its row in the scope summary) plus the flag recorded in the
  tracker (`tables_exact`). `lemma_tables_complete` turns `table_complete` + one row per location +
  `rows_dist` into the scope table's completeness (`sum_complete` over `sum_to_parts`).
- **To the scope.** `Builder::build` and `build_tracker` carry it as `tables_ok_parts(flag, ..)`, flag =
  laws ∧ `single_source` (G14) ∧ `summarize_outputs` exact (G3); node 0 is blank by construction.
  `assemble` stores the flag (`Subgraph::spec_tables_ok`), and `Subgraph::wf` ties it to the fixed
  parts (opaque, so every method keeps it, as G1's flag). `lemma_scope_output`'s premise is now the
  flag, not the table's completeness.
- **An empty dataflow.** `summarize_outputs` required at least one location (`shape_bounds`), but an
  empty dataflow has none and the original runs it there too. The bound moved to the one lemma that
  needs it (`lemma_builder_dataflow_wf`, the graph's `wf`); its call sites hold a location
  (`lemma_builder_dataflow_wf_at`).

**T-E1 / T-E2, rerun (2026-10-07).** The same injections as in §4.5 fail the same obligations inside
`summarize_outputs` (T-E1: `combined == ops[m].spec_followed_by(&summary)`; T-E2: the provenance
precondition of `lemma_insert_provenance`); `allocate_from` still verifies, since it is checked against
the contract, not the body. What changed is where the contract sits: it is now the first link of the
verified chain that ends in `lemma_scope_output`, so a scope built by the buggy code can no longer
obtain the table flag, and the safety of its output report (what the parent reads) is no longer
established. That is a refinement finding at the scope's boundary: the bug breaks a fact the scope's
report to its parent needs. The paper's stronger claim (the parent's frontier is wrong) waits for step
3, which composes the two levels.

**The gate lifted.** `gate()` no longer requires `outputs == 0`: a scope's output pointstamps are the
external `tgt` class, reported (`[YYY]`) and never applied, which the drain invariant already handled
for both classes. The subgraph proofs pass unchanged (56 items). The gate keeps "every child local"
(a nested child of the scope is step 3).

**What is trusted on this path.** `allocate_with`'s distribution (`rows_dist`, G11, the same kind of
claim as `tables_of` for the connectivity), `into_sorted`'s sort (T20), `build` passing
`build_tracker`'s flag to `assemble` and `assemble` storing it (G13). Hypotheses: `single_source` (G14),
the summaries' exactness (G3).

### 4.12 D7 step 3 under route B: the interface, the nested harness, T-E3 (2026-10-07)

Route B (user, 2026-10-07): step 3 is stated assume-guarantee, with the two premises that tie the
levels together kept as explicit interface premises; the joint behavior that would discharge them
(3b proper, roadmap §3.3.5) is deferred. What is proved, per level:

| Level | Theorem | Premise left open (the interface) | What would discharge it (route A) |
|---|---|---|---|
| the scope (inner) | `compose::theorem_compose_safety`: the scope's workers' logs, under `certs_ok` / `sched_ok` / `fifo`, form a `c_behavior_ext` and every state is `safe_combined_ext` | **G16**, inside `sched_ok`: `accept_ok` (an accepted frontier change lies at the scope inputs, advances, keeps the view non-negative, dominates every input record the worker has not seen consumed) and `deliver_ok` (a record delivered at a scope input is dominated by every worker's view) | the parent's `safe_combined` at `Target(c, i)`, through `to_inner`, and the told frontier's monotonicity, under the coupling "worker `q`'s inner view at the inputs is `to_inner` of `q`'s told frontier as of its last accept" |
| the scope's report | `Subgraph::lemma_scope_output`: every inner record not at a scope output is covered by the reported output capabilities or by a scope-input pointstamp through the scope summary | none beyond the scope's own invariants (`logs`, `out_flags`, the table flag) | — |
| the parent | `combined_nl::theorem_combined_safe_nl`: the parent with a non-local operator (two channels) is safe at every state | **H** (`prem_h`) at every state: every positive entry of what the second channel has in flight to `q` (the sum, and the head of each queue) lies at or above a positive entry of `q`'s view | the coverage invariant on views (roadmap §3.3.5): every positive entry of `q`'s inner view is covered by `q`'s parent view, from `lemma_scope_output` and the atomicity of a scope step |

So the result under B reads: a scope is safe whenever its parent behaves as G16 says, and a parent is
safe whenever its non-local children behave as H says; each side's report to the other is proved safe
on its own side (`lemma_scope_output` for the scope's internals). The circularity (G16 needs the
parent's safety, H needs the scope's) is the induction route A closes.

**The nested harness (3d).** `diff_common.rs` gains cfg 5 / 6: a root-driven `Subgraph<Root, u64>`
whose one child is a `Subgraph<u64, Product<u64, u64>>` (a non-local child) holding a chain of 1–3
toy operators over `Product` timestamps (the toy is now generic over its timestamp; the cfg 3 / 4
traces are unchanged). The driver keeps three views of a sent record consistent: the outer scope's
input count (`u64`), the inner scope's input count and the first inner toy's inbox (`Product(t, 0)`).
The shim worker has no channel events, so the driver activates the inner scope's path `[0, 1]` every
round, a superset of what timely's worker does when the scope's progress channel has data (without it
the inner scope is never rescheduled and its later toys never see the frontier move). Eager (5) and
demand (6) mode. `diff.sh 8 200`: **56/56** byte-identical (cfg 5 / 6: 1,183–1,466 lines per trace;
the parent's close makes the three inner toys drop their capabilities in turn and the outer scope
report `internal [((), -1)]`).

**T-E3, run (#360).** The re-injection moves the scope's `accept_frontier` from the head of
`schedule()` to after the children are scheduled (`scripts/bench/timely/te3/`: `subgraph.patch` on
the original, `port.patch` on the port). This is a superset of the historical bug, which skipped the
accept only at set-up; the first call, the one #360 is about, behaves the same.

- *The executable witness* (`te3/te3.sh 8 200`, the original patched against the original unpatched,
  cfg 3 and cfg 5): in 12 of 16 runs a toy fed directly from the scope input is scheduled before the
  parent's frontier is accepted, sees an empty frontier and drops its capability while the parent's
  frontier is still open; in cfg 3 seed 3 it does so in the very call that consumes records at time 2.
  In all six cfg 5 witnesses timely's own check then fires (`Operator prematurely shut down: itoy1`,
  the panic in `PerOperatorState::schedule`) when the accepted frontier reaches the toy. The 4 runs without a
  witness are the seeds whose step 0 sends nothing. The unpatched original: 0 of 16.
- *The verifier*: the port with `port.patch` verifies (`ports::timely::progress::subgraph`, 56 items,
  0 errors, rolling Verus). Under route B this is expected, and it is not a proof gap in the scope's
  code: `step` keeps `wf` and `logs` in either order, since an `Accept` is legal on its own. What the
  reordering breaks is G16. In the witness run worker 0's inner view at `Source(0, 0)` is still zero
  (the initial view, `certs_ok`) when the record at `(1, 0)` reaches the first toy; the toy's
  `PerformOp` consumes it, so a `Deliver` of that record must precede it in any schedule of the run,
  and that `Deliver` fails `deliver_ok` (the view has no entry below it). The run has no schedule
  satisfying `sched_ok`, and `theorem_compose_safety` says nothing about it.

T-E3 is therefore an **interface finding under B**: the bug lives exactly in the premise the
assume-guarantee split leaves to the host, and the proof flags it as "the environment premise G16
fails", not as a failed obligation in the code. A proof-level catch needs route A: there G16 is derived
from the parent's safety and the coupling above, and the coupling's "the inner view at the inputs is
the told frontier as of the last accept, and every child step comes after the step's accept" would be
an obligation of `step` that the reordered code cannot meet (expected, not yet run). The planned expectation (historical-bugs §3: "`outputs_ok`
or the initial clause of `certs_ok` fails") does not hold in this form: the scope's initial view is
zero at the external class by construction, and both clauses are proved for it.

### 4.13 D6 step 1: the capability discipline seeded (2026-10-07)

Fourteen files of `timely/src/dataflow/` seeded verbatim by `scripts/port_seed_timely.py` (two new
rules: `::bincode::` and `byteorder::` to their shims): the capability layer (`operators/capability.rs`),
the counters and the output session (`channels/{pushers,pullers}/counter.rs`, `pushers/progress.rs`),
the message (`channels/mod.rs`), the operator builders (`generic/builder_rc.rs`, `builder_raw.rs`,
`handles.rs`, `operator_info.rs`) and the channel plumbing they name (`pushers/{mod,tee,exchange}.rs`,
`pullers/mod.rs`). What they reach and the port does not carry is T30; the one change to ported code
is T31 (the port's `PartialOrder` has spec members since D3, so `Capability`'s impl moves into
`verus!`). The crate compiles with no warning from the new files. Verbatim (`port_diff_timely.sh`):
87.0–100% per file (`capability.rs` 98.8%, its rewrites the import lines and T31), the port total
83.5% of 6,223 original lines.

### 4.14 D6-1: records sent under an empty stamp are lost through an exchange (2026-10-07)

**The defect.** PR #813 (2026-08-18, unreleased; upstream master is the pin) lets an output session be
opened with an empty `CapabilitySet`: the message's stamp is empty, so it is counted at no pointstamp.
`pushers::Counter::push` forwards a flush (`None`) only when its `produced` batch is non-empty:

```rust
// only propagate `None` if dirty (indicates flush)
if message.is_some() || !self.produced.borrow_mut().is_empty() {
    self.pushee.push(message);
}
```

The gate rests on "a message was pushed since the last flush ⟹ `produced` is non-empty". Before #813
every message carried a time, so every push made the batch dirty. An empty-stamp push leaves it clean,
and the session's closing flush is swallowed. A pipeline pusher delivers on push and does not notice;
`Exchange` buffers records in its container builders until a flush (or a push with a different
stamp), so the records stay there. If the operator sends nothing else, they are never delivered: not
while the dataflow runs, and not when it completes (the buffers are dropped with it). #813's message
promises "best-effort delivery near dataflow teardown" for zero-capability messages; here the records
are sent at the first step of a dataflow that then runs for 1,000 steps.

**Witness** (`scripts/bench/timely/d6witness/`, against the pinned original, two workers): an operator
holds its initial capability (the dataflow stays open), sends `[1, 2, 3]` once under
`CapabilitySet::new()`, and a sink reads through `Exchange::new(|x| *x)`. After 1,000 steps: **0 of 3
records received**, and 0 when the dataflow completes. Controls: the same send under the held
capability through the exchange delivers 3 of 3 while open; the empty-stamp send through `Pipeline`
delivers 3 of 3. Causal check: with `Counter` forwarding every flush (`counter_flush.patch`) the
empty-stamp send through the exchange delivers 3 of 3. timely's own tests cover empty stamps only
through `Pipeline` (`tests/stamps.rs::zero_capability_stamps`) and multi-element stamps through
`Exchange`, not the combination.

**Kind.** A delivery (liveness) defect, not a frontier-safety one: empty-stamp messages make no
progress claim, so no frontier is wrong; records are lost. It is a regression of #813: the gate's
premise held for every message before it.

**How it was found.** While stating the counters' contracts for the D6 ledger (§4.13; roadmap, D6
against the code, step 3): `Counter` is a counting wrapper, and its contract has to say when it forwards
a flush. The premise above is the invariant that contract needs, and #813's empty stamp breaks it. Found
by the specification work, then witnessed, then **confirmed by the verifier** (§4.15): the port's
`Counter::push`, verified against the invariant its own gate relies on, fails exactly one obligation,
at the data push, and passes once every message is assumed to carry a time (the pre-#813 premise).
A fix would gate on "records forwarded since the last flush" instead of on `produced`. Not reported
upstream.

### 4.15 D6 step 3a: the push counter verified; D6-1 confirmed by the verifier (2026-10-07)

`pushers::Counter` is inside `verus!` (T32). Its `produced` cell is shared (the operator's
bookkeeping drains it at `publish_progress`), so it is modelled as vstd's `InvCell` is: the cell has
a ghost component `pending` (records forwarded since the last forwarded flush) and a fixed invariant
that every borrow may assume and must restore, the premise the code states for its own gate ("only
propagate `None` if dirty (indicates flush)"):

```
count_inv(b, pending) = b.wf() && b.wf_ord()
    && (b.exact() && key_laws ==> zmset_of(b@).nonneg())
    && (pending && b.exact() && key_laws ==> exists t. zmset_of(b@).zcount(t) > 0)
```

`push` instruments the two borrows the code already makes. At a data push the loop accounts the
record count at each stamp element (the loop invariant keeps the counts non-negative and records
whether a positive count was added), `pending` becomes "pending, or the message carries records" (it
is forwarded below), and the borrow is released. At a flush the gate reads `is_empty`; when it drops
the flush, `count_inv` gives "nothing pending" (proved: the `exists` meets `is_empty`'s "the multiset
was empty"); when it forwards it, `pending` is cleared. `CountGuard::update` / `is_empty` forward to
`ChangeBatch`'s verified methods and carry their contracts; `release` requires the invariant.

**The verifier on #813's code** (`scripts/bench/timely/d6witness/verify_d6_1.sh`, raw output
excerpt `verify_d6_1.expected`): **one error**, `precondition not satisfied` at the data push's
`produced.release()`, the failed precondition `count_inv(self.batch(), self.pending())`: a message
with records and an empty stamp leaves the counts unchanged, possibly all zero, while records await a
flush. **Control:** with the premise "every message carries a time" (`stamp@.len() > 0`, true of
every message before #813) `push` verifies (4 items, 0 errors). So the failing obligation is exactly
the empty stamp, which is D6-1 (§4.14): found while stating this contract, witnessed, and now the
verifier's. In the crate the case is excluded by the gate G18 (roadmap §3.2: "a message carrying
records carries a time"), one tagged `assume` in `push` that the script removes; with it the counter
and `stamp.rs` verify (23 items).

### 4.16 D6 step 2: the stamp's contracts (2026-10-07)

What the capability layer and the scope boundaries need from `Stamp`, proved (`stamp.rs`, 19 items):
`insert` leaves the inserted element (if inserted) and elements the stamp held before, nothing else
(a `CapabilitySet`'s stamp is made of its capabilities' times); `map_into`'s result consists of images
of the stamp's elements (`mapped_from`; feedback's new stamp is made of the times its input elements
advance to); `map_pointwise`'s result is, as a multiset, the elements' images one by one (#813's
obligation at enter and leave: both ends account a crossing message from its stamp, so the counts must
agree element-wise); `iter` states its iterator (what a `for` loop over a stamp needs). T33 makes the
two maps take `Fn` closures.

Checked while here, in the light of D6-1: the only place in `dataflow/` and `progress/` that reads a
count batch's emptiness as a signal is `Counter`'s gate. The same gate sits inside `enter`
(`IngressNub` wraps its `Tee` in a `Counter`), so an empty-stamp message entering a scope whose first
operator exchanges is lost the same way: a second path to D6-1, not a second defect.

### 4.17 A16: the audit surface (2026-10-17)

raft-rs's A16 (`../raftrs/roadmap.md` §3) applied to the port (`roadmap.md` §11). No diff-1 change; the proofs
stay where they were.

| Edit | File | What changed | Class |
|---|---|---|---|
| A16 | `alpha.rs` | the four law bundles (`key_laws`, `order_laws`, `ord_compat`, `antichain_laws`) moved verbatim to `surface/scope.rs`; `laws_hold` is generated from `surface/gate_schema.json` as `surface/scope_gen.rs` (the conjuncts verbatim); `alpha.rs` re-exports the names. Its 49 view functions stay: moving them to `surface/views.rs` (tried) pushed `summarize_outputs`'s final loop (`progress/reachability.rs`, 28M of ≈30M rlimit on `main`) over the default limit, and a doubled limit made the solver wander for over half an hour | port-own file |
| A16 | `outview.rs` | its 23 spec functions moved verbatim to `surface/bindings.rs` (`to_outer_mono`, `refines_laws` to `surface/scope.rs`); the lemmas stay, the names are re-exported | port-own file |
| A16 | `progress/subgraph.rs` | unchanged. `logs_core`, `logs` and `lview` were to move to `surface/couple.rs` and a generated `surface/views_gen.rs` (with the scope's fields `pub(crate)` and one-line wrappers left, as kad's); withdrawn: any spec function over `Subgraph<TOuter, TInner>` in another module, method or free function, makes Verus 0.2026.10.12 panic (`vir/src/sst_to_air.rs:510`). The three stay here and the index points at them | none |
| A16 | `surface/trusted.txt` | every `external_body`, `assume_specification` and `uninterp` of `src/ports/timely`, 128 items on 87 lines, each with its reason; `scripts/trusted_manifest_lint.py --port src/ports/timely --manifest src/ports/timely/surface/trusted.txt` in the lint job | manifest |

## 5. Compile status (D1 acceptance)

- `verus --crate-type=dylib src/lib.rs --no-verify` (pinned 0.2026.08.02): compiles, 0 errors, 0
  warnings from `src/ports/timely/`.
- The verified modules are unaffected (`protocol::Timely::zmset` re-verified with the port present).
- Verbatim: 97.8% of the original's 4,125 lines (raft-rs at A1: 98%).
- The local gate (`scripts/ci_local.sh format test lint rolling drift`, 2026-10-03, log `ci-local/20261003-235019`):
  all five jobs pass; rolling Verus 2529 items verified, 0 errors, 0 auto-trigger notes.

## 6. Fidelity and performance: the harness and the D1 baseline

The behavioral evidence follows raft-rs's shape (`../raftrs/port-audit.md` §8–§9, `scripts/bench/raftrs/`):
one harness body compiled twice, once against the pinned original with cargo and once against the port with
`verus --compile --no-verify -C opt-level=3`. Harness: `scripts/bench/timely/`.

| File | Role |
|---|---|
| `origbench/` | the original side: a cargo crate with a path dependency on `third_party/timely/timely`; `src/main.rs` is the `prelude` that names the original's types |
| `vbench.rs`, `ports/mod.rs` | the port side: a Verus root that `#[path]`-includes `src/ports/timely` and a `prelude` naming the port's types (the shim `Worker::single` in place of `Worker::new(Config, Allocator::Thread, None)`) |
| `diff_common.rs` | the differential scenarios (below) and the toy child operator |
| `bench_common.rs` | the micro-benchmarks (below) |
| `diff.sh`, `run.sh` | drivers; `run.sh` prints a three-column summary (`out/summary.txt`) |
| `origbench-vecsmall/`, `smallvec-vec/` | the T10 attribution build: the original timely with `smallvec` replaced (cargo `[patch]`) by the port's Vec-backed `SmallVec` (the shim module as a crate, plus the `inline_size` / `spilled` / `from_raw_parts` / serde surface timely's `columnation` dependency needs) |

The two sides see the same surfaces: `ChangeBatch`, `Antichain`, `MutableAntichain`, `reachability::{Builder,
Tracker}`, `SubgraphBuilder` / `Subgraph`, `Operate` / `Schedule` / `SharedProgress`, `Activations`, a
`Worker`. The harness has no data plane: a toy operator's messages are counts in a shared `ChangeBatch`
(the subgraph's `input_messages` for the first child, the producer's "outbox" for the rest), and the
activation a pusher would perform is done by the producer (`activations.activate(next_path)`); the driver
calls `advance()` before each `schedule()`, as the worker's `step` does.

### 6.1 Differential test (2026-10-04)

`scripts/bench/timely/diff.sh 8 200`: 5 scenarios × 8 seeds × 200 steps, every trace byte-identical
(**40/40**). What each scenario prints:

| cfg | Scenario | Observables printed |
|---|---|---|
| 0 | `ChangeBatch<u64>`: random `update` / `compact` / `drain_into` / `drain` / `extend` / `len` / `is_empty` | the sorted contents of both batches every 25 steps, each `len` / `is_dirty` |
| 1 | `MutableAntichain<Product<u64,u64>>`: random `update_iter` on a multiset kept non-negative | the changes `update_iter` returns, the frontier, `less_than` / `less_equal` / `count_for` / `is_empty` at a random time |
| 2 | `reachability::Tracker` on a random acyclic graph (3–6 nodes, 1–2 ports a side, random internal summaries 0/+1), random `update_source` / `update_target` on non-negative counts, `propagate_all` | `is_acyclic`, the scope summary, every `pushed` change (sorted), every node's `cap_counts` and the implication frontiers of all its ports, `tracking_anything`, `is_global` at a random location |
| 3 | `Subgraph<(), u64>` with a chain of 2–4 toy operators (identity summary, one capability each that follows the input frontier), driven by sends at the parent's position, parent-frontier advances, a close after the midpoint, scheduled to quiescence | each toy's frontier changes, consumed counts and capability moves; the subgraph's reported `consumeds` / `internals` / `produceds` and its `schedule()` return value every round |
| 4 | as 3 in `Demand` progress mode | the same |
| 5 | [D7, 2026-10-07] a scope inside a scope: `Subgraph<(), u64>` holding one `Subgraph<u64, Product<u64,u64>>` with a chain of 1–3 toys over `Product`; the same driver, with every send counted at the outer input, the inner input and the first inner toy (§4.12) | as 3, the inner toys' frontiers and capabilities in `Product` |
| 6 | as 5 in `Demand` progress mode | the same |

The trace is substantive: in `cfg 3 seed 1` (1,823 lines) the toys consume on 79 rounds, capabilities move
with the input frontier, and the close makes every toy drop its capability and the subgraph report
`more=false`. The first cut of the shim `Activations` (consume-on-read) made the toys run only once; the
subgraph trace showed it and the shim became timely's own logic (§3.2).

Since 2026-10-07 (§4.12): cfg 5 / 6, a nested scope, **56/56**.

Not covered yet (D5 proper): several workers and the real `Progcaster` channel (the nested scenario's
driver stands in for the worker's channel events), timely's own examples through a fork.

### 6.2 Performance baseline (2026-10-04)

`BENCH_CORE=8 scripts/bench/timely/run.sh`; one core (`taskset`), 2 runs each, run-to-run spread under 2%.
Checksums identical across the three builds. `original+vecsmall` is the original timely with the T10
substitution only (§6 table).

| Benchmark | original | original + Vec-backed smallvec | port |
|---|---|---|---|
| `ChangeBatch::new_from` + `Antichain::from_elem` (a fresh 1-element pair per iteration) | **5.0** | 56.1 | 55.2 |
| `MutableAntichain::new` + 2 updates (fresh per iteration) | **94.6** | 143.1 | 129.2 |
| `ChangeBatch::update`, 4 keys | 52.2 | 48.9 | 48.8 |
| `ChangeBatch::update`, 64 keys | 100.2 | 97.2 | 96.9 |
| `ChangeBatch::update`, 1024 keys | 117.1 | 113.2 | 113.9 |
| `ChangeBatch::drain_into`, 2 elements | 50.0 | 37.8 | 38.2 |
| `MutableAntichain::update_iter` (reused) | 135.3 | 128.3 | 130.2 |
| `Tracker::propagate_all`, chain of 4 | 1,814 | 1,163 | 1,229 |
| `Tracker::propagate_all`, chain of 16 | 8,391 | 6,289 | 6,463 |
| `Tracker::propagate_all`, chain of 64 | 37,062 | 29,360 | 29,631 |
| `Subgraph::schedule`, 2 toys, eager | 1,632 | 1,095 | 957 |
| `Subgraph::schedule`, 8 toys, eager | 3,892 | 2,715 | 2,425 |
| `Subgraph::schedule`, 8 toys, demand | 3,952 | 2,690 | 2,525 |

ns per operation. Reading:

1. **The port is not slower than the original in any steady-state benchmark**, and is 20–30% faster on the
   tracker and 35% faster on the subgraph. The middle column shows the cause: the original with the Vec-backed
   `SmallVec` lands on the port's numbers (tracker within 3%), so the gain is **T10**, not anything the port
   does. `SmallVec<[T; 1]>` / `[T; 2]` checks "inline or spilled" on every access and every push; once the
   structure has spilled (every tracker and antichain of more than two entries), that check is pure cost.
2. **T10 is a cost where structures are short-lived.** A fresh one-element `ChangeBatch` + `Antichain` costs
   5 ns with inline storage and 55 ns with a heap allocation each; a fresh `MutableAntichain` with two updates,
   95 vs. 129–143 ns. Timely creates these at operator construction (`vec![ChangeBatch::new(); n]`,
   `Antichain::from_elem` in summaries) and in `update_iter`'s temporaries; which direction dominates in a
   real dataflow is what D5's fork run on timely's examples decides. The D2 options are to keep `Vec` (verified
   through vstd's `Vec`) and carry this table, or a verified `SmallVec` later if the examples show the
   allocation cost.
3. **The shims cost nothing measurable** and remove a little: the remaining 7–10% between `original+vecsmall`
   and the port on `Subgraph::schedule` is the loopback progress channel in place of the `Thread` allocator's
   channel, the `Activations` without its `mpsc` drain and timer check in `advance`, and `logging()` as a
   constant `None`. D5's fork run, with the real worker, removes this column.
4. **Toolchain checked.** cargo uses rustc 1.98.0; Verus's `--compile` uses its pinned rustc 1.97.1. The
   original rebuilt with rustc 1.97.1 (`origbench/target-1971`) reproduces the original column within 2%, so
   the compiler is not a factor.

**After D2 (2026-10-04, all ten files in `verus!`).** Unchanged: `Subgraph::schedule` 8 toys 2,541 ns vs.
2,547 for `original+vecsmall`; `Tracker::propagate_all` chain 64 29,833 vs. 29,686; differential test
40/40.

**After D2's reachability work (2026-10-04).** The same table, re-run with `propagate_all` verified: every
line within run-to-run noise of the D1 baseline (`Tracker::propagate_all` chain 16: 6,487 ns vs. 6,499 for
`original+vecsmall`; chain 64: 30,382 vs. 29,751; `Subgraph::schedule` 8 toys: 2,508 vs. 2,571). The
first cut of the shims cost 8–10% on the tracker until the shim methods (`BinaryHeap::push` / `pop` /
`peek`, `get2`, `wrapping_add_i64`, the `Run` and `Once` iterators) carried `#[inline]`, which the std
methods they stand for have. The differential test stays at 40/40.

### 6.4 D5: the fork, and timely's own tests on it (2026-10-07)

**The fork** (`scripts/bench/timely/fork/make_fork.sh`, output `out/fork/timely`). A copy of the pinned
timely in which the port and its spec are modules of the `timely` crate and timely's `progress` and
`order` modules re-export them; everything else (worker, communication, scheduling, the operator
library) is timely's own. It builds with a plain `cargo build` against `vstd` (git, the Verus release's
revision), which erases the ghost code. The adapter steps, each a script:

- `fork_layout.py`: the module wiring above; `lib.rs`'s `#![forbid(missing_docs)]` relaxed; timely's
  `Capability` gets the `less_than` the port's `PartialOrder` no longer provides by default (T3).
- `fork_shims.py`: the shims that stand for timely's runtime become re-exports of it (`worker`,
  `logging*`, `communication`, `serde`, `timely_container`, `scheduling::{Schedule, activate}`,
  `ExchangeData`); the port's `Bincode` keeps its type and gets timely's wire encoding verbatim;
  `SmallVec` and the ghost `ExactFlag` get serde impls (a sequence; nothing).
- `fork_derives.py`: the serde derives the seed dropped, restored by name (`Antichain`, `ChangeBatch`,
  `Location`, `MutableAntichain`, `Port`, `PortConnectivity`, `Product`, `Root`, `Stamp`).
- `fork_ghost_imports.py`: a plain build erases spec and proof items, so 607 `use` leaves naming only
  ghost items move under `#[cfg(verus_only)]` and 30 impls of vstd's spec traits under
  `#[cfg(verus_keep_ghost)]` (the guards Verus's documentation prescribes); two
  `#[verifier::external]` written outside `verus!` become `cfg_attr`s.
- `fork_impls.rs`: the original's `()` and `Duration` timestamp impls the port leaves out (T15),
  verbatim, unverified.
- The original's unit tests carried in the port's files call `update_iter` with an `IntoIterator`; the
  port takes an `Iterator` (T3), so those calls get `.into_iter()`.

The D6 `dataflow/` copy is not in the fork yet (its `Push` is the port's verified trait).

**timely's test suite on the fork** (`cargo test -p timely --tests`, debug, as timely's CI runs it):
every test passes, the same set as on the original: 11 unit tests (including the port files' own), 3
`barrier`, 1 `gh_523`, 12 `shape_scaling` (six of them through a `region`, a nested scope, with up to
100,000 inputs), 5 `stamps`. In release mode both the original and the fork hang in
`builder_rc::tests::incorrect_capabilities`: a `#[should_panic]` test of the output-capability check
that PR #689 made a `debug_assert!`, so without debug assertions the misused capabilities are never
dropped and the dataflow never completes (the original's behaviour, not the port's).

**Finding P-1: the port's `summarize_outputs` is quadratic in a scope's ports.** `shape_scaling`'s
`subgraph_scaling` builds a region with N inputs and N outputs. Release timings, original → fork:
N = 1,000: 0.02 s → 0.03 s; 10,000: 0.15 s → 0.50 s; 100,000: 1.49 s → 54.3 s. (`operator_scaling`,
one operator with N ports outside any scope: 1.47 s → 1.79 s at 100,000.) Sampled stacks (gdb; perf is
not permitted here) sit in `reachability::summarize_outputs`. At D2 the port replaced the original's
two indexed lookups by scans to keep the proofs simple: a target's incoming edge by a linear scan of
`reverse_edges` instead of `binary_search_by_key`, and a source's internal connections by a loop over
all the node's inputs and their entries instead of `partition_point` on the sorted `reverse_internal`.
Each is O(N) per worklist item, O(N²) in all, where the original is O(N log N). The module
micro-benchmarks (§6.2) use small graphs and did not show it. A port-introduced cost, not timely's;
the fix restores the original's sorted indices and binary searches with their contracts, and
re-verifies `summarize_outputs` (whose completeness D7 step 2 relies on).

**P-1 fixed (2026-10-07).** The two reverse indexes are arrays indexed by location, built once in a
pass over the edges and a pass over the connectivity (`src_of[n][p]`: the source of the edge into
`Target(n, p)`, the first in the builder's order, which is the first of the original's sorted list;
`rev_conn[n][q]`: the `(input, entry)` pairs of node `n` naming output `q`, in input-then-entry order,
which is the original's `take_while` order). Each lookup is an index, so the walk does exactly the
original's proposals, in the same order, at O(1) per lookup instead of O(log n). The contracts
(`outputs.rs`): `src_shape` / `src_sound` / `src_complete` (every recorded source is an edge's source;
every edge's target has one) and `rc_ok` (`row_sound`: every listed pair names the output it is listed
under; `row_complete`: every entry is listed, `pair_listed`), with `list_walked` for the walk; the
completeness argument is the D4 one with "every input scanned" replaced by "every entry naming `q` is
listed". `summarize_outputs` verifies again (soundness and completeness unchanged); T-E1 (#651
re-injected) fails the same obligation as before (`combined == ops[m].spec_followed_by(&summary)`).
Sorted vectors searched by `partition_point` would have been closer to the original's text, but need
the location order's laws in every lookup; the indexes need none and are no slower. On the fork,
release: `subgraph_scaling` N = 10,000: 0.50 s → 0.17 s (original 0.15 s); N = 100,000: 54.3 s → 1.76 s
(original 1.49 s); `operator_scaling` N = 100,000: 1.68 s (original 1.47 s). The remaining 15–20% is
the representation changes measured in §6.2 (T10).

**timely's examples on the fork** (`fork/examples.sh`, release, 1 / 2 / 4 workers; the output
compared as a multiset of lines with durations and rates removed, exit statuses compared): `hello`,
`simple`, `distinct`, `wordcount`, `rc`, `unordered_input`, `threadless`, `columnar`, `barrier`,
`bfs`, `exchange`, `hashjoin`, `pagerank`, `pingpong`, `unionfind` produce the original's output
(51 runs, including the feedback loops of `barrier`, `bfs`, `pagerank`, `pingpong`); the latency loops
`loopdemo` / `openloop` exit as the original does (their output is measured latencies); `event_driven`
runs until killed on both (`for round in 0..`). The networked examples (`capture_send` / `recv`,
`logging-send` / `recv`) are not run.

**PR #813's stamps under several workers** (`fork/stamp_scenarios.rs`, `fork/stamps.sh`): five
scenarios × 1 / 2 / 4 workers, each sink checking the frontier property on every message. Multi-element
stamps through a feedback loop with an exchange (S1), into and out of a nested region with exchanges
(S2), and out of an iterative scope with collapsing projections (S3): every record delivered, no
violation, no stall. Empty stamps through an exchange (S4) and into a region that exchanges (S5):
delivered with one worker, 0 of 10 with two and four (D6-1, its second path through `enter`
witnessed; `findings.md`). The fork's 15 lines equal the original's.

**A probe for refinement-level defects outside the gate** (2026-10-08, `scripts/bench/timely/probe/`;
the question: is there a defect the refinement would catch if extended to timely's operator library
or its transport?). Two test-only monitors on both trees (`probe_patch.py`): every message an operator
built by `builder_rc` pulls is checked against the input frontier it was given for that schedule (the
frontier property `safe_combined` states, observed at every operator input); every progress message
a worker receives is checked for its sequence number per channel and source (G2: FIFO, no loss, no
duplication). `probe_random.rs` builds random pipelines from the library (`map`, `filter`, `exchange`,
`broadcast`, `concat`, `partition`, a frontier-driven stash on `unary_frontier`, a batching operator that
sends under a `CapabilitySet`, regions, iterative scopes with feedback summaries 1 and 2, regions inside
loops, and an operator that re-sends under two incomparable times), feeds each worker irregular epochs
with a few steps between them, and runs to completion; each seed under five configurations (in-process
typed channels with 1 / 2 / 4 workers, in-process binary channels with 2 / 4 workers, the latter through
the zero-copy allocator #816 and #821 changed). 1,000 seeds, 5,000 runs per side: **no frontier
violation (3.81 M messages checked), no sequence violation (2.32 M progress messages), no stall; the
record multisets agree between the original and the fork, and between typed and binary channels.** Three
earlier rounds found only defects of the probe's own operators (a loop counter its `map` disturbed; a
batching operator that held its capability at its own input frontier inside a loop and so never let
it empty; a stash that duplicated records per stamp element), each fixed in the probe. So within this
coverage nothing points at a refinement-level defect in the operator library or the transport.

**End-to-end throughput** (2026-10-08, `fork/perf.sh`: release, cores 100–107 of a shared 128-core
machine, original and fork alternating, median of 5 wall times; ratio = fork / original):

| example (args) | 1 worker | 2 workers | 4 workers |
|---|---|---|---|
| `barrier 1000000` (progress tracking only) | 2.75 → 2.35 s (0.85) | 4.14 → 5.04 s (1.22) | 6.19 → 8.42 s (1.36) |
| `exchange 1000000 200` | 0.74 → 0.80 s (1.07) | 1.96 → 2.22 s (1.13) | 2.20 → 2.54 s (1.15) |
| `pingpong 1000 300000` | 0.76 → 0.63 s (0.83) | 4.52 → 4.64 s (1.03) | 2.23 → 2.31 s (1.04) |
| `pagerank 50000 500000` | 2.89 → 2.91 s (1.01) | 1.90 → 1.95 s (1.03) | 1.31 → 1.35 s (1.03) |
| `bfs 1000000 10000000` | 1.16 → 1.19 s (1.03) | 0.66 → 0.66 s (1.00) | 0.35 → 0.36 s (1.03) |
| `hashjoin 100000 1000000 10000` | 1.12 → 1.12 s (1.00) | 0.49 → 0.48 s (0.98) | 0.26 → 0.29 s (1.13) |
| `unionfind 1000000 10000000 100000` | 1.88 → 1.93 s (1.03) | 1.13 → 1.16 s (1.03) | 0.94 → 0.95 s (1.01) |

Data-bound examples are within a few percent; with one worker the progress-only `barrier` and
`pingpong` are faster on the fork. **Finding P-2: with several workers `barrier` is 20–36% slower**
(a 7-run repetition: 2 workers 4.07–4.17 s → 4.86–5.09 s, 4 workers 6.16–6.53 s → 7.41–8.87 s).
Sampled stacks (gdb, 4 workers) show the fork's time in `free` and in glibc's arena lock
(`__lll_lock_wait_private`), the freed objects being the `Vec` of a progress message's
`ChangeBatch<(Location, T)>`. The original keeps those one- or two-update batches in `SmallVec<[_; 2]>`'s
inline storage; the port's `SmallVec` is a `Vec` (T10), so every progress message allocates, and the
receiving worker frees it on another thread, which contends for the allocator. This is T10's measured
cost (§6.2: 10× on short-lived one-element structures) amplified by cross-thread frees; the smaller
excesses of `exchange` and `hashjoin` at four workers are likely the same.

**P-2 addressed (2026-10-09, user: "fix the performance without weakening the proof").** The shim
`SmallVec` now keeps up to two elements inline in a safe enum (`Empty`, `One(T)`, `Two([T; 2])`,
`Heap(Vec<T>)`): contiguous, so it derefs to a slice (`slice::from_ref` for one element, the array for
two) with no `unsafe`; the view (the element sequence) and every contract are unchanged, so no proof of
the port changed except `compact`'s two writes (T34). More of the shim is verified than before (`push`,
`len`, `as_slice`, `deref`, `clear`, `set_delta`, `insert`, `pop`, `clone`, `from_vec`, ...); the trusted
part is the same set of `external_body` methods as since D2, plus `split2` (moving out of a two-element
array, a slice pattern Verus rejects) and two std specifications. Hot paths are in place (a heap
`push`, `clear`, `set_delta`); the spill from two to the heap allocates once at capacity four, as
smallvec does. Gate after the change: 3416 items verified (3406 before: the shim functions now verified), 0 errors, 0 trigger notes; harness 56/56; timely's tests pass on the fork.
Results (median of 5–7, cores 100–107):

| `barrier 1000000` | 1 worker | 2 workers | 4 workers |
|---|---|---|---|
| original | 2.76 s | 4.09–4.14 s | 6.21–6.34 s |
| port, `Vec` shim (before) | 2.35 s (0.85) | 4.91 s (1.19) | 8.02 s (1.27) |
| port, inline shim | 2.95–3.00 s (1.07–1.09) | 4.27–4.33 s (1.04–1.06) | 6.76–6.84 s (1.07–1.10) |

The data-bound examples execute the same number of instructions as the original (callgrind,
`exchange 1000000 200`: 5.306 G original, 5.290 G inline); their wall times move with code layout:
`exchange` with one worker takes 0.74 s (original) against 1.04 s (inline), but 0.85 s against 0.97 s
when both are built with 64-byte loop alignment (`-C llvm-args=-align-loops=64`), with the same
instruction counts. On `barrier` (progress tracking only) the inline build executes about 20% more
instructions than the original (callgrind, 20,000 rounds: 226 M original, 226 M `Vec` shim, 270 M
inline), half of it the dispatch on the representation in `len` and `as_slice` on every access. A stored
length would remove most of it, but Verus's type invariants must hold after every mutable borrow of a
field, so a length updated after the representation cannot be one; that, or `unsafe` storage, is
what is left.

### 6.3 Still planned (D5)

1. **The fork.** The port replaces `timely::progress` in a fork of timely at the pinned commit; timely's
   examples run on both and their outputs are compared. This exercises the real transport, scheduler and
   logger behind the shims' contracts, several workers, and nested scopes once D7 is in.
2. **Examples as benchmarks** (`open-loop` for latency; the examples' end-to-end throughput), with T10 / T11 /
   T12 attributed separately as §6.2 does for T10.
