//! Port of timely-dataflow `timely/src/progress/reachability.rs` (pinned: third_party/timely.lock).
//! Seeded verbatim by scripts/port_seed_timely.py (import re-anchoring and
//! dropping external derive macros only); every further edit is logged in
//! docs/ghost-log/timely/port-audit.md. Measure against the original with
//! scripts/port_diff_timely.sh.

//! Manages pointstamp reachability within a timely dataflow graph.
//!
//! Timely dataflow is concerned with understanding and communicating the potential
//! for capabilities to reach nodes in a directed graph, by following paths through
//! the graph (along edges and through nodes). This module contains one abstraction
//! for managing this information.
//!
//! # Examples
//!
//! ```rust
//! use timely::progress::{Location, Port};
//! use timely::progress::frontier::Antichain;
//! use timely::progress::{Source, Target};
//! use timely::progress::reachability::{Builder, Tracker};
//!
//! // allocate a new empty topology builder.
//! let mut builder = Builder::<usize>::new();
//!
//! // Each node with one input connected to one output.
//! builder.add_node(0, 1, 1, vec![[(0, Antichain::from_elem(0))].into_iter().collect()]);
//! builder.add_node(1, 1, 1, vec![[(0, Antichain::from_elem(0))].into_iter().collect()]);
//! builder.add_node(2, 1, 1, vec![[(0, Antichain::from_elem(1))].into_iter().collect()]);
//!
//! // Connect nodes in sequence, looping around to the first from the last.
//! builder.add_edge(Source::new(0, 0), Target::new(1, 0));
//! builder.add_edge(Source::new(1, 0), Target::new(2, 0));
//! builder.add_edge(Source::new(2, 0), Target::new(0, 0));
//!
//! // Construct a reachability tracker.
//! let (mut tracker, _) = builder.build(None);
//!
//! // Introduce a pointstamp at the output of the first node.
//! tracker.update_source(Source::new(0, 0), 17, 1);
//!
//! // Propagate changes; until this call updates are simply buffered.
//! tracker.propagate_all();
//!
//! let mut results =
//! tracker
//!     .pushed()
//!     .0
//!     .drain()
//!     .filter(|((location, time), delta)| location.is_target())
//!     .collect::<Vec<_>>();
//!
//! results.sort();
//!
//! println!("{:?}", results);
//!
//! assert_eq!(results.len(), 3);
//! assert_eq!(results[0], ((Location::new_target(0, 0), 18), 1));
//! assert_eq!(results[1], ((Location::new_target(1, 0), 17), 1));
//! assert_eq!(results[2], ((Location::new_target(2, 0), 17), 1));
//!
//! // Introduce a pointstamp at the output of the first node.
//! tracker.update_source(Source::new(0, 0), 17, -1);
//!
//! // Propagate changes; until this call updates are simply buffered.
//! tracker.propagate_all();
//!
//! let mut results =
//! tracker
//!     .pushed()
//!     .0
//!     .drain()
//!     .filter(|((location, time), delta)| location.is_target())
//!     .collect::<Vec<_>>();
//!
//! results.sort();
//!
//! assert_eq!(results.len(), 3);
//! assert_eq!(results[0], ((Location::new_target(0, 0), 18), -1));
//! assert_eq!(results[1], ((Location::new_target(1, 0), 17), -1));
//! assert_eq!(results[2], ((Location::new_target(2, 0), 17), -1));
//! ```

// [port, D2, T12] std's heap and `Reverse`, as the shim's (the worklist is a verified-code value).
use crate::ports::timely::shims::collections::{BinaryHeap, Reverse};

use crate::ports::timely::shims::columnar::{Vecs, Index as ColumnarIndex};

use crate::ports::timely::progress::Timestamp;
use crate::ports::timely::progress::{Source, Target};
use crate::ports::timely::progress::ChangeBatch;
use crate::ports::timely::progress::{Location, Port};
use crate::ports::timely::progress::operate::{Connectivity, PortConnectivity, PortConnectivityBuilder};
use crate::ports::timely::progress::frontier::{Antichain, MutableAntichain, dom_in};
use crate::ports::timely::progress::timestamp::PathSummary;
use crate::ports::timely::shims::smallvec::SmallVec;
use vstd::prelude::*;
// [D3] the abstraction and the refinement lemmas
use crate::ports::timely::alpha::{pconfig_of, dataflow_of, glob_at, imp_at, work_at, worklist_at, laws_hold, antichain_laws, key_laws, po_of, zmset_of,
    lemma_laws_antichain, lemma_zmset_of_add, lemma_key_sum_push, num_locations, loc_of_index, loc_index, lemma_loc_index_inverse};
use crate::ports::timely::refine::{structural, distinct_entries, distinct_targets, wl_count, wl_contrib, min_of, tuple_le, lemma_worklist_at_ext, lemma_wl_count_remove,
    lemma_wl_count_push, lemma_wl_count_absent, lemma_min_of_remove, lemma_min_minimality, lemma_run_exhausted,
    entries_contrib, edges_contrib, run_contrib, res_of, lemma_entries_contrib_take_step, lemma_edges_contrib_take_step,
    lemma_entries_contrib_take_push, lemma_edges_contrib_take_push, lemma_entries_contrib_empty, lemma_edges_contrib_empty,
    lemma_zmset_of_singleton, lemma_propagate_step, lemma_behavior_extend, lemma_entry_obeys, lemma_tuple_antisym, lemma_prefix_trans,
    cm_contrib, cm_guard, cm_chain, lemma_cm_run, lemma_behavior_append,
    reloc_target, reloc_source, pending_view, inject, entries_wf, lemma_pconfig_entries_wf, lemma_cm_all_empty, lemma_cm_all_add,
    lemma_cm_chain_is_cm_all, lemma_inject_is_image, lemma_image_add_zmset, lemma_image_empty_zmset, lemma_all_work_empty, lemma_pchain_extend,
    lemma_pconfig_shape_ok, lemma_image_single_zmset};
use crate::ports::timely::alpha::{lemma_key_laws_target, lemma_key_laws_source, lemma_key_laws_pair, lemma_key_laws_location};
use crate::ports::timely::refine::{pushes_since, tag_loc, lemma_pushes_run, lemma_pushes_since_refl, lemma_pushes_since_trans, lemma_pushes_since_same};
use crate::ports::timely::outview::{tables_ok_parts, rows_dist, lemma_tables_complete};
use crate::ports::timely::outview::{outs_since, oc_cnt, oc_cnt_v, oc_exact_v, lemma_out_entry_step, ent_cnt, loc_entries, same_tables, lemma_ent_cnt_add, lemma_ent_cnt_empty, lemma_ent_cnt_take_step, lemma_ent_cnt_take_all, lemma_ent_cnt_take0, lemma_outs_since_trans, lemma_outs_since_same, lemma_outs_since_run, lemma_outs_since_same_pts, lemma_propagate_all_pts};
use crate::ports::timely::alpha::{builder_shape, builder_dataflow, lemma_index_loc_inverse};
use crate::ports::timely::outputs::{builder_pre, shape_bounds, edges_ok, table_sound, output_loc, sum_ok, loc_part, todo_locs, props_locs, todo_ok, props_ok, acc_ok, rows_ok, rev_ok, lemma_builder_dataflow_wf, lemma_internal_in_graph, lemma_edge_in_graph, lemma_is_path_sum_step, lemma_conn_summaries_mem, lemma_acc_ok_add, lemma_acc_ok_perm, lemma_table_sound_from_rows, lemma_order_po_summary, lemma_props_perm};
use crate::ports::timely::alpha::conn_summaries;
use crate::ports::timely::alpha::{node_offset, lemma_node_offset_mono, dataflow_of_parts, lemma_builder_dataflow};
use crate::ports::timely::acyclic::{no_zero_path, acyclic_flag_ok, check_pre, offsets_ok, wl_below, slots_from, entries_slots, target_processed, elem_slots, cnt, sum_sel, sel_is, shape_ok, degrees_ok, degrees_minus, wl_ok, zeros_covered, done_ok, slots_ordered_done, sel_complement, pos_count, lemma_sel_start, lemma_sel_insert, lemma_sel_next_node, lemma_sel_phase, lemma_sel_full, lemma_sum_sel_empty, lemma_cnt_empty, lemma_cnt_add, lemma_cnt_take_succ, lemma_cnt_take_le, lemma_load, lemma_charge, lemma_charge_wl, lemma_degrees_loaded, lemma_degrees_minus_start, lemma_degrees_minus_end, lemma_elem_slots_step, lemma_entries_slots_step, lemma_target_processed_le, lemma_pos_count_push, lemma_pos_count_update, lemma_pos_count_le_len, lemma_pos_count_nonneg, lemma_fill, lemma_pop, lemma_all_done, lemma_order_no_zero_path};
use crate::ports::timely::order::PartialOrder;
use crate::ports::timely::outputs::{table_complete, single_source, node0_blank, acc_dom, props_dom, todo_has, elem_in, dom_of_acc, dom_of_props, no_props, no_todo, prefix_of, expanded, acc_closed, seeds_closed, seeds_prefix, acc_covered, elems_from, props_covered, elems_walked, src_shape, src_sound, src_prefix, src_complete, rc_ok, row_sound, row_complete, list_walked, pair_listed, rows_has, rows_cover, lemma_push_keeps_contains, lemma_conn_summaries_rev, lemma_acc_dom_up, lemma_acc_dom_mono, lemma_acc_covered_trans, lemma_acc_step_covered, lemma_acc_push_covered, lemma_acc_perm_facts, lemma_acc_refl, lemma_dom_in_trans, lemma_todo_has_grow, lemma_props_dom_grow, lemma_props_dom_perm, lemma_expanded_source, lemma_expanded_target, lemma_expanded_props_to_acc, lemma_expanded_props_perm, lemma_expanded_props_grow, lemma_closed_transfer, lemma_table_complete_from_rows, lemma_batch_step, lemma_insert_covered, lemma_insert_provenance, lemma_insert_elems};
use crate::ports::timely::progress::operate::conn_refines;
use crate::protocol::Timely::graph::{lemma_path_empty, lemma_plus_zero};
use crate::protocol::Timely::combined::{cm_all, propagate_chain, propagate_step, propagate_all as spec_propagate_all};
use crate::protocol::Timely::propagate_safety::all_work_empty;
use crate::protocol::Timely::image::image;
use crate::ports::timely::shims::collections::once_remaining;
use crate::ports::timely::shims::ghost::clone_of;
use crate::ports::timely::alpha::{tables_of, init_pconfig};
use crate::protocol::Timely::propagate::{PConfig, next, next_propagate, frontier_changes};
use crate::protocol::Timely::propagate_safety::propagate_behavior;
use crate::protocol::Timely::zmset::{ZMset, lemma_add_comm, lemma_add_assoc, lemma_add_empty, lemma_sub_wf, lemma_single_wf};
use vstd::std_specs::cmp::OrdSpec;

/// Build a `Vecs<Vecs<Vec<S>>>` from nested iterators.
///
/// The outer iterator yields nodes, each node yields ports, each port yields data items.
fn build_nested_vecs<S>(nodes: impl Iterator<Item = impl Iterator<Item = impl Iterator<Item = S>>>) -> Vecs<Vecs<Vec<S>>> {
    let mut result: Vecs<Vecs<Vec<S>>> = Default::default();
    for node in nodes {
        for port in node {
            result.values.push_iter(port);
        }
        result.bounds.push(result.values.bounds.len() as u64);
    }
    result
}

// [port, D2] Inside `verus!` (ledger: docs/ghost-log/timely/port-audit.md §4.3): the builder,
// the tracker and `propagate_all`; the constructor and the summary computation are trusted (below).
verus! {

/// [port, D2] The second `debug_assert` of `Builder::add_node`, verbatim, as a trusted helper:
/// every port a connectivity names is below `outputs`.
#[verifier::external_body]
fn connectivity_ports_below<TS>(summary: &Connectivity<TS>, outputs: usize) -> (r: bool)
    ensures r == (forall|i: int, j: int| 0 <= i < summary@.len() && 0 <= j < summary@[i].spec_entries().len()
        ==> (#[trigger] summary@[i].spec_entries()[j]).0 < outputs),
{
    summary.iter().all(|os| os.iter_ports().all(|(o,_)| o < outputs))
}


/// A topology builder, which can summarize reachability along paths.
///
/// A `Builder` takes descriptions of the nodes and edges in a graph, and compiles
/// a static summary of the minimal actions a timestamp must endure going from any
/// input or output port to a destination input port.
///
/// A graph is provides as (i) several indexed nodes, each with some number of input
/// and output ports, and each with a summary of the internal paths connecting each
/// input to each output, and (ii) a set of edges connecting output ports to input
/// ports. Edges do not adjust timestamps; only nodes do this.
///
/// The resulting summary describes, for each origin port in the graph and destination
/// input port, a set of incomparable path summaries, each describing what happens to
/// a timestamp as it moves along the path. There may be multiple summaries for each
/// part of origin and destination due to the fact that the actions on timestamps may
/// not be totally ordered (e.g., "increment the timestamp" and "take the maximum of
/// the timestamp and seven").
///
/// # Examples
///
/// ```rust
/// use timely::progress::frontier::Antichain;
/// use timely::progress::{Source, Target};
/// use timely::progress::reachability::Builder;
///
/// // allocate a new empty topology builder.
/// let mut builder = Builder::<usize>::new();
///
/// // Each node with one input connected to one output.
/// builder.add_node(0, 1, 1, vec![[(0, Antichain::from_elem(0))].into_iter().collect()]);
/// builder.add_node(1, 1, 1, vec![[(0, Antichain::from_elem(0))].into_iter().collect()]);
/// builder.add_node(2, 1, 1, vec![[(0, Antichain::from_elem(1))].into_iter().collect()]);
///
/// // Connect nodes in sequence, looping around to the first from the last.
/// builder.add_edge(Source::new(0, 0), Target::new(1, 0));
/// builder.add_edge(Source::new(1, 0), Target::new(2, 0));
/// builder.add_edge(Source::new(2, 0), Target::new(0, 0));
///
/// // Summarize reachability information.
/// let (tracker, _) = builder.build(None);
/// ```
// [port, D2, T4] `Clone` is written by hand below (Verus does not specify a derived Clone).
#[derive(Debug)]
pub struct Builder<T: Timestamp> {
    /// Internal connections within hosted operators.
    ///
    /// Indexed by operator index, then input port, then output port. This is the
    /// same format returned by `initialize`, as if we simply appended
    /// all of the summaries for the hosted nodes.
    pub nodes: Vec<Connectivity<T::Summary>>,
    /// Direct connections from sources to targets.
    ///
    /// Edges do not affect timestamps, so we only need to know the connectivity.
    /// Indexed by operator index then output port.
    pub edges: Vec<Vec<Vec<Target>>>,
    /// Numbers of inputs and outputs for each node.
    pub shape: Vec<(usize, usize)>,
}

impl<T: Timestamp> Builder<T> {
    /// [D2] The three lists describe the same operators; every operator's edge list has one
    /// entry per output. [D3] Its connectivity has one row per input, naming only its outputs.
    pub open spec fn wf(&self) -> bool {
        &&& self.nodes@.len() == self.shape@.len()
        &&& self.edges@.len() == self.shape@.len()
        &&& forall|n: int| 0 <= n < self.shape@.len() ==> (#[trigger] self.edges@[n])@.len() == self.shape@[n].1
        &&& forall|n: int| 0 <= n < self.shape@.len() ==> (#[trigger] self.nodes@[n])@.len() == self.shape@[n].0
        &&& forall|n: int, p: int, j: int| 0 <= n < self.shape@.len() && 0 <= p < self.nodes@[n]@.len() && 0 <= j < self.nodes@[n]@[p].spec_entries().len()
            ==> (#[trigger] self.nodes@[n]@[p].spec_entries()[j]).0 < self.shape@[n].1
    }
}

impl<T: Timestamp> Clone for Builder<T> {
    fn clone(&self) -> Self {
        Builder { nodes: self.nodes.clone(), edges: self.edges.clone(), shape: self.shape.clone() }
    }
}


impl<T: Timestamp> Builder<T> {

    /// Create a new empty topology builder.
    pub fn new() -> (r: Self)
        ensures r.wf(), r.shape@.len() == 0,
    {
        Builder {
            nodes: Vec::new(),
            edges: Vec::new(),
            shape: Vec::new(),
        }
    }

    /// Add links internal to operators.
    ///
    /// This method overwrites any existing summary, instead of anything more sophisticated.
    // [port, D2] The two `debug_assert`s are the preconditions (prove-or-find); the runtime checks stay,
    // the second through a trusted helper (its iterator chain has no vstd spec).
    pub fn add_node(&mut self, index: usize, inputs: usize, outputs: usize, summary: Connectivity<T::Summary>)
        requires old(self).wf(), index < usize::MAX,
            inputs == summary@.len(),
            forall|i: int, j: int| 0 <= i < summary@.len() && 0 <= j < summary@[i].spec_entries().len()
                ==> (#[trigger] summary@[i].spec_entries()[j]).0 < outputs,
        ensures self.wf(), self.shape@.len() > index, self.shape@[index as int] == (inputs, outputs),
            self.shape@.len() as int == if old(self).shape@.len() > index { old(self).shape@.len() as int } else { index + 1 },
            // [D3] what was recorded: the summary at `index`, its edge lists (kept when their
            // number already matched, fresh otherwise), every other operator as before, the
            // filler operators (between the old end and `index`) empty
            self.nodes@[index as int] == summary,
            self.edges@[index as int]@.len() == outputs,
            forall|o: int| 0 <= o < outputs ==> (#[trigger] self.edges@[index as int]@[o])@
                == (if old(self).shape@.len() > index && old(self).edges@[index as int]@.len() == outputs { old(self).edges@[index as int]@[o]@ } else { Seq::<Target>::empty() }),
            forall|n: int| 0 <= n < old(self).shape@.len() && n != index ==> #[trigger] self.shape@[n] == old(self).shape@[n]
                && self.nodes@[n] == old(self).nodes@[n] && self.edges@[n] == old(self).edges@[n],
            forall|n: int| old(self).shape@.len() <= n < self.shape@.len() && n != index ==> #[trigger] self.shape@[n] == (0usize, 0usize)
                && self.nodes@[n]@.len() == 0 && self.edges@[n]@.len() == 0,
    {

        // Assert that all summaries exist.
        debug_assert_eq!(inputs, summary.len());
        debug_assert!(connectivity_ports_below(&summary, outputs));

        while self.nodes.len() <= index
            invariant self.wf(), index < usize::MAX,
                self.shape@.len() >= old(self).shape@.len(),
                self.shape@.len() <= old(self).shape@.len() || self.shape@.len() <= index + 1,
                forall|n: int| 0 <= n < old(self).shape@.len() ==> #[trigger] self.shape@[n] == old(self).shape@[n]
                    && self.nodes@[n] == old(self).nodes@[n] && self.edges@[n] == old(self).edges@[n],
                forall|n: int| old(self).shape@.len() <= n < self.shape@.len() ==> #[trigger] self.shape@[n] == (0usize, 0usize)
                    && self.nodes@[n]@.len() == 0 && self.edges@[n]@.len() == 0,
            decreases index + 1 - self.nodes@.len(),
        {
            self.nodes.push(Vec::new());
            self.edges.push(Vec::new());
            self.shape.push((0, 0));
        }

        self.nodes[index] = summary;
        if self.edges[index].len() != outputs {
            self.edges[index] = vec![Vec::new(); outputs];
        }
        self.shape[index] = (inputs, outputs);
    }

    /// Add links between operators.
    ///
    /// This method does not check that the associated nodes and ports exist. References to
    /// missing nodes or ports are discovered in `build`.
    // [port, D2] The two `debug_assert`s are the preconditions (prove-or-find); the runtime checks stay.
    pub fn add_edge(&mut self, source: Source, target: Target)
        requires old(self).wf(),
            source.node < old(self).shape@.len(), source.port < old(self).shape@[source.node as int].1,
            target.node < old(self).shape@.len(), target.port < old(self).shape@[target.node as int].0,
        ensures self.wf(), self.shape@ == old(self).shape@,
            // [D3] what was recorded: the target appended to the source's list, nothing else
            self.nodes@ == old(self).nodes@,
            self.edges@.len() == old(self).edges@.len(),
            forall|n: int| 0 <= n < self.edges@.len() && n != source.node ==> #[trigger] self.edges@[n] == old(self).edges@[n],
            self.edges@[source.node as int]@.len() == old(self).edges@[source.node as int]@.len(),
            forall|o: int| 0 <= o < self.edges@[source.node as int]@.len() && o != source.port
                ==> #[trigger] self.edges@[source.node as int]@[o] == old(self).edges@[source.node as int]@[o],
            self.edges@[source.node as int]@[source.port as int]@ == old(self).edges@[source.node as int]@[source.port as int]@.push(target),
    {

        // Assert that the edge is between existing ports.
        debug_assert!(source.port < self.shape[source.node].1);
        debug_assert!(target.port < self.shape[target.node].0);

        self.edges[source.node][source.port].push(target);
    }

    /// Compiles the current nodes and edges into immutable path summaries.
    ///
    /// This method has the opportunity to perform some error checking that the path summaries
    /// are valid, including references to undefined nodes and ports, as well as self-loops with
    /// default summaries (a serious liveness issue).
    ///
    /// The optional logger information is baked into the resulting tracker.
    // [port, D2 → G1, T24] Verified (it was trusted at D2): the zero-cycle check decides
    // `no_zero_path` (T23), a graph that fails it is refused where the original printed and went
    // on, and the tracker records the check in its ghost `acyclic` flag (`acyclic_flag_ok` in
    // `wf`). [D3] It passes `allocate_from`'s contract on (G11), including the tables (`tables_of`).
    pub fn build(self, logger: Option<logging::TrackerLogger<T>>) -> (r: (Tracker<T>, Connectivity<T::Summary>))
        requires self.wf(), self.shape@.len() > 0, check_pre(self),
        ensures r.0.wf(),
            r.0.refines(), r.0.spec_exact(), r.0.spec_guarded(),
            tables_of(r.0, self),
            pconfig_of(r.0) == init_pconfig(dataflow_of(r.0)),
            r.0.spec_pushed().len() == 0,
            r.0.spec_acyclic(),
            // [D7] the scope's table is complete (under the laws, single-source edges, blank node 0
            // and the summaries' exactness)
            tables_ok_parts::<T>(laws_hold::<T>() && single_source(self) && node0_blank(self) && r.0.spec_tables_exact(),
                r.0.shape(), r.0.spec_nodes(), r.0.spec_edges(), r.0.spec_tsums(), r.0.spec_ssums(), r.1@),
    {

        if !self.is_acyclic() {
            // [G1] refused, where the original printed "Cycle detected without timestamp increment"
            refuse_zero_cycle(&self);
        }

        let ghost b = self;
        let (mut tracker, summary) = Tracker::allocate_from(self, logger);
        let ghost t0 = tracker;
        tracker.acyclic = Ghost(true);
        proof {
            // the ghost flag is the only change: the view, the tables and the trace are the same
            Tracker::<T>::lemma_batches_only(t0, tracker);
            assert(crate::ports::timely::refine::structural(t0));
            Tracker::<T>::lemma_structural_frame(t0, tracker);
            assert(tracker.spec_pushed() == t0.spec_pushed());
            assert(tables_of(tracker, b));
            lemma_builder_dataflow(tracker, b);
            assert(dataflow_of(tracker) == builder_dataflow(b));
            assert(acyclic_flag_ok::<T>(true, tracker.shape(), tracker.nodes, tracker.edges)) by {
                reveal(acyclic_flag_ok);
                assert(dataflow_of_parts::<T>(tracker.shape(), tracker.nodes, tracker.edges) == dataflow_of(tracker));
            }
        }
        (tracker, summary)
    }

    /// Tests whether the graph includes a cycle of default path summaries.
    ///
    /// Graphs containing cycles of default path summaries will most likely
    /// not work well with progress tracking, as a timestamp can result in
    /// itself. Such computations can still *run*, but one should not block
    /// on frontier information before yielding results, as you many never
    /// unblock.
    ///
    /// # Examples
    ///
    /// ```rust
    /// use timely::progress::frontier::Antichain;
    /// use timely::progress::{Source, Target};
    /// use timely::progress::reachability::Builder;
    ///
    /// // allocate a new empty topology builder.
    /// let mut builder = Builder::<usize>::new();
    ///
    /// // Each node with one input connected to one output.
    /// builder.add_node(0, 1, 1, vec![[(0, Antichain::from_elem(0))].into_iter().collect()]);
    /// builder.add_node(1, 1, 1, vec![[(0, Antichain::from_elem(0))].into_iter().collect()]);
    /// builder.add_node(2, 1, 1, vec![[(0, Antichain::from_elem(0))].into_iter().collect()]);
    ///
    /// // Connect nodes in sequence, looping around to the first from the last.
    /// builder.add_edge(Source::new(0, 0), Target::new(1, 0));
    /// builder.add_edge(Source::new(1, 0), Target::new(2, 0));
    ///
    /// assert!(builder.is_acyclic());
    ///
    /// builder.add_edge(Source::new(2, 0), Target::new(0, 0));
    ///
    /// assert!(!builder.is_acyclic());
    /// ```
    ///
    /// This test exists because it is possible to describe dataflow graphs that
    /// do not contain non-incrementing cycles, but without feedback nodes that
    /// strictly increment timestamps. For example,
    ///
    /// ```rust
    /// use timely::progress::frontier::Antichain;
    /// use timely::progress::{Source, Target};
    /// use timely::progress::reachability::Builder;
    ///
    /// // allocate a new empty topology builder.
    /// let mut builder = Builder::<usize>::new();
    ///
    /// // Two inputs and outputs, only one of which advances.
    /// builder.add_node(0, 2, 2, vec![
    ///     [(0,Antichain::from_elem(0)),(1,Antichain::new())].into_iter().collect(),
    ///     [(0,Antichain::new()),(1,Antichain::from_elem(1))].into_iter().collect(),
    /// ]);
    ///
    /// // Connect each output to the opposite input.
    /// builder.add_edge(Source::new(0, 0), Target::new(0, 1));
    /// builder.add_edge(Source::new(0, 1), Target::new(0, 0));
    ///
    /// assert!(builder.is_acyclic());
    /// ```
    // [port, G1, T23] Inside `verus!` with a contract (it was a trusted diagnostic at D2): `true`
    // means no cycle of zero summaries in the builder's graph (`no_zero_path`, `acyclic.rs`). The
    // proof is Kahn's: the in-degrees count the zero-summary slots from the locations not yet
    // popped, exactly; a location is popped once its count is zero, so the pop order increases
    // along every slot; with nothing remaining every location was popped. Changes: iterator
    // chains → index loops (T3); the `index_of` closure → the method `index_of`; `vec![0; n]` →
    // pushes; `Location::from` → `new_target`; `summary == &Default::default()` → the shim
    // `is_zero` (G10); `iter().filter(..).count()` → a loop; `while let Some(..) = pop()` →
    // `while len > 0` with `pop().unwrap()`; the two `+= 1` → `checked_add`, and an in-degree that
    // would overflow a `usize` answers `false` (the original panics in debug builds, wraps in
    // release). Same counts in the same order, same answer.
    #[verifier::exec_allows_no_decreases_clause]
    pub fn is_acyclic(&self) -> (r: bool)
        requires check_pre(*self),
        ensures laws_hold::<T>() && r ==> no_zero_path(builder_dataflow(*self)),
    {
        let ghost b = *self;
        let ghost shape = builder_shape(b);
        let ghost nl = num_locations(shape);

        // Dense per-location in-degree counts, with each node's targets and
        // then sources laid out contiguously at a per-node offset.
        let mut offsets: Vec<usize> = Vec::with_capacity(self.shape.len());
        let mut locations: usize = 0;
        let ns = self.shape.len();
        for n in 0..ns
            invariant
                check_pre(b), b == *self, shape == builder_shape(b), ns == b.shape@.len(),
                offsets@.len() == n, locations as int == node_offset(shape, n as int),
                forall|m: int| 0 <= m < n ==> (#[trigger] offsets@[m]) as int == node_offset(shape, m),
        {
            offsets.push(locations);
            proof {
                lemma_node_offset_mono(shape, n as int + 1, shape.len() as int);
                assert(node_offset(shape, n as int + 1) == node_offset(shape, n as int) + shape[n as int].0 + shape[n as int].1);
                assert(shape[n as int] == (b.shape@[n as int].0 as int, b.shape@[n as int].1 as int));
            }
            locations = locations + self.shape[n].0 + self.shape[n].1;
        }
        proof {
            assert(locations as int == nl);
            assert(offsets_ok(shape, offsets@));
        }
        // [port, T3] `vec![0usize; locations]`
        let mut in_degree: Vec<usize> = Vec::new();
        for k in 0..locations
            invariant in_degree@.len() == k, forall|j: int| 0 <= j < k ==> #[trigger] in_degree@[j] == 0,
        {
            in_degree.push(0);
        }
        let ghost mut sel: Set<int> = Set::empty();
        proof {
            lemma_sel_start(shape);
            assert forall|j: int| 0 <= j < nl implies (#[trigger] in_degree@[j]) as int == sum_sel(b, sel, j, nl) by { lemma_sum_sel_empty(b, j, nl); }
            assert(degrees_ok(b, sel, in_degree@));
        }

        // Load edges as default summaries.
        let ne = self.edges.len();
        for node in 0..ne
            invariant
                check_pre(b), b == *self, shape == builder_shape(b), nl == num_locations(shape), ne == b.edges@.len(),
                offsets_ok(shape, offsets@),
                degrees_ok(b, sel, in_degree@),
                sel_is(shape, sel, 1, node as int, 0),
        {
            let outs = self.edges[node].len();
            for output in 0..outs
                invariant
                    check_pre(b), b == *self, shape == builder_shape(b), nl == num_locations(shape), ne == b.edges@.len(), node < ne,
                    outs == b.edges@[node as int]@.len(),
                    offsets_ok(shape, offsets@),
                    degrees_ok(b, sel, in_degree@),
                    sel_is(shape, sel, 1, node as int, output as int),
            {
                let ghost src = Location { node, port: Port::Source(output) };
                let ghost i = loc_index(shape, src);
                let ghost sl = slots_from(b, i);
                proof {
                    assert(shape[node as int].1 == b.edges@[node as int]@.len());
                    lemma_sel_insert(shape, sel, 1, node as int, output as int);
                    lemma_loc_index_inverse(shape, src);
                    assert(sl == b.edges@[node as int]@[output as int]@.map_values(|t: Target| loc_index(shape, Location { node: t.node, port: Port::Target(t.port) })));
                    assert(sl.take(0) =~= Seq::<int>::empty());
                    assert forall|j: int| 0 <= j < nl implies (#[trigger] in_degree@[j]) as int == sum_sel(b, sel, j, nl) + cnt(sl.take(0), j) by { lemma_cnt_empty(j); }
                }
                let ts = self.edges[node][output].len();
                for k in 0..ts
                    invariant
                        check_pre(b), b == *self, shape == builder_shape(b), nl == num_locations(shape), ne == b.edges@.len(), node < ne,
                        outs == b.edges@[node as int]@.len(), output < outs, ts == b.edges@[node as int]@[output as int]@.len(),
                        offsets_ok(shape, offsets@),
                        in_degree@.len() == nl, 0 <= i < nl, !sel.contains(i),
                        src == (Location { node, port: Port::Source(output) }), i == loc_index(shape, src), sl == slots_from(b, i), sl.len() == ts,
                        sl == b.edges@[node as int]@[output as int]@.map_values(|t: Target| loc_index(shape, Location { node: t.node, port: Port::Target(t.port) })),
                        forall|j: int| 0 <= j < nl ==> (#[trigger] in_degree@[j]) as int == sum_sel(b, sel, j, nl) + cnt(sl.take(k as int), j),
                        sel_is(shape, sel, 1, node as int, output as int),
                {
                    let target = self.edges[node][output][k];
                    let tl = Location::new_target(target.node, target.port);
                    proof {
                        assert(Tracker::<T>::target_ok(shape, b.edges@[node as int]@[output as int]@[k as int]));
                        assert(Tracker::<T>::loc_ok(shape, tl));
                    }
                    let index = self.index_of(&offsets, tl);
                    let ghost t = loc_index(shape, tl);
                    proof {
                        lemma_loc_index_inverse(shape, tl);
                        assert(sl[k as int] == t);
                        assert(sl.take(k as int + 1) =~= sl.take(k as int).push(t));
                    }
                    match in_degree[index].checked_add(1) {
                        Some(v) => {
                            let ghost before = in_degree@;
                            in_degree[index] = v;
                            proof { lemma_load(b, sel, before, sl.take(k as int), t); }
                        }
                        None => { return false; }
                    }
                }
                proof {
                    assert(sl.take(ts as int) =~= sl);
                    lemma_degrees_loaded(b, sel, in_degree@, i);
                    sel = sel.insert(i);
                }
            }
            proof { lemma_sel_next_node(shape, sel, 1, node as int); }
        }
        proof { lemma_sel_phase(shape, sel); }

        // Load default intra-node summaries.
        let nn = self.nodes.len();
        for index in 0..nn
            invariant
                check_pre(b), b == *self, shape == builder_shape(b), nl == num_locations(shape), nn == b.nodes@.len(),
                offsets_ok(shape, offsets@),
                degrees_ok(b, sel, in_degree@),
                sel_is(shape, sel, 2, index as int, 0),
        {
            let inputs = self.nodes[index].len();
            for input in 0..inputs
                invariant
                    check_pre(b), b == *self, shape == builder_shape(b), nl == num_locations(shape), nn == b.nodes@.len(), index < nn,
                    inputs == b.nodes@[index as int]@.len(),
                    offsets_ok(shape, offsets@),
                    degrees_ok(b, sel, in_degree@),
                    sel_is(shape, sel, 2, index as int, input as int),
            {
                let ghost tgt = Location { node: index, port: Port::Target(input) };
                let ghost i = loc_index(shape, tgt);
                let ghost es = b.nodes@[index as int]@[input as int].spec_entries();
                let ghost sl = slots_from(b, i);
                proof {
                    assert(shape[index as int].0 == b.nodes@[index as int]@.len());
                    lemma_sel_insert(shape, sel, 2, index as int, input as int);
                    lemma_loc_index_inverse(shape, tgt);
                    assert(sl == entries_slots::<T::Summary, T>(shape, index as int, es, es.len() as int));
                    assert(target_processed::<T::Summary, T>(shape, index as int, es, 0, 0) =~= Seq::<int>::empty());
                    assert forall|j: int| 0 <= j < nl implies (#[trigger] in_degree@[j]) as int == sum_sel(b, sel, j, nl) + cnt(target_processed::<T::Summary, T>(shape, index as int, es, 0, 0), j) by { lemma_cnt_empty(j); }
                }
                let entries = self.nodes[index][input].entries();
                let ne2 = entries.len();
                for j2 in 0..ne2
                    invariant
                        check_pre(b), b == *self, shape == builder_shape(b), nl == num_locations(shape), nn == b.nodes@.len(), index < nn,
                        inputs == b.nodes@[index as int]@.len(), input < inputs,
                        entries@ == es, ne2 == es.len(), es == b.nodes@[index as int]@[input as int].spec_entries(),
                        offsets_ok(shape, offsets@),
                        in_degree@.len() == nl, 0 <= i < nl, !sel.contains(i),
                        tgt == (Location { node: index, port: Port::Target(input) }), i == loc_index(shape, tgt), sl == slots_from(b, i),
                        sl == entries_slots::<T::Summary, T>(shape, index as int, es, es.len() as int),
                        forall|j: int| 0 <= j < nl ==> (#[trigger] in_degree@[j]) as int == sum_sel(b, sel, j, nl) + cnt(target_processed::<T::Summary, T>(shape, index as int, es, j2 as int, 0), j),
                        sel_is(shape, sel, 2, index as int, input as int),
                {
                    let output = entries[j2].0;
                    let source = Location::new_source(index, output);
                    proof {
                        assert(es[j2 as int].0 < shape[index as int].1);
                        assert(Tracker::<T>::loc_ok(shape, source));
                    }
                    let sidx = self.index_of(&offsets, source);
                    let ghost t = loc_index(shape, source);
                    proof { lemma_loc_index_inverse(shape, source); }
                    let elems = entries[j2].1.elements();
                    let nm = elems.len();
                    for m in 0..nm
                        invariant
                            check_pre(b), b == *self, shape == builder_shape(b), nl == num_locations(shape), nn == b.nodes@.len(), index < nn,
                            inputs == b.nodes@[index as int]@.len(), input < inputs,
                            entries@ == es, ne2 == es.len(), j2 < ne2, es == b.nodes@[index as int]@[input as int].spec_entries(),
                            elems@ == es[j2 as int].1@, nm == elems@.len(), output == es[j2 as int].0,
                            source == (Location { node: index, port: Port::Source(output) }), t == loc_index(shape, source), sidx == t,
                            offsets_ok(shape, offsets@),
                            in_degree@.len() == nl, 0 <= i < nl, !sel.contains(i), 0 <= t < nl,
                            tgt == (Location { node: index, port: Port::Target(input) }), i == loc_index(shape, tgt), sl == slots_from(b, i),
                            sl == entries_slots::<T::Summary, T>(shape, index as int, es, es.len() as int),
                            forall|j: int| 0 <= j < nl ==> (#[trigger] in_degree@[j]) as int == sum_sel(b, sel, j, nl) + cnt(target_processed::<T::Summary, T>(shape, index as int, es, j2 as int, m as int), j),
                            sel_is(shape, sel, 2, index as int, input as int),
                    {
                        if crate::ports::timely::shims::ghost::is_zero::<T, T::Summary>(&elems[m]) {
                            proof {
                                lemma_elem_slots_step::<T::Summary, T>(shape, index as int, output, elems@, m as int, t);
                                assert(target_processed::<T::Summary, T>(shape, index as int, es, j2 as int, m as int + 1)
                                    =~= target_processed::<T::Summary, T>(shape, index as int, es, j2 as int, m as int).push(t));
                            }
                            match in_degree[sidx].checked_add(1) {
                                Some(v) => {
                                    let ghost before = in_degree@;
                                    in_degree[sidx] = v;
                                    proof { lemma_load(b, sel, before, target_processed::<T::Summary, T>(shape, index as int, es, j2 as int, m as int), t); }
                                }
                                None => { return false; }
                            }
                        } else {
                            proof {
                                assert(target_processed::<T::Summary, T>(shape, index as int, es, j2 as int, m as int + 1)
                                    =~= target_processed::<T::Summary, T>(shape, index as int, es, j2 as int, m as int));
                            }
                        }
                    }
                    proof {
                        assert(target_processed::<T::Summary, T>(shape, index as int, es, j2 as int, nm as int)
                            =~= target_processed::<T::Summary, T>(shape, index as int, es, j2 as int + 1, 0));
                    }
                }
                proof {
                    assert(target_processed::<T::Summary, T>(shape, index as int, es, ne2 as int, 0) =~= sl);
                    lemma_degrees_loaded(b, sel, in_degree@, i);
                    sel = sel.insert(i);
                }
            }
            proof { lemma_sel_next_node(shape, sel, 2, index as int); }
        }
        proof { lemma_sel_full(shape, sel); }

        // A worklist of nodes that cannot be reached from the whole graph.
        // Initially this list contains locations with no incoming edges, but
        // as the algorithm develops we add to it any locations that can only
        // be reached by nodes that have been on this list.
        // [port, T3] `in_degree.iter().filter(|count| **count > 0).count()` as a loop
        let mut remaining: usize = 0;
        for j in 0..locations
            invariant in_degree@.len() == nl, locations as int == nl, remaining as int == pos_count(in_degree@.take(j as int)),
        {
            proof {
                lemma_pos_count_le_len(in_degree@.take(j as int));
                assert(in_degree@.take(j as int + 1) =~= in_degree@.take(j as int).push(in_degree@[j as int]));
                lemma_pos_count_push(in_degree@.take(j as int), in_degree@[j as int]);
            }
            if in_degree[j] > 0 { remaining = remaining + 1; }
        }
        proof { assert(in_degree@.take(nl) =~= in_degree@); }
        let mut worklist: Vec<Location> = Vec::with_capacity(locations);
        for node in 0..ns
            invariant
                check_pre(b), b == *self, shape == builder_shape(b), nl == num_locations(shape), ns == b.shape@.len(),
                offsets_ok(shape, offsets@), in_degree@.len() == nl,
                wl_ok(shape, in_degree@, Set::<int>::empty(), worklist@),
                wl_below(shape, worklist@, node_offset(shape, node as int)),
                zeros_covered(shape, in_degree@, Set::<int>::empty(), worklist@, node_offset(shape, node as int)),
        {
            let (targets, sources) = self.shape[node];
            proof {
                assert(shape[node as int] == (targets as int, sources as int));
                lemma_node_offset_mono(shape, node as int + 1, shape.len() as int);
                assert(node_offset(shape, node as int + 1) == node_offset(shape, node as int) + targets + sources);
            }
            for port in 0..targets
                invariant
                    check_pre(b), b == *self, shape == builder_shape(b), nl == num_locations(shape), ns == b.shape@.len(), node < ns,
                    shape[node as int] == (targets as int, sources as int),
                    offsets_ok(shape, offsets@), in_degree@.len() == nl,
                    wl_ok(shape, in_degree@, Set::<int>::empty(), worklist@),
                    wl_below(shape, worklist@, node_offset(shape, node as int) + port),
                    zeros_covered(shape, in_degree@, Set::<int>::empty(), worklist@, node_offset(shape, node as int) + port),
            {
                let location = Location::new_target(node, port);
                proof { assert(Tracker::<T>::loc_ok(shape, location)); lemma_loc_index_inverse(shape, location); }
                let idx = self.index_of(&offsets, location);
                proof { lemma_fill(shape, in_degree@, worklist@, location, idx as int); }
                if in_degree[idx] == 0 { worklist.push(location); }
            }
            for port in 0..sources
                invariant
                    check_pre(b), b == *self, shape == builder_shape(b), nl == num_locations(shape), ns == b.shape@.len(), node < ns,
                    shape[node as int] == (targets as int, sources as int),
                    offsets_ok(shape, offsets@), in_degree@.len() == nl,
                    wl_ok(shape, in_degree@, Set::<int>::empty(), worklist@),
                    wl_below(shape, worklist@, node_offset(shape, node as int) + targets + port),
                    zeros_covered(shape, in_degree@, Set::<int>::empty(), worklist@, node_offset(shape, node as int) + targets + port),
            {
                let location = Location::new_source(node, port);
                proof { assert(Tracker::<T>::loc_ok(shape, location)); lemma_loc_index_inverse(shape, location); }
                let idx = self.index_of(&offsets, location);
                proof { lemma_fill(shape, in_degree@, worklist@, location, idx as int); }
                if in_degree[idx] == 0 { worklist.push(location); }
            }
        }
        let ghost mut done: Set<int> = Set::empty();
        let ghost mut order: Map<int, int> = Map::empty();
        let ghost mut next: int = 0;
        proof {
            assert(node_offset(shape, ns as int) == nl);
            assert(sel_complement(sel, done, nl));
            assert(done_ok(in_degree@, done, order, next, nl));
            assert(slots_ordered_done(b, done, order));
        }

        // Repeatedly remove nodes and update adjacent in-edges.
        // [port, T3] `while let Some(Location { node, port }) = worklist.pop()` as `while len > 0`
        while worklist.len() > 0
            invariant
                check_pre(b), b == *self, shape == builder_shape(b), nl == num_locations(shape),
                offsets_ok(shape, offsets@), in_degree@.len() == nl,
                degrees_ok(b, sel, in_degree@), sel_complement(sel, done, nl),
                wl_ok(shape, in_degree@, done, worklist@), zeros_covered(shape, in_degree@, done, worklist@, nl),
                done_ok(in_degree@, done, order, next, nl), slots_ordered_done(b, done, order),
                remaining as int == pos_count(in_degree@),
        {
            let ghost wl_before = worklist@;
            let location = worklist.pop().unwrap();
            let node = location.node;
            let ghost i = loc_index(shape, location);
            let ghost sl = slots_from(b, i);
            proof {
                assert(wl_before.last() == location);
                assert(worklist@ =~= wl_before.drop_last());
                lemma_pop(b, sel, in_degree@, done, order, next, wl_before, location);
                done = done.insert(i);
                order = order.insert(i, next);
                next = next + 1;
                lemma_degrees_minus_start(b, sel, in_degree@);
                lemma_loc_index_inverse(shape, location);
            }
            match location.port {
                Port::Source(port) => {
                    proof {
                        assert(sl == b.edges@[node as int]@[port as int]@.map_values(|t: Target| loc_index(shape, Location { node: t.node, port: Port::Target(t.port) })));
                        assert(sl.take(0) =~= Seq::<int>::empty());
                    }
                    let ts = self.edges[node][port].len();
                    for k in 0..ts
                        invariant
                            check_pre(b), b == *self, shape == builder_shape(b), nl == num_locations(shape),
                            offsets_ok(shape, offsets@), in_degree@.len() == nl,
                            node < b.edges@.len(), port < b.edges@[node as int]@.len(), ts == b.edges@[node as int]@[port as int]@.len(),
                            0 <= i < nl, sel.contains(i), sl == slots_from(b, i), sl.len() == ts,
                            sl == b.edges@[node as int]@[port as int]@.map_values(|t: Target| loc_index(shape, Location { node: t.node, port: Port::Target(t.port) })),
                            degrees_minus(b, sel, in_degree@, sl.take(k as int)),
                            wl_ok(shape, in_degree@, done, worklist@), zeros_covered(shape, in_degree@, done, worklist@, nl),
                            done_ok(in_degree@, done, order, next, nl), slots_ordered_done(b, done, order),
                            remaining as int == pos_count(in_degree@),
                    {
                        let target = self.edges[node][port][k];
                        let tl = Location::new_target(target.node, target.port);
                        proof {
                            assert(Tracker::<T>::target_ok(shape, b.edges@[node as int]@[port as int]@[k as int]));
                            assert(Tracker::<T>::loc_ok(shape, tl));
                        }
                        let index = self.index_of(&offsets, tl);
                        let ghost t = loc_index(shape, tl);
                        let ghost before = in_degree@;
                        proof {
                            lemma_loc_index_inverse(shape, tl);
                            assert(sl[k as int] == t);
                            assert(sl.take(k as int + 1) =~= sl.take(k as int).push(t));
                            lemma_cnt_take_le(sl, k as int + 1, t);
                            lemma_charge(b, sel, before, i, sl.take(k as int), t);
                            lemma_charge_wl(shape, before, done, order, next, nl, worklist@, tl);
                            lemma_pos_count_update(before, t, (before[t] - 1) as usize);
                            lemma_pos_count_nonneg(before.update(t, (before[t] - 1) as usize));
                        }
                        let v = in_degree[index] - 1;
                        in_degree[index] = v;
                        if v == 0 {
                            remaining = remaining - 1;
                            worklist.push(tl);
                        }
                    }
                    proof {
                        assert(sl.take(ts as int) =~= sl);
                        lemma_degrees_minus_end(b, sel, in_degree@, i);
                        sel = sel.remove(i);
                    }
                },
                Port::Target(port) => {
                    let ghost es = b.nodes@[node as int]@[port as int].spec_entries();
                    proof {
                        assert(sl == entries_slots::<T::Summary, T>(shape, node as int, es, es.len() as int));
                        assert(target_processed::<T::Summary, T>(shape, node as int, es, 0, 0) =~= Seq::<int>::empty());
                    }
                    let entries = self.nodes[node][port].entries();
                    let ne2 = entries.len();
                    for j2 in 0..ne2
                        invariant
                            check_pre(b), b == *self, shape == builder_shape(b), nl == num_locations(shape),
                            offsets_ok(shape, offsets@), in_degree@.len() == nl,
                            node < b.nodes@.len(), port < b.nodes@[node as int]@.len(),
                            entries@ == es, ne2 == es.len(), es == b.nodes@[node as int]@[port as int].spec_entries(),
                            0 <= i < nl, sel.contains(i), sl == slots_from(b, i),
                            sl == entries_slots::<T::Summary, T>(shape, node as int, es, es.len() as int),
                            degrees_minus(b, sel, in_degree@, target_processed::<T::Summary, T>(shape, node as int, es, j2 as int, 0)),
                            wl_ok(shape, in_degree@, done, worklist@), zeros_covered(shape, in_degree@, done, worklist@, nl),
                            done_ok(in_degree@, done, order, next, nl), slots_ordered_done(b, done, order),
                            remaining as int == pos_count(in_degree@),
                    {
                        let output = entries[j2].0;
                        let source = Location::new_source(node, output);
                        proof {
                            assert(es[j2 as int].0 < shape[node as int].1);
                            assert(Tracker::<T>::loc_ok(shape, source));
                        }
                        let sidx = self.index_of(&offsets, source);
                        let ghost t = loc_index(shape, source);
                        proof { lemma_loc_index_inverse(shape, source); }
                        let elems = entries[j2].1.elements();
                        let nm = elems.len();
                        for m in 0..nm
                            invariant
                                check_pre(b), b == *self, shape == builder_shape(b), nl == num_locations(shape),
                                offsets_ok(shape, offsets@), in_degree@.len() == nl,
                                node < b.nodes@.len(), port < b.nodes@[node as int]@.len(),
                                entries@ == es, ne2 == es.len(), j2 < ne2, es == b.nodes@[node as int]@[port as int].spec_entries(),
                                elems@ == es[j2 as int].1@, nm == elems@.len(), output == es[j2 as int].0,
                                source == (Location { node, port: Port::Source(output) }), t == loc_index(shape, source), sidx == t, 0 <= t < nl,
                                0 <= i < nl, sel.contains(i), sl == slots_from(b, i),
                                sl == entries_slots::<T::Summary, T>(shape, node as int, es, es.len() as int),
                                degrees_minus(b, sel, in_degree@, target_processed::<T::Summary, T>(shape, node as int, es, j2 as int, m as int)),
                                wl_ok(shape, in_degree@, done, worklist@), zeros_covered(shape, in_degree@, done, worklist@, nl),
                                done_ok(in_degree@, done, order, next, nl), slots_ordered_done(b, done, order),
                                remaining as int == pos_count(in_degree@),
                        {
                            if crate::ports::timely::shims::ghost::is_zero::<T, T::Summary>(&elems[m]) {
                                let ghost before = in_degree@;
                                let ghost processed = target_processed::<T::Summary, T>(shape, node as int, es, j2 as int, m as int);
                                proof {
                                    lemma_elem_slots_step::<T::Summary, T>(shape, node as int, output, elems@, m as int, t);
                                    assert(target_processed::<T::Summary, T>(shape, node as int, es, j2 as int, m as int + 1) =~= processed.push(t));
                                    lemma_target_processed_le::<T::Summary, T>(shape, node as int, es, j2 as int, m as int + 1, t);
                                    lemma_charge(b, sel, before, i, processed, t);
                                    lemma_charge_wl(shape, before, done, order, next, nl, worklist@, source);
                                    lemma_pos_count_update(before, t, (before[t] - 1) as usize);
                                    lemma_pos_count_nonneg(before.update(t, (before[t] - 1) as usize));
                                }
                                let v = in_degree[sidx] - 1;
                                in_degree[sidx] = v;
                                if v == 0 {
                                    remaining = remaining - 1;
                                    worklist.push(source);
                                }
                            } else {
                                proof {
                                    assert(target_processed::<T::Summary, T>(shape, node as int, es, j2 as int, m as int + 1)
                                        =~= target_processed::<T::Summary, T>(shape, node as int, es, j2 as int, m as int));
                                }
                            }
                        }
                        proof {
                            assert(target_processed::<T::Summary, T>(shape, node as int, es, j2 as int, nm as int)
                                =~= target_processed::<T::Summary, T>(shape, node as int, es, j2 as int + 1, 0));
                        }
                    }
                    proof {
                        assert(target_processed::<T::Summary, T>(shape, node as int, es, ne2 as int, 0) =~= sl);
                        lemma_degrees_minus_end(b, sel, in_degree@, i);
                        sel = sel.remove(i);
                    }
                },
            }
        }

        // Acyclic graphs should drain every positive in-degree to zero.
        proof {
            if remaining == 0 && laws_hold::<T>() {
                lemma_all_done(b, in_degree@, done, order, worklist@);
                lemma_order_no_zero_path(b, order);
            }
        }
        remaining == 0
    }

    /// [port, G1, T23] `index_of`: a location's index from the per-node offsets (the closure of
    /// `is_acyclic`, as a method so that it carries its contract).
    fn index_of(&self, offsets: &Vec<usize>, location: Location) -> (r: usize)
        requires
            check_pre(*self), offsets_ok(builder_shape(*self), offsets@),
            Tracker::<T>::loc_ok(builder_shape(*self), location),
        ensures r as int == loc_index(builder_shape(*self), location),
    {
        let ghost shape = builder_shape(*self);
        proof {
            lemma_node_offset_mono(shape, 0, location.node as int);
            lemma_node_offset_mono(shape, location.node as int + 1, shape.len() as int);
            assert(node_offset(shape, location.node as int + 1) == node_offset(shape, location.node as int) + shape[location.node as int].0 + shape[location.node as int].1);
            assert(shape[location.node as int] == (self.shape@[location.node as int].0 as int, self.shape@[location.node as int].1 as int));
        }
        let (targets, _) = self.shape[location.node];
        match location.port {
            Port::Target(port) => offsets[location.node] + port,
            Port::Source(port) => offsets[location.node] + targets + port,
        }
    }
}

/// [G1] The gate's refusal: construction stops here, where the original printed its two lines
/// and went on. Trusted: it does not return.
#[verifier::external_body]
fn refuse_zero_cycle<T: Timestamp>(builder: &Builder<T>) -> !
    ensures false,
{
    println!("Cycle detected without timestamp increment");
    println!("{:?}", builder);
    std::process::abort()
}

impl<T: Timestamp> Default for Builder<T> {
    fn default() -> Self {
        Self::new()
    }
}

/// An interactive tracker of propagated reachability information.
///
/// A `Tracker` tracks, for a fixed graph topology, the implications of
/// pointstamp changes at various node input and output ports. These changes may
/// alter the potential pointstamps that could arrive at downstream input ports.
// [port, D2] `T` sits under the opaque logger type, which Verus treats as a non-positive position.
#[verifier::reject_recursive_types(T)]
pub struct Tracker<T:Timestamp> {

    /// Internal operator connectivity, columnar form of `Vec<Vec<PortConnectivity<T::Summary>>>`.
    /// Indexed by `(node, input_port)` to yield `(output_port, summary)` pairs.
    nodes: Vecs<Vecs<Vec<(usize, T::Summary)>>>,
    /// Edge connectivity, columnar form of `Vec<Vec<Vec<Target>>>`.
    /// Indexed by `(node, output_port)` to yield target slices.
    edges: Vecs<Vecs<Vec<Target>>>,

    /// Summaries from each target (operator input) to scope outputs.
    /// Indexed by `(node, target_port)` to yield `(scope_output, summary)` pairs.
    target_summaries: Vecs<Vecs<Vec<(usize, T::Summary)>>>,
    /// Summaries from each source (operator output) to scope outputs.
    /// Indexed by `(node, source_port)` to yield `(scope_output, summary)` pairs.
    source_summaries: Vecs<Vecs<Vec<(usize, T::Summary)>>>,

    /// Each source and target has a mutable antichain to ensure that we track their discrete frontiers,
    /// rather than their multiplicities. We separately track the frontiers resulting from propagated
    /// frontiers, to protect them from transient negativity in inbound target updates.
    per_operator: Vec<PerOperator<T>>,

    /// Source and target changes are buffered, which allows us to delay processing until propagation,
    /// and so consolidate updates, but to leap directly to those frontiers that may have changed.
    target_changes: ChangeBatch<(Target, T)>,
    source_changes: ChangeBatch<(Source, T)>,

    /// Worklist of updates to perform, ordered by increasing timestamp and target.
    worklist: BinaryHeap<Reverse<(T, Location, i64)>>,

    /// Buffer of consequent changes.
    pushed_changes: ChangeBatch<(Location, T)>,

    /// Compiled summaries from each internal location (not scope inputs) to each scope output.
    output_changes: Vec<ChangeBatch<T>>,

    /// A non-negative sum of post-filtration input changes.
    ///
    /// This sum should be zero exactly when the accumulated input changes are zero,
    /// indicating that the progress tracker is currently tracking nothing. It should
    /// always be exactly equal to the sum across all operators of the frontier sizes
    /// of the target and source `pointstamps` member.
    total_counts: i64,

    /// Optionally, a unique logging identifier and logging for tracking events.
    logger: Option<logging::TrackerLogger<T>>,

    // [D3] Ghost: the spec's behavior this tracker has followed (`refines`); whether it is still
    // exactly tracked (`exact`: every accumulation within `i64`, every `results_in` total, every
    // batch exact) and lawfully driven (`guarded`: every pointstamp change at a time its
    // implications cover, the operator contract G5).
    exact: Ghost<bool>,
    guarded: Ghost<bool>,
    // [G1] Ghost: whether the gated `build` checked the graph for zero cycles (`acyclic_ok`).
    acyclic: Ghost<bool>,
    // [D7] Ghost: whether `summarize_outputs` composed every summary (G3), the condition of its
    // completeness (read at construction only).
    tables_exact: Ghost<bool>,
}

/// Target and source information for each operator.
pub struct PerOperator<T: Timestamp> {
    /// Port information for each target.
    pub targets: Vec<PortInformation<T>>,
    /// Port information for each source.
    pub sources: Vec<PortInformation<T>>,
    /// Sum across outputs of capabilities.
    pub cap_counts: i64,
}

impl<T: Timestamp> PerOperator<T> {
    /// [D2] Every port's antichains are well-formed.
    pub open spec fn wf(&self) -> bool {
        &&& forall|i: int| 0 <= i < self.targets@.len() ==> (#[trigger] self.targets@[i]).wf()
        &&& forall|i: int| 0 <= i < self.sources@.len() ==> (#[trigger] self.sources@[i]).wf()
    }
}


impl<T: Timestamp> PerOperator<T> {
    /// A new PerOperator bundle from numbers of input and output ports.
    // [port, D2, T3] `vec![PortInformation::new(); n]` → `n` pushes of a fresh port (the same values;
    // vstd's `vec![x; n]` spec says only that the elements are clones).
    pub fn new(inputs: usize, outputs: usize) -> (r: Self)
        ensures r.wf(), r.targets@.len() == inputs, r.sources@.len() == outputs, r.cap_counts == 0,
    {
        let mut targets: Vec<PortInformation<T>> = Vec::with_capacity(inputs);
        for k in 0..inputs
            invariant targets@.len() == k, forall|i: int| 0 <= i < k ==> (#[trigger] targets@[i]).wf(),
        {
            let port = PortInformation::new();
            targets.push(port);
            assert(targets@[k as int] == port);
        }
        let mut sources: Vec<PortInformation<T>> = Vec::with_capacity(outputs);
        for k in 0..outputs
            invariant sources@.len() == k, forall|i: int| 0 <= i < k ==> (#[trigger] sources@[i]).wf(),
        {
            let port = PortInformation::new();
            sources.push(port);
            assert(sources@[k as int] == port);
        }
        PerOperator {
            targets,
            sources,
            cap_counts: 0,
        }
    }
}

/// Per-port progress-tracking information.
// [port, D2, T4] `Clone` is written by hand below (Verus does not specify a derived Clone).
pub struct PortInformation<T: Timestamp> {
    /// Current counts of active pointstamps.
    pub pointstamps: MutableAntichain<T>,
    /// Current implications of active pointstamps across the dataflow.
    pub implications: MutableAntichain<T>,
}

impl<T: Timestamp> PortInformation<T> {
    /// [D2] Both antichains are well-formed ([D3] with canonical compacted prefixes, and each
    /// frontier listing the frontier of its updates' multiset: `tracks`).
    pub open spec fn wf(&self) -> bool {
        &&& self.pointstamps.wf() && self.pointstamps.wf_ord() && self.pointstamps.tracks()
        &&& self.implications.wf() && self.implications.wf_ord() && self.implications.tracks()
        // [D3] no pending frontier changes (every `update_iter` drains them): what makes the
        // changes an `update_iter` returns exactly the frontier's delta
        &&& self.pointstamps.spec_changes().len() == 0
        &&& self.implications.spec_changes().len() == 0
    }
}

impl<T: Timestamp> Clone for PortInformation<T> {
    fn clone(&self) -> (r: Self)
        ensures self.wf() ==> r.pointstamps.wf() && r.implications.wf(),
    {
        PortInformation { pointstamps: self.pointstamps.clone(), implications: self.implications.clone() }
    }
}


impl<T: Timestamp> PortInformation<T> {
    /// Creates empty port information.
    pub fn new() -> (r: Self)
        ensures r.wf(),
    {
        let r = PortInformation {
            pointstamps: MutableAntichain::new(),
            implications: MutableAntichain::new(),
        };
        proof {
            r.pointstamps.lemma_fresh_wf_ord(); r.implications.lemma_fresh_wf_ord();
            r.pointstamps.lemma_fresh_tracks(); r.implications.lemma_fresh_tracks();
        }
        r
    }

    /// Returns `true` if updates at this pointstamp uniquely block progress.
    ///
    /// This method returns `true` if the currently maintained pointstamp
    /// counts are such that zeroing out outstanding updates at *this*
    /// pointstamp would change the frontiers at this operator. When the
    /// method returns `false` it means that, temporarily at least, there
    /// are outstanding pointstamp updates that are strictly less than
    /// this pointstamp.
    #[inline]
    pub fn is_global(&self, time: &T) -> bool
        requires self.wf(),
    {
        let dominated = self.implications.frontier().iter().any(|t| t.less_than(time));
        let redundant = self.implications.count_for(time) > 1;
        !dominated && !redundant
    }
}

impl<T: Timestamp> Default for PortInformation<T> {
    fn default() -> Self {
        Self::new()
    }
}

/// [port, D2, T14] The run of changes at one location, as `peeking_take_while(..).map(..)`
/// yielded it: `(time, diff)` for each entry of a slice of the compacted batch.
struct Run<'a, K, T> {
    items: &'a [((K, T), i64)],
    pos: usize,
}

/// [D3] What a run yields: the `(time, diff)` pairs of its entries from the position on.
pub open spec fn run_remaining<K, T>(items: Seq<((K, T), i64)>, pos: int) -> Seq<(T, i64)> {
    items.skip(pos).map(|i: int, e: ((K, T), i64)| (e.0.1, e.1))
}

// [D3] The run iterator obeys vstd's iterator laws (its `remaining` is `run_remaining`), so the
// `update_iter` of a run in `propagate_all` has its functional contract.
impl<'a, K, T: Clone> vstd::std_specs::iter::IteratorSpecImpl for Run<'a, K, T> {
    open spec fn obeys_prophetic_iter_laws(&self) -> bool { true }
    closed spec fn remaining(&self) -> Seq<Self::Item> {
        if self.pos <= self.items@.len() { run_remaining(self.items@, self.pos as int) } else { Seq::empty() }
    }
    closed spec fn produces(&self) -> Seq<bool> {
        let rem = if self.pos <= self.items@.len() { run_remaining(self.items@, self.pos as int) } else { Seq::<Self::Item>::empty() };
        Seq::new(rem.len(), |_i: int| true)
    }
    closed spec fn decrease(&self) -> Option<nat> { Some(run_len(self)) }
    closed spec fn peek(&self, index: int) -> Option<Self::Item> {
        if 0 <= index < run_len(self) { Some(run_remaining(self.items@, self.pos as int)[index]) } else { None }
    }
}

closed spec fn run_len<K, T>(r: &Run<K, T>) -> nat {
    if r.pos <= r.items@.len() { (r.items@.len() - r.pos) as nat } else { 0 }
}

impl<'a, K, T: Clone> Iterator for Run<'a, K, T> {
    type Item = (T, i64);
    #[inline]
    fn next(&mut self) -> (r: Option<(T, i64)>) {
        if self.pos < self.items.len() {
            let x = &self.items[self.pos];
            self.pos = self.pos + 1;
            // [port, D3, T16] `.clone()` as the shim `clone_of` (G10: the clone is the value)
            let r = Some((crate::ports::timely::shims::ghost::clone_of(&x.0.1), x.1));
            proof {
                assert(run_remaining(self.items@, old(self).pos as int) =~= run_remaining(self.items@, self.pos as int).insert(0, (x.0.1, x.1)));
                assert(run_remaining(self.items@, old(self).pos as int).drop_first() =~= run_remaining(self.items@, self.pos as int));
            }
            r
        } else {
            None
        }
    }
}

impl<T: Timestamp> Tracker<T> {
    /// [D2] The number of input and output ports of every operator.
    pub open spec fn shape_of(ops: Seq<PerOperator<T>>) -> Seq<(int, int)> {
        ops.map(|i: int, po: PerOperator<T>| (po.targets@.len() as int, po.sources@.len() as int))
    }
    pub open spec fn target_ok(shape: Seq<(int, int)>, t: Target) -> bool {
        t.node < shape.len() && t.port < shape[t.node as int].0
    }
    pub open spec fn source_ok(shape: Seq<(int, int)>, s: Source) -> bool {
        s.node < shape.len() && s.port < shape[s.node as int].1
    }
    pub open spec fn loc_ok(shape: Seq<(int, int)>, l: Location) -> bool {
        l.node < shape.len() && match l.port {
            Port::Target(p) => p < shape[l.node as int].0,
            Port::Source(p) => p < shape[l.node as int].1,
        }
    }

    /// [D2] What `propagate_all` keeps while one operator's port is borrowed, over the fields
    /// themselves (a borrowed `per_operator` forbids mentioning `self`): the nested lists agree
    /// with `shape`, every index they hold is in range, the batches are well-formed, and the
    /// worklist holds only locations in range.
    pub closed spec fn frame_parts(
        shape: Seq<(int, int)>,
        nodes: Vecs<Vecs<Vec<(usize, T::Summary)>>>,
        edges: Vecs<Vecs<Vec<Target>>>,
        target_summaries: Vecs<Vecs<Vec<(usize, T::Summary)>>>,
        source_summaries: Vecs<Vecs<Vec<(usize, T::Summary)>>>,
        output_changes: Vec<ChangeBatch<T>>,
        target_changes: ChangeBatch<(Target, T)>,
        source_changes: ChangeBatch<(Source, T)>,
        pushed_changes: ChangeBatch<(Location, T)>,
        worklist: BinaryHeap<Reverse<(T, Location, i64)>>,
    ) -> bool {
        &&& nodes.wf() && edges.wf() && target_summaries.wf() && source_summaries.wf()
        &&& nodes.spec_len() == shape.len()
        &&& edges.spec_len() == shape.len()
        &&& target_summaries.spec_len() == shape.len()
        &&& source_summaries.spec_len() == shape.len()
        &&& forall|n: int| 0 <= n < shape.len() ==> #[trigger] nodes.spec_ports(n) == shape[n].0
        &&& forall|n: int| 0 <= n < shape.len() ==> #[trigger] target_summaries.spec_ports(n) == shape[n].0
        &&& forall|n: int| 0 <= n < shape.len() ==> #[trigger] edges.spec_ports(n) == shape[n].1
        &&& forall|n: int| 0 <= n < shape.len() ==> #[trigger] source_summaries.spec_ports(n) == shape[n].1
        &&& forall|n: int, p: int, k: int| 0 <= n < shape.len() && 0 <= p < shape[n].0 && 0 <= k < nodes.spec_entries(n, p).len()
            ==> (#[trigger] nodes.spec_entries(n, p)[k]).0 < shape[n].1
        &&& forall|n: int, p: int, k: int| 0 <= n < shape.len() && 0 <= p < shape[n].0 && 0 <= k < target_summaries.spec_entries(n, p).len()
            ==> (#[trigger] target_summaries.spec_entries(n, p)[k]).0 < output_changes@.len()
        &&& forall|n: int, p: int, k: int| 0 <= n < shape.len() && 0 <= p < shape[n].1 && 0 <= k < source_summaries.spec_entries(n, p).len()
            ==> (#[trigger] source_summaries.spec_entries(n, p)[k]).0 < output_changes@.len()
        &&& forall|n: int, p: int, k: int| 0 <= n < shape.len() && 0 <= p < shape[n].1 && 0 <= k < edges.spec_entries(n, p).len()
            ==> Self::target_ok(shape, #[trigger] edges.spec_entries(n, p)[k])
        &&& forall|i: int| 0 <= i < output_changes@.len() ==> #[trigger] output_changes@[i].wf()
        &&& forall|i: int| 0 <= i < output_changes@.len() ==> #[trigger] output_changes@[i].wf_ord()
        &&& target_changes.wf() && target_changes.wf_ord() && source_changes.wf() && source_changes.wf_ord() && pushed_changes.wf() && pushed_changes.wf_ord()
        &&& forall|i: int| 0 <= i < pushed_changes@.len() ==> Self::loc_ok(shape, (#[trigger] pushed_changes@[i]).0.0)
        &&& forall|i: int| 0 <= i < worklist@.len() ==> Self::loc_ok(shape, (#[trigger] worklist@[i]).0.1)
    }

    pub closed spec fn frame_ok(&self, shape: Seq<(int, int)>) -> bool {
        Self::frame_parts(shape, self.nodes, self.edges, self.target_summaries, self.source_summaries,
            self.output_changes, self.target_changes, self.source_changes, self.pushed_changes, self.worklist)
    }

    /// [D4] Two trackers with the same per-operator state have the same implications (and shape).
    proof fn lemma_imp_same(a: Self, b: Self)
        requires a.per_operator == b.per_operator,
        ensures a.shape() == b.shape(), pconfig_of(a).imp == pconfig_of(b).imp,
    {
        assert forall|i: int| 0 <= i < num_locations(a.shape()) implies #[trigger] pconfig_of(a).imp[i] == pconfig_of(b).imp[i] by {
            let l = loc_of_index(a.shape(), i);
            assert(a.spec_port(l) == b.spec_port(l));
        }
        assert(pconfig_of(a).imp =~= pconfig_of(b).imp);
    }

    /// [D2] The tracker's shape, for contracts (the field is private).
    pub closed spec fn shape(&self) -> Seq<(int, int)> {
        Self::shape_of(self.per_operator@)
    }
    /// [D2] The number of operators, for contracts.
    pub closed spec fn spec_num_operators(&self) -> int {
        self.per_operator@.len() as int
    }
    /// [D2] Operator `index`'s state, for contracts.
    pub closed spec fn spec_operator(&self, index: int) -> PerOperator<T> {
        self.per_operator@[index]
    }
    /// [D2] The shape has one entry per operator.
    pub proof fn lemma_shape_len(&self)
        ensures self.shape().len() == self.spec_num_operators(),
    {
    }
    /// [D2] The number of scope outputs (`output_changes.len()`), for contracts.
    pub closed spec fn spec_outputs(&self) -> int {
        self.output_changes@.len() as int
    }
    /// [D2] The pushed changes, for contracts.
    pub closed spec fn spec_pushed(&self) -> Seq<((Location, T), i64)> {
        self.pushed_changes@
    }
    /// [D4] Whether the pushed changes' accumulation stayed exact.
    pub closed spec fn pushed_exact(&self) -> bool {
        self.pushed_changes.exact()
    }

    /// [D3] The state of a port (its pointstamps and implications), for the view.
    pub closed spec fn spec_port(&self, l: Location) -> PortInformation<T> {
        match l.port {
            Port::Target(p) => self.per_operator@[l.node as int].targets@[p as int],
            Port::Source(p) => self.per_operator@[l.node as int].sources@[p as int],
        }
    }

    /// [D3] The worklist's entries, for the view.
    pub closed spec fn spec_worklist(&self) -> Seq<Reverse<(T, Location, i64)>> {
        self.worklist@
    }

    /// [D7] The scope-output tables at a target / a source: `(output, summary)` pairs
    /// (`summarize_outputs`'s rows, flattened by `allocate_from`).
    pub closed spec fn spec_tsum_entries(&self, n: int, p: int) -> Seq<(usize, T::Summary)> {
        self.target_summaries.spec_entries(n, p)
    }
    pub closed spec fn spec_ssum_entries(&self, n: int, p: int) -> Seq<(usize, T::Summary)> {
        self.source_summaries.spec_entries(n, p)
    }
    /// [D7] An output's pending batch (`output_changes[o]`), and whether every output batch's
    /// accumulation stayed exact.
    pub closed spec fn spec_out_batch(&self, o: int) -> Seq<(T, i64)> {
        self.output_changes@[o]@
    }
    pub closed spec fn spec_out_exact(&self) -> bool {
        forall|o: int| 0 <= o < self.output_changes@.len() ==> (#[trigger] self.output_changes@[o]).exact()
    }
    pub closed spec fn spec_out_exact_at(&self, o: int) -> bool {
        self.output_changes@[o].exact()
    }
    /// [D7] The output batches and the tables themselves (for frames).
    pub closed spec fn spec_out_all(&self) -> Seq<crate::ports::timely::progress::ChangeBatch<T>> { self.output_changes@ }
    pub closed spec fn spec_tsums(&self) -> Vecs<Vecs<Vec<(usize, T::Summary)>>> { self.target_summaries }
    pub closed spec fn spec_ssums(&self) -> Vecs<Vecs<Vec<(usize, T::Summary)>>> { self.source_summaries }
    /// [D7] `spec_out_exact` is the conjunction of the per-output flags.
    pub proof fn lemma_out_exact_at(&self)
        ensures self.spec_out_exact() <==> forall|o: int| 0 <= o < self.spec_outputs() ==> #[trigger] self.spec_out_exact_at(o),
    {
        if forall|o: int| 0 <= o < self.spec_outputs() ==> #[trigger] self.spec_out_exact_at(o) {
            assert forall|o: int| 0 <= o < self.output_changes@.len() implies (#[trigger] self.output_changes@[o]).exact() by {
                assert(self.spec_out_exact_at(o));
            }
        }
    }

    /// [D3] An operator's internal connectivity from input `p`: `(output, summary)` pairs.
    pub open spec fn spec_node_entries(&self, n: int, p: int) -> Seq<(usize, T::Summary)> {
        self.spec_nodes().spec_entries(n, p)
    }

    /// [D3] The connectivity tables themselves (fixed at construction): what the spec's
    /// dataflow is built from, so that it is one value across the tracker's states.
    pub closed spec fn spec_nodes(&self) -> Vecs<Vecs<Vec<(usize, T::Summary)>>> {
        self.nodes
    }
    pub closed spec fn spec_edges(&self) -> Vecs<Vecs<Vec<Target>>> {
        self.edges
    }

    /// [D3] The per-operator state, for contracts.
    pub closed spec fn spec_per_operator(&self) -> Seq<PerOperator<T>> { self.per_operator@ }

    /// [D3] The pending pointstamp changes (the two batches), for the view, and their exactness.
    pub closed spec fn spec_target_changes(&self) -> Seq<((Target, T), i64)> { self.target_changes@ }
    pub closed spec fn spec_source_changes(&self) -> Seq<((Source, T), i64)> { self.source_changes@ }
    pub closed spec fn pending_exact(&self) -> bool { self.target_changes.exact() && self.source_changes.exact() }
    pub closed spec fn spec_target_exact(&self) -> bool { self.target_changes.exact() }
    pub closed spec fn spec_source_exact(&self) -> bool { self.source_changes.exact() }

    /// [D3] The ghost trace and flags, for contracts.
    /// [R4 2026-10-16] The configuration is reachable in the propagation model: some behavior ends at it.
    /// (The behavior was a stored ghost trace, a second history beside the worker's log; now a witness.)
    pub open spec fn reachable(&self) -> bool {
        exists|b: Seq<PConfig<T>>| #[trigger] propagate_behavior(dataflow_of(*self), b) && b.last() == pconfig_of(*self)
    }
    pub closed spec fn spec_exact(&self) -> bool { self.exact@ }
    pub closed spec fn spec_guarded(&self) -> bool { self.guarded@ }

    /// [D3] The refinement: the tracker's configuration (`pconfig_of`) is the last of a behavior
    /// of the spec's propagation model over its dataflow (`dataflow_of`), while it is exactly
    /// tracked and lawfully driven, for a lawful timestamp type; and it has the structure the
    /// view needs. Established by the trusted constructor, kept by every method.
    pub open spec fn refines(&self) -> bool {
        &&& structural(*self)
        &&& laws_hold::<T>() && self.spec_exact() && self.spec_guarded() ==> self.reachable()
    }

    /// [D3] What a method that touches neither the per-operator state nor the worklist (nor the
    /// ghost) leaves unchanged.
    pub open spec fn same_view(a: Self, b: Self) -> bool {
        &&& pconfig_of(a) == pconfig_of(b)
        &&& a.shape() == b.shape() && a.spec_nodes() == b.spec_nodes() && a.spec_edges() == b.spec_edges()
        &&& a.spec_exact() == b.spec_exact() && a.spec_guarded() == b.spec_guarded()
        // [D7] the output side: the pending output batches and the scope-output tables
        &&& a.spec_out_all() == b.spec_out_all() && a.spec_tsums() == b.spec_tsums() && a.spec_ssums() == b.spec_ssums()
    }

    /// [D7] The same view has the same output side, entry by entry.
    pub proof fn lemma_same_view_out(a: Self, b: Self)
        requires Self::same_view(a, b),
        ensures
            same_tables(a, b), b.spec_outputs() == a.spec_outputs(), b.spec_out_exact() == a.spec_out_exact(),
            forall|o: int| #[trigger] b.spec_out_batch(o) == a.spec_out_batch(o),
            forall|o: int| #[trigger] b.spec_out_exact_at(o) == a.spec_out_exact_at(o),
    {
    }

    pub proof fn lemma_same_view_refines(a: Self, b: Self)
        requires Self::same_view(a, b), a.refines(),
        ensures b.refines(),
    {
        Self::lemma_structural_frame(a, b);
        assert(dataflow_of(b) == dataflow_of(a));
    }

    /// [D3] The structure lives in the shape and the connectivity tables.
    proof fn lemma_structural_frame(a: Self, b: Self)
        requires structural(a), a.shape() == b.shape(), a.nodes == b.nodes, a.edges == b.edges,
        ensures structural(b),
    {
        let shape = a.shape();
        assert forall|n: int, p: int| 0 <= n < shape.len() && 0 <= p < shape[n].0 implies distinct_entries(#[trigger] b.spec_node_entries(n, p)) by {
            assert(b.spec_node_entries(n, p) == a.spec_node_entries(n, p));
        }
        assert forall|n: int, o: int| 0 <= n < shape.len() && 0 <= o < shape[n].1 implies distinct_targets(#[trigger] b.spec_edge_entries(n, o)) by {
            assert(b.spec_edge_entries(n, o) == a.spec_edge_entries(n, o));
        }
    }

    /// [D3] For a caller: two tracker states with the same view parts have the same view and
    /// the same refinement (what a method that returns a borrow into the tracker cannot state).
    pub proof fn lemma_view_frame(a: Self, b: Self)
        requires
            a.spec_per_operator() == b.spec_per_operator(), a.spec_worklist() == b.spec_worklist(),
            a.spec_nodes() == b.spec_nodes(), a.spec_edges() == b.spec_edges(),
            a.spec_exact() == b.spec_exact(), a.spec_guarded() == b.spec_guarded(),
            a.spec_out_all() == b.spec_out_all(), a.spec_tsums() == b.spec_tsums(), a.spec_ssums() == b.spec_ssums(),
        ensures Self::same_view(a, b), a.refines() ==> b.refines(),
    {
        Self::lemma_batches_only(a, b);
    }

    /// [D3] A method that touched only the batches (and the counters) keeps the refinement.
    proof fn lemma_batches_only(a: Self, b: Self)
        requires
            a.per_operator@ == b.per_operator@, a.worklist@ == b.worklist@,
            a.nodes == b.nodes, a.edges == b.edges,
            a.exact == b.exact, a.guarded == b.guarded,
            a.output_changes@ == b.output_changes@, a.target_summaries == b.target_summaries, a.source_summaries == b.source_summaries,
        ensures Self::same_view(a, b), a.refines() ==> b.refines(),
    {
        Self::lemma_pconfig_frame(a, b);
        if a.refines() { Self::lemma_same_view_refines(a, b); }
    }

    /// [D7] A method that touched only an output batch (`drain_output_at`) keeps the view and the
    /// refinement; the output side is the caller's to account.
    pub proof fn lemma_out_only(a: Self, b: Self)
        requires
            a.spec_per_operator() == b.spec_per_operator(), a.spec_worklist() == b.spec_worklist(),
            a.spec_nodes() == b.spec_nodes(), a.spec_edges() == b.spec_edges(),
            a.spec_exact() == b.spec_exact(), a.spec_guarded() == b.spec_guarded(),
        ensures pconfig_of(a) == pconfig_of(b), a.shape() == b.shape(), dataflow_of(a) == dataflow_of(b), a.refines() ==> b.refines(),
    {
        Self::lemma_pconfig_frame(a, b);
        assert(a.shape() == b.shape());
        assert(dataflow_of(a) == dataflow_of(b));
        if structural(a) { Self::lemma_structural_frame(a, b); }
    }

    /// [D3] The view depends on the per-operator state and the worklist's counts only.
    proof fn lemma_pconfig_frame(a: Self, b: Self)
        requires a.per_operator@ == b.per_operator@,
            forall|l: Location, t: T| #[trigger] wl_count(a.worklist@, l, t) == wl_count(b.worklist@, l, t),
        ensures pconfig_of(a) == pconfig_of(b),
    {
        let shape = a.shape();
        assert(b.shape() == shape);
        let nl = num_locations(shape);
        assert(pconfig_of(a).work.len() == pconfig_of(b).work.len());
        assert forall|i: int| 0 <= i < pconfig_of(a).pts.len() implies #[trigger] pconfig_of(a).pts[i] == pconfig_of(b).pts[i] by {
            let l = loc_of_index(shape, i);
            assert(a.spec_port(l) == b.spec_port(l));
        }
        assert forall|i: int| 0 <= i < pconfig_of(a).imp.len() implies #[trigger] pconfig_of(a).imp[i] == pconfig_of(b).imp[i] by {
            let l = loc_of_index(shape, i);
            assert(a.spec_port(l) == b.spec_port(l));
        }
        assert forall|i: int| 0 <= i < pconfig_of(a).work.len() implies #[trigger] pconfig_of(a).work[i] == pconfig_of(b).work[i] by {
            let l = loc_of_index(shape, i);
            lemma_worklist_at_ext(a.worklist@, b.worklist@, l);
            assert(work_at(a, l) == worklist_at(a.worklist@, l));
            assert(work_at(b, l) == worklist_at(b.worklist@, l));
            assert(pconfig_of(a).work[i] == work_at(a, l));
            assert(pconfig_of(b).work[i] == work_at(b, l));
        }
        assert(pconfig_of(a).pts =~= pconfig_of(b).pts);
        assert(pconfig_of(a).imp =~= pconfig_of(b).imp);
        assert(pconfig_of(a).work =~= pconfig_of(b).work);
    }

    /// [D3] After one port of `a` was replaced (the nested `vec_index_mut` updates of
    /// `b.per_operator[node].{targets|sources}[p]`): the shape is as before, every other port as
    /// before.
    proof fn lemma_one_port_changed(a: Self, b: Self, location: Location)
        requires
            Self::loc_ok(a.shape(), location),
            b.per_operator@.len() == a.per_operator@.len(),
            forall|n: int| 0 <= n < a.per_operator@.len() && n != location.node ==> #[trigger] b.per_operator@[n] == a.per_operator@[n],
            ({
                let n = location.node as int;
                let oa = a.per_operator@[n];
                let ob = b.per_operator@[n];
                &&& ob.targets@.len() == oa.targets@.len() && ob.sources@.len() == oa.sources@.len()
                &&& match location.port {
                    Port::Target(p) => {
                        &&& ob.sources@ == oa.sources@
                        &&& forall|q: int| 0 <= q < oa.targets@.len() && q != p ==> #[trigger] ob.targets@[q] == oa.targets@[q]
                    }
                    Port::Source(p) => {
                        &&& ob.targets@ == oa.targets@
                        &&& forall|q: int| 0 <= q < oa.sources@.len() && q != p ==> #[trigger] ob.sources@[q] == oa.sources@[q]
                    }
                }
            }),
        ensures
            Self::shape_of(b.per_operator@) == Self::shape_of(a.per_operator@),
            forall|l: Location| Self::loc_ok(a.shape(), l) && l != location ==> #[trigger] b.spec_port(l) == a.spec_port(l),
    {
        assert forall|n: int| 0 <= n < a.per_operator@.len() implies #[trigger] Self::shape_of(b.per_operator@)[n] == Self::shape_of(a.per_operator@)[n] by {}
        assert(Self::shape_of(b.per_operator@) =~= Self::shape_of(a.per_operator@));
    }

    /// [D3] The per-port views after one port's pointstamps changed.
    proof fn lemma_port_frame_pts(a: Self, b: Self, location: Location)
        requires
            Self::loc_ok(a.shape(), location),
            b.shape() == a.shape(),
            b.spec_port(location).implications == a.spec_port(location).implications,
            forall|l: Location| Self::loc_ok(a.shape(), l) && l != location ==> #[trigger] b.spec_port(l) == a.spec_port(l),
        ensures
            forall|l: Location| Self::loc_ok(a.shape(), l) ==> #[trigger] imp_at(b, l) == imp_at(a, l),
            forall|l: Location| Self::loc_ok(a.shape(), l) && l != location ==> #[trigger] glob_at(b, l) == glob_at(a, l),
    {
    }

    /// [D3] One run of pointstamp changes closed (passes 1 and 2): `t2` is `t0` after the run
    /// `run` entered the pointstamps at `location` and the drained changes `chs` were pushed
    /// there — a chain of `next_cm` steps of the spec (`lemma_cm_run`), while exact and guarded,
    /// for a lawful type.
    #[verifier::spinoff_prover]
    proof fn lemma_close_cm_run(t0: Self, t2: Self, location: Location, run: Seq<(T, i64)>, chs: Seq<(T, i64)>)
        requires
            t0.refines(),
            t2.nodes == t0.nodes, t2.edges == t0.edges,
            Self::shape_of(t2.per_operator@) == Self::shape_of(t0.per_operator@),
            Self::loc_ok(t0.shape(), location),
            // the one antichain changed: its implications as before, its pointstamps' updates extended by the run
            t2.spec_port(location).implications == t0.spec_port(location).implications,
            forall|l: Location| Self::loc_ok(t0.shape(), l) && l != location ==> #[trigger] t2.spec_port(l) == t0.spec_port(l),
            t2.exact@ && laws_hold::<T>() ==> {
                let pts = t2.spec_port(location).pointstamps;
                let pts0 = t0.spec_port(location).pointstamps;
                &&& pts.updates_exact() && pts.changes_exact()
                &&& zmset_of(pts.spec_updates()) == zmset_of(pts0.spec_updates() + run)
                &&& zmset_of(chs) == zmset_of(pts0.spec_changes()).add(frontier_changes(po_of::<T>(), zmset_of(pts.spec_updates()), zmset_of(pts0.spec_updates())))
                &&& pts0.spec_changes().len() == 0
            },
            // the worklist gained the changes at `location`
            forall|l2: Location, u: T| #[trigger] wl_count(t2.worklist@, l2, u)
                == wl_count(t0.worklist@, l2, u) + cm_contrib(location, chs, l2, u),
            // the operator contract for the run
            t2.guarded@ && laws_hold::<T>() ==> forall|i: int| 0 <= i < run.len()
                ==> cm_guard(dataflow_of(t0), pconfig_of(t0), loc_index(t0.shape(), location), (#[trigger] run[i]).0),
        ensures
            structural(t2), dataflow_of(t2) == dataflow_of(t0),
            laws_hold::<T>() && t2.exact@ ==> ({
                let b = cm_chain(dataflow_of(t0), pconfig_of(t0), loc_index(t0.shape(), location), run);
                &&& b.len() == run.len() + 1
                &&& b[0] == pconfig_of(t0)
                &&& b.last() == pconfig_of(t2)
                &&& t2.guarded@ ==> forall|i: int| 0 <= i < b.len() - 1 ==> next(dataflow_of(t0), #[trigger] b[i], b[i + 1])
            }),
    {
        assert(t2.shape() == t0.shape());
        Self::lemma_structural_frame(t0, t2);
        if laws_hold::<T>() && t2.exact@ {
            lemma_laws_antichain::<T>();
            let pts = t2.spec_port(location).pointstamps;
            let pts0 = t0.spec_port(location).pointstamps;
            Self::lemma_port_frame_pts(t0, t2, location);
            lemma_zmset_of_add(pts0.spec_updates(), run);
            assert(glob_at(t2, location) == glob_at(t0, location).add(zmset_of(run)));
            assert(pts0.spec_changes() =~= Seq::<(T, i64)>::empty());
            let fc = frontier_changes(po_of::<T>(), zmset_of(pts.spec_updates()), zmset_of(pts0.spec_updates()));
            lemma_sub_wf(crate::protocol::Timely::propagate::frontier_mset(po_of::<T>(), zmset_of(pts.spec_updates())), crate::protocol::Timely::propagate::frontier_mset(po_of::<T>(), zmset_of(pts0.spec_updates())));
            lemma_add_comm(ZMset::<T>::empty(), fc);
            lemma_add_empty(fc);
            assert(zmset_of(chs) == fc);
            lemma_cm_run::<T>(t0, t2, location, run, chs);
        }
    }

    /// [D3] The per-port views after one port's implications changed.
    proof fn lemma_port_frame(a: Self, b: Self, location: Location)
        requires
            Self::loc_ok(a.shape(), location),
            b.shape() == a.shape(),
            b.spec_port(location).pointstamps == a.spec_port(location).pointstamps,
            forall|l: Location| Self::loc_ok(a.shape(), l) && l != location ==> #[trigger] b.spec_port(l) == a.spec_port(l),
        ensures
            forall|l: Location| Self::loc_ok(a.shape(), l) ==> #[trigger] glob_at(b, l) == glob_at(a, l),
            forall|l: Location| Self::loc_ok(a.shape(), l) && l != location ==> #[trigger] imp_at(b, l) == imp_at(a, l),
    {
    }

    /// [D3] The targets of the edges from output `o` of operator `n`.
    pub open spec fn spec_edge_entries(&self, n: int, o: int) -> Seq<Target> {
        self.spec_edges().spec_entries(n, o)
    }

    /// [G1] Whether the gated `build` checked this tracker's graph.
    pub closed spec fn spec_acyclic(&self) -> bool { self.acyclic@ }
    pub closed spec fn spec_tables_exact(&self) -> bool { self.tables_exact@ }

    /// [G1] What the flag stands for.
    pub proof fn lemma_acyclic_flag(&self)
        requires self.wf(), self.spec_acyclic(), laws_hold::<T>(),
        ensures no_zero_path(dataflow_of(*self)),
    {
        reveal(acyclic_flag_ok);
        assert(dataflow_of(*self) == dataflow_of_parts::<T>(self.shape(), self.nodes, self.edges));
    }

    pub closed spec fn wf(&self) -> bool {
        let shape = Self::shape_of(self.per_operator@);
        &&& acyclic_flag_ok::<T>(self.acyclic@, shape, self.nodes, self.edges)
        &&& self.frame_ok(shape)
        &&& forall|n: int| 0 <= n < self.per_operator@.len() ==> (#[trigger] self.per_operator@[n]).wf()
        &&& forall|i: int| 0 <= i < self.target_changes@.len() ==> Self::target_ok(shape, (#[trigger] self.target_changes@[i]).0.0)
        &&& forall|i: int| 0 <= i < self.source_changes@.len() ==> Self::source_ok(shape, (#[trigger] self.source_changes@[i]).0.0)
    }
}


impl<T:Timestamp> Tracker<T> {

    /// Updates the count for a time at a location.
    #[inline]
    pub fn update(&mut self, location: Location, time: T, value: i64)
        requires old(self).wf(), Self::loc_ok(old(self).shape(), location),
        ensures self.wf(), self.shape() == old(self).shape(), self.spec_outputs() == old(self).spec_outputs(),
            Self::same_view(*old(self), *self), old(self).refines() ==> self.refines(),
            self.spec_pushed() == old(self).spec_pushed(), self.pushed_exact() == old(self).pushed_exact(),
            // [D3] the pending changes gain the entry (in the spec's coordinates; while exact)
            self.pending_exact() ==> old(self).pending_exact(),
            laws_hold::<T>() && self.pending_exact() ==> pending_view(*self)
                == pending_view(*old(self)).add(ZMset::<(int, T)>::single((loc_index(old(self).shape(), location), time), value as int)),
    {
        let ghost shape = self.shape();
        match location.port {
            Port::Target(port) => {
                self.update_target(Target::new(location.node, port), time, value);
                proof {
                    if laws_hold::<T>() && self.pending_exact() {
                        reveal(laws_hold);
                        lemma_key_laws_target();
                        lemma_key_laws_pair::<Target, T>();
                        let f = reloc_target::<T>(shape);
                        let k = (Target { node: location.node, port }, time);
                        assert(zmset_of(self.spec_target_changes()) == zmset_of(old(self).spec_target_changes()).add(ZMset::single(k, value as int)));
                        lemma_image_add_zmset(f, zmset_of(old(self).spec_target_changes()), ZMset::single(k, value as int));
                        lemma_image_single_zmset(f, k, value as int);
                        assert(f(k) == (loc_index(shape, location), time));
                        let a = image(f, zmset_of(old(self).spec_target_changes()));
                        let b = image(reloc_source::<T>(shape), zmset_of(old(self).spec_source_changes()));
                        let s = ZMset::<(int, T)>::single((loc_index(shape, location), time), value as int);
                        lemma_add_assoc(a, s, b);
                        lemma_add_comm(s, b);
                        lemma_add_assoc(a, b, s);
                    }
                }
            }
            Port::Source(port) => {
                self.update_source(Source::new(location.node, port), time, value);
                proof {
                    if laws_hold::<T>() && self.pending_exact() {
                        reveal(laws_hold);
                        lemma_key_laws_source();
                        lemma_key_laws_pair::<Source, T>();
                        let f = reloc_source::<T>(shape);
                        let k = (Source { node: location.node, port }, time);
                        assert(zmset_of(self.spec_source_changes()) == zmset_of(old(self).spec_source_changes()).add(ZMset::single(k, value as int)));
                        lemma_image_add_zmset(f, zmset_of(old(self).spec_source_changes()), ZMset::single(k, value as int));
                        lemma_image_single_zmset(f, k, value as int);
                        assert(f(k) == (loc_index(shape, location), time));
                        let a = image(reloc_target::<T>(shape), zmset_of(old(self).spec_target_changes()));
                        let b = image(f, zmset_of(old(self).spec_source_changes()));
                        let s = ZMset::<(int, T)>::single((loc_index(shape, location), time), value as int);
                        lemma_add_assoc(a, b, s);
                    }
                }
            }
        };
    }

    /// Updates the count for a time at a target (operator input, scope output).
    #[inline]
    pub fn update_target(&mut self, target: Target, time: T, value: i64)
        requires old(self).wf(), Self::target_ok(old(self).shape(), target),
        ensures self.wf(), self.shape() == old(self).shape(), self.spec_outputs() == old(self).spec_outputs(),
            Self::same_view(*old(self), *self), old(self).refines() ==> self.refines(),
            self.spec_pushed() == old(self).spec_pushed(), self.pushed_exact() == old(self).pushed_exact(),
            self.spec_source_changes() == old(self).spec_source_changes(),
            self.pending_exact() ==> old(self).pending_exact(),
            self.pending_exact() && key_laws::<(Target, T)>() ==> zmset_of(self.spec_target_changes())
                == zmset_of(old(self).spec_target_changes()).add(ZMset::single((target, time), value as int)),
    {
        self.target_changes.update((target, time), value);
        proof { Self::lemma_batches_only(*old(self), *self); }
    }
    /// Updates the count for a time at a source (operator output, scope input).
    #[inline]
    pub fn update_source(&mut self, source: Source, time: T, value: i64)
        requires old(self).wf(), Self::source_ok(old(self).shape(), source),
        ensures self.wf(), self.shape() == old(self).shape(), self.spec_outputs() == old(self).spec_outputs(),
            Self::same_view(*old(self), *self), old(self).refines() ==> self.refines(),
            self.spec_pushed() == old(self).spec_pushed(), self.pushed_exact() == old(self).pushed_exact(),
            self.spec_target_changes() == old(self).spec_target_changes(),
            self.pending_exact() ==> old(self).pending_exact(),
            self.pending_exact() && key_laws::<(Source, T)>() ==> zmset_of(self.spec_source_changes())
                == zmset_of(old(self).spec_source_changes()).add(ZMset::single((source, time), value as int)),
    {
        self.source_changes.update((source, time), value);
        proof { Self::lemma_batches_only(*old(self), *self); }
    }

    /// Indicates if any pointstamps have positive count.
    pub fn tracking_anything(&mut self) -> (r: bool)
        requires old(self).wf(),
        ensures self.wf(), self.shape() == old(self).shape(), self.spec_outputs() == old(self).spec_outputs(),
            Self::same_view(*old(self), *self), old(self).refines() ==> self.refines(),
            self.spec_pushed() == old(self).spec_pushed(), self.pushed_exact() == old(self).pushed_exact(),
            // [D3] `is_empty` may compact the batches: their multisets (the pending view) are kept
            self.pending_exact() == old(self).pending_exact(),
            laws_hold::<T>() && self.pending_exact() ==> pending_view(*self) == pending_view(*old(self)),
    {
        let r = !self.source_changes.is_empty() ||
        !self.target_changes.is_empty() ||
        self.total_counts > 0;
        proof {
            Self::lemma_batches_only(*old(self), *self);
            if laws_hold::<T>() && self.pending_exact() {
                reveal(laws_hold);
                lemma_key_laws_target();
                lemma_key_laws_pair::<Target, T>();
                lemma_key_laws_source();
                lemma_key_laws_pair::<Source, T>();
                assert(zmset_of(self.spec_target_changes()) == zmset_of(old(self).spec_target_changes()));
                assert(zmset_of(self.spec_source_changes()) == zmset_of(old(self).spec_source_changes()));
            }
        }
        r
    }

    /// Allocate a new `Tracker` using the shape from `summaries`.
    ///
    /// The result is a pair of tracker, and the summaries from each input port to each
    /// output port.
    ///
    /// If the optional logger is provided, it will be used to log various tracker events.
    // [port, D7, T28] The call to `summarize_outputs` is made here, in the verified part; the rest
    // of the constructor is `allocate_with`, which receives the table (the same value, the same
    // call order: the summaries were computed first in the original too).
    pub fn allocate_from(builder: Builder<T>, logger: Option<logging::TrackerLogger<T>>) -> (r: (Self, Connectivity<T::Summary>))
        requires builder.wf(), builder.shape@.len() > 0, builder_pre(builder),
        ensures r.0.wf(),
            r.0.refines(), r.0.spec_exact(), r.0.spec_guarded(),
            tables_of(r.0, builder),
            pconfig_of(r.0) == init_pconfig(dataflow_of(r.0)),
            r.0.spec_pushed().len() == 0,
            // [D7] the scope's table (the tracker's rows and the scope summary) is complete, under
            // the laws, the builder's single-source edges and blank node 0, and the summaries' exactness
            tables_ok_parts::<T>(laws_hold::<T>() && single_source(builder) && node0_blank(builder) && r.0.spec_tables_exact(),
                r.0.shape(), r.0.spec_nodes(), r.0.spec_edges(), r.0.spec_tsums(), r.0.spec_ssums(), r.1@),
    {
        let ghost b = builder;
        // Compile summaries from each location to each scope output.
        let (output_summaries, exact) = summarize_outputs::<T>(&builder);
        let ghost tbl = output_summaries@;
        let r = Self::allocate_with(builder, logger, output_summaries, exact);
        proof {
            reveal(tables_ok_parts);
            if laws_hold::<T>() && single_source(b) && node0_blank(b) && r.0.spec_tables_exact() {
                lemma_builder_dataflow(r.0, b);
                assert(dataflow_of_parts::<T>(r.0.shape(), r.0.spec_nodes(), r.0.spec_edges()) == builder_dataflow(b));
                lemma_tables_complete::<T>(b, tbl, r.0.shape(), r.0.spec_nodes(), r.0.spec_edges(), r.0.spec_tsums(), r.0.spec_ssums(), r.1@);
            }
        }
        r
    }

    // [port, D2] The constructor is trusted at D2: it builds the four nested lists and the
    // scope summaries by iterator chains (`build_nested_vecs`), and its postcondition is the
    // tracker's well-formedness. D3 states what it delivers. [D7, T28] It receives the table of
    // summaries to the outputs (computed by the caller) and distributes its rows.
    #[verifier::external_body]
    fn allocate_with(builder: Builder<T>, logger: Option<logging::TrackerLogger<T>>,
        output_summaries: Vec<(Location, PortConnectivity<T::Summary>)>, exact: Ghost<bool>) -> (r: (Self, Connectivity<T::Summary>))
        requires builder.wf(), builder.shape@.len() > 0,
            forall|i: int, j: int| 0 <= i < j < output_summaries@.len() ==> (#[trigger] output_summaries@[i]).0 != (#[trigger] output_summaries@[j]).0,
        ensures r.0.wf(),
            // [D7, G11] trusted: a child's port gets its row flattened into the output tables (as
            // `nodes` its connectivity), a scope input its row as the scope summary's; the
            // summaries' exactness is recorded
            rows_dist::<T>(r.0.shape(), r.0.spec_tsums(), r.0.spec_ssums(), r.1@, output_summaries@),
            r.0.spec_tables_exact() == exact@,
            // [D3, G11] trusted: the tracker is structural (duplicate-free tables, an indexable
            // shape), exact and guarded, and its trace is the spec's initial configuration
            r.0.refines(), r.0.spec_exact(), r.0.spec_guarded(),
            // [D3, G11] trusted: the tables are the builder's (`per_operator` from `shape`,
            // `nodes` the connectivities flattened by the `flat_map` below, `edges` copied)
            tables_of(r.0, builder),
            // [D4, G11] trusted: nothing is tracked yet (fresh antichains, an empty worklist)
            pconfig_of(r.0) == init_pconfig(dataflow_of(r.0)),
            r.0.spec_pushed().len() == 0,
    {

        // Allocate buffer space for each input and input port.
        let per_operator =
        builder
            .shape
            .iter()
            .map(|&(inputs, outputs)| PerOperator::new(inputs, outputs))
            .collect::<Vec<_>>();

        // Summary of scope inputs to scope outputs.
        let mut builder_summary = vec![PortConnectivity::default(); builder.shape[0].1];

        // Compile summaries from each location to each scope output.
        // Collect into per-node, per-port buckets for flattening.
        // [port, D7, T28] `let output_summaries = summarize_outputs::<T>(&builder).0;` made by the caller.

        // Temporary storage: target_sum[node][port] and source_sum[node][port].
        let mut target_sum: Vec<Vec<PortConnectivity<T::Summary>>> = builder.shape.iter()
            .map(|&(inputs, _)| vec![PortConnectivity::default(); inputs])
            .collect();
        let mut source_sum: Vec<Vec<PortConnectivity<T::Summary>>> = builder.shape.iter()
            .map(|&(_, outputs)| vec![PortConnectivity::default(); outputs])
            .collect();

        for (location, summaries) in output_summaries.into_iter() {
            // Summaries from scope inputs are useful in summarizing the scope.
            if location.node == 0 {
                if let Port::Source(port) = location.port {
                    builder_summary[port] = summaries;
                }
                else {
                    // Ignore (ideally trivial) output to output summaries.
                }
            }
            // Summaries from internal nodes are important for projecting capabilities.
            else {
                match location.port {
                    Port::Target(port) => {
                        target_sum[location.node][port] = summaries;
                    },
                    Port::Source(port) => {
                        source_sum[location.node][port] = summaries;
                    },
                }
            }
        }

        // Build columnar nodes: Vecs<Vecs<Vec<(usize, T::Summary)>>>.
        let nodes = build_nested_vecs(builder.nodes.into_iter().map(|connectivity| {
            connectivity.into_iter().map(|port_conn| {
                port_conn.into_iter().flat_map(|(port, antichain)| {
                    antichain.into_iter().map(move |s| (port, s))
                })
            })
        }));

        // Build columnar edges: Vecs<Vecs<Vec<Target>>>.
        let edges = build_nested_vecs(builder.edges.iter().map(|node_edges| {
            node_edges.iter().map(|port_edges| port_edges.iter().cloned())
        }));

        // Build columnar target and source summaries.
        let target_summaries = build_nested_vecs(target_sum.into_iter().map(|ports| {
            ports.into_iter().map(|port_conn| {
                port_conn.into_iter().flat_map(|(port, antichain)| {
                    antichain.into_iter().map(move |s| (port, s))
                })
            })
        }));
        let source_summaries = build_nested_vecs(source_sum.into_iter().map(|ports| {
            ports.into_iter().map(|port_conn| {
                port_conn.into_iter().flat_map(|(port, antichain)| {
                    antichain.into_iter().map(move |s| (port, s))
                })
            })
        }));

        let scope_outputs = builder.shape[0].0;
        let output_changes = vec![ChangeBatch::new(); scope_outputs];

        let tracker =
        Tracker {
            nodes,
            edges,
            target_summaries,
            source_summaries,
            per_operator,
            target_changes: ChangeBatch::new(),
            source_changes: ChangeBatch::new(),
            worklist: BinaryHeap::new(),
            pushed_changes: ChangeBatch::new(),
            output_changes,
            total_counts: 0,
            logger,
            exact: Ghost::assume_new(),
            guarded: Ghost::assume_new(),
            acyclic: Ghost(false),
            tables_exact: exact,
        };

        (tracker, builder_summary)
    }

    /// Propagates all pending updates.
    ///
    /// The method drains `self.input_changes` and circulates their implications
    /// until we cease deriving new implications.
    // [port, D2] The worklist loop has no measure: its termination is the no-zero-cycle property
    // of the dataflow (a liveness fact the spec states as `no_zero_cycle`), not an exec obligation.
    #[verifier::exec_allows_no_decreases_clause]
    pub fn propagate_all(&mut self)
        requires old(self).wf(), old(self).refines(),
        ensures self.wf(), self.shape() == old(self).shape(), self.spec_outputs() == old(self).spec_outputs(),
            self.spec_nodes() == old(self).spec_nodes(), self.spec_edges() == old(self).spec_edges(),
            self.refines(),
            self.spec_exact() ==> old(self).spec_exact(), self.spec_guarded() ==> old(self).spec_guarded(),
            // [D3] the Combined model's view of a `propagate_all`: the pending changes applied at
            // once (`cm_all`, the RecvUpd's effect), then the spec's `propagate_all` to a
            // configuration whose worklists are empty
            self.spec_target_changes().len() == 0, self.spec_source_changes().len() == 0, self.spec_worklist().len() == 0,
            self.spec_exact() ==> old(self).pending_exact(),
            laws_hold::<T>() && self.spec_exact() ==> spec_propagate_all(dataflow_of(*old(self)),
                cm_all(dataflow_of(*old(self)), pconfig_of(*old(self)), pending_view(*old(self))), pconfig_of(*self)),
            // [D4] the output coupling: the pushed changes grew by the implications' frontier changes
            self.pushed_exact() ==> old(self).pushed_exact(),
            laws_hold::<T>() && self.spec_exact() && self.pushed_exact() ==> pushes_since(*old(self), *self),
            // [D7] the output side: each output's batch grew by the change of the output view
            same_tables(*old(self), *self), self.spec_out_exact() ==> old(self).spec_out_exact(),
            laws_hold::<T>() && self.spec_exact() && self.spec_out_exact() ==> outs_since(*old(self), *self),
    {
        // [port, D2] The logging branch of the original, verbatim inside a trusted helper
        // (G7: logging is outside the proof).
        self.log_changes();

        // Steps 1 and 2: the pending pointstamp changes into the per-port antichains.
        // [port, D3, T3] as their own methods (`drain_target_changes`, `drain_source_changes`).
        let ghost g = dataflow_of(*old(self));
        let ghost c0 = pconfig_of(*old(self));
        let ghost shape = old(self).shape();
        self.drain_target_changes();
        let ghost s1 = *self;
        self.drain_source_changes();
        proof {
            if laws_hold::<T>() && self.exact@ {
                assert(dataflow_of(s1) == g);
                assert(pconfig_of(s1) == cm_all(g, c0, image(reloc_target::<T>(shape), zmset_of(old(self).spec_target_changes()))));
                assert(pconfig_of(*self) == cm_all(g, pconfig_of(s1), image(reloc_source::<T>(shape), zmset_of(s1.spec_source_changes()))));
                lemma_pconfig_entries_wf(*old(self));
                lemma_pconfig_shape_ok(*old(self));
                lemma_cm_all_add(g, c0, image(reloc_target::<T>(shape), zmset_of(old(self).spec_target_changes())), image(reloc_source::<T>(shape), zmset_of(old(self).spec_source_changes())));
                assert(pconfig_of(*self) == cm_all(g, c0, pending_view(*old(self))));
            }
        }
        // Step 3: Drain the worklist, propagating implications along summaries and edges.
        // [port, D3, T3] as its own method (`propagate_worklist`), so that the refinement proof's
        // `old(self)` is the pass's start.
        let ghost s2 = *self;
        self.propagate_worklist();
        proof {
            // [D4] the drains touched neither the pushed changes nor the implications
            if laws_hold::<T>() && self.spec_exact() && self.pushed_exact() {
                lemma_pushes_since_refl(*old(self));
                assert(crate::ports::timely::refine::pushed_view(s2) == crate::ports::timely::refine::pushed_view(*old(self)));
                assert(pconfig_of(s2).imp == pconfig_of(*old(self)).imp);
                lemma_pushes_since_same(*old(self), *old(self), s2);
                lemma_pushes_since_trans(*old(self), s2, *self);
            }
            // [D7] the drains moved the output side in step; the worklist moved no pointstamp
            if laws_hold::<T>() && self.spec_exact() && self.spec_out_exact() {
                assert(spec_propagate_all(dataflow_of(s2), pconfig_of(s2), pconfig_of(*self)));
                lemma_propagate_all_pts(dataflow_of(s2), pconfig_of(s2), pconfig_of(*self));
                lemma_outs_since_same_pts(s2, *self);
                lemma_outs_since_trans(*old(self), s1, s2);
                lemma_outs_since_trans(*old(self), s2, *self);
            }
        }
    }

    /// [D7] A drain's run closed: its frontier changes `chs` at `location` moved the pointstamps
    /// there, the output batches grew by their images, so the output side moved in step.
    proof fn lemma_out_run_close(t0: Self, t_end: Self, s: Self, location: Location, chs: Seq<(T, i64)>, es: Seq<(usize, T::Summary)>)
        requires
            laws_hold::<T>(), structural(t0), Self::loc_ok(t0.shape(), location),
            t_end.shape() == t0.shape(), t_end.output_changes@.len() == t0.output_changes@.len(),
            s.per_operator == t_end.per_operator, s.output_changes == t_end.output_changes,
            t_end.target_summaries == t0.target_summaries, t_end.source_summaries == t0.source_summaries,
            s.target_summaries == t0.target_summaries, s.source_summaries == t0.source_summaries,
            es == loc_entries(t0, location),
            forall|l: Location| Self::loc_ok(t0.shape(), l) && l != location ==> #[trigger] glob_at(t_end, l) == glob_at(t0, l),
            zmset_of(chs) == frontier_changes(po_of::<T>(), glob_at(t_end, location), glob_at(t0, location)),
            forall|o: int, u: T| 0 <= o < t_end.output_changes@.len() ==>
                #[trigger] oc_cnt_v(t_end.output_changes@, o, u) == oc_cnt_v(t0.output_changes@, o, u) + ent_cnt::<T>(es, o, zmset_of(chs), u),
        ensures outs_since(t0, s),
    {
        let po = po_of::<T>();
        let fm1 = crate::protocol::Timely::propagate::frontier_mset(po, glob_at(t_end, location));
        let fm0 = crate::protocol::Timely::propagate::frontier_mset(po, glob_at(t0, location));
        crate::protocol::Timely::zmset::lemma_from_counts_wf(crate::protocol::Timely::order::frontier(po, glob_at(t_end, location)), |t: T| 1int);
        crate::ports::timely::refine::lemma_add_sub_round(fm1, fm0);
        assert(fm0.add(zmset_of(chs)) == fm1);
        assert forall|o: int, u: T| 0 <= o < t0.spec_outputs() implies
            #[trigger] oc_cnt(t_end, o, u) == oc_cnt(t0, o, u) + ent_cnt::<T>(loc_entries(t0, location), o, zmset_of(chs), u) by {
            assert(oc_cnt_v(t_end.output_changes@, o, u) == oc_cnt_v(t0.output_changes@, o, u) + ent_cnt::<T>(es, o, zmset_of(chs), u));
        }
        lemma_outs_since_run(t0, t_end, location, zmset_of(chs));
        assert forall|l: Location| #[trigger] glob_at(s, l) == glob_at(t_end, l) by {}
        assert forall|o: int| 0 <= o < t_end.spec_outputs() implies #[trigger] s.spec_out_batch(o) == t_end.spec_out_batch(o) by {}
        lemma_outs_since_same(t_end, s);
        lemma_outs_since_trans(t0, t_end, s);
    }

    /// Step 1 of `propagate_all`: drain the pending target changes into the per-port pointstamps,
    /// pushing their frontier changes into the worklist (and the scope-output summaries' images
    /// into `output_changes`). [D3] Each run of changes at one target is a chain of `next_cm` steps
    /// of the spec (`lemma_cm_run`), under the operator contract (`cm_guard`: the `guarded` flag).
    // [port, D2, T14] `drain().peekable()` with `peeking_take_while(..).map(..)` (itertools) has no
    // vstd spec. The same runs of changes are read in place from the compacted batch (`drain`
    // compacts first) and the batch is cleared afterwards (`drain` leaves it empty); `Run` yields
    // the `(time, diff)` pairs of one location, as the `map` did. [T8] `+=` on the counts wraps as
    // the original's does in release (finding D2-1). [T11] the nested lists are read through
    // `get2` (the same elements) instead of columnar's `Index` chain.
    // [port, D3, T3] as its own method (the refinement proof's `old(self)` is the pass's start);
    // `for (time, diff) in changes` as `for ch in it: changes` (the iterator named).
    #[verifier::rlimit(40)]
    fn drain_target_changes(&mut self)
        requires old(self).wf(), old(self).refines(),
        ensures self.wf(), self.shape() == old(self).shape(), self.spec_outputs() == old(self).spec_outputs(),
            self.spec_nodes() == old(self).spec_nodes(), self.spec_edges() == old(self).spec_edges(),
            self.refines(),
            self.spec_exact() ==> old(self).spec_exact(), self.spec_guarded() ==> old(self).spec_guarded(),
            // [D3] the Combined model's view: the batch applied at once (`cm_all`), the batch empty
            self.spec_target_changes().len() == 0,
            self.spec_exact() ==> old(self).spec_target_exact(),
            self.spec_source_changes() == old(self).spec_source_changes(), self.spec_source_exact() == old(self).spec_source_exact(),
            laws_hold::<T>() && self.spec_exact() ==> pconfig_of(*self)
                == cm_all(dataflow_of(*old(self)), pconfig_of(*old(self)), image(reloc_target::<T>(old(self).shape()), zmset_of(old(self).spec_target_changes()))),
            // [D4] the pushed changes are untouched
            self.spec_pushed() == old(self).spec_pushed(), self.pushed_exact() == old(self).pushed_exact(),
            // [D7] the output side: each output's batch grew by the change of the output view
            same_tables(*old(self), *self), self.spec_out_exact() ==> old(self).spec_out_exact(),
            laws_hold::<T>() && self.spec_exact() && self.spec_out_exact() ==> outs_since(*old(self), *self),
    {
        let ghost shape = Self::shape_of(self.per_operator@);
        let ghost lh = laws_hold::<T>();
        let ghost g = dataflow_of(*old(self));
        let ghost c_old = pconfig_of(*old(self));
        let ghost f = reloc_target::<T>(shape);
        proof {
            if lh {
                lemma_laws_antichain::<T>();
                reveal(laws_hold);
                lemma_key_laws_target();
                lemma_key_laws_pair::<Target, T>();
            }
        }
        // [D3] the batch's exactness joins the tracker's (its multiset is then the pending view)
        let ghost still0 = self.exact@ && self.target_changes.exact();
        self.exact = Ghost(still0);
        proof {
            Self::lemma_pconfig_frame(*old(self), *self);
            Self::lemma_structural_frame(*old(self), *self);
            assert(dataflow_of(*self) == dataflow_of(*old(self)));
            assert(self.refines());
        }
        let ghost t_pre = *self;
        self.target_changes.compact();
        proof {
            Self::lemma_batches_only(t_pre, *self);
            lemma_pconfig_entries_wf(*old(self));
            lemma_pconfig_shape_ok(*old(self));
            assert(c_old.shape_ok(g));
            if lh && self.exact@ {
                assert(zmset_of(self.target_changes@) == zmset_of(old(self).target_changes@));
                assert(zmset_of(self.target_changes@.take(0)) == ZMset::<(Target, T)>::empty()) by {
                    assert(self.target_changes@.take(0) =~= Seq::<((Target, T), i64)>::empty());
                }
                lemma_image_empty_zmset::<(Target, T), (int, T)>(f);
                lemma_cm_all_empty(g, c_old);
            }
        }
        proof {
            // [D7] nothing on the output side moved yet
            lemma_outs_since_same(*old(self), *self);
        }
        {
            let items = self.target_changes.unstable_internal_updates();
            let mut start: usize = 0;
            while start < items.len()
                invariant
                    self.pushed_changes == old(self).pushed_changes,
                    self.output_changes@.len() == old(self).output_changes@.len(),
                    self.wf(),
                    Self::shape_of(self.per_operator@) == shape,
                    items@ == self.target_changes@,
                    self.source_changes == old(self).source_changes,
                    self.nodes == old(self).nodes, self.edges == old(self).edges,
                    self.refines(),
                    self.exact@ ==> old(self).exact@,
                    self.guarded@ ==> old(self).guarded@,
                    lh == laws_hold::<T>(), shape == Self::shape_of(old(self).per_operator@),
                    g == dataflow_of(*old(self)), c_old == pconfig_of(*old(self)), f == reloc_target::<T>(shape),
                    start <= items@.len(),
                    self.exact@ ==> still0,
                    // [D7] the output side so far
                    self.target_summaries == old(self).target_summaries, self.source_summaries == old(self).source_summaries,
                    self.spec_out_exact() ==> old(self).spec_out_exact(),
                    lh && self.exact@ && self.spec_out_exact() ==> outs_since(*old(self), *self),
                    // [D3] the processed prefix is applied: the tracker's view is `cm_all` of it
                    lh && self.exact@ ==> pconfig_of(*self) == cm_all(g, c_old, image(f, zmset_of(items@.take(start as int)))),
                decreases items@.len() - start,
            {
                let ghost t0 = *self;
                proof { if lh { lemma_laws_antichain::<T>(); } }
                let target = items[start].0.0;
                // (the run starts with `items[start]` itself, so the scan may begin one past it)
                let mut end = start + 1;
                while end < items.len() && items[end].0.0 == target
                    invariant start < end <= items@.len(),
                        self.pushed_changes == old(self).pushed_changes,
                        forall|i: int| start <= i < end ==> (#[trigger] items@[i]).0.0 == target,
                    decreases items@.len() - end,
                {
                    end = end + 1;
                }
                assert(Self::target_ok(shape, target));
                let ghost location = Location { node: target.node, port: Port::Target(target.port) };
                let ghost loc = loc_index(shape, location);
                let ghost run = run_remaining(items@.subrange(start as int, end as int), 0);
                // [D3] the operator contract for this run (G5): each change at a time the
                // implications' frontier covers
                let ghost ok = forall|i: int| 0 <= i < run.len() ==> cm_guard(dataflow_of(t0), pconfig_of(t0), loc, (#[trigger] run[i]).0);
                let operator = &mut self.per_operator[target.node].targets[target.port];
                let target_updates = Run { items: &items[start..end], pos: 0 };
                proof {
                    assert(target_updates.items@ == items@.subrange(start as int, end as int));
                    assert(vstd::std_specs::iter::IteratorSpec::remaining(&target_updates) == run);
                }
                let changes = operator.pointstamps.update_iter(target_updates);
                let ghost chs = vstd::std_specs::iter::IteratorSpec::remaining(&changes);
                let ghost w1 = self.worklist@;
                let ghost es = self.target_summaries.spec_entries(target.node as int, target.port as int);
                proof {
                    assert forall|l2: Location, u: T| #[trigger] cm_contrib(location, chs.take(0), l2, u) == 0 by {
                        assert(chs.take(0) =~= Seq::<(T, i64)>::empty());
                    }
                    // [D7] the output batches are as at the run's start
                    assert(chs.take(0) =~= Seq::<(T, i64)>::empty());
                    crate::ports::timely::refine::lemma_zmset_of_empty::<T>();
                    assert forall|o: int, u: T| 0 <= o < self.output_changes@.len() implies
                        #[trigger] oc_cnt_v(self.output_changes@, o, u) == oc_cnt_v(t0.output_changes@, o, u) + ent_cnt::<T>(es, o, zmset_of(chs.take(0)), u) by {
                        lemma_ent_cnt_empty::<T>(es, o, u);
                    }
                }
                for ch in it: changes
                    invariant
                        self.pushed_changes == old(self).pushed_changes,
                        self.output_changes@.len() == old(self).output_changes@.len(),
                        Self::frame_parts(shape, self.nodes, self.edges, self.target_summaries, self.source_summaries, self.output_changes, self.target_changes, self.source_changes, self.pushed_changes, self.worklist),
                        Self::target_ok(shape, target),
                        location == (Location { node: target.node, port: Port::Target(target.port) }),
                        self.nodes == t0.nodes, self.edges == t0.edges, self.guarded == t0.guarded, self.exact@ ==> t0.exact@,
                        lh == laws_hold::<T>(),
                        it.seq() == chs, it.index() <= chs.len(),
                        forall|l2: Location, u: T| #[trigger] wl_count(self.worklist@, l2, u)
                            == wl_count(w1, l2, u) + cm_contrib(location, chs.take(it.index()), l2, u),
                        // [D7] the output batches grew by the images of the changes so far
                        self.target_summaries == t0.target_summaries, self.source_summaries == t0.source_summaries,
                        es == self.target_summaries.spec_entries(target.node as int, target.port as int),
                        oc_exact_v(self.output_changes@) ==> oc_exact_v(t0.output_changes@),
                        lh && self.exact@ && oc_exact_v(self.output_changes@) ==> forall|o: int, u: T| 0 <= o < self.output_changes@.len() ==>
                            #[trigger] oc_cnt_v(self.output_changes@, o, u) == oc_cnt_v(t0.output_changes@, o, u) + ent_cnt::<T>(es, o, zmset_of(chs.take(it.index())), u),
                {
                    let (time, diff) = ch;
                    let ghost j = it.index();
                    let ghost wj = self.worklist@;
                    self.total_counts = crate::ports::timely::shims::num::wrapping_add_i64(self.total_counts, diff);

                    // [port, D2, T3] `for entry in <slice>.iter()` as an index loop (the same elements, in order):
                    // the verifier relates each element to the list's specification by its index.
                    let summaries = self.target_summaries.get2(target.node, target.port);
                    let ghost ocj = self.output_changes@;
                    let ghost exj = self.exact@;
                    proof {
                        assert forall|o: int, u: T| 0 <= o < self.output_changes@.len() implies
                            #[trigger] oc_cnt_v(self.output_changes@, o, u) == oc_cnt_v(ocj, o, u) + ent_cnt::<T>(summaries@.take(0), o, ZMset::<T>::single(time, diff as int), u) by {
                            lemma_ent_cnt_take0::<T>(summaries@, o, ZMset::<T>::single(time, diff as int), u);
                        }
                    }
                    for k in 0..summaries.len()
                        invariant
                            self.pushed_changes == old(self).pushed_changes,
                            self.output_changes@.len() == old(self).output_changes@.len(),
                            Self::frame_parts(shape, self.nodes, self.edges, self.target_summaries, self.source_summaries, self.output_changes, self.target_changes, self.source_changes, self.pushed_changes, self.worklist),
                            Self::target_ok(shape, target),
                            summaries@ == self.target_summaries.spec_entries(target.node as int, target.port as int),
                            // [D7] the batches grew by this change's images under the entries so far
                            self.exact@ ==> exj, oc_exact_v(self.output_changes@) ==> oc_exact_v(ocj),
                            self.output_changes@.len() == ocj.len(),
                            lh == laws_hold::<T>(),
                            lh && self.exact@ && oc_exact_v(self.output_changes@) ==> forall|o: int, u: T| 0 <= o < self.output_changes@.len() ==>
                                #[trigger] oc_cnt_v(self.output_changes@, o, u) == oc_cnt_v(ocj, o, u) + ent_cnt::<T>(summaries@.take(k as int), o, ZMset::<T>::single(time, diff as int), u),
                    {
                        let entry = &summaries[k];
                        let output = entry.0;
                        let summary = &entry.1;
                        let ghost ock = self.output_changes@;
                        if let Some(out_time) = summary.results_in(&time) {
                            self.output_changes[output].update(out_time, diff);
                            proof {
                                // the batches' exactness is sticky
                                if oc_exact_v(self.output_changes@) {
                                    assert forall|o: int| 0 <= o < ock.len() implies (#[trigger] ock[o]).exact() by {
                                        assert(self.output_changes@[o].exact());
                                        if o != output as int { assert(self.output_changes@[o] == ock[o]); }
                                    }
                                }
                                if lh && self.exact@ {
                                    reveal(laws_hold);
                                    lemma_out_entry_step::<T>(ocj, ock, self.output_changes@, summaries@, k as int, time, diff, out_time);
                                }
                            }
                        } else {
                            // [D7] a summary without headroom (G3): the output image is dropped, exactness lost
                            self.exact = Ghost(false);
                        }
                    }
                    proof {
                        // [D7] the run's prefix grew by this change
                        if lh && self.exact@ && oc_exact_v(self.output_changes@) {
                            assert(j < chs.len());
                            assert(ch == chs[j]);
                            assert(chs.take(j + 1) =~= chs.take(j).push(ch));
                            crate::ports::timely::alpha::lemma_zmset_of_push(chs.take(j), ch);
                            assert forall|o: int, u: T| 0 <= o < self.output_changes@.len() implies
                                #[trigger] oc_cnt_v(self.output_changes@, o, u) == oc_cnt_v(t0.output_changes@, o, u) + ent_cnt::<T>(es, o, zmset_of(chs.take(j + 1)), u) by {
                                lemma_ent_cnt_take_all::<T>(summaries@, o, ZMset::<T>::single(time, diff as int), u);
                                assert(oc_cnt_v(ocj, o, u) == oc_cnt_v(t0.output_changes@, o, u) + ent_cnt::<T>(es, o, zmset_of(chs.take(j)), u));
                                lemma_ent_cnt_add::<T>(es, o, zmset_of(chs.take(j)), ZMset::<T>::single(time, diff as int), u);
                            }
                        }
                    }
                    let pushed = Reverse((time, Location::from(target), diff));
                    self.worklist.push(pushed);
                    proof {
                        assert(j < chs.len());
                        assert(ch == chs[j]);
                        assert(chs.take(j + 1) =~= chs.take(j).push(ch));
                        assert forall|l2: Location, u: T| #[trigger] wl_count(self.worklist@, l2, u)
                            == wl_count(w1, l2, u) + cm_contrib(location, chs.take(j + 1), l2, u) by {
                            lemma_wl_count_push(wj, pushed, l2, u);
                            lemma_key_sum_push(chs.take(j), ch, u);
                        }
                    }
                }
                let ghost t_end = *self;
                proof {
                    assert(chs.take(chs.len() as int) =~= chs);
                    Self::lemma_one_port_changed(t0, *self, location);
                    assert(self.spec_port(location).implications == t0.spec_port(location).implications);
                }
                // [D3] the antichain's exactness and the run's guard join the tracker's flags; the
                // trace takes the chain of steps
                let ghost pts_now = self.spec_port(location).pointstamps;
                let ghost still = self.exact@ && pts_now.updates_exact() && pts_now.changes_exact();
                self.exact = Ghost(still);
                let ghost still_g = self.guarded@ && ok;
                self.guarded = Ghost(still_g);
                let ghost t2 = *self;
                let ghost b = cm_chain(dataflow_of(t0), pconfig_of(t0), loc, run);
                proof {
                    if t2.exact@ && lh {
                        let pts = t2.spec_port(location).pointstamps;
                        let pts0 = t0.spec_port(location).pointstamps;
                        assert(pts.updates_exact() && pts.changes_exact());
                        assert(zmset_of(pts.spec_updates()) == zmset_of(pts0.spec_updates() + run));
                        assert(zmset_of(chs) == zmset_of(pts0.spec_changes()).add(frontier_changes(po_of::<T>(), zmset_of(pts.spec_updates()), zmset_of(pts0.spec_updates()))));
                        assert(pts0.spec_changes().len() == 0);
                    }
                    Self::lemma_close_cm_run(t0, t2, location, run, chs);
                    if lh && t2.exact@ && t2.guarded@ {
                        // [R4] the behavior that reached t0, extended by the run's chain
                        let tr = choose|tr: Seq<PConfig<T>>| #[trigger] propagate_behavior(dataflow_of(t0), tr) && tr.last() == pconfig_of(t0);
                        lemma_behavior_append(dataflow_of(t0), tr, b);
                        assert(propagate_behavior(dataflow_of(t2), tr + b.drop_first()));
                    }
                    assert(dataflow_of(*self) == dataflow_of(t0));
                    assert(self.refines());
                    // [D3] the run applied is `cm_all` of the run's entries, so the processed prefix grows by it
                    if lh && self.exact@ {
                        assert(dataflow_of(t0) == g);
                        let sub = items@.subrange(start as int, end as int);
                        lemma_pconfig_entries_wf(t0);
                        lemma_pconfig_shape_ok(t0);
                        assert(pconfig_of(t0).shape_ok(g));
                        lemma_loc_index_inverse(shape, location);
                        lemma_cm_chain_is_cm_all(g, pconfig_of(t0), loc, run);
                        assert forall|i: int| 0 <= i < sub.len() implies f((#[trigger] sub[i]).0) == (loc, sub[i].0.1) by {
                            assert(sub[i] == items@[start + i]);
                        }
                        lemma_inject_is_image(f, loc, sub);
                        assert(pconfig_of(*self) == cm_all(g, pconfig_of(t0), image(f, zmset_of(sub))));
                        lemma_cm_all_add(g, c_old, image(f, zmset_of(items@.take(start as int))), image(f, zmset_of(sub)));
                        assert(items@.take(end as int) =~= items@.take(start as int) + sub);
                        lemma_zmset_of_add(items@.take(start as int), sub);
                        lemma_image_add_zmset(f, zmset_of(items@.take(start as int)), zmset_of(sub));
                        assert(pconfig_of(*self) == cm_all(g, c_old, image(f, zmset_of(items@.take(end as int)))));
                    }
                    // [D7] the run moved the output side by the images of its frontier changes
                    if self.spec_out_exact() {
                        assert(oc_exact_v(self.output_changes@));
                        assert(oc_exact_v(t0.output_changes@));
                        assert(t0.spec_out_exact());
                    }
                    if lh && self.exact@ && self.spec_out_exact() {
                        let pts = t_end.spec_port(location).pointstamps;
                        let pts0 = t0.spec_port(location).pointstamps;
                        assert(pts.updates_exact() && pts.changes_exact());
                        assert(zmset_of(chs) == zmset_of(pts0.spec_changes()).add(frontier_changes(po_of::<T>(), zmset_of(pts.spec_updates()), zmset_of(pts0.spec_updates()))));
                        assert(pts0.spec_changes() =~= Seq::<(T, i64)>::empty());
                        crate::ports::timely::refine::lemma_zmset_of_empty::<T>();
                        lemma_sub_wf(crate::protocol::Timely::propagate::frontier_mset(po_of::<T>(), zmset_of(pts.spec_updates())), crate::protocol::Timely::propagate::frontier_mset(po_of::<T>(), zmset_of(pts0.spec_updates())));
                        lemma_add_empty(frontier_changes(po_of::<T>(), zmset_of(pts.spec_updates()), zmset_of(pts0.spec_updates())));
                        lemma_add_comm(ZMset::<T>::empty(), frontier_changes(po_of::<T>(), zmset_of(pts.spec_updates()), zmset_of(pts0.spec_updates())));
                        Self::lemma_port_frame_pts(t0, t_end, location);
                        Self::lemma_out_run_close(t0, t_end, *self, location, chs, es);
                        lemma_outs_since_trans(*old(self), t0, *self);
                    }
                }
                start = end;
            }
            proof {
                assert(start == items@.len());
                assert(items@.take(start as int) =~= items@);
                if lh && self.exact@ {
                    // the compacted batch is the old batch's multiset (exact, lawful keys)
                    assert(self.target_changes.exact());
                    assert(zmset_of(self.target_changes@) == zmset_of(old(self).target_changes@));
                    assert(pconfig_of(*self) == cm_all(g, c_old, image(f, zmset_of(old(self).spec_target_changes()))));
                }
            }
        }
        let ghost t3 = *self;
        self.target_changes.clear();
        proof {
            Self::lemma_batches_only(t3, *self);
            lemma_outs_since_same(t3, *self);
            if lh && self.exact@ && self.spec_out_exact() {
                lemma_outs_since_trans(*old(self), t3, *self);
            }
        }
    }

    /// Step 2 of `propagate_all`: drain the pending source changes into the per-port pointstamps,
    /// pushing their frontier changes into the worklist (and the scope-output summaries' images
    /// into `output_changes`). [D3] Each run of changes at one source is a chain of `next_cm` steps
    /// of the spec (`lemma_cm_run`), under the operator contract (`cm_guard`: the `guarded` flag).
    // [port, D2, T14] `drain().peekable()` with `peeking_take_while(..).map(..)` (itertools) has no
    // vstd spec. The same runs of changes are read in place from the compacted batch (`drain`
    // compacts first) and the batch is cleared afterwards (`drain` leaves it empty); `Run` yields
    // the `(time, diff)` pairs of one location, as the `map` did. [T8] `+=` on the counts wraps as
    // the original's does in release (finding D2-1). [T11] the nested lists are read through
    // `get2` (the same elements) instead of columnar's `Index` chain.
    // [port, D3, T3] as its own method (the refinement proof's `old(self)` is the pass's start);
    // `for (time, diff) in changes` as `for ch in it: changes` (the iterator named).
    #[verifier::rlimit(40)] #[verifier::spinoff_prover] // [TiKV merge, 2026-11-01] own solver: the full-crate run exceeded 40
    fn drain_source_changes(&mut self)
        requires old(self).wf(), old(self).refines(),
        ensures self.wf(), self.shape() == old(self).shape(), self.spec_outputs() == old(self).spec_outputs(),
            self.spec_nodes() == old(self).spec_nodes(), self.spec_edges() == old(self).spec_edges(),
            self.refines(),
            self.spec_exact() ==> old(self).spec_exact(), self.spec_guarded() ==> old(self).spec_guarded(),
            // [D3] the Combined model's view: the batch applied at once (`cm_all`), the batch empty
            self.spec_source_changes().len() == 0,
            self.spec_exact() ==> old(self).spec_source_exact(),
            self.spec_target_changes() == old(self).spec_target_changes(), self.spec_target_exact() == old(self).spec_target_exact(),
            laws_hold::<T>() && self.spec_exact() ==> pconfig_of(*self)
                == cm_all(dataflow_of(*old(self)), pconfig_of(*old(self)), image(reloc_source::<T>(old(self).shape()), zmset_of(old(self).spec_source_changes()))),
            // [D4] the pushed changes are untouched
            self.spec_pushed() == old(self).spec_pushed(), self.pushed_exact() == old(self).pushed_exact(),
            // [D7] the output side: each output's batch grew by the change of the output view
            same_tables(*old(self), *self), self.spec_out_exact() ==> old(self).spec_out_exact(),
            laws_hold::<T>() && self.spec_exact() && self.spec_out_exact() ==> outs_since(*old(self), *self),
    {
        let ghost shape = Self::shape_of(self.per_operator@);
        let ghost lh = laws_hold::<T>();
        let ghost g = dataflow_of(*old(self));
        let ghost c_old = pconfig_of(*old(self));
        let ghost f = reloc_source::<T>(shape);
        proof {
            if lh {
                lemma_laws_antichain::<T>();
                reveal(laws_hold);
                lemma_key_laws_source();
                lemma_key_laws_pair::<Source, T>();
            }
        }
        // [D3] the batch's exactness joins the tracker's (its multiset is then the pending view)
        let ghost still0 = self.exact@ && self.source_changes.exact();
        self.exact = Ghost(still0);
        proof {
            Self::lemma_pconfig_frame(*old(self), *self);
            Self::lemma_structural_frame(*old(self), *self);
            assert(dataflow_of(*self) == dataflow_of(*old(self)));
            assert(self.refines());
        }
        let ghost t_pre = *self;
        self.source_changes.compact();
        proof {
            Self::lemma_batches_only(t_pre, *self);
            lemma_pconfig_entries_wf(*old(self));
            lemma_pconfig_shape_ok(*old(self));
            assert(c_old.shape_ok(g));
            if lh && self.exact@ {
                assert(zmset_of(self.source_changes@) == zmset_of(old(self).source_changes@));
                assert(zmset_of(self.source_changes@.take(0)) == ZMset::<(Source, T)>::empty()) by {
                    assert(self.source_changes@.take(0) =~= Seq::<((Source, T), i64)>::empty());
                }
                lemma_image_empty_zmset::<(Source, T), (int, T)>(f);
                lemma_cm_all_empty(g, c_old);
            }
        }
        proof {
            // [D7] nothing on the output side moved yet
            lemma_outs_since_same(*old(self), *self);
        }
        {
            let items = self.source_changes.unstable_internal_updates();
            let mut start: usize = 0;
            while start < items.len()
                invariant
                    self.pushed_changes == old(self).pushed_changes,
                    self.output_changes@.len() == old(self).output_changes@.len(),
                    self.wf(),
                    Self::shape_of(self.per_operator@) == shape,
                    items@ == self.source_changes@,
                    self.target_changes == old(self).target_changes,
                    self.nodes == old(self).nodes, self.edges == old(self).edges,
                    self.refines(),
                    self.exact@ ==> old(self).exact@,
                    self.guarded@ ==> old(self).guarded@,
                    lh == laws_hold::<T>(), shape == Self::shape_of(old(self).per_operator@),
                    g == dataflow_of(*old(self)), c_old == pconfig_of(*old(self)), f == reloc_source::<T>(shape),
                    start <= items@.len(),
                    self.exact@ ==> still0,
                    // [D7] the output side so far
                    self.target_summaries == old(self).target_summaries, self.source_summaries == old(self).source_summaries,
                    self.spec_out_exact() ==> old(self).spec_out_exact(),
                    lh && self.exact@ && self.spec_out_exact() ==> outs_since(*old(self), *self),
                    // [D3] the processed prefix is applied: the tracker's view is `cm_all` of it
                    lh && self.exact@ ==> pconfig_of(*self) == cm_all(g, c_old, image(f, zmset_of(items@.take(start as int)))),
                decreases items@.len() - start,
            {
                let ghost t0 = *self;
                proof { if lh { lemma_laws_antichain::<T>(); } }
                let source = items[start].0.0;
                // (the run starts with `items[start]` itself, so the scan may begin one past it)
                let mut end = start + 1;
                while end < items.len() && items[end].0.0 == source
                    invariant start < end <= items@.len(),
                        self.pushed_changes == old(self).pushed_changes,
                        forall|i: int| start <= i < end ==> (#[trigger] items@[i]).0.0 == source,
                    decreases items@.len() - end,
                {
                    end = end + 1;
                }
                assert(Self::source_ok(shape, source));
                let ghost location = Location { node: source.node, port: Port::Source(source.port) };
                let ghost loc = loc_index(shape, location);
                let ghost run = run_remaining(items@.subrange(start as int, end as int), 0);
                // [D3] the operator contract for this run (G5): each change at a time the
                // implications' frontier covers
                let ghost ok = forall|i: int| 0 <= i < run.len() ==> cm_guard(dataflow_of(t0), pconfig_of(t0), loc, (#[trigger] run[i]).0);
                let operator = &mut self.per_operator[source.node];
                let op_source = &mut operator.sources[source.port];
                let source_updates = Run { items: &items[start..end], pos: 0 };
                let changes = op_source.pointstamps.update_iter(source_updates);
                let ghost chs = vstd::std_specs::iter::IteratorSpec::remaining(&changes);
                let ghost w1 = self.worklist@;
                let ghost es = self.source_summaries.spec_entries(source.node as int, source.port as int);
                proof {
                    assert forall|l2: Location, u: T| #[trigger] cm_contrib(location, chs.take(0), l2, u) == 0 by {
                        assert(chs.take(0) =~= Seq::<(T, i64)>::empty());
                    }
                    // [D7] the output batches are as at the run's start
                    assert(chs.take(0) =~= Seq::<(T, i64)>::empty());
                    crate::ports::timely::refine::lemma_zmset_of_empty::<T>();
                    assert forall|o: int, u: T| 0 <= o < self.output_changes@.len() implies
                        #[trigger] oc_cnt_v(self.output_changes@, o, u) == oc_cnt_v(t0.output_changes@, o, u) + ent_cnt::<T>(es, o, zmset_of(chs.take(0)), u) by {
                        lemma_ent_cnt_empty::<T>(es, o, u);
                    }
                }
                for ch in it: changes
                    invariant
                        self.pushed_changes == old(self).pushed_changes,
                        self.output_changes@.len() == old(self).output_changes@.len(),
                        Self::frame_parts(shape, self.nodes, self.edges, self.target_summaries, self.source_summaries, self.output_changes, self.target_changes, self.source_changes, self.pushed_changes, self.worklist),
                        Self::source_ok(shape, source),
                        location == (Location { node: source.node, port: Port::Source(source.port) }),
                        self.nodes == t0.nodes, self.edges == t0.edges, self.guarded == t0.guarded, self.exact@ ==> t0.exact@,
                        lh == laws_hold::<T>(),
                        it.seq() == chs, it.index() <= chs.len(),
                        forall|l2: Location, u: T| #[trigger] wl_count(self.worklist@, l2, u)
                            == wl_count(w1, l2, u) + cm_contrib(location, chs.take(it.index()), l2, u),
                        // [D7] the output batches grew by the images of the changes so far
                        self.target_summaries == t0.target_summaries, self.source_summaries == t0.source_summaries,
                        es == self.source_summaries.spec_entries(source.node as int, source.port as int),
                        oc_exact_v(self.output_changes@) ==> oc_exact_v(t0.output_changes@),
                        lh && self.exact@ && oc_exact_v(self.output_changes@) ==> forall|o: int, u: T| 0 <= o < self.output_changes@.len() ==>
                            #[trigger] oc_cnt_v(self.output_changes@, o, u) == oc_cnt_v(t0.output_changes@, o, u) + ent_cnt::<T>(es, o, zmset_of(chs.take(it.index())), u),
                {
                    let (time, diff) = ch;
                    let ghost j = it.index();
                    let ghost wj = self.worklist@;
                    self.total_counts = crate::ports::timely::shims::num::wrapping_add_i64(self.total_counts, diff);
                    operator.cap_counts = crate::ports::timely::shims::num::wrapping_add_i64(operator.cap_counts, diff);
                    // [port, D2, T3] `for entry in <slice>.iter()` as an index loop (the same elements, in order):
                    // the verifier relates each element to the list's specification by its index.
                    let summaries = self.source_summaries.get2(source.node, source.port);
                    let ghost ocj = self.output_changes@;
                    let ghost exj = self.exact@;
                    proof {
                        assert forall|o: int, u: T| 0 <= o < self.output_changes@.len() implies
                            #[trigger] oc_cnt_v(self.output_changes@, o, u) == oc_cnt_v(ocj, o, u) + ent_cnt::<T>(summaries@.take(0), o, ZMset::<T>::single(time, diff as int), u) by {
                            lemma_ent_cnt_take0::<T>(summaries@, o, ZMset::<T>::single(time, diff as int), u);
                        }
                    }
                    for k in 0..summaries.len()
                        invariant
                            self.pushed_changes == old(self).pushed_changes,
                            self.output_changes@.len() == old(self).output_changes@.len(),
                            Self::frame_parts(shape, self.nodes, self.edges, self.target_summaries, self.source_summaries, self.output_changes, self.target_changes, self.source_changes, self.pushed_changes, self.worklist),
                            Self::source_ok(shape, source),
                            summaries@ == self.source_summaries.spec_entries(source.node as int, source.port as int),
                            // [D7] the batches grew by this change's images under the entries so far
                            self.exact@ ==> exj, oc_exact_v(self.output_changes@) ==> oc_exact_v(ocj),
                            self.output_changes@.len() == ocj.len(),
                            lh == laws_hold::<T>(),
                            lh && self.exact@ && oc_exact_v(self.output_changes@) ==> forall|o: int, u: T| 0 <= o < self.output_changes@.len() ==>
                                #[trigger] oc_cnt_v(self.output_changes@, o, u) == oc_cnt_v(ocj, o, u) + ent_cnt::<T>(summaries@.take(k as int), o, ZMset::<T>::single(time, diff as int), u),
                    {
                        let entry = &summaries[k];
                        let output = entry.0;
                        let summary = &entry.1;
                        let ghost ock = self.output_changes@;
                        if let Some(out_time) = summary.results_in(&time) {
                            self.output_changes[output].update(out_time, diff);
                            proof {
                                // the batches' exactness is sticky
                                if oc_exact_v(self.output_changes@) {
                                    assert forall|o: int| 0 <= o < ock.len() implies (#[trigger] ock[o]).exact() by {
                                        assert(self.output_changes@[o].exact());
                                        if o != output as int { assert(self.output_changes@[o] == ock[o]); }
                                    }
                                }
                                if lh && self.exact@ {
                                    reveal(laws_hold);
                                    lemma_out_entry_step::<T>(ocj, ock, self.output_changes@, summaries@, k as int, time, diff, out_time);
                                }
                            }
                        } else {
                            // [D7] a summary without headroom (G3): the output image is dropped, exactness lost
                            self.exact = Ghost(false);
                        }
                    }
                    proof {
                        // [D7] the run's prefix grew by this change
                        if lh && self.exact@ && oc_exact_v(self.output_changes@) {
                            assert(j < chs.len());
                            assert(ch == chs[j]);
                            assert(chs.take(j + 1) =~= chs.take(j).push(ch));
                            crate::ports::timely::alpha::lemma_zmset_of_push(chs.take(j), ch);
                            assert forall|o: int, u: T| 0 <= o < self.output_changes@.len() implies
                                #[trigger] oc_cnt_v(self.output_changes@, o, u) == oc_cnt_v(t0.output_changes@, o, u) + ent_cnt::<T>(es, o, zmset_of(chs.take(j + 1)), u) by {
                                lemma_ent_cnt_take_all::<T>(summaries@, o, ZMset::<T>::single(time, diff as int), u);
                                assert(oc_cnt_v(ocj, o, u) == oc_cnt_v(t0.output_changes@, o, u) + ent_cnt::<T>(es, o, zmset_of(chs.take(j)), u));
                                lemma_ent_cnt_add::<T>(es, o, zmset_of(chs.take(j)), ZMset::<T>::single(time, diff as int), u);
                            }
                        }
                    }
                    let pushed = Reverse((time, Location::from(source), diff));
                    self.worklist.push(pushed);
                    proof {
                        assert(j < chs.len());
                        assert(ch == chs[j]);
                        assert(chs.take(j + 1) =~= chs.take(j).push(ch));
                        assert forall|l2: Location, u: T| #[trigger] wl_count(self.worklist@, l2, u)
                            == wl_count(w1, l2, u) + cm_contrib(location, chs.take(j + 1), l2, u) by {
                            lemma_wl_count_push(wj, pushed, l2, u);
                            lemma_key_sum_push(chs.take(j), ch, u);
                        }
                    }
                }
                let ghost t_end = *self;
                proof {
                    assert(chs.take(chs.len() as int) =~= chs);
                    Self::lemma_one_port_changed(t0, *self, location);
                    assert(self.spec_port(location).implications == t0.spec_port(location).implications);
                }
                // [D3] the antichain's exactness and the run's guard join the tracker's flags; the
                // trace takes the chain of steps
                let ghost pts_now = self.spec_port(location).pointstamps;
                let ghost still = self.exact@ && pts_now.updates_exact() && pts_now.changes_exact();
                self.exact = Ghost(still);
                let ghost still_g = self.guarded@ && ok;
                self.guarded = Ghost(still_g);
                let ghost t2 = *self;
                let ghost b = cm_chain(dataflow_of(t0), pconfig_of(t0), loc, run);
                proof {
                    if t2.exact@ && lh {
                        let pts = t2.spec_port(location).pointstamps;
                        let pts0 = t0.spec_port(location).pointstamps;
                        assert(pts.updates_exact() && pts.changes_exact());
                        assert(zmset_of(pts.spec_updates()) == zmset_of(pts0.spec_updates() + run));
                        assert(zmset_of(chs) == zmset_of(pts0.spec_changes()).add(frontier_changes(po_of::<T>(), zmset_of(pts.spec_updates()), zmset_of(pts0.spec_updates()))));
                        assert(pts0.spec_changes().len() == 0);
                    }
                    Self::lemma_close_cm_run(t0, t2, location, run, chs);
                    if lh && t2.exact@ && t2.guarded@ {
                        // [R4] the behavior that reached t0, extended by the run's chain
                        let tr = choose|tr: Seq<PConfig<T>>| #[trigger] propagate_behavior(dataflow_of(t0), tr) && tr.last() == pconfig_of(t0);
                        lemma_behavior_append(dataflow_of(t0), tr, b);
                        assert(propagate_behavior(dataflow_of(t2), tr + b.drop_first()));
                    }
                    assert(dataflow_of(*self) == dataflow_of(t0));
                    assert(self.refines());
                    // [D3] the run applied is `cm_all` of the run's entries, so the processed prefix grows by it
                    if lh && self.exact@ {
                        assert(dataflow_of(t0) == g);
                        let sub = items@.subrange(start as int, end as int);
                        lemma_pconfig_entries_wf(t0);
                        lemma_pconfig_shape_ok(t0);
                        assert(pconfig_of(t0).shape_ok(g));
                        lemma_loc_index_inverse(shape, location);
                        lemma_cm_chain_is_cm_all(g, pconfig_of(t0), loc, run);
                        assert forall|i: int| 0 <= i < sub.len() implies f((#[trigger] sub[i]).0) == (loc, sub[i].0.1) by {
                            assert(sub[i] == items@[start + i]);
                        }
                        lemma_inject_is_image(f, loc, sub);
                        assert(pconfig_of(*self) == cm_all(g, pconfig_of(t0), image(f, zmset_of(sub))));
                        lemma_cm_all_add(g, c_old, image(f, zmset_of(items@.take(start as int))), image(f, zmset_of(sub)));
                        assert(items@.take(end as int) =~= items@.take(start as int) + sub);
                        lemma_zmset_of_add(items@.take(start as int), sub);
                        lemma_image_add_zmset(f, zmset_of(items@.take(start as int)), zmset_of(sub));
                        assert(pconfig_of(*self) == cm_all(g, c_old, image(f, zmset_of(items@.take(end as int)))));
                    }
                    // [D7] the run moved the output side by the images of its frontier changes
                    if self.spec_out_exact() {
                        assert(oc_exact_v(self.output_changes@));
                        assert(oc_exact_v(t0.output_changes@));
                        assert(t0.spec_out_exact());
                    }
                    if lh && self.exact@ && self.spec_out_exact() {
                        let pts = t_end.spec_port(location).pointstamps;
                        let pts0 = t0.spec_port(location).pointstamps;
                        assert(pts.updates_exact() && pts.changes_exact());
                        assert(zmset_of(chs) == zmset_of(pts0.spec_changes()).add(frontier_changes(po_of::<T>(), zmset_of(pts.spec_updates()), zmset_of(pts0.spec_updates()))));
                        assert(pts0.spec_changes() =~= Seq::<(T, i64)>::empty());
                        crate::ports::timely::refine::lemma_zmset_of_empty::<T>();
                        lemma_sub_wf(crate::protocol::Timely::propagate::frontier_mset(po_of::<T>(), zmset_of(pts.spec_updates())), crate::protocol::Timely::propagate::frontier_mset(po_of::<T>(), zmset_of(pts0.spec_updates())));
                        lemma_add_empty(frontier_changes(po_of::<T>(), zmset_of(pts.spec_updates()), zmset_of(pts0.spec_updates())));
                        lemma_add_comm(ZMset::<T>::empty(), frontier_changes(po_of::<T>(), zmset_of(pts.spec_updates()), zmset_of(pts0.spec_updates())));
                        Self::lemma_port_frame_pts(t0, t_end, location);
                        Self::lemma_out_run_close(t0, t_end, *self, location, chs, es);
                        lemma_outs_since_trans(*old(self), t0, *self);
                    }
                }
                start = end;
            }
            proof {
                assert(start == items@.len());
                assert(items@.take(start as int) =~= items@);
                if lh && self.exact@ {
                    // the compacted batch is the old batch's multiset (exact, lawful keys)
                    assert(self.source_changes.exact());
                    assert(zmset_of(self.source_changes@) == zmset_of(old(self).source_changes@));
                    assert(pconfig_of(*self) == cm_all(g, c_old, image(f, zmset_of(old(self).spec_source_changes()))));
                }
            }
        }
        let ghost t3 = *self;
        self.source_changes.clear();
        proof {
            Self::lemma_batches_only(t3, *self);
            lemma_outs_since_same(t3, *self);
            if lh && self.exact@ && self.spec_out_exact() {
                lemma_outs_since_trans(*old(self), t3, *self);
            }
        }
    }

    /// Step 3 of `propagate_all`: drain the worklist, propagating implications along summaries
    /// and edges. [D3] Each run of equal `(time, location)` entries popped is one `next_propagate`
    /// step of the spec (`lemma_propagate_step`), or a stutter when its total is zero.
    // [port, D2, T3] `peek().map(..).unwrap_or(false)` as a match; the loop has no measure
    // (termination is the no-zero-cycle property, not an exec obligation).
    // [port, D3, T3] `while let Some(..) = self.worklist.pop()` as a `loop` with the pop in the body
    // (the proof names the worklist before it); `for (time, diff) in changes` as `for ch in it: changes`
    // (the iterator named); `time.clone()` as `clone_of` (T16).
    #[verifier::exec_allows_no_decreases_clause]
    #[verifier::rlimit(40)]
    fn propagate_worklist(&mut self)
        requires old(self).wf(), old(self).refines(),
        ensures self.wf(), self.shape() == old(self).shape(), self.spec_outputs() == old(self).spec_outputs(),
            self.spec_nodes() == old(self).spec_nodes(), self.spec_edges() == old(self).spec_edges(),
            self.refines(),
            self.spec_exact() ==> old(self).spec_exact(), self.spec_guarded() == old(self).spec_guarded(),
            // [D3] the Combined model's view: the worklist drained is the spec's `propagate_all`
            self.spec_worklist().len() == 0,
            self.spec_target_changes() == old(self).spec_target_changes(), self.spec_source_changes() == old(self).spec_source_changes(),
            laws_hold::<T>() && self.spec_exact() ==> spec_propagate_all(dataflow_of(*old(self)), pconfig_of(*old(self)), pconfig_of(*self)),
            // [D4] the output coupling: the pushed changes grew by the implications' frontier changes
            self.pushed_exact() ==> old(self).pushed_exact(),
            laws_hold::<T>() && self.spec_exact() && self.pushed_exact() ==> pushes_since(*old(self), *self),
            // [D7] the output side is untouched (the pointstamps do not move: the spec's propagation)
            same_tables(*old(self), *self), self.spec_out_exact() == old(self).spec_out_exact(),
            forall|o: int| 0 <= o < self.spec_outputs() ==> #[trigger] self.spec_out_batch(o) == old(self).spec_out_batch(o),
    {
        let ghost shape = Self::shape_of(self.per_operator@);
        let ghost lh = laws_hold::<T>();
        let ghost g = dataflow_of(*old(self));
        proof { if lh { lemma_laws_antichain::<T>(); } }
        let ghost mut pchain: Seq<PConfig<T>> = seq![pconfig_of(*old(self))];
        proof { lemma_pushes_since_refl(*old(self)); }
        loop
            invariant
                self.output_changes@.len() == old(self).output_changes@.len(),
                self.output_changes == old(self).output_changes, self.target_summaries == old(self).target_summaries, self.source_summaries == old(self).source_summaries,
                self.wf(),
                Self::shape_of(self.per_operator@) == shape,
                self.nodes == old(self).nodes, self.edges == old(self).edges,
                self.target_changes == old(self).target_changes, self.source_changes == old(self).source_changes,
                self.refines(),
                self.exact@ ==> old(self).exact@,
                self.guarded@ == old(self).guarded@,
                lh == laws_hold::<T>(), g == dataflow_of(*old(self)), shape == Self::shape_of(old(self).per_operator@),
                // [D4] the pushed changes grew by the frontier changes of the implications
                self.pushed_changes.exact() ==> old(self).pushed_changes.exact(),
                lh && self.exact@ && self.pushed_changes.exact() ==> pushes_since(*old(self), *self),
                // [D3] the runs so far are a propagate chain from the pass's start to here
                lh && self.exact@ ==> propagate_chain(g, pchain) && pchain[0] == pconfig_of(*old(self)) && pchain.last() == pconfig_of(*self),
            ensures self.worklist@.len() == 0,
        {
            let ghost t0 = *self;
            let ghost w0 = self.worklist@;
            proof { if lh { reveal(laws_hold); lemma_entry_obeys::<T>(); } }
            let popped = self.worklist.pop();
            if popped.is_none() {
                proof {
                    Self::lemma_pconfig_frame(t0, *self);
                    Self::lemma_structural_frame(t0, *self);
                    assert(dataflow_of(*self) == dataflow_of(t0));
                    assert(self.refines());
                    assert(self.worklist@.len() == 0);
                    // [D4] an empty pop moved nothing
                    Self::lemma_imp_same(t0, *self);
                    if lh && self.exact@ && self.pushed_changes.exact() {
                        lemma_pushes_since_same(*old(self), t0, *self);
                    }
                }
                break;
            }
            let Reverse((time, location, diff0)) = popped.unwrap();
            let ghost r = (time, location, diff0);
            let ghost i0 = choose|i: int| 0 <= i < w0.len() && #[trigger] w0[i] == Reverse(r) && self.worklist@ == w0.remove(i);
            assert(Self::loc_ok(shape, location));
            proof {
                assert forall|l2: Location, u: T| #[trigger] wl_count(self.worklist@, l2, u)
                    == wl_count(w0, l2, u) - (if l2 == location && u == time { diff0 as int } else { 0 }) by {
                    lemma_wl_count_remove(w0, i0, l2, u);
                }
                if lh { assert(min_of(r, w0)); lemma_min_of_remove(r, w0, i0); }
            }
            let mut diff = diff0;
            let ghost mut ksum: int = diff0 as int;
            // [port, D3, T3] `while (match self.worklist.peek() {..})` as a `loop` with the peek named
            // (its result is what the proof reads the run's end from)
            loop
                invariant
                    self.output_changes@.len() == old(self).output_changes@.len(),
                self.output_changes == old(self).output_changes, self.target_summaries == old(self).target_summaries, self.source_summaries == old(self).source_summaries,
                    self.wf(),
                    Self::shape_of(self.per_operator@) == shape,
                    self.per_operator == t0.per_operator, self.nodes == t0.nodes, self.edges == t0.edges,
                    self.pushed_changes == t0.pushed_changes,
                    self.guarded == t0.guarded, self.exact@ ==> t0.exact@,
                    lh == laws_hold::<T>(),
                    r == (time, location, diff0),
                    // [D3] the popped entries are the run's: its total so far, exact while flagged
                    self.exact@ ==> diff as int == ksum,
                    lh ==> forall|l2: Location, u: T| #[trigger] wl_count(self.worklist@, l2, u)
                        == wl_count(w0, l2, u) - (if l2 == location && u == time { ksum } else { 0 }),
                    lh ==> min_of(r, self.worklist@),
                ensures lh ==> wl_count(self.worklist@, location, time) == 0,
            {
                let peeked = self.worklist.peek();
                let go = match peeked { Some(x) => (x.0).0 == time && (x.0).1 == location, None => false };
                if !go {
                    // the run is exhausted: every entry of its key is popped
                    proof {
                        if lh {
                            reveal(laws_hold);
                            lemma_entry_obeys::<T>();
                            let w = self.worklist@;
                            if peeked is None {
                                lemma_wl_count_absent(w, location, time);
                            } else {
                                let p = (*peeked.unwrap()).0;
                                assert(min_of(p, w));
                                assert(!((*peeked.unwrap()).0.0 == time && (*peeked.unwrap()).0.1 == location));
                                assert(!(p.0 == r.0 && p.1 == r.1));
                                lemma_run_exhausted(r, w, p);
                            }
                        }
                    }
                    break;
                }
                let ghost w = self.worklist@;
                let next_entry = self.worklist.pop().unwrap();
                let ghost ii = choose|i: int| 0 <= i < w.len() && #[trigger] w[i] == next_entry && self.worklist@ == w.remove(i);
                let d = (next_entry.0).2;
                proof {
                    if lh {
                        reveal(laws_hold);
                        lemma_entry_obeys::<T>();
                        // the popped entry is the peeked one (both minima of a total order)
                        let p = (*peeked.unwrap()).0;
                        assert(min_of(p, w));
                        assert(min_of(next_entry.0, w));
                        assert(tuple_le(p, next_entry.0));
                        assert(tuple_le(next_entry.0, p));
                        lemma_tuple_antisym(p, next_entry.0);
                        assert((next_entry.0).0 == time && (next_entry.0).1 == location);
                        lemma_min_of_remove(r, w, ii);
                        assert forall|l2: Location, u: T| #[trigger] wl_count(self.worklist@, l2, u)
                            == wl_count(w, l2, u) - wl_contrib(next_entry, l2, u) by {
                            lemma_wl_count_remove(w, ii, l2, u);
                        }
                    }
                }
                let ghost still = self.exact@ && lh && i64::MIN <= diff as int + d as int <= i64::MAX;
                self.exact = Ghost(still);
                proof { ksum = ksum + d as int; }
                diff = crate::ports::timely::shims::num::wrapping_add_i64(diff, d);
            }
            proof { if lh { assert(wl_count(w0, location, time) == ksum); } }
            let ghost w1 = self.worklist@;
            let ghost ex1 = self.exact@;

            if diff != 0 {
                match location.port {
                    Port::Target(port_index) => {
                        let ghost entries_all = self.nodes.spec_entries(location.node as int, port_index as int);
                        let changes =
                        self.per_operator[location.node]
                            .targets[port_index]
                            .implications
                            .update_iter(crate::ports::timely::shims::collections::once((time, diff))); // [port, D2, T3] `update_iter` takes an `Iterator`; `Some(x).into_iter()` has no vstd spec
                        let ghost chs = vstd::std_specs::iter::IteratorSpec::remaining(&changes);
                        proof {
                            assert(entries_all == t0.nodes.spec_entries(location.node as int, port_index as int));
                            assert forall|l2: Location, u: T| #[trigger] entries_contrib::<T>(location.node, entries_all, chs.take(0), l2, u) == 0 by {
                                assert(chs.take(0) =~= Seq::<(T, i64)>::empty());
                                lemma_entries_contrib_empty::<T>(location.node, entries_all, l2, u);
                            }
                        }
                        for ch in it: changes
                            invariant
                                self.output_changes@.len() == old(self).output_changes@.len(),
                self.output_changes == old(self).output_changes, self.target_summaries == old(self).target_summaries, self.source_summaries == old(self).source_summaries,
                                Self::frame_parts(shape, self.nodes, self.edges, self.target_summaries, self.source_summaries, self.output_changes, self.target_changes, self.source_changes, self.pushed_changes, self.worklist),
                                Self::loc_ok(shape, location),
                                location.port == Port::Target(port_index),
                                self.nodes == t0.nodes, self.edges == t0.edges, self.guarded == t0.guarded,
                                self.exact@ ==> ex1, lh == laws_hold::<T>(),
                                entries_all == self.nodes.spec_entries(location.node as int, port_index as int),
                                it.seq() == chs, it.index() <= chs.len(),
                                self.pushed_changes.exact() ==> t0.pushed_changes.exact(),
                                self.exact@ && lh && self.pushed_changes.exact() ==> zmset_of(self.pushed_changes@) == zmset_of(t0.pushed_changes@).add(zmset_of(tag_loc(location, chs.take(it.index())))),
                                self.exact@ && lh ==> forall|l2: Location, u: T| #[trigger] wl_count(self.worklist@, l2, u)
                                    == wl_count(w1, l2, u) + entries_contrib::<T>(location.node, entries_all, chs.take(it.index()), l2, u),
                        {
                            let (time, diff) = ch;
                            let ghost j = it.index();
                            let ghost wj = self.worklist@;
                            let ghost exj = self.exact@;
                            let ghost pj = self.pushed_changes;
                            let entries = self.nodes.get2(location.node, port_index);
                            proof {
                                assert(self.nodes == t0.nodes);
                                assert(entries@ == self.nodes.spec_entries(location.node as int, port_index as int));
                                assert(entries@ == entries_all);
                                assert(j < chs.len());
                                assert(ch == chs[j]);
                                if self.exact@ && lh {
                                    assert forall|l2: Location, u: T| #[trigger] entries_contrib::<T>(location.node, entries_all.take(0), seq![(time, diff)], l2, u) == 0 by {
                                        assert(entries_all.take(0) =~= Seq::<(usize, T::Summary)>::empty());
                                    }
                                }
                            }
                            for k in 0..entries.len()
                                invariant
                                    self.output_changes@.len() == old(self).output_changes@.len(),
                self.output_changes == old(self).output_changes, self.target_summaries == old(self).target_summaries, self.source_summaries == old(self).source_summaries,
                                    Self::frame_parts(shape, self.nodes, self.edges, self.target_summaries, self.source_summaries, self.output_changes, self.target_changes, self.source_changes, self.pushed_changes, self.worklist),
                                    Self::loc_ok(shape, location),
                                    location.port == Port::Target(port_index),
                                    self.nodes == t0.nodes, self.edges == t0.edges, self.guarded == t0.guarded,
                                    self.exact@ ==> exj, exj ==> ex1, lh == laws_hold::<T>(),
                                    self.pushed_changes == pj,
                                    entries@ == self.nodes.spec_entries(location.node as int, port_index as int),
                                    entries@ == entries_all,
                                    self.exact@ && lh ==> forall|l2: Location, u: T| #[trigger] wl_count(self.worklist@, l2, u)
                                        == wl_count(wj, l2, u) + entries_contrib::<T>(location.node, entries_all.take(k as int), seq![(time, diff)], l2, u),
                            {
                                let entry = &entries[k];
                                assert(*entry == self.nodes.spec_entries(location.node as int, port_index as int)[k as int]);
                                let output_port = entry.0;
                                assert(output_port < shape[location.node as int].1);
                                let summary = &entry.1;
                                let ghost wk = self.worklist@;
                                proof {
                                    if self.exact@ && lh {
                                        assert forall|l2: Location, u: T| #[trigger] entries_contrib::<T>(location.node, entries_all.take(k + 1), seq![(time, diff)], l2, u)
                                            == entries_contrib::<T>(location.node, entries_all.take(k as int), seq![(time, diff)], l2, u)
                                                + if l2 == (Location { node: location.node, port: Port::Source(entries_all[k as int].0) }) && res_of::<T>(entries_all[k as int].1)(time) == u { diff as int } else { 0 } by {
                                            lemma_entries_contrib_take_step::<T>(location.node, entries_all, k as int, (time, diff), l2, u);
                                        }
                                    }
                                }
                                if let Some(new_time) = summary.results_in(&time) {
                                    let source = Location { node: location.node, port: Port::Source(output_port) };
                                    self.worklist.push(Reverse((new_time, source, diff)));
                                    proof {
                                        if self.exact@ && lh {
                                            reveal(laws_hold);
                                            assert(new_time == summary.spec_results_in(time));
                                            assert forall|l2: Location, u: T| #[trigger] wl_count(self.worklist@, l2, u)
                                                == wl_count(wk, l2, u) + wl_contrib(Reverse((new_time, source, diff)), l2, u) by {
                                                lemma_wl_count_push(wk, Reverse((new_time, source, diff)), l2, u);
                                            }
                                        }
                                    }
                                } else {
                                    // [D3] a summary without headroom (G3): the implication is dropped, exactness lost
                                    self.exact = Ghost(false);
                                }
                            }
                            proof { assert(entries_all.take(entries_all.len() as int) =~= entries_all); }
                            self.pushed_changes.update((location, time), diff);
                            proof {
                                // [D4] the pushed changes gained this frontier change
                                if self.exact@ && lh && self.pushed_changes.exact() {
                                    reveal(laws_hold);
                                    lemma_key_laws_location();
                                    lemma_key_laws_pair::<Location, T>();
                                    assert(tag_loc(location, chs.take(j + 1)) =~= tag_loc(location, chs.take(j)).push(((location, time), diff)));
                                    crate::ports::timely::alpha::lemma_zmset_of_push(tag_loc(location, chs.take(j)), ((location, time), diff));
                                    lemma_add_assoc(zmset_of(t0.pushed_changes@), zmset_of(tag_loc(location, chs.take(j))), ZMset::<(Location, T)>::single((location, time), diff as int));
                                }
                            }
                            proof {
                                if self.exact@ && lh {
                                    assert forall|l2: Location, u: T| #[trigger] wl_count(self.worklist@, l2, u)
                                        == wl_count(w1, l2, u) + entries_contrib::<T>(location.node, entries_all, chs.take(j + 1), l2, u) by {
                                        lemma_entries_contrib_take_push::<T>(location.node, entries_all, chs, j, l2, u);
                                    }
                                }
                            }
                        }
                        proof {
                            assert(chs.take(chs.len() as int) =~= chs);
                            Self::lemma_one_port_changed(t0, *self, location);
                            assert(self.spec_port(location).pointstamps == t0.spec_port(location).pointstamps);
                        }
                        // [D3] the antichain's exactness joins the tracker's; the trace takes the step
                        let ghost imp_now = self.spec_port(location).implications;
                        let ghost still = self.exact@ && imp_now.updates_exact() && imp_now.changes_exact();
                        self.exact = Ghost(still);
                        proof {
                            Self::lemma_close_run(t0, *self, w0, r, ksum, chs);
                            // [D4] the run's pushes are its frontier changes: the output coupling carries over
                            if lh && self.exact@ && self.pushed_changes.exact() {
                                assert(chs.take(chs.len() as int) =~= chs);
                                lemma_pushes_run(t0, *self, location, chs);
                                lemma_pushes_since_trans(*old(self), t0, *self);
                            }
                            if lh && self.exact@ && self.guarded@ {
                                // [R4] the behavior that reached t0, extended by this step
                                assert(t0.exact@ && t0.guarded@);
                                let tr = choose|tr: Seq<PConfig<T>>| #[trigger] propagate_behavior(dataflow_of(t0), tr) && tr.last() == pconfig_of(t0);
                                lemma_behavior_extend(dataflow_of(t0), tr, pconfig_of(*self));
                                assert(propagate_behavior(dataflow_of(*self), tr.push(pconfig_of(*self))));
                            }
                        }
                        let ghost t2 = *self;
                        proof {
                            assert(dataflow_of(*self) == dataflow_of(t0));
                            assert(self.refines());
                            Self::lemma_imp_same(t2, *self);
                            if lh && self.exact@ && self.pushed_changes.exact() {
                                lemma_pushes_since_same(*old(self), t2, *self);
                            }
                            // [D3] the Combined view: one propagate step of the pass's chain
                            if lh && self.exact@ {
                                assert(dataflow_of(t0) == g);
                                assert(propagate_step(g, pconfig_of(t0), pconfig_of(*self)));
                                lemma_pchain_extend(g, pchain, pconfig_of(*self));
                                pchain = pchain.push(pconfig_of(*self));
                            }
                        }
                    }
                    Port::Source(port_index) => {
                        let ghost targets_all = self.edges.spec_entries(location.node as int, port_index as int);
                        let changes =
                        self.per_operator[location.node]
                            .sources[port_index]
                            .implications
                            .update_iter(crate::ports::timely::shims::collections::once((time, diff))); // [port, D2, T3] `update_iter` takes an `Iterator`; `Some(x).into_iter()` has no vstd spec
                        let ghost chs = vstd::std_specs::iter::IteratorSpec::remaining(&changes);
                        proof {
                            assert(targets_all == t0.edges.spec_entries(location.node as int, port_index as int));
                            assert forall|l2: Location, u: T| #[trigger] edges_contrib(targets_all, chs.take(0), l2, u) == 0 by {
                                assert(chs.take(0) =~= Seq::<(T, i64)>::empty());
                                lemma_edges_contrib_empty(targets_all, l2, u);
                            }
                        }
                        for ch in it: changes
                            invariant
                                self.output_changes@.len() == old(self).output_changes@.len(),
                self.output_changes == old(self).output_changes, self.target_summaries == old(self).target_summaries, self.source_summaries == old(self).source_summaries,
                                Self::frame_parts(shape, self.nodes, self.edges, self.target_summaries, self.source_summaries, self.output_changes, self.target_changes, self.source_changes, self.pushed_changes, self.worklist),
                                Self::loc_ok(shape, location),
                                location.port == Port::Source(port_index),
                                self.nodes == t0.nodes, self.edges == t0.edges, self.guarded == t0.guarded,
                                self.exact@ ==> ex1, lh == laws_hold::<T>(),
                                targets_all == self.edges.spec_entries(location.node as int, port_index as int),
                                it.seq() == chs, it.index() <= chs.len(),
                                self.pushed_changes.exact() ==> t0.pushed_changes.exact(),
                                self.exact@ && lh && self.pushed_changes.exact() ==> zmset_of(self.pushed_changes@) == zmset_of(t0.pushed_changes@).add(zmset_of(tag_loc(location, chs.take(it.index())))),
                                self.exact@ && lh ==> forall|l2: Location, u: T| #[trigger] wl_count(self.worklist@, l2, u)
                                    == wl_count(w1, l2, u) + edges_contrib(targets_all, chs.take(it.index()), l2, u),
                        {
                            let (time, diff) = ch;
                            let ghost j = it.index();
                            let ghost wj = self.worklist@;
                            let ghost exj = self.exact@;
                            let ghost pj = self.pushed_changes;
                            let targets = self.edges.get2(location.node, port_index);
                            proof {
                                assert(self.edges == t0.edges);
                                assert(targets@ == self.edges.spec_entries(location.node as int, port_index as int));
                                assert(targets@ == targets_all);
                                assert(j < chs.len());
                                assert(ch == chs[j]);
                                if self.exact@ && lh {
                                    assert forall|l2: Location, u: T| #[trigger] edges_contrib(targets_all.take(0), seq![(time, diff)], l2, u) == 0 by {
                                        assert(targets_all.take(0) =~= Seq::<Target>::empty());
                                    }
                                }
                            }
                            for k in 0..targets.len()
                                invariant
                                    self.output_changes@.len() == old(self).output_changes@.len(),
                self.output_changes == old(self).output_changes, self.target_summaries == old(self).target_summaries, self.source_summaries == old(self).source_summaries,
                                    Self::frame_parts(shape, self.nodes, self.edges, self.target_summaries, self.source_summaries, self.output_changes, self.target_changes, self.source_changes, self.pushed_changes, self.worklist),
                                    Self::loc_ok(shape, location),
                                    location.port == Port::Source(port_index),
                                    self.nodes == t0.nodes, self.edges == t0.edges, self.guarded == t0.guarded,
                                    self.exact@ ==> exj, exj ==> ex1, lh == laws_hold::<T>(),
                                    self.pushed_changes == pj,
                                    targets@ == self.edges.spec_entries(location.node as int, port_index as int),
                                    targets@ == targets_all,
                                    self.exact@ && lh ==> forall|l2: Location, u: T| #[trigger] wl_count(self.worklist@, l2, u)
                                        == wl_count(wj, l2, u) + edges_contrib(targets_all.take(k as int), seq![(time, diff)], l2, u),
                            {
                                let new_target = &targets[k];
                                assert(*new_target == self.edges.spec_entries(location.node as int, port_index as int)[k as int]);
                                assert(Self::target_ok(shape, *new_target));
                                let ghost wk = self.worklist@;
                                let pushed = Reverse((
                                    clone_of(&time),
                                    Location::from(*new_target),
                                    diff,
                                ));
                                self.worklist.push(pushed);
                                proof {
                                    if self.exact@ && lh {
                                        assert forall|l2: Location, u: T| #[trigger] wl_count(self.worklist@, l2, u)
                                            == wl_count(wj, l2, u) + edges_contrib(targets_all.take(k + 1), seq![(time, diff)], l2, u) by {
                                            lemma_wl_count_push(wk, pushed, l2, u);
                                            lemma_edges_contrib_take_step(targets_all, k as int, (time, diff), l2, u);
                                        }
                                    }
                                }
                            }
                            proof { assert(targets_all.take(targets_all.len() as int) =~= targets_all); }
                            self.pushed_changes.update((location, time), diff);
                            proof {
                                // [D4] the pushed changes gained this frontier change
                                if self.exact@ && lh && self.pushed_changes.exact() {
                                    reveal(laws_hold);
                                    lemma_key_laws_location();
                                    lemma_key_laws_pair::<Location, T>();
                                    assert(tag_loc(location, chs.take(j + 1)) =~= tag_loc(location, chs.take(j)).push(((location, time), diff)));
                                    crate::ports::timely::alpha::lemma_zmset_of_push(tag_loc(location, chs.take(j)), ((location, time), diff));
                                    lemma_add_assoc(zmset_of(t0.pushed_changes@), zmset_of(tag_loc(location, chs.take(j))), ZMset::<(Location, T)>::single((location, time), diff as int));
                                }
                            }
                            proof {
                                if self.exact@ && lh {
                                    assert forall|l2: Location, u: T| #[trigger] wl_count(self.worklist@, l2, u)
                                        == wl_count(w1, l2, u) + edges_contrib(targets_all, chs.take(j + 1), l2, u) by {
                                        lemma_edges_contrib_take_push(targets_all, chs, j, l2, u);
                                    }
                                }
                            }
                        }
                        proof {
                            assert(chs.take(chs.len() as int) =~= chs);
                            Self::lemma_one_port_changed(t0, *self, location);
                            assert(self.spec_port(location).pointstamps == t0.spec_port(location).pointstamps);
                        }
                        // [D3] the antichain's exactness joins the tracker's; the trace takes the step
                        let ghost imp_now = self.spec_port(location).implications;
                        let ghost still = self.exact@ && imp_now.updates_exact() && imp_now.changes_exact();
                        self.exact = Ghost(still);
                        proof {
                            Self::lemma_close_run(t0, *self, w0, r, ksum, chs);
                            // [D4] the run's pushes are its frontier changes: the output coupling carries over
                            if lh && self.exact@ && self.pushed_changes.exact() {
                                assert(chs.take(chs.len() as int) =~= chs);
                                lemma_pushes_run(t0, *self, location, chs);
                                lemma_pushes_since_trans(*old(self), t0, *self);
                            }
                            if lh && self.exact@ && self.guarded@ {
                                // [R4] the behavior that reached t0, extended by this step
                                assert(t0.exact@ && t0.guarded@);
                                let tr = choose|tr: Seq<PConfig<T>>| #[trigger] propagate_behavior(dataflow_of(t0), tr) && tr.last() == pconfig_of(t0);
                                lemma_behavior_extend(dataflow_of(t0), tr, pconfig_of(*self));
                                assert(propagate_behavior(dataflow_of(*self), tr.push(pconfig_of(*self))));
                            }
                        }
                        let ghost t2 = *self;
                        proof {
                            assert(dataflow_of(*self) == dataflow_of(t0));
                            assert(self.refines());
                            Self::lemma_imp_same(t2, *self);
                            if lh && self.exact@ && self.pushed_changes.exact() {
                                lemma_pushes_since_same(*old(self), t2, *self);
                            }
                            // [D3] the Combined view: one propagate step of the pass's chain
                            if lh && self.exact@ {
                                assert(dataflow_of(t0) == g);
                                assert(propagate_step(g, pconfig_of(t0), pconfig_of(*self)));
                                lemma_pchain_extend(g, pchain, pconfig_of(*self));
                                pchain = pchain.push(pconfig_of(*self));
                            }
                        }
                    },
                };
            } else {
                // [D3] a run with total zero: the counts are as before, a stutter of the spec
                proof {
                    Self::lemma_structural_frame(t0, *self);
                    assert(dataflow_of(*self) == dataflow_of(t0));
                    if lh && self.exact@ && self.guarded@ {
                        assert(ksum == 0);
                        Self::lemma_pconfig_frame(t0, *self);
                        assert(self.reachable()); // [R4] the same configuration, the same witness
                    }
                    if lh && self.exact@ {
                        Self::lemma_pconfig_frame(t0, *self);
                    }
                    assert(self.refines());
                    // [D4] no run: neither the pushed changes nor the implications moved
                    Self::lemma_imp_same(t0, *self);
                    if lh && self.exact@ && self.pushed_changes.exact() {
                        lemma_pushes_since_same(*old(self), t0, *self);
                    }
                }
            }
        }
        proof {
            if lh && self.exact@ {
                lemma_all_work_empty(*self);
                assert(spec_propagate_all(g, pconfig_of(*old(self)), pconfig_of(*self))) by {
                    assert(propagate_chain(g, pchain) && pchain[0] == pconfig_of(*old(self)) && pchain.last() == pconfig_of(*self) && all_work_empty(pconfig_of(*self)));
                }
            }
        }
    }

    /// [D3] One worklist run closed: `t2` is `t0` after the run's pops, the implications' update
    /// at the run's location and the pushes — a `next_propagate` step of the spec (while exact and
    /// guarded, for a lawful type). `w0` is `t0`'s worklist, `r` the popped minimum, `ksum` the run's
    /// exact total, `chs` the drained frontier changes.
    #[verifier::spinoff_prover]
    proof fn lemma_close_run(t0: Self, t2: Self, w0: Seq<Reverse<(T, Location, i64)>>, r: (T, Location, i64), ksum: int, chs: Seq<(T, i64)>)
        requires
            t0.refines(),
            t2.nodes == t0.nodes, t2.edges == t0.edges,
            Self::shape_of(t2.per_operator@) == Self::shape_of(t0.per_operator@),
            w0 == t0.worklist@,
            Self::loc_ok(t0.shape(), r.1),
            // the run
            laws_hold::<T>() ==> wl_count(w0, r.1, r.0) == ksum && min_of(r, w0),
            t2.exact@ ==> ksum != 0,
            // the one antichain changed: its pointstamps as before, its implications' updates extended
            t2.spec_port(r.1).pointstamps == t0.spec_port(r.1).pointstamps,
            forall|l: Location| Self::loc_ok(t0.shape(), l) && l != r.1 ==> #[trigger] t2.spec_port(l) == t0.spec_port(l),
            t2.exact@ && laws_hold::<T>() ==> {
                let imp = t2.spec_port(r.1).implications;
                let imp0 = t0.spec_port(r.1).implications;
                &&& imp.updates_exact() && imp.changes_exact()
                &&& zmset_of(imp.spec_updates()) == zmset_of(imp0.spec_updates() + seq![(r.0, ksum as i64)])
                &&& zmset_of(chs) == zmset_of(imp0.spec_changes()).add(frontier_changes(po_of::<T>(), zmset_of(imp.spec_updates()), zmset_of(imp0.spec_updates())))
                &&& imp0.spec_changes().len() == 0
                &&& ksum as i64 as int == ksum
            },
            // the worklist lost the run and gained its pushes
            t2.exact@ && laws_hold::<T>() ==> forall|l2: Location, u: T| #[trigger] wl_count(t2.worklist@, l2, u)
                == wl_count(w0, l2, u) - (if l2 == r.1 && u == r.0 { ksum } else { 0 }) + run_contrib(t0, r.1, chs, l2, u),
        ensures
            structural(t2), dataflow_of(t2) == dataflow_of(t0),
            laws_hold::<T>() && t2.exact@ ==> next_propagate(dataflow_of(t0), pconfig_of(t0), pconfig_of(t2), loc_index(t0.shape(), r.1), r.0),
            // [D4] the drained changes are the implications' frontier delta; the other ports' implications are as before
            laws_hold::<T>() && t2.exact@ ==> zmset_of(chs) == frontier_changes(po_of::<T>(), imp_at(t2, r.1), imp_at(t0, r.1)),
            forall|l: Location| Self::loc_ok(t0.shape(), l) && l != r.1 ==> #[trigger] imp_at(t2, l) == imp_at(t0, l),
            laws_hold::<T>() && t2.exact@ ==> next(dataflow_of(t0), pconfig_of(t0), pconfig_of(t2)),
    {
        assert(t2.shape() == t0.shape());
        Self::lemma_structural_frame(t0, t2);
        if laws_hold::<T>() && t2.exact@ {
            lemma_laws_antichain::<T>();
            let shape = t0.shape();
            let location = r.1;
            let time = r.0;
            let imp = t2.spec_port(location).implications;
            let imp0 = t0.spec_port(location).implications;
            Self::lemma_port_frame(t0, t2, location);
            // the implications gained (time, ksum)
            lemma_zmset_of_add(imp0.spec_updates(), seq![(time, ksum as i64)]);
            lemma_zmset_of_singleton((time, ksum as i64));
            assert(imp_at(t2, location) == imp_at(t0, location).add(ZMset::single(time, ksum)));
            // the drained changes are the frontier's delta (no pending changes before)
            assert(imp0.spec_changes() =~= Seq::<(T, i64)>::empty());
            let fc = frontier_changes(po_of::<T>(), zmset_of(imp.spec_updates()), zmset_of(imp0.spec_updates()));
            lemma_sub_wf(crate::protocol::Timely::propagate::frontier_mset(po_of::<T>(), zmset_of(imp.spec_updates())), crate::protocol::Timely::propagate::frontier_mset(po_of::<T>(), zmset_of(imp0.spec_updates())));
            lemma_add_comm(ZMset::<T>::empty(), fc);
            lemma_add_empty(fc);
            assert(zmset_of(chs) == fc);
            // minimality over the worklist before the run
            assert forall|l2: Location, t2x: T| Self::loc_ok(shape, l2) && #[trigger] wl_count(w0, l2, t2x) != 0
                implies !po_of::<T>().lt(t2x, time) by {
                lemma_min_minimality(r, w0, l2, t2x);
            }
            lemma_propagate_step::<T>(t0, t2, location, time, ksum, chs);
            let loc = loc_index(shape, location);
            assert(next_propagate(dataflow_of(t0), pconfig_of(t0), pconfig_of(t2), loc, time));
        }
    }

    /// [port, D2] The logging branch at the head of `propagate_all`, verbatim; trusted (G7).
    /// `iter()` compacts the batches, which keeps them well-formed and changes nothing else
    /// the proof tracks.
    #[verifier::external_body]
    fn log_changes(&mut self)
        requires old(self).wf(),
        ensures *self == *old(self),
    {
        if let Some(logger) = &mut self.logger {
            let target_changes =
            self.target_changes
                .iter()
                .map(|((target, time), diff)| (target.node, target.port, time, *diff));
            logger.log_target_updates(target_changes);
            let source_changes =
            self.source_changes
                .iter()
                .map(|((source, time), diff)| (source.node, source.port, time, *diff));
            logger.log_source_updates(source_changes);
        }
    }

    /// Implications of maintained capabilities projected to each output.
    // [port, D2, T3] `&mut v[..]` (a `RangeFull` index) has no vstd spec: `as_mut_slice`.
    pub fn pushed_output(&mut self) -> &mut [ChangeBatch<T>] {
        self.output_changes.as_mut_slice()
    }

    /// A mutable reference to the pushed results of changes.
    /// [port, D2] The three steps `pushed().0.drain()` performs, as tracker methods (the subgraph
    /// reads the pushed changes in place while it also reads operator states): compact, read, clear.
    pub fn pushed_compact(&mut self)
        requires old(self).wf(),
        ensures self.wf(), self.shape() == old(self).shape(), self.spec_outputs() == old(self).spec_outputs(),
            Self::same_view(*old(self), *self), old(self).refines() ==> self.refines(),
            self.spec_target_changes() == old(self).spec_target_changes(), self.spec_source_changes() == old(self).spec_source_changes(), self.pending_exact() == old(self).pending_exact(),
            // [D4] the pushed changes' multiset is kept (while exact), the per-operator state untouched
            self.pushed_exact() == old(self).pushed_exact(), self.spec_per_operator() == old(self).spec_per_operator(),
            key_laws::<(Location, T)>() && self.pushed_exact() ==> zmset_of(self.spec_pushed()) == zmset_of(old(self).spec_pushed()),
    {
        self.pushed_changes.compact();
        proof { Self::lemma_batches_only(*old(self), *self); }
    }

    pub fn pushed_entries(&self) -> (r: &SmallVec<[((Location, T), i64); 2]>)
        requires self.wf(),
        ensures r@ == self.spec_pushed(),
            forall|i: int| 0 <= i < r@.len() ==> Self::loc_ok(self.shape(), (#[trigger] r@[i]).0.0),
    {
        self.pushed_changes.unstable_internal_updates()
    }

    pub fn pushed_clear(&mut self)
        requires old(self).wf(),
        ensures self.wf(), self.shape() == old(self).shape(), self.spec_outputs() == old(self).spec_outputs(),
            Self::same_view(*old(self), *self), old(self).refines() ==> self.refines(),
            self.spec_target_changes() == old(self).spec_target_changes(), self.spec_source_changes() == old(self).spec_source_changes(), self.pending_exact() == old(self).pending_exact(),
            // [D4] nothing pushed any more, the per-operator state untouched
            self.spec_pushed().len() == 0, self.spec_per_operator() == old(self).spec_per_operator(),
    {
        self.pushed_changes.clear();
        proof { Self::lemma_batches_only(*old(self), *self); }
    }

    /// [port, D2] `pushed_output()[output].drain()` as one method (the tracker stays well-formed).
    pub fn drain_output_at<'a>(&'a mut self, output: usize) -> (d: crate::ports::timely::shims::smallvec::Drain<'a, [(T, i64); 2]>)
        requires old(self).wf(), output < old(self).spec_outputs(),
        ensures self.wf(), self.shape() == old(self).shape(), self.spec_outputs() == old(self).spec_outputs(),
            vstd::std_specs::iter::IteratorSpec::decrease(&d) is Some,
            // [D3] the view's parts are untouched (the caller re-establishes `refines` with
            // `lemma_view_frame` once the drain is consumed; the borrow forbids it here)
            self.spec_per_operator() == old(self).spec_per_operator(), self.spec_worklist() == old(self).spec_worklist(),
            self.spec_nodes() == old(self).spec_nodes(), self.spec_edges() == old(self).spec_edges(),
            self.spec_exact() == old(self).spec_exact(), self.spec_guarded() == old(self).spec_guarded(),
            self.spec_target_changes() == old(self).spec_target_changes(), self.spec_source_changes() == old(self).spec_source_changes(), self.pending_exact() == old(self).pending_exact(),
            self.spec_pushed() == old(self).spec_pushed(), self.pushed_exact() == old(self).pushed_exact(),
            // [D7] the output's batch is handed out whole (its multiset, while exact) and left empty;
            // the other batches and the tables are as they were
            vstd::std_specs::iter::IteratorSpec::obeys_prophetic_iter_laws(&d),
            self.spec_out_batch(output as int).len() == 0,
            forall|o: int| 0 <= o < self.spec_outputs() && o != output as int ==> #[trigger] self.spec_out_batch(o) == old(self).spec_out_batch(o),
            forall|o: int| 0 <= o < self.spec_outputs() ==> #[trigger] self.spec_out_exact_at(o) == old(self).spec_out_exact_at(o),
            same_tables(*old(self), *self), self.spec_tsums() == old(self).spec_tsums(), self.spec_ssums() == old(self).spec_ssums(),
            old(self).spec_out_exact_at(output as int) && key_laws::<T>() ==> zmset_of(vstd::std_specs::iter::IteratorSpec::remaining(&d)) == zmset_of(old(self).spec_out_batch(output as int)),
    {
        self.output_changes[output].drain()
    }

    pub fn pushed(&mut self) -> (&mut ChangeBatch<(Location, T)>, &[PerOperator<T>]) {
        (&mut self.pushed_changes, &self.per_operator)
    }

    /// Reveals per-operator frontier state.
    pub fn node_state(&self, index: usize) -> (r: &PerOperator<T>)
        requires index < self.shape().len(),
        ensures *r == self.spec_operator(index as int),
    {
        &self.per_operator[index]
    }

    /// Indicates if pointstamp is in the scope-wide frontier.
    ///
    /// Such a pointstamp would, if removed from `self.pointstamps`, cause a change
    /// to `self.implications`, which is what we track for per operator input frontiers.
    /// If the above do not hold, then its removal either 1. shouldn't be possible,
    /// or 2. will not affect the output of `self.implications`.
    pub fn is_global(&self, location: Location, time: &T) -> bool
        requires self.wf(), Self::loc_ok(self.shape(), location),
    {
        match location.port {
            Port::Target(port) => self.per_operator[location.node].targets[port].is_global(time),
            Port::Source(port) => self.per_operator[location.node].sources[port].is_global(time),
        }
    }
}

} // verus!

verus! {

/// A sorted map maintained as a single vector of power-of-two sorted runs.
///
/// The vector's length always reveals the run structure: the binary
/// representation of the length, read from the high bit down, gives the
/// sizes of the sorted runs in order. Adjacent runs may in fact be parts
/// of larger sorted runs, but we make no attempt to claim those wins.
///
/// Keys are distinct across all runs. Novel keys are introduced by
/// re-sorting the suffix whose run structure their addition changes, as
/// in binary addition. Each element is re-sorted at most logarithmically
/// often (so `O(n log^2 n)` comparisons in total, a log factor more than
/// merging would cost, for much less code), and lookups visit at most
/// logarithmically many runs.
// [port, D4, T20] A performance structure, trusted under a map contract (its run structure is its own
// invariant, not the proof's): `position` finds a present key's entry (or finds none), `insert_batch`
// adds the batch's entries, `into_sorted` returns the entries. The proof never needs the keys distinct.
struct BinaryRuns<K, V> { entries: Vec<(K, V)> }

impl<K: Ord, V> BinaryRuns<K, V> {
    fn new() -> (r: Self)
        ensures r.entries@.len() == 0,
    {
        Self { entries: Vec::new() }
    }

    /// `get_mut`, as the position of the key's entry (the caller indexes `entries`).
    #[verifier::external_body]
    fn position(&self, key: &K) -> (r: Option<usize>)
        ensures r is Some ==> r.unwrap() < self.entries@.len() && self.entries@[r.unwrap() as int].0 == *key,
    {
        let mut position = None;
        let mut offset = 0;
        for bit in (0..usize::BITS).rev() {
            let size = 1usize << bit;
            if self.entries.len() & size != 0 {
                let run = &self.entries[offset .. offset + size];
                if let Ok(index) = run.binary_search_by(|(k, _)| k.cmp(key)) {
                    position = Some(offset + index);
                    break;
                }
                offset += size;
            }
        }
        position
    }

    /// Introduces a batch of keys distinct from each other and from those present.
    #[verifier::external_body]
    fn insert_batch(&mut self, batch: Vec<(K, V)>)
        ensures self.entries@.to_multiset() == old(self).entries@.to_multiset().add(batch@.to_multiset()),
    {
        if batch.is_empty() { return; }
        let total = self.entries.len() + batch.len();
        // Runs at the leading bits on which the lengths agree are unaffected; mask
        // away the highest differing bit (the xor is non-zero) and below.
        let stable = total & !(usize::MAX >> (self.entries.len() ^ total).leading_zeros());
        self.entries.extend(batch);
        self.entries[stable..].sort_unstable_by(|x, y| x.0.cmp(&y.0));
    }

    /// Merges all runs into one sorted vector.
    #[verifier::external_body]
    fn into_sorted(self) -> (r: Vec<(K, V)>)
        ensures r@.to_multiset() == self.entries@.to_multiset(),
            // [D7] sorted by key (the `sort_unstable_by` on `cmp`)
            forall|i: int, j: int| 0 <= i < j < r@.len() ==> (#[trigger] r@[i]).0.cmp_spec(&(#[trigger] r@[j]).0) != core::cmp::Ordering::Greater,
    {
        let mut entries = self.entries;
        entries.sort_unstable_by(|x, y| x.0.cmp(&y.0));
        entries
    }
}

/// [D7] In a list sorted by `(location, output)`, a location's entries are contiguous: an entry
/// between two at the same location is at that location (lexicographic order and antisymmetry).
proof fn lemma_sorted_contiguous<V>(s: Seq<((Location, usize), V)>, i: int, j: int, k: int)
    requires
        key_laws::<Location>(), key_laws::<usize>(),
        forall|a: int, b: int| 0 <= a < b < s.len() ==> (#[trigger] s[a]).0.cmp_spec(&(#[trigger] s[b]).0) != core::cmp::Ordering::Greater,
        0 <= i < j < k < s.len(), s[i].0.0 == s[k].0.0,
    ensures s[j].0.0 == s[i].0.0,
{
    let l = s[i].0.0;
    let m = s[j].0.0;
    assert(s[i].0.cmp_spec(&s[j].0) != core::cmp::Ordering::Greater);
    assert(s[j].0.cmp_spec(&s[k].0) != core::cmp::Ordering::Greater);
    assert(l.cmp_spec(&m) != core::cmp::Ordering::Greater);
    assert(m.cmp_spec(&l) != core::cmp::Ordering::Greater);
    if l.cmp_spec(&m) == core::cmp::Ordering::Less {
        assert(m.cmp_spec(&l) == core::cmp::Ordering::Greater);
    }
}

/// [D7] The rows built from the first `si` sorted entries have distinct locations, each an
/// entry's already read, the last row's the entry just before `si` (opaque: revealed in the two
/// step lemmas below only).
#[verifier::opaque]
pub open spec fn rows_locs_ok<V, R>(sorted0: Seq<((Location, usize), V)>, si: int, rows: Seq<(Location, R)>) -> bool {
    &&& forall|r1: int, r2: int| 0 <= r1 < r2 < rows.len() ==> (#[trigger] rows[r1]).0 != (#[trigger] rows[r2]).0
    &&& (si == 0 <==> rows.len() == 0)
    &&& si > 0 ==> rows.last().0 == sorted0[si - 1].0.0
    &&& forall|r: int| 0 <= r < rows.len() ==> exists|i: int| 0 <= i < si && #[trigger] sorted0[i].0.0 == (#[trigger] rows[r]).0
}

pub open spec fn sorted_by_key<V>(s: Seq<((Location, usize), V)>) -> bool {
    forall|a: int, c: int| 0 <= a < c < s.len() ==> (#[trigger] s[a]).0.cmp_spec(&(#[trigger] s[c]).0) != core::cmp::Ordering::Greater
}

/// The entry joins the last row (same location): the rows' locations are as before.
proof fn lemma_rows_locs_append<V, R>(sorted0: Seq<((Location, usize), V)>, si: int, rows: Seq<(Location, R)>, rows2: Seq<(Location, R)>)
    requires
        rows_locs_ok(sorted0, si, rows), 0 <= si < sorted0.len(), rows.len() > 0, rows.last().0 == sorted0[si].0.0,
        rows2.len() == rows.len(), forall|r: int| 0 <= r < rows.len() ==> #[trigger] rows2[r].0 == rows[r].0,
    ensures rows_locs_ok(sorted0, si + 1, rows2),
{
    reveal(rows_locs_ok);
    assert forall|r1: int, r2: int| 0 <= r1 < r2 < rows2.len() implies (#[trigger] rows2[r1]).0 != (#[trigger] rows2[r2]).0 by {
        assert(rows2[r1].0 == rows[r1].0 && rows2[r2].0 == rows[r2].0);
    }
    assert(rows2.last().0 == rows.last().0);
    assert forall|r: int| 0 <= r < rows2.len() implies exists|i: int| 0 <= i < si + 1 && #[trigger] sorted0[i].0.0 == (#[trigger] rows2[r]).0 by {
        let i = choose|i: int| 0 <= i < si && #[trigger] sorted0[i].0.0 == rows[r].0;
        assert(sorted0[i].0.0 == rows2[r].0);
    }
}

/// The entry starts a new row (another location than the last row's): no earlier row has it,
/// since a location's entries are contiguous.
proof fn lemma_rows_locs_push<V, R>(sorted0: Seq<((Location, usize), V)>, si: int, rows: Seq<(Location, R)>, row: (Location, R))
    requires
        key_laws::<Location>(), key_laws::<usize>(), sorted_by_key(sorted0),
        rows_locs_ok(sorted0, si, rows), 0 <= si < sorted0.len(), row.0 == sorted0[si].0.0,
        rows.len() > 0 ==> rows.last().0 != row.0,
    ensures rows_locs_ok(sorted0, si + 1, rows.push(row)),
{
    reveal(rows_locs_ok);
    let rows2 = rows.push(row);
    assert forall|r: int| 0 <= r < rows.len() implies (#[trigger] rows[r]).0 != row.0 by {
        let i = choose|i: int| 0 <= i < si && #[trigger] sorted0[i].0.0 == rows[r].0;
        if rows[r].0 == row.0 {
            if i < si - 1 {
                lemma_sorted_contiguous(sorted0, i, si - 1, si);
            }
            assert(rows.last().0 == row.0);
        }
    }
    assert forall|r1: int, r2: int| 0 <= r1 < r2 < rows2.len() implies (#[trigger] rows2[r1]).0 != (#[trigger] rows2[r2]).0 by {
        assert(rows2[r1] == rows[r1]);
        if r2 < rows.len() { assert(rows2[r2] == rows[r2]); }
    }
    assert forall|r: int| 0 <= r < rows2.len() implies exists|i: int| 0 <= i < si + 1 && #[trigger] sorted0[i].0.0 == (#[trigger] rows2[r]).0 by {
        if r < rows.len() {
            let i = choose|i: int| 0 <= i < si && #[trigger] sorted0[i].0.0 == rows[r].0;
            assert(rows2[r] == rows[r]);
        } else {
            assert(sorted0[si].0.0 == rows2[r].0);
        }
    }
}

/// The rows' locations are distinct (the opaque predicate, unfolded).
proof fn lemma_rows_locs_distinct<V, R>(sorted0: Seq<((Location, usize), V)>, si: int, rows: Seq<(Location, R)>)
    requires rows_locs_ok(sorted0, si, rows),
    ensures forall|r1: int, r2: int| 0 <= r1 < r2 < rows.len() ==> (#[trigger] rows[r1]).0 != (#[trigger] rows[r2]).0,
{
    reveal(rows_locs_ok);
}

/// Determines summaries from locations to scope outputs.
///
/// Specifically, for each location whose node identifier is non-zero, we compile
/// the summaries along which they can reach each output.
///
/// Graph locations may be missing from the output, in which case they have no
/// paths to scope outputs. The result is sorted by location.
// [port, D4] Verified against the output contract (`outputs.rs`): every summary listed is a path
// sum of the builder's graph (`table_sound`). Changes to the original, each the same proposals in
// the same rounds: the builder is passed instead of its two tables (the spec reads its shape);
// the iterator chains are index loops (T3); the two pre-sorted reverse indexes are read by a
// linear scan (reverse edges) and by a direct scan of the connectivity (reverse internal
// summaries) instead of `binary_search_by_key` / `partition_point` (T19: construction-time cost
// O(n) per visit instead of O(log n)); `drain(..).peekable()` is an index loop; `mem::take` is a
// swap; `.clone()` is `clone_of`, `Default::default()` is `zero_of` (G10). The second result is
// the ghost "every `followed_by` returned `Some`" (G3), on which completeness will be conditioned.
#[verifier::exec_allows_no_decreases_clause]
fn summarize_outputs<T: Timestamp>(builder: &Builder<T>) -> (r: (Vec<(Location, PortConnectivity<T::Summary>)>, Ghost<bool>))
    requires builder_pre(*builder),
    ensures
        laws_hold::<T>() ==> table_sound(*builder, r.0@),
        laws_hold::<T>() && single_source(*builder) && node0_blank(*builder) && r.1@ ==> table_complete(*builder, r.0@),
        // [D7] one row per location (what `allocate_from`'s distribution of the rows needs)
        forall|i: int, j: int| 0 <= i < j < r.0@.len() ==> (#[trigger] r.0@[i]).0 != (#[trigger] r.0@[j]).0,
{
    let ghost b = *builder;
    let ghost g = builder_dataflow(b);
    let ghost shape = builder_shape(b);
    let ghost lh = laws_hold::<T>();
    proof { if lh && num_locations(shape) > 0 { lemma_builder_dataflow_wf(b); } }
    let ghost mut exact: bool = true;
    let ghost ss = single_source(b);

    // A reverse edge map, to allow us to walk back up the dataflow graph.
    // [port, P-1, T19] Indexed by target location (`src_of[n][p]`: the source of the edge into
    // `Target(n, p)`, the first in the builder's order), in place of the original's vector of
    // `(target, source)` pairs sorted for `binary_search_by_key`: each target should have at most
    // one source, and a lookup is an index instead of a search.
    let nn = builder.edges.len();
    let mut src_of: Vec<Vec<Option<Location>>> = Vec::new();
    for node in 0..nn
        invariant
            builder_pre(b), nn == b.edges@.len(), b == *builder,
            src_of@.len() == node,
            forall|n: int| 0 <= n < node ==> (#[trigger] src_of@[n])@.len() == b.nodes@[n]@.len(),
            forall|n: int, p: int| 0 <= n < node && 0 <= p < src_of@[n]@.len() ==> (#[trigger] src_of@[n]@[p]) is None,
    {
        let ins = builder.nodes[node].len();
        let mut row: Vec<Option<Location>> = Vec::new();
        for p in 0..ins
            invariant row@.len() == p, forall|i: int| 0 <= i < p ==> (#[trigger] row@[i]) is None,
        {
            row.push(None);
        }
        src_of.push(row);
    }
    proof { assert(src_shape(b, src_of@)); assert(src_sound(b, src_of@)); }
    for node in 0..nn
        invariant
            builder_pre(b), nn == b.edges@.len(), b == *builder,
            src_shape(b, src_of@), src_sound(b, src_of@),
            src_prefix(b, src_of@, node as int, 0, 0),
    {
        let outs = builder.edges[node].len();
        for output in 0..outs
            invariant
                builder_pre(b), nn == b.edges@.len(), b == *builder, node < nn, outs == b.edges@[node as int]@.len(),
                src_shape(b, src_of@), src_sound(b, src_of@),
                src_prefix(b, src_of@, node as int, output as int, 0),
        {
            let ts = builder.edges[node][output].len();
            for k in 0..ts
                invariant
                    builder_pre(b), nn == b.edges@.len(), b == *builder, node < nn, outs == b.edges@[node as int]@.len(), output < outs,
                    ts == b.edges@[node as int]@[output as int]@.len(),
                    src_shape(b, src_of@), src_sound(b, src_of@),
                    src_prefix(b, src_of@, node as int, output as int, k as int),
            {
                let target = builder.edges[node][output][k];
                proof {
                    assert(b.edges@[node as int]@[output as int]@.contains(target));
                    assert(builder_shape(b).len() == b.edges@.len());
                    assert(Tracker::<T>::target_ok(builder_shape(b), b.edges@[node as int]@[output as int]@[k as int]));
                    assert(b.nodes@[target.node as int]@.len() == builder_shape(b)[target.node as int].0);
                }
                if src_of[target.node][target.port].is_none() {
                    let ghost s_prev = src_of@;
                    src_of[target.node][target.port] = Some(Location { node, port: Port::Source(output) });
                    proof {
                        assert(src_of@.len() == s_prev.len());
                        assert forall|n: int| 0 <= n < src_of@.len() implies (#[trigger] src_of@[n])@.len() == b.nodes@[n]@.len() by {
                            if n != target.node as int { assert(src_of@[n] == s_prev[n]); }
                        }
                        assert forall|n: int, p: int| 0 <= n < src_of@.len() && 0 <= p < src_of@[n]@.len() && (#[trigger] src_of@[n]@[p]) is Some
                            implies rev_ok(b, (Location { node: n as usize, port: Port::Target(p as usize) }, src_of@[n]@[p].unwrap())) by {
                            if n == target.node as int && p == target.port as int {
                                assert(b.edges@[node as int]@[output as int]@.contains(Target { node: target.node, port: target.port }));
                            } else if n == target.node as int {
                                assert(src_of@[n]@[p] == s_prev[n]@[p]);
                            } else {
                                assert(src_of@[n] == s_prev[n]);
                            }
                        }
                        assert forall|n: int, q: int, k2: int| 0 <= n < b.edges@.len() && 0 <= q < b.edges@[n]@.len() && 0 <= k2 < b.edges@[n]@[q]@.len()
                            && (n < node || (n == node && q < output) || (n == node && q == output && k2 < k + 1))
                            implies src_of@[(#[trigger] b.edges@[n]@[q]@[k2]).node as int]@[b.edges@[n]@[q]@[k2].port as int] is Some by {
                            let t2 = b.edges@[n]@[q]@[k2];
                            if !(n == node && q == output && k2 == k) {
                                assert(s_prev[t2.node as int]@[t2.port as int] is Some);
                                if t2.node == target.node && t2.port == target.port {
                                } else if t2.node == target.node {
                                    assert(src_of@[t2.node as int]@[t2.port as int] == s_prev[t2.node as int]@[t2.port as int]);
                                } else {
                                    assert(src_of@[t2.node as int] == s_prev[t2.node as int]);
                                }
                            }
                        }
                    }
                }
                proof { assert(src_prefix(b, src_of@, node as int, output as int, k + 1)); }
            }
        }
    }
    proof {
        assert forall|n: int, q: int, k: int| 0 <= n < b.edges@.len() && 0 <= q < b.edges@[n]@.len() && 0 <= k < b.edges@[n]@[q]@.len()
            implies src_of@[(#[trigger] b.edges@[n]@[q]@[k]).node as int]@[b.edges@[n]@[q]@[k].port as int] is Some by {
            assert(n < nn);
        }
        assert(src_complete(b, src_of@));
    }

    // [port, P-1, T19] The reverse internal summaries, indexed by node and output (`rev_conn[n][q]`:
    // the `(input, entry)` pairs of node `n`'s connectivity naming output `q`, in increasing input
    // then entry order), in place of the original's vector sorted for `partition_point`.
    let mut rev_conn: Vec<Vec<Vec<(usize, usize)>>> = Vec::new();
    for node in 0..nn
        invariant
            builder_pre(b), nn == b.edges@.len(), b == *builder,
            rc_ok(b, rev_conn@, node as int),
    {
        let outs = builder.edges[node].len();
        let mut row: Vec<Vec<(usize, usize)>> = Vec::new();
        for q in 0..outs
            invariant row@.len() == q, forall|i: int| 0 <= i < q ==> (#[trigger] row@[i])@.len() == 0,
        {
            row.push(Vec::new());
        }
        proof { assert(row_sound(b, node as int, row@)); assert(row_complete(b, node as int, row@, 0, 0)); }
        let ins = builder.nodes[node].len();
        for p in 0..ins
            invariant
                builder_pre(b), nn == b.edges@.len(), b == *builder, node < nn,
                ins == b.nodes@[node as int]@.len(), row@.len() == b.edges@[node as int]@.len(),
                rc_ok(b, rev_conn@, node as int),
                row_sound(b, node as int, row@),
                row_complete(b, node as int, row@, p as int, 0),
        {
            let entries = builder.nodes[node][p].entries();
            let ne = entries.len();
            for j in 0..ne
                invariant
                    builder_pre(b), nn == b.edges@.len(), b == *builder, node < nn, p < ins,
                    ins == b.nodes@[node as int]@.len(), row@.len() == b.edges@[node as int]@.len(),
                    entries@ == b.nodes@[node as int]@[p as int].spec_entries(), ne == entries@.len(),
                    rc_ok(b, rev_conn@, node as int),
                    row_sound(b, node as int, row@),
                    row_complete(b, node as int, row@, p as int, j as int),
            {
                let q2 = entries[j].0;
                proof {
                    assert(b.nodes@[node as int]@[p as int].spec_entries()[j as int].0 < b.shape@[node as int].1);
                }
                let ghost r_prev = row@;
                row[q2].push((p, j));
                proof {
                    assert(row@.len() == r_prev.len());
                    assert forall|qq: int, i: int| 0 <= qq < row@.len() && 0 <= i < row@[qq]@.len() implies {
                        let pj = #[trigger] row@[qq]@[i];
                        &&& (pj.0 as int) < b.nodes@[node as int]@.len()
                        &&& (pj.1 as int) < b.nodes@[node as int]@[pj.0 as int].spec_entries().len()
                        &&& b.nodes@[node as int]@[pj.0 as int].spec_entries()[pj.1 as int].0 == qq
                    } by {
                        if qq == q2 as int {
                            if i < r_prev[qq]@.len() { assert(row@[qq]@[i] == r_prev[qq]@[i]); }
                        } else {
                            assert(row@[qq] == r_prev[qq]);
                        }
                    }
                    assert forall|p3: int, j3: int| 0 <= p3 < b.nodes@[node as int]@.len() && 0 <= j3 < b.nodes@[node as int]@[p3].spec_entries().len() && (p3 < p || (p3 == p && j3 < j + 1))
                        implies pair_listed(row@[(#[trigger] b.nodes@[node as int]@[p3].spec_entries()[j3]).0 as int]@, p3, j3) by {
                        let qq = b.nodes@[node as int]@[p3].spec_entries()[j3].0 as int;
                        if p3 == p && j3 == j {
                            let last = row@[qq]@.len() - 1;
                            assert(row@[qq]@[last] == (p, j));
                        } else {
                            assert(pair_listed(r_prev[qq]@, p3, j3));
                            let i = choose|i: int| 0 <= i < r_prev[qq]@.len() && (#[trigger] r_prev[qq]@[i]).0 as int == p3 && r_prev[qq]@[i].1 as int == j3;
                            if qq == q2 as int { assert(row@[qq]@[i] == r_prev[qq]@[i]); } else { assert(row@[qq] == r_prev[qq]); }
                        }
                    }
                }
            }
            proof {
                assert forall|p3: int, j3: int| 0 <= p3 < b.nodes@[node as int]@.len() && 0 <= j3 < b.nodes@[node as int]@[p3].spec_entries().len() && (p3 < p + 1 || (p3 == p + 1 && j3 < 0))
                    implies pair_listed(row@[(#[trigger] b.nodes@[node as int]@[p3].spec_entries()[j3]).0 as int]@, p3, j3) by {
                    if p3 == p { assert(j3 < ne); }
                }
            }
        }
        let ghost rc_prev = rev_conn@;
        rev_conn.push(row);
        proof {
            assert forall|n: int| 0 <= n < node + 1 implies (#[trigger] rev_conn@[n])@.len() == b.edges@[n]@.len() by {
                if n < node { assert(rev_conn@[n] == rc_prev[n]); }
            }
            assert forall|n: int| 0 <= n < node + 1 implies row_sound(b, n, (#[trigger] rev_conn@[n])@) by {
                if n < node { assert(rev_conn@[n] == rc_prev[n]); }
            }
            assert forall|n: int| 0 <= n < node + 1 implies row_complete(b, n, (#[trigger] rev_conn@[n])@, b.nodes@[n]@.len() as int, 0) by {
                if n < node { assert(rev_conn@[n] == rc_prev[n]); }
            }
        }
    }

    // Accumulated summaries to scope outputs, keyed by `(location, output)`.
    let mut accumulated: BinaryRuns<(Location, usize), Antichain<T::Summary>> = BinaryRuns::new();

    // Round-based (semi-naive) fixed point. Each round walks reverse edges and reverse
    // internal summaries from the triples that changed last round, and the proposals
    // that improve the accumulated antichains form the next round's work.
    // The scope may have no outputs, in which case we can do no work.
    let mut todo: Vec<(Location, usize, T::Summary)> = Vec::new();
    for node in 0..nn
        invariant
            builder_pre(b),
            nn == b.edges@.len(), b == *builder, lh == laws_hold::<T>(), g == builder_dataflow(b), shape == builder_shape(b),
            todo_locs(b, todo@),
            lh ==> todo_ok(b, todo@),
            seeds_prefix(b, todo@, node as int, 0, 0),
    {
        let outs = builder.edges[node].len();
        for output in 0..outs
            invariant
                builder_pre(b),
                nn == b.edges@.len(), b == *builder, node < nn, outs == b.edges@[node as int]@.len(),
                lh == laws_hold::<T>(), g == builder_dataflow(b), shape == builder_shape(b),
                todo_locs(b, todo@),
                lh ==> todo_ok(b, todo@),
                seeds_prefix(b, todo@, node as int, output as int, 0),
        {
            let ts = builder.edges[node][output].len();
            for k in 0..ts
                invariant
                    builder_pre(b),
                    nn == b.edges@.len(), b == *builder, node < nn, outs == b.edges@[node as int]@.len(), output < outs,
                    ts == b.edges@[node as int]@[output as int]@.len(),
                    lh == laws_hold::<T>(), g == builder_dataflow(b), shape == builder_shape(b),
                    todo_locs(b, todo@),
                    lh ==> todo_ok(b, todo@),
                    seeds_prefix(b, todo@, node as int, output as int, k as int),
            {
                let target = builder.edges[node][output][k];
                if target.node == 0 {
                    let zero: T::Summary = crate::ports::timely::shims::ghost::zero_of::<T, T::Summary>();
                    proof {
                        // the seed: the output itself, reached by the empty path
                        let l = Location { node: target.node, port: Port::Target(target.port) };
                        assert(shape.len() == b.edges@.len());
                        assert(b.edges@[node as int]@.len() == shape[node as int].1);
                        assert(Tracker::<T>::target_ok(shape, b.edges@[node as int]@[output as int]@[k as int]));
                        assert(loc_part(b, l, target.port as int));
                        if lh {
                            crate::ports::timely::outputs::lemma_builder_dataflow_wf_at(b, l);
                            lemma_loc_index_inverse(shape, l);
                            lemma_path_empty(g, loc_index(shape, l));
                            assert(sum_ok(b, l, target.port as int, zero));
                        }
                    }
                    let ghost todo_prev = todo@;
                    todo.push((Location::new_target(target.node, target.port), target.port, zero));
                    proof {
                        assert(todo@[todo@.len() - 1] == (output_loc(target.port as int), target.port, zero));
                        assert forall|n: int, q: int, k2: int| 0 <= n < b.edges@.len() && 0 <= q < b.edges@[n]@.len() && 0 <= k2 < b.edges@[n]@[q]@.len()
                            && (n < node || (n == node && q < output) || (n == node && q == output && k2 < k + 1))
                            && (#[trigger] b.edges@[n]@[q]@[k2]).node == 0
                            implies todo_has(todo@, output_loc(b.edges@[n]@[q]@[k2].port as int), b.edges@[n]@[q]@[k2].port as int, T::Summary::spec_zero()) by {
                            if n == node && q == output && k2 == k {
                                assert(b.edges@[n]@[q]@[k2] == target);
                            } else {
                                lemma_todo_has_grow(todo_prev, todo@, output_loc(b.edges@[n]@[q]@[k2].port as int), b.edges@[n]@[q]@[k2].port as int, T::Summary::spec_zero());
                            }
                        }
                    }
                }
            }
        }
    }
    proof {
        if lh && ss && exact {
            // [completeness] the seeds are on `todo`; nothing is accumulated yet
            assert forall|n: int, q: int, k: int| 0 <= n < shape.len() && 0 <= q < shape[n].1 && 0 <= k < b.edges@[n]@[q]@.len() && (#[trigger] b.edges@[n]@[q]@[k]).node == 0
                implies todo_has(todo@, output_loc(b.edges@[n]@[q]@[k].port as int), b.edges@[n]@[q]@[k].port as int, T::Summary::spec_zero()) by {
                assert(shape.len() == b.edges@.len() && shape[n].1 == b.edges@[n]@.len());
            }
            assert(seeds_closed(b, accumulated.entries@, no_props(), todo@));
            assert(acc_closed(b, accumulated.entries@, no_props(), todo@));
        }
    }

    let mut proposals: Vec<((Location, usize), T::Summary)> = Vec::new();

    // Loop until we stop discovering novel reachability paths.
    while todo.len() > 0
        invariant
            builder_pre(b),
            b == *builder, lh == laws_hold::<T>(), g == builder_dataflow(b), shape == builder_shape(b),
            src_shape(b, src_of@), src_sound(b, src_of@), src_complete(b, src_of@), rc_ok(b, rev_conn@, b.edges@.len() as int),
            proposals@.len() == 0,
            todo_locs(b, todo@),
            lh ==> todo_ok(b, todo@),
            lh ==> acc_ok(b, accumulated.entries@),
            ss == single_source(b),
            lh && ss && exact ==> acc_closed(b, accumulated.entries@, no_props(), todo@),
            lh && ss && exact ==> seeds_closed(b, accumulated.entries@, no_props(), todo@),
    {
        // Collect proposed summaries from the triples changed last round.
        let ghost exact_c = exact;
        let ntodo = todo.len();
        let mut t: usize = 0;
        while t < ntodo
            invariant
                builder_pre(b),
                t <= ntodo, ntodo == todo@.len(),
                b == *builder, lh == laws_hold::<T>(), g == builder_dataflow(b), shape == builder_shape(b),
                src_shape(b, src_of@), src_sound(b, src_of@), src_complete(b, src_of@), rc_ok(b, rev_conn@, b.edges@.len() as int),
                todo_locs(b, todo@), props_locs(b, proposals@),
                lh ==> todo_ok(b, todo@),
                lh ==> props_ok(b, proposals@),
                ss == single_source(b),
                exact ==> exact_c,
                lh && ss && exact ==> forall|i: int| 0 <= i < t ==> expanded(b, dom_of_props(proposals@), (#[trigger] todo@[i]).0, todo@[i].1 as int, todo@[i].2),
            decreases ntodo - t,
        {
            let location = todo[t].0;
            let output = todo[t].1;
            let summary = crate::ports::timely::shims::ghost::clone_of(&todo[t].2);
            let ghost ps_t = proposals@;
            let ghost exact_t = exact;
            proof {
                assert(loc_part(b, location, output as int));
                if lh { assert(sum_ok(b, location, output as int, summary)); }
            }
            match location.port {

                // This is an output port of an operator, or a scope input.
                // We want to crawl up the operator, to its inputs.
                Port::Source(q) => {
                    let n = location.node;
                    proof {
                        assert(Tracker::<T>::loc_ok(shape, location));
                        assert(n < shape.len());
                        assert(b.nodes@.len() == shape.len());
                        assert(rev_conn@[n as int]@.len() == b.edges@[n as int]@.len());
                        assert(b.edges@[n as int]@.len() == shape[n as int].1);
                    }
                    // [port, P-1, T19] the original's `partition_point` on the sorted reverse internal
                    // summaries, then `take_while` over the source's entries, as the index's list
                    let list = &rev_conn[n][q];
                    let nl = list.len();
                    proof { assert(row_sound(b, n as int, rev_conn@[n as int]@)); }
                    for i in 0..nl
                        invariant
                            builder_pre(b),
                            b == *builder, lh == laws_hold::<T>(), g == builder_dataflow(b), shape == builder_shape(b),
                            n < b.nodes@.len(), q < rev_conn@[n as int]@.len(), list@ == rev_conn@[n as int]@[q as int]@, nl == list@.len(),
                            row_sound(b, n as int, rev_conn@[n as int]@),
                            location == (Location { node: n, port: Port::Source(q) }), loc_part(b, location, output as int), sum_ok(b, location, output as int, summary) || !lh,
                            props_locs(b, proposals@),
                            lh ==> props_ok(b, proposals@),
                            ss == single_source(b),
                            exact ==> exact_t,
                            prefix_of(ps_t, proposals@),
                            lh && ss && exact ==> list_walked(b, proposals@, n as int, list@, output as int, summary, i as int),
                    {
                        let (p, j) = list[i];
                        proof {
                            let pj = rev_conn@[n as int]@[q as int]@[i as int];
                            assert(pj == (p, j));
                            assert((p as int) < b.nodes@[n as int]@.len());
                            assert((j as int) < b.nodes@[n as int]@[p as int].spec_entries().len());
                            assert(b.nodes@[n as int]@[p as int].spec_entries()[j as int].0 == q);
                        }
                        let entries = builder.nodes[n][p].entries();
                        let ops = entries[j].1.elements();
                        let nops = ops.len();
                        for m in 0..nops
                            invariant
                                builder_pre(b),
                                b == *builder, lh == laws_hold::<T>(), g == builder_dataflow(b), shape == builder_shape(b),
                                n < b.nodes@.len(), (p as int) < b.nodes@[n as int]@.len(),
                                entries@ == b.nodes@[n as int]@[p as int].spec_entries(), (j as int) < entries@.len(), entries@[j as int].0 == q,
                                ops@ == entries@[j as int].1@, nops == ops@.len(),
                                i < nl, list@[i as int] == (p, j),
                                location == (Location { node: n, port: Port::Source(q) }), loc_part(b, location, output as int), sum_ok(b, location, output as int, summary) || !lh,
                                props_locs(b, proposals@),
                                lh ==> props_ok(b, proposals@),
                                ss == single_source(b),
                                exact ==> exact_t,
                                prefix_of(ps_t, proposals@),
                                lh && ss && exact ==> list_walked(b, proposals@, n as int, list@, output as int, summary, i as int),
                                lh && ss && exact ==> elems_walked::<T>(proposals@, ops@, Location { node: n, port: Port::Target(p) }, output as int, summary, m as int),
                        {
                            match ops[m].followed_by(&summary) {
                                Some(combined) => {
                                    let ghost l1 = Location { node: n, port: Port::Target(p) };
                                    proof {
                                        // the input `(n, p)` is a location: `p` indexes the node's connectivity rows
                                        assert(b.nodes@[n as int]@.len() == shape[n as int].0);
                                        assert(Tracker::<T>::loc_ok(shape, l1));
                                        assert(loc_part(b, l1, output as int));
                                        if lh {
                                            reveal(laws_hold);
                                            crate::ports::timely::outputs::lemma_builder_dataflow_wf_at(b, l1);
                                            assert(combined == ops@[m as int].spec_followed_by(&summary));
                                            lemma_conn_summaries_mem(entries@, j as int, m as int);
                                            lemma_internal_in_graph(b, n as int, p as int, q as int, ops@[m as int]);
                                            lemma_loc_index_inverse(shape, location);
                                            lemma_is_path_sum_step(g, loc_index(shape, l1), loc_index(shape, location), loc_index(shape, output_loc(output as int)), ops@[m as int], summary);
                                            assert(sum_ok(b, l1, output as int, combined));
                                        }
                                    }
                                    let ghost ps_prev = proposals@;
                                    proposals.push(((Location::new_target(n, p), output), combined));
                                    proof {
                                        lemma_props_dom_grow(ps_prev, proposals@);
                                        if lh && ss && exact {
                                            reveal(laws_hold);
                                            let tgt = Location { node: n, port: Port::Target(p) };
                                            assert(proposals@[proposals@.len() - 1] == ((tgt, output), combined));
                                            assert(combined == ops@[m as int].spec_followed_by(&summary));
                                            assert(combined.spec_less_equal(&combined));
                                            assert(props_dom(proposals@, tgt, output as int, ops@[m as int].spec_followed_by(&summary)));
                                            assert(elems_walked::<T>(proposals@, ops@, tgt, output as int, summary, m + 1));
                                        }
                                    }
                                }
                                None => {
                                    // [D4, G3] a composition without headroom: the proposal is dropped, completeness lost
                                    proof { exact = false; }
                                }
                            }
                        }
                        proof {
                            if lh && ss && exact {
                                // [completeness] pair `i` has been walked: its elements are the antichain's
                                assert forall|i2: int, mm: int| 0 <= i2 < i + 1 && 0 <= mm < b.nodes@[n as int]@[list@[i2].0 as int].spec_entries()[list@[i2].1 as int].1@.len()
                                    implies props_dom(proposals@, Location { node: n, port: Port::Target(list@[i2].0) }, output as int,
                                        (#[trigger] b.nodes@[n as int]@[list@[i2].0 as int].spec_entries()[list@[i2].1 as int].1@[mm]).spec_followed_by(&summary)) by {
                                    if i2 == i {
                                        assert(ops@[mm] == b.nodes@[n as int]@[p as int].spec_entries()[j as int].1@[mm]);
                                    }
                                }
                                assert(list_walked(b, proposals@, n as int, list@, output as int, summary, i + 1));
                            }
                        }
                    }
                    proof {
                        if lh && ss && exact {
                            // [completeness] every listed pair walked, and every entry naming `q` is listed: the triple is expanded
                            assert(b.nodes@[n as int]@.len() == shape[n as int].0);
                            assert(row_complete(b, n as int, rev_conn@[n as int]@, b.nodes@[n as int]@.len() as int, 0));
                            assert forall|p2: int, op: T::Summary| 0 <= p2 < shape[n as int].0
                                && #[trigger] conn_summaries(b.nodes@[n as int]@[p2].spec_entries(), q as int).contains(op)
                                implies dom_of_props(proposals@)(Location { node: n, port: Port::Target(p2 as usize) }, output as int, op.spec_followed_by(&summary)) by {
                                lemma_conn_summaries_rev(b.nodes@[n as int]@[p2].spec_entries(), q as int, op);
                                let (j2, mm) = choose|j2: int, mm: int| 0 <= j2 < b.nodes@[n as int]@[p2].spec_entries().len() && b.nodes@[n as int]@[p2].spec_entries()[j2].0 == q && 0 <= mm < b.nodes@[n as int]@[p2].spec_entries()[j2].1@.len() && #[trigger] b.nodes@[n as int]@[p2].spec_entries()[j2].1@[mm] == op;
                                assert(pair_listed(rev_conn@[n as int]@[q as int]@, p2, j2));
                                let i2 = choose|i2: int| 0 <= i2 < list@.len() && (#[trigger] list@[i2]).0 as int == p2 && list@[i2].1 as int == j2;
                                assert(b.nodes@[n as int]@[list@[i2].0 as int].spec_entries()[list@[i2].1 as int].1@[mm] == op);
                                assert(props_dom(proposals@, Location { node: n, port: Port::Target(p2 as usize) }, output as int, op.spec_followed_by(&summary)));
                            }
                            assert(expanded(b, dom_of_props(proposals@), location, output as int, summary));
                        }
                    }
                }

                // This is an input port of an operator, or a scope output.
                // We want to walk back the (unique) edge leading to it.
                Port::Target(_port) => {
                    // [port, P-1, T19] `reverse_edges.binary_search_by_key(&location, |(target, _)| *target)` as a
                    // lookup in the index by target location
                    proof {
                        assert(Tracker::<T>::loc_ok(shape, location));
                        assert(b.nodes@[location.node as int]@.len() == shape[location.node as int].0);
                    }
                    let found: Option<Location> = src_of[location.node][_port];
                    if let Some(source) = found {
                        proof {
                            assert(src_of@[location.node as int]@[_port as int] == Some(source));
                            assert(rev_ok(b, (location, source)));
                            assert(shape.len() == b.edges@.len());
                            match (location.port, source.port) {
                                (Port::Target(pp), Port::Source(qq)) => {
                                    assert(b.edges@[source.node as int]@.len() == shape[source.node as int].1);
                                    assert(Tracker::<T>::loc_ok(shape, source));
                                    assert(loc_part(b, source, output as int));
                                    if lh {
                                        crate::ports::timely::outputs::lemma_builder_dataflow_wf_at(b, source);
                                        let tg = Target { node: location.node, port: pp };
                                        let kk = choose|kk: int| 0 <= kk < b.edges@[source.node as int]@[qq as int]@.len() && b.edges@[source.node as int]@[qq as int]@[kk] == tg;
                                        lemma_edge_in_graph(b, source.node as int, qq as int, kk);
                                        lemma_loc_index_inverse(shape, location);
                                        lemma_is_path_sum_step(g, loc_index(shape, source), loc_index(shape, location), loc_index(shape, output_loc(output as int)), T::Summary::spec_zero(), summary);
                                        lemma_plus_zero(g.sm, summary);
                                        assert(sum_ok(b, source, output as int, summary));
                                    }
                                }
                                _ => { assert(false); }
                            }
                        }
                        proposals.push(((source, output), summary));
                    }
                    proof {
                        if lh && ss && exact {
                            // [completeness] the one edge into this input (single_source) has its source proposed, or there is none
                            lemma_order_po_summary::<T>();
                            reveal(crate::ports::timely::progress::frontier::order_po);
                            assert forall|n: int, q: int, k: int| 0 <= n < shape.len() && 0 <= q < shape[n].1 && 0 <= k < b.edges@[n]@[q]@.len()
                                && (#[trigger] b.edges@[n]@[q]@[k]) == (Target { node: location.node, port: _port })
                                implies dom_of_props(proposals@)(Location { node: n as usize, port: Port::Source(q as usize) }, output as int, summary) by {
                                let src2 = Location { node: n as usize, port: Port::Source(q as usize) };
                                assert(shape.len() == b.edges@.len() && shape[n].1 == b.edges@[n]@.len());
                                match found {
                                    Some(source) => {
                                        assert(src_of@[location.node as int]@[_port as int] == Some(source));
                                        assert(rev_ok(b, (location, source)));
                                        match source.port {
                                            Port::Source(sq) => {
                                                let tg = Target { node: location.node, port: _port };
                                                assert(b.edges@[source.node as int]@[sq as int]@.contains(tg));
                                                let kk = choose|kk: int| 0 <= kk < b.edges@[source.node as int]@[sq as int]@.len() && b.edges@[source.node as int]@[sq as int]@[kk] == tg;
                                                assert(b.edges@[n]@[q]@[k] == b.edges@[source.node as int]@[sq as int]@[kk]);
                                                assert(n == source.node && q == sq);
                                                assert(src2 == source);
                                                assert(proposals@[proposals@.len() - 1] == ((source, output), summary));
                                                assert(summary.spec_less_equal(&summary));
                                                assert(props_dom(proposals@, src2, output as int, summary));
                                            }
                                            Port::Target(_) => { assert(false); }
                                        }
                                    }
                                    None => {
                                        assert(src_of@[b.edges@[n]@[q]@[k].node as int]@[b.edges@[n]@[q]@[k].port as int] is Some);
                                        assert(false);
                                    }
                                }
                            }
                            assert(expanded(b, dom_of_props(proposals@), location, output as int, summary));
                        }
                    }
                }
            }
            proof {
                if lh && ss && exact {
                    // [completeness] the triples before `t` stay expanded as the proposals grow; this one is expanded now
                    assert(prefix_of(ps_t, proposals@));
                    assert forall|i: int| 0 <= i < t + 1 implies expanded(b, dom_of_props(proposals@), (#[trigger] todo@[i]).0, todo@[i].1 as int, todo@[i].2) by {
                        if i < t {
                            lemma_expanded_props_grow(b, ps_t, proposals@, todo@[i].0, todo@[i].1 as int, todo@[i].2);
                        } else {
                            assert(todo@[i].0 == location && todo@[i].1 == output && todo@[i].2 == summary);
                        }
                    }
                }
            }
            t += 1;
        }
        let ghost td0 = todo@;
        todo.clear();

        // Merge the batch of proposals into the accumulated summaries. Proposals are
        // first collapsed per key into an antichain, so that only elements novel to
        // the accumulated antichain (in an order-independent sense) seed the next round.
        // [port, D4, T3] `drain(..).peekable()` with `peek` as an index loop over the sorted list.
        let ghost props_before_sort = proposals@;
        crate::ports::timely::shims::collections::sort_unstable_by_key(&mut proposals, |e| e.0);
        proof { lemma_props_perm(b, props_before_sort, proposals@, lh); }
        let mut fresh: Vec<((Location, usize), Antichain<T::Summary>)> = Vec::new();
        proof {
            if lh && ss && exact {
                // [completeness] every accumulated triple was expanded into the antichains or was on the old `todo`,
                // hence is expanded into this round's proposals (a permutation of what the walk produced); the seeds likewise
                let acc = accumulated.entries@;
                assert forall|i: int, k: int| 0 <= i < acc.len() && 0 <= k < acc[i].1@.len() implies
                    expanded(b, dom_of_acc(acc), acc[i].0.0, acc[i].0.1 as int, #[trigger] acc[i].1@[k])
                    || expanded(b, dom_of_props(proposals@), acc[i].0.0, acc[i].0.1 as int, acc[i].1@[k])
                    || todo_has(todo@, acc[i].0.0, acc[i].0.1 as int, acc[i].1@[k]) by {
                    let l = acc[i].0.0;
                    let o = acc[i].0.1 as int;
                    let s = acc[i].1@[k];
                    if todo_has(td0, l, o, s) {
                        let t2 = choose|t2: int| 0 <= t2 < td0.len() && (#[trigger] td0[t2]).0 == l && td0[t2].1 == o && td0[t2].2 == s;
                        assert(expanded(b, dom_of_props(props_before_sort), td0[t2].0, td0[t2].1 as int, td0[t2].2));
                        lemma_expanded_props_perm(b, props_before_sort, proposals@, l, o, s);
                    } else if expanded(b, dom_of_props(no_props::<T::Summary>()), l, o, s) {
                        lemma_expanded_props_grow(b, no_props(), proposals@, l, o, s);
                    }
                }
                assert forall|n: int, q: int, k: int| 0 <= n < shape.len() && 0 <= q < shape[n].1 && 0 <= k < b.edges@[n]@[q]@.len() && (#[trigger] b.edges@[n]@[q]@[k]).node == 0
                    implies acc_dom(acc, Location { node: n as usize, port: Port::Source(q as usize) }, b.edges@[n]@[q]@[k].port as int, T::Summary::spec_zero())
                     || props_dom(proposals@, Location { node: n as usize, port: Port::Source(q as usize) }, b.edges@[n]@[q]@[k].port as int, T::Summary::spec_zero())
                     || todo_has(todo@, output_loc(b.edges@[n]@[q]@[k].port as int), b.edges@[n]@[q]@[k].port as int, T::Summary::spec_zero()) by {
                    let tg = b.edges@[n]@[q]@[k];
                    let src = Location { node: n as usize, port: Port::Source(q as usize) };
                    let o = tg.port as int;
                    if todo_has(td0, output_loc(o), o, T::Summary::spec_zero()) {
                        let t2 = choose|t2: int| 0 <= t2 < td0.len() && (#[trigger] td0[t2]).0 == output_loc(o) && td0[t2].1 == o && td0[t2].2 == T::Summary::spec_zero();
                        assert(expanded(b, dom_of_props(props_before_sort), output_loc(o), o, T::Summary::spec_zero()));
                        assert(output_loc(o) == (Location { node: tg.node, port: Port::Target(tg.port) }));
                        lemma_expanded_target(b, dom_of_props(props_before_sort), tg, o, T::Summary::spec_zero(), n, q, k);
                        lemma_props_dom_perm(props_before_sort, proposals@, src, o, T::Summary::spec_zero());
                    }
                }
                assert(acc + fresh@ =~= acc);
                assert(acc_closed(b, acc + fresh@, proposals@, todo@));
                assert(seeds_closed(b, acc + fresh@, proposals@, todo@));
            }
        }
        let np = proposals.len();
        let mut idx: usize = 0;
        while idx < np
            invariant
                builder_pre(b),
                idx <= np, np == proposals@.len(),
                b == *builder, lh == laws_hold::<T>(), g == builder_dataflow(b), shape == builder_shape(b),
                props_locs(b, proposals@), todo_locs(b, todo@),
                lh ==> props_ok(b, proposals@),
                lh ==> acc_ok(b, accumulated.entries@),
                lh ==> acc_ok(b, fresh@),
                lh ==> todo_ok(b, todo@),
                ss == single_source(b),
                lh && ss && exact ==> forall|j: int| 0 <= j < idx ==> acc_dom(accumulated.entries@ + fresh@, (#[trigger] proposals@[j]).0.0, proposals@[j].0.1 as int, proposals@[j].1),
                lh && ss && exact ==> acc_closed(b, accumulated.entries@ + fresh@, proposals@, todo@),
                lh && ss && exact ==> seeds_closed(b, accumulated.entries@ + fresh@, proposals@, todo@),
            decreases np - idx,
        {
            let ghost g0 = idx;
            let key = proposals[idx].0;
            proof { assert(loc_part(b, key.0, key.1 as int)); }
            let mut batch: Antichain<T::Summary> = Antichain::new();
            // Collapse this round's proposals for the key into one antichain.
            // (the batch's elements are proposals for `key`: the invariant of both loops below)
            let first = crate::ports::timely::shims::ghost::clone_of(&proposals[idx].1);
            let ghost prev0 = batch@;
            let ins0 = batch.insert(first);
            proof {
                if lh {
                    lemma_order_po_summary::<T>();
                    reveal(crate::ports::timely::progress::frontier::order_po);
                    Antichain::<T::Summary>::lemma_insert_dominates(prev0, batch@, first, ins0);
                    assert forall|y: int| 0 <= y < batch@.len() implies sum_ok(b, key.0, key.1 as int, #[trigger] batch@[y]) by {
                        assert(batch@[y] == first);
                    }
                }
            }
            idx += 1;
            let ghost idx_start = idx;
            while idx < np && proposals[idx].0.0 == key.0 && proposals[idx].0.1 == key.1
                invariant
                    builder_pre(b),
                    idx_start <= idx <= np, np == proposals@.len(),
                    b == *builder, lh == laws_hold::<T>(), g == builder_dataflow(b), shape == builder_shape(b),
                    lh ==> props_ok(b, proposals@),
                    lh ==> forall|y: int| 0 <= y < batch@.len() ==> sum_ok(b, key.0, key.1 as int, #[trigger] batch@[y]),
                    g0 + 1 == idx_start,
                    forall|j: int| g0 <= j < idx ==> (#[trigger] proposals@[j]).0 == key,
                    lh ==> forall|j: int| g0 <= j < idx ==> dom_in(batch@, (#[trigger] proposals@[j]).1),
                decreases np - idx,
            {
                let next = crate::ports::timely::shims::ghost::clone_of(&proposals[idx].1);
                let ghost prev = batch@;
                let ins = batch.insert(next);
                proof {
                    if lh {
                        lemma_order_po_summary::<T>();
                    reveal(crate::ports::timely::progress::frontier::order_po);
                        Antichain::<T::Summary>::lemma_insert_dominates(prev, batch@, next, ins);
                        assert forall|y: int| 0 <= y < batch@.len() implies sum_ok(b, key.0, key.1 as int, #[trigger] batch@[y]) by {
                            if prev.contains(batch@[y]) {
                                let z = choose|z: int| 0 <= z < prev.len() && prev[z] == batch@[y];
                            }
                        }
                        // [completeness] the group's proposals so far stay dominated by the batch
                        lemma_batch_step(prev, batch@, next, proposals@, g0 as int, idx as int);
                    }
                }
                idx += 1;
            }
            match accumulated.position(&key) {
                Some(pos) => {
                    let elems = batch.elements();
                    let nb = elems.len();
                    let ghost acc_g = accumulated.entries@;
                    let ghost todo_g = todo@;
                    proof { if lh { lemma_order_po_summary::<T>(); lemma_acc_refl(acc_g + fresh@, todo_g); } }
                    for e in 0..nb
                        invariant
                            builder_pre(b),
                            nb == elems@.len(), elems@ == batch@, pos < accumulated.entries@.len(), accumulated.entries@[pos as int].0 == key,
                            b == *builder, lh == laws_hold::<T>(), g == builder_dataflow(b), shape == builder_shape(b),
                            loc_part(b, key.0, key.1 as int), todo_locs(b, todo@),
                            lh ==> forall|y: int| 0 <= y < batch@.len() ==> sum_ok(b, key.0, key.1 as int, #[trigger] batch@[y]),
                            lh ==> acc_ok(b, accumulated.entries@),
                            lh ==> todo_ok(b, todo@),
                            accumulated.entries@.len() == acc_g.len(),
                            forall|i: int| 0 <= i < acc_g.len() && i != pos ==> #[trigger] accumulated.entries@[i] == acc_g[i],
                            prefix_of(todo_g, todo@),
                            lh ==> forall|e2: int| 0 <= e2 < e ==> dom_in(accumulated.entries@[pos as int].1@, #[trigger] elems@[e2]),
                            lh ==> acc_covered(acc_g + fresh@, accumulated.entries@ + fresh@),
                            lh ==> elems_from(accumulated.entries@ + fresh@, acc_g + fresh@, todo@),
                    {
                        let ghost prev = accumulated.entries@[pos as int].1@;
                        let ghost acc_before = accumulated.entries@;
                        let inserted = accumulated.entries[pos].1.insert_ref(&elems[e]);
                        proof {
                            if lh {
                                lemma_order_po_summary::<T>();
                    reveal(crate::ports::timely::progress::frontier::order_po);
                                Antichain::<T::Summary>::lemma_insert_dominates(prev, accumulated.entries@[pos as int].1@, elems@[e as int], inserted);
                                assert forall|i: int, k: int| 0 <= i < accumulated.entries@.len() && 0 <= k < accumulated.entries@[i].1@.len()
                                    implies sum_ok(b, accumulated.entries@[i].0.0, accumulated.entries@[i].0.1 as int, #[trigger] accumulated.entries@[i].1@[k]) by {
                                    if i == pos {
                                        if prev.contains(accumulated.entries@[i].1@[k]) {
                                            let z = choose|z: int| 0 <= z < prev.len() && prev[z] == accumulated.entries@[i].1@[k];
                                            assert(sum_ok(b, acc_before[i].0.0, acc_before[i].0.1 as int, acc_before[i].1@[z]));
                                        }
                                    } else {
                                        assert(accumulated.entries@[i] == acc_before[i]);
                                    }
                                }
                            }
                        }
                        let ghost todo_prev = todo@;
                        if inserted {
                            todo.push((key.0, key.1, crate::ports::timely::shims::ghost::clone_of(&elems[e])));
                        }
                        proof {
                            if lh {
                                // [completeness] the insert covers the old antichain; its new element is on `todo`
                                lemma_order_po_summary::<T>();
                                lemma_insert_covered(acc_g, acc_before, accumulated.entries@, fresh@, pos as int, prev);
                                lemma_insert_provenance(acc_g, acc_before, accumulated.entries@, fresh@, pos as int, key, prev, elems@[e as int], inserted, todo_prev, todo@);
                                lemma_insert_elems(prev, accumulated.entries@[pos as int].1@, elems@[e as int], elems@, e as int);
                            }
                        }
                    }
                    proof {
                        if lh && ss && exact {
                            // [completeness] the group is merged: the closure facts carry over, and its proposals are dominated at `pos`
                            lemma_order_po_summary::<T>();
                            reveal(crate::ports::timely::progress::frontier::order_po);
                            let a1 = acc_g + fresh@;
                            let a2 = accumulated.entries@ + fresh@;
                            lemma_closed_transfer(b, a1, a2, proposals@, todo_g, todo@);
                            assert forall|j: int| 0 <= j < idx implies acc_dom(a2, (#[trigger] proposals@[j]).0.0, proposals@[j].0.1 as int, proposals@[j].1) by {
                                if j < g0 {
                                    lemma_acc_dom_mono(a1, a2, proposals@[j].0.0, proposals@[j].0.1 as int, proposals@[j].1);
                                } else {
                                    let y = choose|y: int| 0 <= y < batch@.len() && (#[trigger] batch@[y]).spec_less_equal(&proposals@[j].1);
                                    let z = choose|z: int| 0 <= z < accumulated.entries@[pos as int].1@.len() && (#[trigger] accumulated.entries@[pos as int].1@[z]).spec_less_equal(&elems@[y]);
                                    assert(a2[pos as int] == accumulated.entries@[pos as int]);
                                    assert(a2[pos as int].1@[z].spec_less_equal(&proposals@[j].1));
                                    assert(proposals@[j].0 == key);
                                }
                            }
                        }
                    }
                }
                None => {
                    let ghost bat = batch@;
                    let ghost todo_g = todo@;
                    let elems = batch.elements();
                    let nb = elems.len();
                    for e in 0..nb
                        invariant
                            builder_pre(b),
                            nb == elems@.len(), elems@ == batch@,
                            b == *builder, lh == laws_hold::<T>(),
                            loc_part(b, key.0, key.1 as int), todo_locs(b, todo@),
                            lh ==> forall|y: int| 0 <= y < batch@.len() ==> sum_ok(b, key.0, key.1 as int, #[trigger] batch@[y]),
                            lh ==> todo_ok(b, todo@),
                            elems@ == bat,
                            prefix_of(todo_g, todo@),
                            forall|e2: int| 0 <= e2 < e ==> todo_has(todo@, key.0, key.1 as int, #[trigger] bat[e2]),
                    {
                        let ghost todo_prev = todo@;
                        todo.push((key.0, key.1, crate::ports::timely::shims::ghost::clone_of(&elems[e])));
                        proof {
                            assert forall|e2: int| 0 <= e2 < e + 1 implies todo_has(todo@, key.0, key.1 as int, #[trigger] bat[e2]) by {
                                if e2 < e {
                                    lemma_todo_has_grow(todo_prev, todo@, key.0, key.1 as int, bat[e2]);
                                } else {
                                    assert(todo@[todo@.len() - 1] == (key.0, key.1, bat[e2]));
                                }
                            }
                        }
                    }
                    let mut taken: Antichain<T::Summary> = Antichain::new();
                    core::mem::swap(&mut taken, &mut batch);
                    let ghost taken_v = taken;
                    let ghost fresh_before = fresh@;
                    fresh.push((key, taken));
                    proof {
                        if lh && ss && exact {
                            // [completeness] a fresh key: the batch is appended whole, its elements all on `todo`
                            lemma_order_po_summary::<T>();
                            reveal(crate::ports::timely::progress::frontier::order_po);
                            let a1 = accumulated.entries@ + fresh_before;
                            let a2 = accumulated.entries@ + fresh@;
                            assert(fresh@ == fresh_before.push((key, taken_v)));
                            assert(a2 =~= a1.push((key, taken_v)));
                            lemma_acc_push_covered(a1, (key, taken_v));
                            assert(taken_v@ == bat);
                            assert forall|i: int, k: int| 0 <= i < a2.len() && 0 <= k < a2[i].1@.len() implies elem_in(a1, a2[i].0, #[trigger] a2[i].1@[k]) || todo_has(todo@, a2[i].0.0, a2[i].0.1 as int, a2[i].1@[k]) by {
                                if i < a1.len() {
                                    assert(a2[i] == a1[i]);
                                    assert(a1[i].1@[k] == a2[i].1@[k]);
                                } else {
                                    assert(a2[i] == (key, taken_v));
                                    assert(todo_has(todo@, key.0, key.1 as int, bat[k]));
                                }
                            }
                            lemma_closed_transfer(b, a1, a2, proposals@, todo_g, todo@);
                            assert forall|j: int| 0 <= j < idx implies acc_dom(a2, (#[trigger] proposals@[j]).0.0, proposals@[j].0.1 as int, proposals@[j].1) by {
                                if j < g0 {
                                    lemma_acc_dom_mono(a1, a2, proposals@[j].0.0, proposals@[j].0.1 as int, proposals@[j].1);
                                } else {
                                    let y = choose|y: int| 0 <= y < bat.len() && (#[trigger] bat[y]).spec_less_equal(&proposals@[j].1);
                                    assert(a2[a2.len() - 1] == (key, taken_v));
                                    assert(a2[a2.len() - 1].1@[y].spec_less_equal(&proposals@[j].1));
                                    assert(proposals@[j].0 == key);
                                }
                            }
                        }
                    }
                }
            }
        }
        proof {
            if lh && ss && exact {
                // [completeness] all proposals merged: what was expanded into the proposals is expanded into the antichains
                lemma_order_po_summary::<T>();
                reveal(crate::ports::timely::progress::frontier::order_po);
                let a = accumulated.entries@ + fresh@;
                assert(props_covered(proposals@, a));
                assert forall|i: int, k: int| 0 <= i < a.len() && 0 <= k < a[i].1@.len() implies
                    expanded(b, dom_of_acc(a), a[i].0.0, a[i].0.1 as int, #[trigger] a[i].1@[k])
                    || expanded(b, dom_of_props(no_props::<T::Summary>()), a[i].0.0, a[i].0.1 as int, a[i].1@[k])
                    || todo_has(todo@, a[i].0.0, a[i].0.1 as int, a[i].1@[k]) by {
                    if expanded(b, dom_of_props(proposals@), a[i].0.0, a[i].0.1 as int, a[i].1@[k]) {
                        lemma_expanded_props_to_acc(b, proposals@, a, a[i].0.0, a[i].0.1 as int, a[i].1@[k]);
                    }
                }
                assert forall|n: int, q: int, k: int| 0 <= n < shape.len() && 0 <= q < shape[n].1 && 0 <= k < b.edges@[n]@[q]@.len() && (#[trigger] b.edges@[n]@[q]@[k]).node == 0
                    implies acc_dom(a, Location { node: n as usize, port: Port::Source(q as usize) }, b.edges@[n]@[q]@[k].port as int, T::Summary::spec_zero())
                     || props_dom(no_props::<T::Summary>(), Location { node: n as usize, port: Port::Source(q as usize) }, b.edges@[n]@[q]@[k].port as int, T::Summary::spec_zero())
                     || todo_has(todo@, output_loc(b.edges@[n]@[q]@[k].port as int), b.edges@[n]@[q]@[k].port as int, T::Summary::spec_zero()) by {
                    let src = Location { node: n as usize, port: Port::Source(q as usize) };
                    let o = b.edges@[n]@[q]@[k].port as int;
                    if props_dom(proposals@, src, o, T::Summary::spec_zero()) {
                        let j = choose|j: int| 0 <= j < proposals@.len() && (#[trigger] proposals@[j]).0.0 == src && proposals@[j].0.1 == o && proposals@[j].1.spec_less_equal(&T::Summary::spec_zero());
                        lemma_acc_dom_up(a, src, o, proposals@[j].1, T::Summary::spec_zero());
                    }
                }
                assert(acc_closed(b, a, no_props(), todo@));
                assert(seeds_closed(b, a, no_props(), todo@));
            }
        }
        proposals.clear();

        // Introduce the novel keys.
        let ghost acc_before = accumulated.entries@;
        accumulated.insert_batch(fresh);
        proof {
            if lh { lemma_acc_ok_add(b, acc_before, fresh@, accumulated.entries@); }
            if lh && ss && exact {
                // [completeness] the runs hold the same entries
                lemma_order_po_summary::<T>();
                reveal(crate::ports::timely::progress::frontier::order_po);
                vstd::seq_lib::lemma_multiset_commutative(acc_before, fresh@);
                assert(accumulated.entries@.to_multiset() == (acc_before + fresh@).to_multiset());
                lemma_acc_perm_facts(acc_before + fresh@, accumulated.entries@);
                assert(elems_from(accumulated.entries@, acc_before + fresh@, todo@));
                assert(prefix_of(todo@, todo@));
                lemma_closed_transfer(b, acc_before + fresh@, accumulated.entries@, no_props(), todo@, todo@);
            }
        }
    }

    // Merge all runs into one sorted list, and group it by location.
    // [port, D4, T3] `results.last_mut()` as an index; the consuming `for` as an index loop with swaps;
    // `into_iter().map(freeze).collect()` as a second loop.
    let ghost acc_final = accumulated.entries@;
    let mut sorted = accumulated.into_sorted();
    proof {
        if lh { lemma_acc_ok_perm(b, acc_final, sorted@); }
        if lh && ss && exact {
            // [completeness] `todo` is empty: the sorted entries are a closure
            lemma_order_po_summary::<T>();
            reveal(crate::ports::timely::progress::frontier::order_po);
            assert(todo@ =~= no_todo::<T::Summary>());
            lemma_acc_perm_facts(acc_final, sorted@);
            assert(elems_from(sorted@, acc_final, no_todo()));
            assert(prefix_of(no_todo::<T::Summary>(), no_todo::<T::Summary>()));
            lemma_closed_transfer(b, acc_final, sorted@, no_props(), no_todo(), no_todo());
        }
    }
    let ghost sorted0 = sorted@;
    proof {
        lemma_key_laws_location();
        crate::ports::timely::alpha::lemma_key_laws_usize();
        assert(sorted_by_key(sorted0));
        assert(rows_locs_ok(sorted0, 0, Seq::<(Location, PortConnectivityBuilder<T::Summary>)>::empty())) by { reveal(rows_locs_ok); }
    }
    let mut results: Vec<(Location, PortConnectivityBuilder<T::Summary>)> = Vec::new();
    let ns = sorted.len();
    let mut si: usize = 0;
    while si < ns
        invariant
            builder_pre(b),
            si <= ns, ns == sorted@.len(), b == *builder, lh == laws_hold::<T>(),
            lh ==> acc_ok(b, sorted@),
            lh ==> rows_ok(b, results@),
            ns == sorted0.len(),
            forall|i: int| si <= i < ns ==> #[trigger] sorted@[i] == sorted0[i],
            lh ==> forall|i: int| 0 <= i < si && (#[trigger] sorted0[i]).1@.len() > 0 ==> rows_has(results@, sorted0[i].0.0, sorted0[i].0.1, sorted0[i].1),
            // [D7] the rows' locations are distinct: each comes from an entry already read, the last
            // row's from the entry just before, and a location's entries are contiguous
            key_laws::<Location>(), key_laws::<usize>(), sorted_by_key(sorted0),
            rows_locs_ok(sorted0, si as int, results@),
        decreases ns - si,
    {
        let mut taken: ((Location, usize), Antichain<T::Summary>) = ((Location::new_target(0, 0), 0), Antichain::new());
        core::mem::swap(&mut taken, &mut sorted[si]);
        let ((location, output), antichain) = taken;
        let ghost sorted_entry = sorted@[si as int];
        proof { assert(sorted0[si as int] == ((location, output), antichain)); }
        let m = results.len();
        if m > 0 && results[m - 1].0 == location {
            let ghost rows_before = results@;
            results[m - 1].1.add_port(output, antichain);
            proof {
                // [D7] the locations are as before; the last row's is this entry's
                assert forall|r: int| 0 <= r < results@.len() implies #[trigger] results@[r].0 == rows_before[r].0 by {}
                lemma_rows_locs_append(sorted0, si as int, rows_before, results@);
                if lh {
                    assert forall|i: int, j: int, k: int| 0 <= i < results@.len() && 0 <= j < results@[i].1.spec_entries().len() && 0 <= k < results@[i].1.spec_entries()[j].1@.len()
                        implies sum_ok(b, results@[i].0, results@[i].1.spec_entries()[j].0 as int, #[trigger] results@[i].1.spec_entries()[j].1@[k]) by {
                        if i != m - 1 {
                            assert(results@[i] == rows_before[i]);
                        } else if j < rows_before[i].1.spec_entries().len() {
                            assert(results@[i].1.spec_entries()[j] == rows_before[i].1.spec_entries()[j]);
                        } else {
                            assert(results@[i].1.spec_entries()[j] == (output, antichain));
                        }
                    }
                    // [completeness] the entries so far keep their rows; this one joins the last row
                    assert forall|i: int| 0 <= i < si + 1 && (#[trigger] sorted0[i]).1@.len() > 0 implies rows_has(results@, sorted0[i].0.0, sorted0[i].0.1, sorted0[i].1) by {
                        if i < si {
                            let (r, j) = choose|r: int, j: int| 0 <= r < rows_before.len() && rows_before[r].0 == sorted0[i].0.0 && 0 <= j < rows_before[r].1.spec_entries().len() && #[trigger] rows_before[r].1.spec_entries()[j] == (sorted0[i].0.1, sorted0[i].1);
                            assert(results@[r].0 == rows_before[r].0);
                            assert(results@[r].1.spec_entries()[j] == rows_before[r].1.spec_entries()[j]);
                        } else {
                            let r = m - 1;
                            let j = results@[r as int].1.spec_entries().len() - 1;
                            assert(results@[r as int].1.spec_entries()[j] == (output, antichain));
                        }
                    }
                }
            }
        } else {
            let mut connectivity = PortConnectivityBuilder::empty();
            connectivity.add_port(output, antichain);
            let ghost rows_before = results@;
            results.push((location, connectivity));
            proof {
                // [D7] a new location: no earlier row has it
                lemma_rows_locs_push(sorted0, si as int, rows_before, (location, connectivity));
                if lh {
                    assert forall|i: int, j: int, k: int| 0 <= i < results@.len() && 0 <= j < results@[i].1.spec_entries().len() && 0 <= k < results@[i].1.spec_entries()[j].1@.len()
                        implies sum_ok(b, results@[i].0, results@[i].1.spec_entries()[j].0 as int, #[trigger] results@[i].1.spec_entries()[j].1@[k]) by {
                        if i < rows_before.len() {
                            assert(results@[i] == rows_before[i]);
                        } else {
                            assert(results@[i].1.spec_entries()[j] == (output, antichain));
                        }
                    }
                    // [completeness] the entries so far keep their rows; this one opens a row
                    assert forall|i: int| 0 <= i < si + 1 && (#[trigger] sorted0[i]).1@.len() > 0 implies rows_has(results@, sorted0[i].0.0, sorted0[i].0.1, sorted0[i].1) by {
                        if i < si {
                            let (r, j) = choose|r: int, j: int| 0 <= r < rows_before.len() && rows_before[r].0 == sorted0[i].0.0 && 0 <= j < rows_before[r].1.spec_entries().len() && #[trigger] rows_before[r].1.spec_entries()[j] == (sorted0[i].0.1, sorted0[i].1);
                            assert(results@[r] == rows_before[r]);
                        } else {
                            let r = results@.len() - 1;
                            assert(results@[r].1.spec_entries()[0] == (output, antichain));
                        }
                    }
                }
            }
        }
        si += 1;
    }
    let ghost rows = results@;
    proof { lemma_rows_locs_distinct(sorted0, ns as int, rows); }
    let mut frozen: Vec<(Location, PortConnectivity<T::Summary>)> = Vec::new();
    let nr = results.len();
    let mut ri: usize = 0;
    while ri < nr
        invariant
            builder_pre(b),
            ri <= nr, nr == results@.len(), results@.len() == rows.len(), b == *builder, lh == laws_hold::<T>(),
            forall|i: int| ri <= i < nr ==> #[trigger] results@[i] == rows[i],
            frozen@.len() == ri,
            forall|i: int| 0 <= i < ri ==> (#[trigger] frozen@[i]).0 == rows[i].0,
            forall|r1: int, r2: int| 0 <= r1 < r2 < rows.len() ==> (#[trigger] rows[r1]).0 != (#[trigger] rows[r2]).0,
            lh ==> forall|i: int| 0 <= i < ri ==> conn_refines(rows[i].1.spec_entries(), (#[trigger] frozen@[i]).1.spec_entries()),
        decreases nr - ri,
    {
        let mut taken: (Location, PortConnectivityBuilder<T::Summary>) = (Location::new_target(0, 0), PortConnectivityBuilder::empty());
        core::mem::swap(&mut taken, &mut results[ri]);
        let (location, bld) = taken;
        let conn = bld.freeze();
        proof {
            if lh {
                reveal(laws_hold);
                assert(crate::ports::timely::progress::frontier::order_po::<T::Summary>()) by {
                    reveal(crate::ports::timely::progress::frontier::order_po);
                }
            }
        }
        frozen.push((location, conn));
        ri += 1;
    }
    proof {
        // [D7] one row per location
        assert forall|i: int, j: int| 0 <= i < j < frozen@.len() implies (#[trigger] frozen@[i]).0 != (#[trigger] frozen@[j]).0 by {
            assert(frozen@[i].0 == rows[i].0);
            assert(frozen@[j].0 == rows[j].0);
        }
        if lh { lemma_table_sound_from_rows(b, rows, frozen@); }
        if lh && single_source(b) && node0_blank(b) && exact {
            // [completeness] the closure, grouped into rows and frozen, dominates every path sum
            assert(rows_cover(sorted0, rows));
            lemma_table_complete_from_rows(b, sorted0, rows, frozen@);
        }
    }
    (frozen, Ghost(exact))
}

} // verus!

/// Logging types for reachability tracking events.
pub mod logging {
    use std::time::Duration;

    use crate::ports::timely::shims::timely_container::CapacityContainerBuilder;
    use crate::ports::timely::shims::timely_logging::TypedLogger;
    use crate::ports::timely::shims::logging_core::Logger;

    /// A container builder for tracker events.
    pub type TrackerEventBuilder<T> = CapacityContainerBuilder<Vec<(Duration, TrackerEvent<T>)>>;

    /// A logger with additional identifying information about the tracker.
    use vstd::prelude::*;

    verus! {

    /// [port, D2] Opaque to the verifier (G7): the tracker holds an `Option` of it.
    #[verifier::external_body]
    #[verifier::reject_recursive_types(T)]
    pub struct TrackerLogger<T: Clone + 'static> {
        identifier: usize,
        logger: TypedLogger<TrackerEventBuilder<T>, TrackerEvent<T>>,
    }

    } // verus!

    impl<T: Clone + 'static> TrackerLogger<T> {
        /// Create a new tracker logger from its fields.
        pub fn new(identifier: usize, logger: Logger<TrackerEventBuilder<T>>) -> Self {
            Self { identifier, logger: logger.into() }
        }

        /// Log source update events with additional identifying information.
        pub fn log_source_updates<'a, I>(&mut self, updates: I)
        where
            I: IntoIterator<Item = (usize, usize, &'a T, i64)>
        {
            let updates: Vec<_> = updates.into_iter().map(|(a,b,c,d)| (a,b,c.clone(),d)).collect();
            if !updates.is_empty() {
                self.logger.log({
                    SourceUpdate {
                        tracker_id: self.identifier,
                        updates
                    }
                });
            }
        }
        /// Log target update events with additional identifying information.
        pub fn log_target_updates<'a, I>(&mut self, updates: I)
        where
            I: IntoIterator<Item = (usize, usize, &'a T, i64)>
        {
            let updates: Vec<_> = updates.into_iter().map(|(a,b,c,d)| (a,b,c.clone(),d)).collect();
            if !updates.is_empty() {
                self.logger.log({
                    TargetUpdate {
                        tracker_id: self.identifier,
                        updates
                    }
                });
            }
        }
    }

    /// Events that the tracker may record.
    #[derive(Debug, Clone)]
    pub enum TrackerEvent<T> {
        /// Updates made at a source of data.
        SourceUpdate(SourceUpdate<T>),
        /// Updates made at a target of data.
        TargetUpdate(TargetUpdate<T>),
    }

    /// An update made at a source of data.
    #[derive(Debug, Clone)]
    pub struct SourceUpdate<T> {
        /// An identifier for the tracker.
        pub tracker_id: usize,
        /// Updates themselves, as `(node, port, time, diff)`.
        pub updates: Vec<(usize, usize, T, i64)>,
    }

    /// An update made at a target of data.
    #[derive(Debug, Clone)]
    pub struct TargetUpdate<T> {
        /// An identifier for the tracker.
        pub tracker_id: usize,
        /// Updates themselves, as `(node, port, time, diff)`.
        pub updates: Vec<(usize, usize, T, i64)>,
    }

    impl<T> From<SourceUpdate<T>> for TrackerEvent<T> {
        fn from(v: SourceUpdate<T>) -> TrackerEvent<T> { TrackerEvent::SourceUpdate(v) }
    }

    impl<T> From<TargetUpdate<T>> for TrackerEvent<T> {
        fn from(v: TargetUpdate<T>) -> TrackerEvent<T> { TrackerEvent::TargetUpdate(v) }
    }
}

// The Drop implementation for `Tracker` makes sure that reachability logging is correct for
// prematurely dropped dataflows. At the moment, this is only possible through `drop_dataflow`,
// because in all other cases the tracker stays alive while it has outstanding work, leaving no
// remaining work for this Drop implementation.
// [port, D2] The destructor logs the final state (G7: logging is outside the proof).
#[verifier::external]
impl<T: Timestamp> Drop for Tracker<T> {
    fn drop(&mut self) {
        let logger = if let Some(logger) = &mut self.logger {
            logger
        } else {
            // No cleanup necessary when there is no logger.
            return;
        };

        // Retract pending data that `propagate_all` would normally log.
        for (index, per_operator) in self.per_operator.iter_mut().enumerate() {
            let target_changes = per_operator.targets
                .iter_mut()
                .enumerate()
                .flat_map(|(port, target)| {
                    target.pointstamps
                        .updates()
                        .map(move |(time, diff)| (index, port, time, -diff))
                });

            logger.log_target_updates(target_changes);

            let source_changes = per_operator.sources
                .iter_mut()
                .enumerate()
                .flat_map(|(port, source)| {
                    source.pointstamps
                        .updates()
                        .map(move |(time, diff)| (index, port, time, -diff))
                });

            logger.log_source_updates(source_changes);
        }
    }
}
