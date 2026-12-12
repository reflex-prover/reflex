//! Port of timely-dataflow `timely/src/progress/subgraph.rs` (pinned: third_party/timely.lock).
//! Seeded verbatim by scripts/port_seed_timely.py (import re-anchoring and
//! dropping external derive macros only); every further edit is logged in
//! docs/ghost-log/timely/port-audit.md. Measure against the original with
//! scripts/port_diff_timely.sh.

//! A dataflow subgraph
//!
//! Timely dataflow graphs can be nested hierarchically, where some region of
//! graph is grouped, and presents upwards as an operator. This grouping needs
//! some care, to make sure that the presented operator reflects the behavior
//! of the grouped operators.

use std::rc::Rc;
use std::cell::RefCell;
// [port, D2, T12] std's heap and `Reverse`, as the shim's (the active-children queue is a verified-code value).
use crate::ports::timely::shims::collections::{BinaryHeap, Reverse};

use crate::ports::timely::shims::logging::TimelyLogger as Logger;
use crate::ports::timely::shims::logging::TimelySummaryLogger as SummaryLogger;

use crate::ports::timely::shims::scheduling::Schedule;
use crate::ports::timely::shims::scheduling::{ActivationsCell, PathRc};
use crate::ports::timely::shims::sharing::{SharedProgressCell, SharedBatchCell};

use crate::ports::timely::progress::frontier::{MutableAntichain, MutableAntichainFilter};
use crate::ports::timely::progress::{Timestamp, Operate, operate::SharedProgress};
use crate::ports::timely::progress::{Location, Port, Source, Target};
use crate::ports::timely::progress::operate::{FrontierInterest, Connectivity, PortConnectivity, PortConnectivityBuilder};
use crate::ports::timely::progress::ChangeBatch;
// [D3] the worker's view of the Combined model and its ghost log
use crate::ports::timely::alpha::{pconfig_of, dataflow_of, zmset_of, laws_hold, key_laws, lemma_key_laws_location, lemma_key_laws_pair,
    lemma_zmset_of_add, lemma_zmset_of_push, loc_index, lemma_loc_index_inverse};
use crate::protocol::Timely::exchange_ext::inner_part;
use crate::ports::timely::refine::{LAction, LView, local_step, local_run, lemma_local_run_extend, lemma_local_run_append, batch_msg, reloc_loc, ext_of, lemma_inner_part_id, lemma_ext_of_root, lemma_recs_msgs_sum_wf, lemma_inner_part_add, lemma_inner_part_single, lemma_inner_part_empty, lemma_ext_of_loc, node0_rows_empty, lemma_ext_of_wf,
    pending_view, RecvRec, recs_sum, recs_msgs_sum, recv_actions, recv_views, lemma_recv_run, lemma_image_recs_sum, lemma_image_add_zmset,
    lemma_image_empty_zmset, lemma_image_single_zmset, lemma_cm_all_add, lemma_cm_all_empty, lemma_cm_all_wf, lemma_pconfig_entries_wf,
    lemma_pconfig_shape_ok, lemma_add_sub_round, lemma_zmset_of_empty, structural, lemma_add_empty_right, lemma_pending_view_wf, lemma_image_wf};
use crate::protocol::Timely::combined::{cm_all, msg_at, cri_po, propagate_all as spec_propagate_all};
use crate::protocol::Timely::zmset::{ZMset, lemma_add_assoc, lemma_add_comm, lemma_add_empty, lemma_add_wf, lemma_from_counts_wf, lemma_add_sub_cancel};
use crate::protocol::Timely::image::{image, image_count};
use crate::ports::timely::shims::ghost::clone_of;
use crate::ports::timely::refine::lemma_prefix_trans;
use crate::ports::timely::progress::broadcast::Progcaster;
use crate::ports::timely::progress::reachability;
use crate::ports::timely::progress::reachability::Tracker;
use crate::ports::timely::alpha::{init_pconfig, num_locations, loc_of_index, lemma_index_loc_inverse, po_of, lemma_node_offset_mono};
use crate::ports::timely::refine::{pushed_view, pushes_since, lemma_msg_at_add, lemma_msg_at_single, lemma_msg_at_empty, lemma_msg_at_wf};
use crate::protocol::Timely::propagate::{frontier_mset, frontier_changes};
use crate::protocol::Timely::zmset::lemma_sub_wf;
use crate::protocol::Timely::ghost_log_compose::init_view;
use crate::ports::timely::glog as gl; // [R2 2026-10-16] the log as an instance of the common core
use crate::ports::timely::glog::LConsts;
use crate::ports::timely::alpha::{builder_dataflow, builder_shape, tables_of, stash_edges, lemma_builder_dataflow, conn_flat};
use crate::ports::timely::acyclic::check_pre;
use crate::ports::timely::progress::timestamp::Refines;
use crate::ports::timely::outview::{out_view, outer_fn, outs_since, oc_cnt, out_cnt, same_tables, lemma_out_view_congr, lemma_zmset_of_map, lemma_zcount_out_view,
    loc_entries, to_outer_mono, lemma_out_view_pos, sum_to_parts, oloc_of, not_out_of, entries_parts, tables_ok_parts};
use crate::ports::timely::outputs::single_source;
use crate::ports::timely::refine::{n0_source, n0_target};
use crate::ports::timely::alpha::{summaries_to, conn_summaries};
use crate::protocol::Timely::scope_out::{sum_complete, lemma_scope_out};
use crate::protocol::Timely::combined_ext::c_invs_ext;
use crate::protocol::Timely::combined::CConfig;
use crate::protocol::Timely::exchange::records;
use crate::protocol::Timely::graph::is_path_sum;
use crate::ports::timely::progress::timestamp::PathSummary;
use crate::ports::timely::order::PartialOrder;
use crate::ports::timely::alpha::{antichain_view, antichain_laws, lemma_laws_antichain};

use crate::ports::timely::shims::worker::ProgressMode;
use vstd::prelude::*;
use vstd::std_specs::iter::IteratorSpec;

// [port, D2] The scope is inside `verus!`: `Subgraph`, its step (`schedule`, as `step`) and the
// five actions it is made of are verified under `Subgraph::wf`; the construction (`SubgraphBuilder`,
// `build`, `initialize`, `PerOperatorState::new` / `empty`) and the child calls (`PerOperatorState::
// schedule` / `shut_down`, the debug validator, logging) are the trusted child interface (T13; the
// operator contract G5 is D3's). Ledger: docs/ghost-log/timely/port-audit.md §4.3.

// IMPORTANT : by convention, a child identifier of zero is used to indicate inputs and outputs of
// the Subgraph itself. An identifier greater than zero corresponds to an actual child, which can
// be found at position (id - 1) in the `children` field of the Subgraph.

/// A builder for interactively initializing a `Subgraph`.
///
/// This collects all the information necessary to get a `Subgraph` up and
/// running, and is important largely through its `build` method which
/// actually creates a `Subgraph`.
pub struct SubgraphBuilder<TInner>
where
    TInner: Timestamp,
{
    /// The name of this subgraph.
    pub name: String,

    /// A sequence of integers uniquely identifying the subgraph.
    pub path: Rc<[usize]>,

    /// The index assigned to the subgraph by its parent.
    index: usize,

    /// A global identifier for this subgraph.
    identifier: usize,

    // Deferred children: (operator, index, identifier). Built into PerOperatorState at build time.
    children: Vec<(Box<dyn Operate<TInner>>, usize, usize)>,
    child_count: usize,

    edge_stash: Vec<(Source, Target)>,

    // shared state written to by the datapath, counting records entering this subgraph instance.
    input_messages: Vec<Rc<RefCell<ChangeBatch<TInner>>>>,

    // expressed capabilities, used to filter changes against.
    outputs: usize,

}

impl<TInner> SubgraphBuilder<TInner>
where
    TInner: Timestamp,
{
    /// Allocates a new input to the subgraph and returns the target to that input in the outer graph.
    pub fn new_input(&mut self, shared_counts: Rc<RefCell<ChangeBatch<TInner>>>) -> Target {
        self.input_messages.push(shared_counts);
        Target::new(self.index, self.input_messages.len() - 1)
    }

    /// Allocates a new output from the subgraph and returns the source of that output in the outer graph.
    pub fn new_output(&mut self) -> Source {
        self.outputs += 1;
        Source::new(self.index, self.outputs - 1)
    }

    /// Introduces a dependence from the source to the target.
    ///
    /// This method does not effect data movement, but rather reveals to the progress tracking infrastructure
    /// that messages produced by `source` should be expected to be consumed at `target`.
    pub fn connect(&mut self, source: Source, target: Target) {
        self.edge_stash.push((source, target));
    }

    /// Creates a `SubgraphBuilder` from a path of indexes from the dataflow root to the subgraph,
    /// terminating with the local index of the new subgraph itself.
    pub fn new_from(
        path: Rc<[usize]>,
        identifier: usize,
        name: &str,
    )
        -> SubgraphBuilder<TInner>
    {
        let index = path[path.len() - 1];

        SubgraphBuilder {
            name: name.to_owned(),
            path,
            index,
            identifier,
            children: Vec::new(),
            child_count: 1,
            edge_stash: Vec::new(),
            input_messages: Vec::new(),
            outputs: 0,
        }
    }

    /// Allocates a new child identifier, for later use.
    pub fn allocate_child_id(&mut self) -> usize {
        self.child_count += 1;
        self.child_count - 1
    }

    /// Adds a new child to the subgraph.
    ///
    /// The child will be initialized and logged when [`build`] is called.
    pub fn add_child(&mut self, child: Box<dyn Operate<TInner>>, index: usize, identifier: usize) {
        self.children.push((child, index, identifier));
    }

    /// Now that initialization is complete, actually build a subgraph.
    // [port, D2, T13] Construction is plain Rust (iterator chains, `format!`, the worker); the
    // scope is assembled by the trusted `Subgraph::assemble`, whose postcondition is `wf`.
    // [port, D7, T27] `where TInner: Refines<TOuter>` added: the scope it assembles speaks of
    // `to_outer` (every caller builds a child scope, whose timestamp refines its parent's).
    pub fn build<TOuter: Timestamp>(mut self, worker: &crate::ports::timely::shims::worker::Worker) -> Subgraph<TOuter, TInner>
        where TInner: Refines<TOuter>
    {
        // at this point, the subgraph is frozen. we should initialize any internal state which
        // may have been determined after construction (e.g. the numbers of inputs and outputs).
        // we also need to determine what to return as a summary and initial capabilities, which
        // will depend on child summaries and capabilities, as well as edges in the subgraph.

        let inputs = self.input_messages.len();
        let outputs = self.outputs;

        let type_name = std::any::type_name::<TInner>();
        let mut logging = worker.logging();
        let mut summary_logging = worker.logger_for(&format!("timely/summary/{type_name}"));

        // Sort stashed children by index, and preface with a child zero mirroring the subgraph shape.
        self.children.sort_unstable_by_key(|&(_, index, _)| index);
        let mut children: Vec<_> = [PerOperatorState::empty(outputs, inputs)]
            .into_iter()
            .chain(self.children.into_iter().map(|(operator, index, identifier)| {
                let child = PerOperatorState::new(operator, index, identifier, logging.clone(), &mut summary_logging);
                if let Some(l) = &mut logging {
                    let mut child_path = Vec::with_capacity(self.path.len() + 1);
                    child_path.extend_from_slice(&self.path[..]);
                    child_path.push(index);
                    l.log(crate::ports::timely::shims::logging::OperatesEvent {
                        id: identifier,
                        addr: child_path,
                        name: child.name.to_owned(),
                    });
                }
                child
            }))
            .collect();
        assert!(children.iter().enumerate().all(|(i,x)| i == x.index));

        let reachability_logging =
        worker.logger_for(&format!("timely/reachability/{type_name}"))
              .map(|logger| reachability::logging::TrackerLogger::new(self.identifier, logger));
        let progress_logging = worker.logger_for(&format!("timely/progress/{type_name}"));
        // [port, D3, T17] The builder-filling lines and `builder.build` moved into `build_tracker`
        // (inside `verus!`, with the contract that the tracker's dataflow is the children's
        // declared summaries and the stashed edges); the reachability logger is created before
        // the call instead of after the loops (no dependence either way). Its preconditions are
        // G14: `PerOperatorState::new`'s runtime asserts on the summaries, the builder's debug
        // asserts on the edges, and child 0's shape as `empty(outputs, inputs)` gives it.
        // [port, D7, T28] the fourth result is the ghost flag of the scope's table (passed on to `assemble`)
        let (tracker, scope_summary, _built, tables_ok) = build_tracker(&mut children, self.edge_stash, inputs, outputs, reachability_logging);

        let progcaster = Progcaster::new(worker, Rc::clone(&self.path), self.identifier, logging, progress_logging);

        let mut incomplete = vec![true; children.len()];
        incomplete[0] = false;
        let incomplete_count = incomplete.len() - 1;

        let activations = worker.activations();

        activations.borrow_mut().activate(&self.path[..]);

        // The subgraph's per-input interest is conservatively the max across all children's inputs.
        let max_interest = children.iter()
            .flat_map(|c| c.notify.iter().copied())
            .max()
            .unwrap_or(FrontierInterest::Never);
        let notify_me: Vec<FrontierInterest> = vec![max_interest; inputs];

        Subgraph::assemble(
            self.name,
            PathRc::new(self.path),
            inputs,
            outputs,
            incomplete,
            incomplete_count,
            ActivationsCell::new(activations),
            BinaryHeap::new(),
            Vec::new(),
            children,
            self.input_messages.into_iter().map(SharedBatchCell::from_rc).collect(),
            vec![MutableAntichain::new(); self.outputs],
            ChangeBatch::new(),
            ChangeBatch::new(),
            progcaster,
            tracker,
            SharedProgressCell::from_rc(Rc::new(RefCell::new(SharedProgress::new(inputs, outputs)))),
            scope_summary,
            worker.config().progress_mode,
            notify_me,
            tables_ok,
        )
    }
}

verus! {

broadcast use crate::protocol::ghost_log_handle::GHist::lemma_spec_of, // [A21] a handle is its records
    crate::protocol::Timely::ghost_log::lemma_sends_of_action_seg, crate::ports::timely::glog::lemma_sends_of_recv_segs, // [R8] the sends projection
    crate::protocol::Timely::ghost_log::lemma_recv_msgs_of_action_seg, crate::ports::timely::glog::lemma_recv_msgs_of_recv_segs, // [IOMatch-in] the receives projection
    crate::protocol::Timely::ghost_log::lemma_told_at_push, crate::protocol::Timely::ghost_log::lemma_told_action_seg, crate::ports::timely::glog::lemma_told_recv_segs, // [R3] what is told, read off the log
    crate::protocol::Timely::ghost_log::lemma_env_ok_action_seg, crate::ports::timely::glog::lemma_env_ok_recv_segs; // [R5b] environment marks stay at closed points

/// A dataflow subgraph.
///
/// The subgraph type contains the infrastructure required to describe the topology of and track
/// progress within a dataflow subgraph.
// [port, D2] The type parameters sit under opaque cells (non-positive positions for Verus).
#[verifier::reject_recursive_types(TOuter)]
#[verifier::reject_recursive_types(TInner)]
pub struct Subgraph<TOuter, TInner>
where
    TOuter: Timestamp,
    TInner: Timestamp,
{
    name: String,           // an informative name.
    /// Path of identifiers from the root. [port, D2, T13] `Rc<[usize]>`, opaque.
    pub path: PathRc,
    inputs: usize,          // number of inputs.
    outputs: usize,         // number of outputs.

    // handles to the children of the scope. index i corresponds to entry i-1, unless things change.
    children: Vec<PerOperatorState<TInner>>,

    incomplete: Vec<bool>,   // the incompletion status of each child.
    incomplete_count: usize, // the number of incomplete children.

    // shared activations (including children). [port, D2, T13] `Rc<RefCell<Activations>>`, opaque.
    activations: ActivationsCell,
    temp_active: BinaryHeap<Reverse<usize>>,
    maybe_shutdown: Vec<usize>,

    // shared state written to by the datapath, counting records entering this subgraph instance.
    // [port, D2, T13] `Vec<Rc<RefCell<ChangeBatch<TInner>>>>`, as opaque cells.
    input_messages: Vec<SharedBatchCell<TInner>>,

    // expressed capabilities, used to filter changes against.
    output_capabilities: Vec<MutableAntichain<TOuter>>,

    // pointstamp messages to exchange. ultimately destined for `messages` or `internal`.
    local_pointstamp: ChangeBatch<(Location, TInner)>,
    final_pointstamp: ChangeBatch<(Location, TInner)>,

    // Graph structure and pointstamp tracker.
    // pointstamp_builder: reachability::Builder<TInner>,
    pointstamp_tracker: reachability::Tracker<TInner>,

    // channel / whatever used to communicate pointstamp updates to peers.
    progcaster: Progcaster<TInner>,

    // [port, D2, T13] `Rc<RefCell<SharedProgress<TOuter>>>`, as an opaque cell.
    shared_progress: SharedProgressCell<TOuter>,
    scope_summary: Connectivity<TInner::Summary>,

    progress_mode: ProgressMode,

    notify_me: Vec<FrontierInterest>,

    // [D3, R2 2026-10-16] Ghost: the worker's log, an instance of the common core (`glog.rs`): one
    // segment per local action (the spec's PerformOp / SendUpd / RecvUpd / Propagate / Accept),
    // closed with the action as its label. The views along it are its replay, the boundaries its
    // `Close` records; the log is the worker's only history (H).
    log: Tracked<crate::protocol::ghost_log_handle::GHist<gl::Entry<TInner>>>, // [A21] a history: appended to, taken back only by a rollback to a checkpoint
    // [TM-CH, A26's kinds] Ghost: what this scope reported to its parent through the shared cell, as it crossed
    // (`ScopeIo`): an I/O record, extended in `propagate_pointstamps` only, where the cell is written.
    gscope: Tracked<crate::protocol::ghost_log_io::IoRec<ScopeIo<TOuter>>>,
    // [D3] Ghost, sticky: every buffer the view read was exact (captured before a buffer is
    // cleared, since a fresh buffer is exact again).
    exact: Ghost<bool>,
    // [D4] Ghost: the initial records, the pointstamps `initialize` injected (G15: every worker's
    // initial capabilities); the log's first view is the initial view with them.
    records: Ghost<ZMset<(int, TInner)>>,
    // [D7] Ghost: whether the scope's table of summaries to its outputs is complete (from
    // `build_tracker`; tied to the fixed parts by `wf`, as G1's flag).
    tables_ok: Ghost<bool>,
}

/// [D2] The number of `true` flags (the meaning of `incomplete_count`).
pub open spec fn count_true(s: Seq<bool>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { count_true(s.drop_last()) + if s.last() { 1int } else { 0int } }
}

pub proof fn lemma_count_true_bounds(s: Seq<bool>)
    ensures 0 <= count_true(s) <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_count_true_bounds(s.drop_last());
    }
}

pub proof fn lemma_count_true_update(s: Seq<bool>, i: int, b: bool)
    requires 0 <= i < s.len(), s[i] != b,
    ensures count_true(s.update(i, b)) == count_true(s) + if b { 1int } else { -1int },
    decreases s.len(),
{
    if i == s.len() - 1 {
        assert(s.update(i, b).drop_last() =~= s.drop_last());
    } else {
        assert(s.update(i, b).drop_last() =~= s.drop_last().update(i, b));
        lemma_count_true_update(s.drop_last(), i, b);
    }
}

// [port, D7, T27] this block (the port's own specs, proofs and the trusted constructor) carries
// `TInner: Refines<TOuter>`, as the original's method block does: the scope's invariant speaks of
// `to_outer` (its output report).
/// [TM-CH] One report of a scope to its parent, as it crosses into the shared cell: messages consumed at a scope
/// input, messages produced at a scope output, or a change of the capabilities held at a scope output.
pub enum ScopeIo<T> {
    Consumed { port: usize, time: T, diff: i64 },
    Produced { port: usize, time: T, diff: i64 },
    Internal { port: usize, time: T, diff: i64 },
}

/// [TM-CH] What one entry of the final pointstamp batch reports to the parent: an entry at child 0 (the scope's own
/// ports) is reported, at its outer time (a source: consumed, negated; a target: produced); any other entry is the
/// tracker's and reports nothing.
pub open spec fn scope_report<TOuter: Timestamp, TInner: Timestamp + Refines<TOuter>>(it: ((Location, TInner), i64)) -> Option<ScopeIo<TOuter>> {
    if it.0.0.node == 0 {
        match it.0.0.port {
            Port::Source(i) => Some(ScopeIo::Consumed { port: i, time: it.0.1.spec_to_outer(), diff: neg_wrap(it.1) }),
            Port::Target(o) => Some(ScopeIo::Produced { port: o, time: it.0.1.spec_to_outer(), diff: it.1 }),
        }
    } else { None }
}

/// [TM-CH] The reports of a batch's entries, in the batch's order.
pub open spec fn scope_reports<TOuter: Timestamp, TInner: Timestamp + Refines<TOuter>>(s: Seq<((Location, TInner), i64)>) -> Seq<ScopeIo<TOuter>>
    decreases s.len(),
{
    if s.len() == 0 { Seq::empty() } else {
        scope_reports::<TOuter, TInner>(s.drop_last()) + (match scope_report::<TOuter, TInner>(s.last()) { Some(x) => seq![x], None => Seq::empty() })
    }
}

impl<TOuter, TInner> Subgraph<TOuter, TInner>
where
    TOuter: Timestamp,
    TInner: Timestamp+Refines<TOuter>,
{
    /// [D2] Well-formed: the tracker is, and describes exactly the children (node 0 mirrors the
    /// scope: as many "inputs" as the scope has outputs and vice versa); every child's state agrees
    /// with its tracker row (§ `PerOperatorState::wf_at`); the vectors indexed by input / output /
    /// child have those lengths; `incomplete_count` counts the flags; every pending pointstamp,
    /// queued child and shutdown candidate names a location or child of this scope; the channel and
    /// the activations handle are this scope's.
    pub closed spec fn wf(&self) -> bool {
        let shape = self.pointstamp_tracker.shape();
        &&& self.pointstamp_tracker.wf()
        &&& self.pointstamp_tracker.refines()
        &&& shape.len() == self.children@.len()
        &&& self.children@.len() >= 1
        &&& shape[0] == (self.outputs as int, self.inputs as int)
        &&& self.pointstamp_tracker.spec_outputs() == self.outputs
        &&& forall|n: int| 0 <= n < self.children@.len() ==> (#[trigger] self.children@[n]).wf_at(n, shape)
        &&& self.incomplete@.len() == self.children@.len()
        &&& self.incomplete_count == count_true(self.incomplete@)
        &&& self.input_messages@.len() == self.inputs
        &&& self.output_capabilities@.len() == self.outputs
        &&& forall|i: int| 0 <= i < self.output_capabilities@.len() ==> (#[trigger] self.output_capabilities@[i]).wf()
        &&& forall|i: int| 0 <= i < self.output_capabilities@.len() ==> (#[trigger] self.output_capabilities@[i]).wf_ord()
        &&& forall|i: int| 0 <= i < self.output_capabilities@.len() ==> (#[trigger] self.output_capabilities@[i]).tracks()
        &&& self.notify_me@.len() == self.inputs
        &&& self.shared_progress.inputs() == self.inputs
        &&& self.shared_progress.outputs() == self.outputs
        &&& self.local_pointstamp.wf() && self.local_pointstamp.wf_ord()
        &&& forall|i: int| 0 <= i < self.local_pointstamp@.len() ==> Tracker::<TInner>::loc_ok(shape, (#[trigger] self.local_pointstamp@[i]).0.0)
        &&& self.final_pointstamp.wf() && self.final_pointstamp.wf_ord()
        &&& forall|i: int| 0 <= i < self.final_pointstamp@.len() ==> Tracker::<TInner>::loc_ok(shape, (#[trigger] self.final_pointstamp@[i]).0.0)
        &&& self.progcaster.shape() == shape
        &&& self.activations.bound() == self.children@.len()
        &&& forall|i: int| 0 <= i < self.temp_active@.len() ==> ((#[trigger] self.temp_active@[i]).0 as int) < self.children@.len()
        &&& forall|i: int| 0 <= i < self.maybe_shutdown@.len() ==> ((#[trigger] self.maybe_shutdown@[i]) as int) < self.children@.len()
        // [D7] node 0 has no internal connectivity (`build_tracker`): the scope's external
        // classes are well formed (`lemma_scope_ext_wf`)
        &&& node0_rows_empty::<TInner>(shape, self.pointstamp_tracker.spec_nodes())
        // [D7] the table flag: the scope's table is complete when it is set
        &&& tables_ok_parts::<TInner>(self.tables_ok@, shape, self.pointstamp_tracker.spec_nodes(), self.pointstamp_tracker.spec_edges(),
                self.pointstamp_tracker.spec_tsums(), self.pointstamp_tracker.spec_ssums(), self.scope_summary@)
    }

    /// [D3] The ghost log, its views and its segment ends, for contracts.
    /// [R2] The log itself.
    pub closed spec fn log_of(&self) -> Seq<gl::Entry<TInner>> { self.log@@ }
    /// [R2] The run's constants and its initial view (G15: the injected records).
    pub open spec fn consts(&self) -> LConsts<TInner> { LConsts { g: self.dataflow(), e: self.ext() } }
    pub open spec fn init_lview(&self) -> LView<TInner> { init_view(self.dataflow(), self.spec_records()) }
    /// [R2] The worker's rank, where its broadcasts are recorded as sent from.
    pub closed spec fn me(&self) -> int { self.progcaster.spec_source() }
    /// The old shape, read off the log (the bridge of `glog.rs`): the actions and the views along them.
    pub open spec fn spec_log(&self) -> Seq<LAction<TInner>> { gl::actions_of(self.log_of()) }
    pub open spec fn spec_views(&self) -> Seq<LView<TInner>> { gl::views_of(self.init_lview(), self.log_of()) }
    pub closed spec fn spec_exact(&self) -> bool { self.exact@ }
    /// [D4] The initial records (what `initialize` injected), for contracts.
    pub closed spec fn spec_records(&self) -> ZMset<(int, TInner)> { self.records@ }
    /// [D4] The frontiers told to the children's inputs, by location index, for contracts.
    /// [D4, R3] Per location (by index), the frontier the child has been told at that input: the sum
    /// of the `Told` marks of the log (the output coupling, roadmap §2.4).
    pub open spec fn spec_told(&self) -> Seq<ZMset<TInner>> { gl::told_of(self.log_of(), num_locations(self.spec_shape())) }
    /// [D4] The scope's shape (its tracker's), for contracts.
    pub closed spec fn spec_shape(&self) -> Seq<(int, int)> { self.pointstamp_tracker.shape() }

    /// [D3] The spec's dataflow of this scope (its tracker's).
    pub closed spec fn dataflow(&self) -> crate::protocol::Timely::graph::Dataflow<TInner, TInner::Summary> {
        dataflow_of(self.pointstamp_tracker)
    }

    /// [D7] The scope's external pointstamps: child 0's ports (none at the root).
    pub closed spec fn ext(&self) -> crate::protocol::Timely::exchange_ext::Ext<(int, TInner)> {
        ext_of::<TInner>(self.pointstamp_tracker.shape())
    }

    /// [G1] The scope's graph passed the gated constructor's zero-cycle check.
    pub closed spec fn acyclic(&self) -> bool {
        self.pointstamp_tracker.spec_acyclic()
    }

    /// [D7] The scope's external classes are well formed for its graph (what
    /// `compose::certs_ok` asks): node 0 is blank, so nothing leaves a scope output and nothing
    /// enters a scope input except along the empty path.
    pub proof fn lemma_scope_ext_wf(&self)
        requires self.wf(),
        ensures self.ext().wf(cri_po(self.dataflow())),
    {
        let tr = self.pointstamp_tracker;
        lemma_ext_of_wf::<TInner>(tr.shape(), tr.spec_nodes(), tr.spec_edges());
    }

    /// [G1] The model's `no_zero_cycle` for the scope's graph: the gate's check (no proper cycle
    /// sums to zero) and the strict-advance law of the timestamp type.
    pub proof fn lemma_scope_no_zero_cycle(&self)
        requires self.wf(), self.acyclic(), laws_hold::<TInner>(), crate::ports::timely::acyclic::advance_law::<TInner>(),
        ensures self.dataflow().no_zero_cycle(),
    {
        let tr = self.pointstamp_tracker;
        tr.lemma_acyclic_flag();
        crate::ports::timely::acyclic::lemma_no_zero_cycle::<TInner>(self.dataflow());
    }

    /// [D3] The configuration gate (roadmap §3.1): the root scope (no ports at child 0, so no
    /// pointstamp leaves for the parent) with local children only (every child's progress goes
    /// through the pre-exchange buffer).
    pub closed spec fn gate(&self) -> bool {
        // [D7] scope inputs and outputs are allowed (their pointstamps are the external `src` /
        // `tgt` classes, reported to the parent, never applied); every child is local
        &&& forall|n: int| 0 <= n < self.children@.len() ==> (#[trigger] self.children@[n]).local
    }

    /// [D3] Every batch the view reads is exact (sticky flags; the headroom assumption).
    pub closed spec fn view_exact(&self) -> bool {
        &&& self.exact@
        &&& self.pointstamp_tracker.spec_exact() && self.pointstamp_tracker.pending_exact()
        &&& self.local_pointstamp.exact() && self.final_pointstamp.exact()
    }

    /// [D3] The worker's view: its unsent progress is the pre-exchange buffer; its propagation
    /// state is the tracker's with every pointstamp change it has received (the tracker's pending
    /// batches and the post-exchange buffer) applied at once, as the spec's RecvUpd applies them.
    pub closed spec fn lview(&self) -> LView<TInner> {
        let tr = self.pointstamp_tracker;
        let shape = tr.shape();
        LView {
            temp: batch_msg(shape, self.local_pointstamp@),   // [code]
            // [D7] the post-exchange buffer's inner part: its entries at child 0's ports are reported
            // to the parent when drained, never applied
            prop: cm_all(dataflow_of(tr), pconfig_of(tr), pending_view(tr).add(inner_part(ext_of::<TInner>(shape), batch_msg(shape, self.final_pointstamp@)))),   // [code]
        }
    }

    /// [StateMatch] The ties of the replay's fields to the code (theory/contract-framework.md §8.4; timely
    /// roadmap.md §12): none. when: -; relation: true. reason: both fields of the view (`lview`) are computed from the
    /// code's buffers and tracker, so the equation alone ties the replay to the code.
    pub open spec fn replay_fields_inv(&self, s: LView<TInner>) -> bool {
        true
    }

    /// [D3] The refinement of the Combined model's worker: the views run along the log (for a
    /// lawful type, inside the gate, while exact) and end at the current view. [StateMatch] `logs_core` holds
    /// StateMatch (`replay == lview`, with `replay_fields_inv`) beside LogRefines and IOMatch; `outputs_ok` binds
    /// what the log says each child was told to the view's frontiers (the output to the children, IOMatch's kind);
    /// `scope_out_ok` is the code's own invariant (`code_inv` in the format): the scope's output capabilities are
    /// the image of the tracker's output view.
    pub open spec fn logs(&self) -> bool {
        &&& self.logs_core()
        &&& self.outputs_ok()
        &&& self.scope_out_ok()
    }

    /// [D7] The flags under which the scope's output side is accounted exactly: lawful types at
    /// both levels, the tracker exact (every `results_in` total, G3) with exact output batches,
    /// every output capability's accumulation exact.
    pub closed spec fn out_flags(&self) -> bool {
        &&& laws_hold::<TInner>() && laws_hold::<TOuter>()
        &&& self.pointstamp_tracker.spec_exact() && self.pointstamp_tracker.spec_out_exact()
        &&& forall|o: int| 0 <= o < self.output_capabilities@.len() ==> (#[trigger] self.output_capabilities@[o]).updates_exact()
    }

    /// [D7] The scope's output side in flight (roadmap §3.3.3): each output capability, plus what
    /// the tracker's output batch still holds, is the output view (the images of the pointstamp
    /// frontiers under the scope-output tables), through `to_outer`.
    pub closed spec fn out_pending(&self) -> bool {
        self.out_flags() ==> forall|o: int, v: TOuter| 0 <= o < self.outputs ==>
            #[trigger] antichain_view(self.output_capabilities@[o]).zcount(v)
                + image_count(outer_fn::<TInner, TOuter>(), zmset_of(self.pointstamp_tracker.spec_out_batch(o)), v)
            == image_count(outer_fn::<TInner, TOuter>(), out_view(self.pointstamp_tracker, o), v)
    }

    /// [D7] Between calls nothing is pending at the outputs: each output capability is the output
    /// view's image.
    pub closed spec fn scope_out_ok(&self) -> bool {
        &&& forall|o: int| 0 <= o < self.outputs ==> (#[trigger] self.pointstamp_tracker.spec_out_batch(o)).len() == 0
        &&& self.out_pending()
    }

    /// [D7] The number of scope outputs, and the output capability at `o` as a multiset (its
    /// updates), for contracts.
    pub closed spec fn spec_outputs(&self) -> int { self.outputs as int }
    /// [D7] Whether the scope's table is known complete (`build_tracker`'s flag).
    pub closed spec fn spec_tables_ok(&self) -> bool { self.tables_ok@ }
    pub closed spec fn spec_out_caps(&self, o: int) -> ZMset<TOuter> { antichain_view(self.output_capabilities@[o]) }
    /// [D7] The tracker's pointstamps (the view's `pts` once nothing is pending), for contracts.
    pub closed spec fn spec_pts(&self) -> Seq<ZMset<TInner>> { pconfig_of(self.pointstamp_tracker).pts }

    /// [D7 step 2] The scope's table of summaries to its outputs, by location index: the tracker's
    /// rows for the children's ports, the scope summary's rows for the scope's inputs (what
    /// `allocate_from` does with `summarize_outputs`'s table: a scope input's row is the scope's
    /// summary to its parent, not an entry of `output_changes`).
    pub closed spec fn sum_to_scope(&self) -> spec_fn(int, int) -> Set<TInner::Summary> {
        let tr = self.pointstamp_tracker;
        sum_to_parts::<TInner>(tr.shape(), tr.spec_tsums(), tr.spec_ssums(), self.scope_summary@)
    }

    /// [D7 step 2] The scope's output `o`, by location index, and the locations that are not
    /// scope outputs.
    pub open spec fn oloc_of(shape: Seq<(int, int)>) -> spec_fn(int) -> int { oloc_of(shape) }
    pub open spec fn not_out_of(shape: Seq<(int, int)>) -> spec_fn(int) -> bool { not_out_of(shape) }

    /// [D7 step 2] The scope's table is complete for its graph (`summarize_outputs`'s
    /// `table_complete`, read through `allocate_from`'s distribution of the rows).
    pub open spec fn scope_tables_complete(&self) -> bool {
        sum_complete(self.dataflow(), self.sum_to_scope(), Self::oloc_of(self.spec_shape()), Self::not_out_of(self.spec_shape()), self.spec_shape()[0].0)
    }

    /// [D7 step 2] THE SCOPE'S OUTPUT REPORT IS SAFE (roadmap §3.3.3). Take a worker whose view of
    /// the pointstamps is the tracker's (after its `Propagate`), any reachable configuration of
    /// the nested model (`c_invs_ext`), and any record `(l, u)` not at a scope output with a path
    /// of summary `s` to output `o`. Either the scope's output capability at `o` (what it reports
    /// to its parent as `internals`) holds an element at or below `to_outer(results_in(u, s))`,
    /// or a pointstamp at a scope input `i` (the parent's own frontier there) with a scope-summary
    /// row from `i` to `o` lands at or below `results_in(u, s)`: what the scope does not report,
    /// the parent sees through its own frontier and the scope's summary.
    pub proof fn lemma_scope_output(&self, c: CConfig<TInner>, q: int, l: int, u: TInner, o: int, s: TInner::Summary)
        requires
            self.wf(), self.logs(), self.out_flags(), to_outer_mono::<TInner, TOuter>(), self.spec_tables_ok(),
            self.dataflow().wf(), self.dataflow().no_zero_cycle(),
            c_invs_ext(self.dataflow(), self.ext(), c), 0 <= q < c.exch.n,
            c.prop[q].pts == self.spec_pts(),
            records(c.exch).zcount((l, u)) > 0, !self.ext().is_tgt((l, u)),
            0 <= o < self.spec_outputs(), is_path_sum(self.dataflow(), l, Self::oloc_of(self.spec_shape())(o), s),
        ensures
            (exists|t2: TOuter| #[trigger] crate::protocol::Timely::order::frontier(po_of::<TOuter>(), self.spec_out_caps(o)).contains(t2)
                && t2.spec_less_equal(&s.spec_results_in(u).spec_to_outer()))
            || (exists|l2: int, u2: TInner, s2: TInner::Summary| 0 <= l2 < num_locations(self.spec_shape()) && n0_source(self.spec_shape(), l2)
                && #[trigger] crate::protocol::Timely::order::frontier(po_of::<TInner>(), self.spec_pts()[l2]).contains(u2)
                && #[trigger] self.sum_to_scope()(l2, o).contains(s2)
                && s2.spec_results_in(u2).spec_less_equal(&s.spec_results_in(u))),
    {
        let g = self.dataflow();
        let e = self.ext();
        let tr = self.pointstamp_tracker;
        let shape = tr.shape();
        let oloc = Self::oloc_of(shape);
        let not_out = Self::not_out_of(shape);
        self.lemma_scope_ext_wf();
        // the table is complete (the flag, through `wf`)
        reveal(tables_ok_parts);
        assert(self.scope_tables_complete());
        assert forall|x: (int, TInner)| !(#[trigger] e.is_tgt(x)) implies not_out(x.0) by {}
        assert(shape[0].0 == self.outputs as int);
        lemma_scope_out(g, e, c, q, self.sum_to_scope(), oloc, not_out, shape[0].0, l, u, o, s);
        let (l2, u2, s2) = choose|l2: int, u2: TInner, s2: TInner::Summary|
            #[trigger] crate::protocol::Timely::order::frontier(g.po, c.prop[q].pts[l2]).contains(u2) && #[trigger] self.sum_to_scope()(l2, o).contains(s2)
            && g.po.le(g.results_in(u2, s2), g.results_in(u, s)) && g.loc_ok(l2) && not_out(l2);
        assert(g.po == po_of::<TInner>());
        assert(g.results_in(u2, s2) == s2.spec_results_in(u2));
        assert(g.results_in(u, s) == s.spec_results_in(u));
        if n0_source(shape, l2) {
            assert(s2.spec_results_in(u2).spec_less_equal(&s.spec_results_in(u)));
        } else {
            // a child's port: the tracker's row, so the output view holds the image
            assert(!n0_target(shape, l2));
            assert(self.sum_to_scope()(l2, o) == summaries_to(loc_entries(tr, loc_of_index(shape, l2)), o));
            let r = s2.spec_results_in(u2);
            crate::protocol::Timely::propagate::lemma_zcount_frontier_mset(po_of::<TInner>(), pconfig_of(tr).pts[l2], u2);
            lemma_out_view_pos(tr, o, l2, u2, s2);
            let of = outer_fn::<TInner, TOuter>();
            crate::protocol::Timely::image::lemma_image_pos_of(of, out_view(tr, o), r);
            // nothing is pending at the outputs between calls: the capability is the image
            assert(tr.spec_out_batch(o) =~= Seq::<(TInner, i64)>::empty());
            lemma_zmset_of_empty::<TInner>();
            crate::protocol::Timely::zmset::lemma_empty_wf::<TInner>();
            crate::protocol::Timely::zmset::lemma_add_empty(ZMset::<TInner>::empty());
            crate::protocol::Timely::image::lemma_image_add(of, ZMset::<TInner>::empty(), ZMset::<TInner>::empty(), r.spec_to_outer());
            let caps = self.spec_out_caps(o);
            assert(caps.zcount(r.spec_to_outer()) > 0);
            reveal(laws_hold);
            lemma_laws_antichain::<TOuter>();
            crate::protocol::Timely::order::lemma_frontier_below(po_of::<TOuter>(), caps, r.spec_to_outer());
            let t2 = choose|x: TOuter| #[trigger] crate::protocol::Timely::order::frontier(po_of::<TOuter>(), caps).contains(x) && po_of::<TOuter>().le(x, r.spec_to_outer());
            // to_outer is monotone, the outer order transitive
            assert(r.spec_less_equal(&s.spec_results_in(u)));
            assert(r.spec_to_outer().spec_less_equal(&s.spec_results_in(u).spec_to_outer()));
            assert(t2.spec_less_equal(&r.spec_to_outer()));
            assert(t2.spec_less_equal(&s.spec_results_in(u).spec_to_outer()));
        }
    }

    /// [D7] What the output side depends on is framed by the tracker's view and the capabilities.
    proof fn lemma_out_pending_frame(a: Self, b: Self)
        requires
            Tracker::<TInner>::same_view(a.pointstamp_tracker, b.pointstamp_tracker),
            b.output_capabilities == a.output_capabilities, b.outputs == a.outputs,
        ensures a.out_pending() ==> b.out_pending(), a.scope_out_ok() ==> b.scope_out_ok(),
    {
        Tracker::<TInner>::lemma_same_view_out(a.pointstamp_tracker, b.pointstamp_tracker);
        assert forall|o: int| 0 <= o < a.outputs implies #[trigger] out_view(b.pointstamp_tracker, o) == out_view(a.pointstamp_tracker, o) by {
            lemma_out_view_congr(a.pointstamp_tracker, b.pointstamp_tracker, o);
        }
        assert(b.out_flags() == a.out_flags());
    }

    /// [D3] The log part of `logs`.
    pub open spec fn logs_core(&self) -> bool {
        &&& gl::fully_closed(self.log_of())
        &&& gl::env_ok(self.log_of()) // [R5b] environment marks only between segments
        &&& laws_hold::<TInner>() && self.gate() && self.view_exact() ==> {
            &&& gl::log_inv(self.consts(), self.init_lview(), self.log_of())
            &&& gl::replay(self.init_lview(), self.log_of()) == self.lview()
            &&& self.replay_fields_inv(gl::replay(self.init_lview(), self.log_of())) // [StateMatch] the ties (none)
            // [R8] the output binding: what the transport was handed is what the log's `Send` records say
            &&& self.spec_sent() == gl::sends_of(self.log_of())
            // [IOMatch-in] the input binding: what the transport delivered is what the log's `RecvUpd` segments consumed
            &&& self.spec_received() == gl::recv_msgs_of(self.log_of())
        }
    }

    /// [§8.6] The guard under which the I/O records are bound to the log (`logs_core`'s): lawful types, the gate, an
    /// exact view.
    pub open spec fn io_bound(&self) -> bool {
        laws_hold::<TInner>() && self.gate() && self.view_exact()
    }

    /// [§8.6] crate::protocol::ghost_log_io::Match at a step against the log (`o` the scope on entry), in the library's words: the send record's
    /// gain is the log's new `Send`s and the receive record's gain the messages of the log's new `RecvUpd` segments,
    /// each in order, read as they are.
    pub open spec fn io_step(&self, o: Self) -> bool {
        &&& crate::protocol::ghost_log_io::sent_equal(o.spec_sent(), self.spec_sent(), crate::protocol::ghost_log_io::as_is::<ZMset<(int, TInner)>>(),
                gl::sends_of(self.log_of()).skip(gl::sends_of(o.log_of()).len() as int))
        &&& crate::protocol::ghost_log_io::recvd_equal(o.spec_received(), self.spec_received(), crate::protocol::ghost_log_io::as_is::<(int, int, ZMset<(int, TInner)>)>(),
                gl::recv_msgs_of(self.log_of()).skip(gl::recv_msgs_of(o.log_of()).len() as int))
    }

    /// [§8.6] `io_step` from the bindings before and after (`logs_core`) and the records' growth.
    pub proof fn lemma_io_step(&self, o: Self)
        requires o.logs_core(), self.logs_core(), o.io_bound(), self.io_bound(),
            o.spec_sent().is_prefix_of(self.spec_sent()), o.spec_received().is_prefix_of(self.spec_received()),
        ensures self.io_step(o),
    {
        let (s0, s1) = (o.spec_sent(), self.spec_sent());
        let (r0, r1) = (o.spec_received(), self.spec_received());
        crate::protocol::ghost_log_io::lemma_gain_crossed(s0, s1);
        crate::protocol::ghost_log_io::lemma_sent_equal_as_is(s0, s1, crate::protocol::ghost_log_io::gain(s0, s1));
        crate::protocol::ghost_log_io::lemma_gain_crossed(r0, r1);
        crate::protocol::ghost_log_io::lemma_recvd_equal_as_is(r0, r1, crate::protocol::ghost_log_io::gain(r0, r1));
    }

    /// [R8] What the worker has handed its transport (the progcaster's record), for contracts.
    pub closed spec fn spec_sent(&self) -> Seq<ZMset<(int, TInner)>> { self.progcaster.sent() }
    /// [IOMatch-in] What the transport has delivered to the worker (the progcaster's record), for contracts.
    pub closed spec fn spec_received(&self) -> Seq<(int, int, ZMset<(int, TInner)>)> { self.progcaster.received() }

    /// [D4] The output coupling (roadmap §2.4): nothing pushed is pending between calls, and the
    /// frontier each child has been told at an input (`told`: the sum of the changes handed to its
    /// `shared_progress.frontiers`) is the frontier of the view's implications there (while exact,
    /// for a lawful type).
    pub closed spec fn outputs_ok(&self) -> bool {
        let shape = self.pointstamp_tracker.shape();
        self.gate() ==> {
            &&& self.pointstamp_tracker.spec_pushed().len() == 0
            &&& laws_hold::<TInner>() && self.view_exact() ==> forall|i: int| 0 <= i < num_locations(shape) && (loc_of_index(shape, i).port is Target)
                ==> #[trigger] gl::told_at(self.log_of(), i) == frontier_mset(po_of::<TInner>(), self.lview().prop.imp[i])
        }
    }

    /// [D4] What a child has been told is the frontier of the worker's implications at its input
    /// (`theorem_frontier_output` in `compose.rs` says where that frontier stands).
    pub proof fn lemma_frontier_told(&self)
        requires self.wf(), self.logs(), laws_hold::<TInner>(), self.gate(), self.view_exact(),
        ensures
            self.spec_told().len() == num_locations(self.spec_shape()),
            forall|i: int| 0 <= i < num_locations(self.spec_shape()) && (loc_of_index(self.spec_shape(), i).port is Target)
                ==> #[trigger] self.spec_told()[i] == frontier_mset(po_of::<TInner>(), self.lview().prop.imp[i]),
    {
        let shape = self.spec_shape();
        lemma_node_offset_mono(shape, 0, shape.len() as int); // num_locations >= 0: the told sequence has that length
        assert(num_locations(shape) >= 0);
    }

    /// [D4] Ready for `initialize`'s injection: nothing sent, nothing tracked, no action logged
    /// (what `assemble` delivers, G13).
    pub closed spec fn init_ready(&self) -> bool {
        &&& self.lview().temp == ZMset::<(int, TInner)>::empty()
        &&& pconfig_of(self.pointstamp_tracker) == init_pconfig(self.dataflow())
        &&& gl::env_marks_after(Seq::<gl::Entry<TInner>>::empty(), self.log@@) // [R5b] no action yet; the hooks' marks may precede it
    }

    /// [D4] The worker's certificate, as the composition takes it (`compose::certs_ok`): inside
    /// the gate, for a lawful type and while exact, the views run along the log from the initial
    /// view with the injected records.
    pub proof fn lemma_worker_cert(&self)
        requires self.wf(), self.logs(), laws_hold::<TInner>(), self.gate(), self.view_exact(),
        ensures
            local_run(self.dataflow(), self.ext(), self.spec_views(), self.spec_log()),
            self.spec_views()[0] == init_view(self.dataflow(), self.spec_records()),
            self.spec_views().last() == self.lview(),
    {
        gl::lemma_local_run_of_log(self.consts(), self.init_lview(), self.log_of()); // [R2] the bridge
    }

    /// [R5] The worker's certificate on its log, as `compose::certs_ok_e` takes it: inside the gate,
    /// for a lawful type and while exact, the log is certified from the initial view and closed, and
    /// replays to the worker's view.
    pub proof fn lemma_worker_cert_e(&self)
        requires self.wf(), self.logs(), laws_hold::<TInner>(), self.gate(), self.view_exact(),
        ensures
            gl::log_inv(self.consts(), self.init_lview(), self.log_of()),
            gl::fully_closed(self.log_of()),
            gl::env_ok(self.log_of()),
            gl::replay(self.init_lview(), self.log_of()) == self.lview(),
            self.spec_sent() == gl::sends_of(self.log_of()), // [R8] the output binding
            self.spec_received() == gl::recv_msgs_of(self.log_of()), // [IOMatch-in] the input binding
    {
    }

    /// [D3] What the methods that touch neither buffer nor the tracker's per-operator state,
    /// worklist and pending batches leave as it was: the view, the log and the gate.
    spec fn view_frame(a: Self, b: Self) -> bool {
        &&& Self::view_frame_core(a, b)
        &&& b.pointstamp_tracker.spec_pushed() == a.pointstamp_tracker.spec_pushed()
    }

    /// [R3] `view_frame_core` with the log grown by marks only (what the hand-out loop of
    /// `propagate_pointstamps` keeps while it records what each input is told).
    spec fn view_frame_marks(a: Self, b: Self) -> bool {
        &&& Tracker::<TInner>::same_view(a.pointstamp_tracker, b.pointstamp_tracker)
        &&& b.output_capabilities == a.output_capabilities
        &&& b.pointstamp_tracker.spec_target_changes() == a.pointstamp_tracker.spec_target_changes()
        &&& b.pointstamp_tracker.spec_source_changes() == a.pointstamp_tracker.spec_source_changes()
        &&& b.pointstamp_tracker.pending_exact() == a.pointstamp_tracker.pending_exact()
        &&& b.local_pointstamp == a.local_pointstamp && b.final_pointstamp == a.final_pointstamp
        &&& b.children == a.children && b.inputs == a.inputs && b.outputs == a.outputs
        &&& gl::marks_after(a.log@@, b.log@@) && b.exact == a.exact && b.records == a.records
        &&& b.progcaster == a.progcaster
    }

    /// [R3] Under the marks frame, the log part of `logs` is as before (marks are passive).
    proof fn lemma_view_frame_marks_logs(a: Self, b: Self)
        requires Self::view_frame_marks(a, b), a.logs_core(),
        ensures b.logs_core(), b.lview() == a.lview(), b.gate() == a.gate(), b.view_exact() == a.view_exact(),
    {
        assert(b.pointstamp_tracker.shape() == a.pointstamp_tracker.shape());
        assert(pending_view(b.pointstamp_tracker) == pending_view(a.pointstamp_tracker));
        assert(dataflow_of(b.pointstamp_tracker) == dataflow_of(a.pointstamp_tracker));
        assert(b.lview() == a.lview());
        assert(b.consts() == a.consts() && b.init_lview() == a.init_lview());
        if laws_hold::<TInner>() && a.gate() && a.view_exact() {
            gl::lemma_marks_keep(a.consts(), a.init_lview(), a.log@@, b.log@@);
        } else {
            gl::lemma_marks_keep_closed(a.log@@, b.log@@);
        }
        gl::lemma_env_ok_marks(a.log@@, b.log@@); // [R5b]
    }

    /// [D4] `view_frame` without the output side (the pushed changes and `told`).
    spec fn view_frame_core(a: Self, b: Self) -> bool {
        &&& Tracker::<TInner>::same_view(a.pointstamp_tracker, b.pointstamp_tracker)
        &&& b.output_capabilities == a.output_capabilities
        &&& b.pointstamp_tracker.spec_target_changes() == a.pointstamp_tracker.spec_target_changes()
        &&& b.pointstamp_tracker.spec_source_changes() == a.pointstamp_tracker.spec_source_changes()
        &&& b.pointstamp_tracker.pending_exact() == a.pointstamp_tracker.pending_exact()
        &&& b.local_pointstamp == a.local_pointstamp && b.final_pointstamp == a.final_pointstamp
        &&& b.children == a.children && b.inputs == a.inputs && b.outputs == a.outputs
        &&& b.log == a.log && b.exact == a.exact && b.records == a.records
        &&& b.progcaster == a.progcaster
    }

    proof fn lemma_view_frame_trans(a: Self, b: Self, c: Self)
        requires Self::view_frame(a, b), Self::view_frame(b, c),
        ensures Self::view_frame(a, c),
    {
    }

    proof fn lemma_view_frame_core_trans(a: Self, b: Self, c: Self)
        requires Self::view_frame_core(a, b), Self::view_frame_core(b, c),
        ensures Self::view_frame_core(a, c),
    {
    }

    /// Under the core frame, the view (and so `logs_core`) is as before.
    proof fn lemma_view_frame_core_logs(a: Self, b: Self)
        requires Self::view_frame_core(a, b), a.logs_core(),
        ensures b.logs_core(), b.lview() == a.lview(), b.gate() == a.gate(), b.view_exact() == a.view_exact(),
    {
        assert(b.pointstamp_tracker.shape() == a.pointstamp_tracker.shape());
        assert(pending_view(b.pointstamp_tracker) == pending_view(a.pointstamp_tracker));
        assert(dataflow_of(b.pointstamp_tracker) == dataflow_of(a.pointstamp_tracker));
        assert(b.lview() == a.lview());
    }

    /// Under the frame, the view (and so `logs`) is as before.
    proof fn lemma_view_frame_logs(a: Self, b: Self)
        requires Self::view_frame(a, b), a.logs(),
        ensures b.logs(), b.lview() == a.lview(), b.gate() == a.gate(), b.view_exact() == a.view_exact(),
    {
        Self::lemma_view_frame_core_logs(a, b);
        assert(b.outputs_ok());
        Self::lemma_out_pending_frame(a, b);
    }

    /// [D7] `view_frame` without the scope's output side (the tracker's output batches and the
    /// output capabilities): what the internals loop of `propagate_pointstamps` keeps.
    spec fn view_frame_noout(a: Self, b: Self) -> bool {
        &&& pconfig_of(a.pointstamp_tracker) == pconfig_of(b.pointstamp_tracker)
        &&& a.pointstamp_tracker.shape() == b.pointstamp_tracker.shape()
        &&& a.pointstamp_tracker.spec_nodes() == b.pointstamp_tracker.spec_nodes() && a.pointstamp_tracker.spec_edges() == b.pointstamp_tracker.spec_edges()
        &&& a.pointstamp_tracker.spec_exact() == b.pointstamp_tracker.spec_exact() && a.pointstamp_tracker.spec_guarded() == b.pointstamp_tracker.spec_guarded()
        &&& a.pointstamp_tracker.spec_tsums() == b.pointstamp_tracker.spec_tsums() && a.pointstamp_tracker.spec_ssums() == b.pointstamp_tracker.spec_ssums()
        &&& b.pointstamp_tracker.spec_outputs() == a.pointstamp_tracker.spec_outputs()
        &&& b.pointstamp_tracker.spec_target_changes() == a.pointstamp_tracker.spec_target_changes()
        &&& b.pointstamp_tracker.spec_source_changes() == a.pointstamp_tracker.spec_source_changes()
        &&& b.pointstamp_tracker.pending_exact() == a.pointstamp_tracker.pending_exact()
        &&& b.local_pointstamp == a.local_pointstamp && b.final_pointstamp == a.final_pointstamp
        &&& b.children == a.children && b.inputs == a.inputs && b.outputs == a.outputs
        &&& b.log == a.log && b.exact == a.exact && b.records == a.records
        &&& b.pointstamp_tracker.spec_pushed() == a.pointstamp_tracker.spec_pushed()
        &&& b.output_capabilities@.len() == a.output_capabilities@.len()
        &&& b.progcaster == a.progcaster
    }

    proof fn lemma_view_frame_noout_logs(a: Self, b: Self)
        requires Self::view_frame_noout(a, b), a.logs_core(), a.outputs_ok(),
        ensures b.logs_core(), b.outputs_ok(), b.lview() == a.lview(), b.gate() == a.gate(), b.view_exact() == a.view_exact(),
    {
        assert(b.pointstamp_tracker.shape() == a.pointstamp_tracker.shape());
        assert(pending_view(b.pointstamp_tracker) == pending_view(a.pointstamp_tracker));
        assert(dataflow_of(b.pointstamp_tracker) == dataflow_of(a.pointstamp_tracker));
        assert(b.lview() == a.lview());
        assert(b.outputs_ok());
    }

    /// [D7] The propagation moved the output side in step: what the output batches gained is
    /// what the output view gained, so the capabilities plus the batches are still its image.
    proof fn lemma_out_propagate(s0: Self, tr1: Tracker<TInner>, s: Self)
        requires
            s0.wf(), s0.scope_out_ok(),
            Tracker::<TInner>::same_view(s0.pointstamp_tracker, tr1),
            s.output_capabilities == s0.output_capabilities, s.outputs == s0.outputs,
            s.pointstamp_tracker.spec_outputs() == tr1.spec_outputs(), s.pointstamp_tracker.shape() == tr1.shape(),
            same_tables(tr1, s.pointstamp_tracker),
            s.pointstamp_tracker.spec_exact() ==> tr1.spec_exact(),
            s.pointstamp_tracker.spec_out_exact() ==> tr1.spec_out_exact(),
            laws_hold::<TInner>() && s.pointstamp_tracker.spec_exact() && s.pointstamp_tracker.spec_out_exact() ==> outs_since(tr1, s.pointstamp_tracker),
        ensures s.out_pending(),
    {
        let tr0 = s0.pointstamp_tracker;
        let tr2 = s.pointstamp_tracker;
        if s.out_flags() {
            Tracker::<TInner>::lemma_same_view_out(tr0, tr1);
            assert(s0.out_flags());
            assert forall|o: int, v: TOuter| 0 <= o < s.outputs implies
                #[trigger] antichain_view(s.output_capabilities@[o]).zcount(v)
                    + image_count(outer_fn::<TInner, TOuter>(), zmset_of(tr2.spec_out_batch(o)), v)
                == image_count(outer_fn::<TInner, TOuter>(), out_view(tr2, o), v) by {
                let of = outer_fn::<TInner, TOuter>();
                let ob = zmset_of(tr2.spec_out_batch(o));
                lemma_out_view_congr(tr0, tr1, o);
                assert(tr0.spec_out_batch(o).len() == 0);
                assert(tr1.spec_out_batch(o) =~= Seq::<(TInner, i64)>::empty());
                lemma_zmset_of_empty::<TInner>();
                // pointwise: the old view is the new view less the batch
                assert forall|u: TInner| #[trigger] out_view(tr1, o).zcount(u) == out_view(tr2, o).sub(ob).zcount(u) by {
                    lemma_zcount_out_view(tr1, o, u);
                    lemma_zcount_out_view(tr2, o, u);
                    assert(oc_cnt(tr2, o, u) + out_cnt(tr1, o, u) == oc_cnt(tr1, o, u) + out_cnt(tr2, o, u));
                    crate::protocol::Timely::zmset::lemma_zcount_empty::<TInner>(u);
                    crate::protocol::Timely::zmset::lemma_zcount_sub(out_view(tr2, o), ob, u);
                }
                crate::protocol::Timely::image::lemma_image_congr(of, out_view(tr1, o), out_view(tr2, o).sub(ob), v);
                crate::protocol::Timely::image::lemma_image_sub(of, out_view(tr2, o), ob, v);
                assert(antichain_view(s0.output_capabilities@[o]).zcount(v)
                    + image_count(of, zmset_of(tr0.spec_out_batch(o)), v) == image_count(of, out_view(tr0, o), v));
                assert(tr0.spec_out_batch(o) =~= Seq::<(TInner, i64)>::empty());
                crate::protocol::Timely::zmset::lemma_empty_wf::<TInner>();
                crate::protocol::Timely::zmset::lemma_add_empty(ZMset::<TInner>::empty());
                crate::protocol::Timely::image::lemma_image_add(of, ZMset::<TInner>::empty(), ZMset::<TInner>::empty(), v);
            }
        }
    }

    /// [D7] One output drained into its capability: the capability gained the batch's image, the
    /// batch is empty, nothing else on the output side moved.
    proof fn lemma_out_drain_step(a: Self, b: Self, output: int, drained: Seq<(TInner, i64)>)
        requires
            a.wf(), 0 <= output < a.outputs, a.out_pending(),
            b.outputs == a.outputs, b.output_capabilities@.len() == a.output_capabilities@.len(),
            b.pointstamp_tracker.shape() == a.pointstamp_tracker.shape(), b.pointstamp_tracker.spec_outputs() == a.pointstamp_tracker.spec_outputs(),
            pconfig_of(b.pointstamp_tracker).pts == pconfig_of(a.pointstamp_tracker).pts,
            same_tables(a.pointstamp_tracker, b.pointstamp_tracker),
            b.pointstamp_tracker.spec_exact() == a.pointstamp_tracker.spec_exact(),
            forall|o: int| 0 <= o < a.outputs ==> #[trigger] b.pointstamp_tracker.spec_out_exact_at(o) == a.pointstamp_tracker.spec_out_exact_at(o),
            b.pointstamp_tracker.spec_out_batch(output).len() == 0,
            forall|o: int| 0 <= o < a.outputs && o != output ==> #[trigger] b.pointstamp_tracker.spec_out_batch(o) == a.pointstamp_tracker.spec_out_batch(o),
            a.pointstamp_tracker.spec_out_exact_at(output) && key_laws::<TInner>() ==> zmset_of(drained) == zmset_of(a.pointstamp_tracker.spec_out_batch(output)),
            forall|o: int| 0 <= o < a.outputs && o != output ==> #[trigger] b.output_capabilities@[o] == a.output_capabilities@[o],
            b.output_capabilities@[output].updates_exact() ==> a.output_capabilities@[output].updates_exact(),
            b.output_capabilities@[output].updates_exact() && antichain_laws::<TOuter>() ==>
                zmset_of(b.output_capabilities@[output].spec_updates())
                    == zmset_of(a.output_capabilities@[output].spec_updates() + drained.map_values(crate::ports::timely::progress::subgraph::outer_entry::<TInner, TOuter>())),
        ensures b.out_pending(),
    {
        let ta = a.pointstamp_tracker;
        let tb = b.pointstamp_tracker;
        if b.out_flags() {
            ta.lemma_out_exact_at();
            tb.lemma_out_exact_at();
            assert(ta.spec_outputs() == a.outputs);
            assert forall|o: int| 0 <= o < ta.spec_outputs() implies #[trigger] ta.spec_out_exact_at(o) by {
                assert(tb.spec_out_exact_at(o));
            }
            assert(ta.spec_out_exact());
            assert forall|o: int| 0 <= o < a.output_capabilities@.len() implies (#[trigger] a.output_capabilities@[o]).updates_exact() by {
                assert(b.output_capabilities@[o].updates_exact());
                if o != output { assert(b.output_capabilities@[o] == a.output_capabilities@[o]); }
            }
            assert(a.out_flags());
            reveal(laws_hold);
            lemma_laws_antichain::<TOuter>();
            let of = outer_fn::<TInner, TOuter>();
            assert forall|o: int, v: TOuter| 0 <= o < b.outputs implies
                #[trigger] antichain_view(b.output_capabilities@[o]).zcount(v)
                    + image_count(of, zmset_of(tb.spec_out_batch(o)), v)
                == image_count(of, out_view(tb, o), v) by {
                lemma_out_view_congr(ta, tb, o);
                assert(antichain_view(a.output_capabilities@[o]).zcount(v)
                    + image_count(of, zmset_of(ta.spec_out_batch(o)), v) == image_count(of, out_view(ta, o), v));
                if o == output {
                    let ent = crate::ports::timely::progress::subgraph::outer_entry::<TInner, TOuter>();
                    let m = |e: (TInner, i64)| (of(e.0), e.1);
                    assert(drained.map_values(ent) =~= drained.map_values(m));
                    lemma_zmset_of_add(a.output_capabilities@[output].spec_updates(), drained.map_values(m));
                    crate::protocol::Timely::zmset::lemma_zcount_add(zmset_of(a.output_capabilities@[output].spec_updates()), zmset_of(drained.map_values(m)), v);
                    lemma_zmset_of_map(drained, of, v);
                    crate::protocol::Timely::image::lemma_image_congr(of, zmset_of(drained), zmset_of(ta.spec_out_batch(output)), v);
                    assert(tb.spec_out_batch(output) =~= Seq::<(TInner, i64)>::empty());
                    lemma_zmset_of_empty::<TInner>();
                    crate::protocol::Timely::zmset::lemma_empty_wf::<TInner>();
                    crate::protocol::Timely::zmset::lemma_add_empty(ZMset::<TInner>::empty());
                    crate::protocol::Timely::image::lemma_image_add(of, ZMset::<TInner>::empty(), ZMset::<TInner>::empty(), v);
                } else {
                    assert(b.output_capabilities@[o] == a.output_capabilities@[o]);
                    assert(tb.spec_out_batch(o) == ta.spec_out_batch(o));
                }
            }
        }
    }

    /// [D3] The view's `prop` is a well-shaped, canonical configuration.
    proof fn lemma_lview_wf(&self)
        requires self.wf(),
        ensures self.lview().prop.shape_ok(self.dataflow()), crate::ports::timely::refine::entries_wf(self.lview().prop),
    {
        let tr = self.pointstamp_tracker;
        lemma_pconfig_shape_ok(tr);
        lemma_cm_all_wf(dataflow_of(tr), pconfig_of(tr), pending_view(tr).add(inner_part(ext_of::<TInner>(tr.shape()), batch_msg(tr.shape(), self.final_pointstamp@))));
    }

    /// [port, D2, T13] The constructor's last step: the fields `build` computed, as one scope.
    /// Trusted at D2 (construction is plain Rust); the postcondition is the scope's
    /// well-formedness, which `build` establishes by how it wires the tracker, the children and
    /// the cells.
    #[verifier::external_body]
    fn assemble(
        name: String,
        path: PathRc,
        inputs: usize,
        outputs: usize,
        incomplete: Vec<bool>,
        incomplete_count: usize,
        activations: ActivationsCell,
        temp_active: BinaryHeap<Reverse<usize>>,
        maybe_shutdown: Vec<usize>,
        children: Vec<PerOperatorState<TInner>>,
        input_messages: Vec<SharedBatchCell<TInner>>,
        output_capabilities: Vec<MutableAntichain<TOuter>>,
        local_pointstamp: ChangeBatch<(Location, TInner)>,
        final_pointstamp: ChangeBatch<(Location, TInner)>,
        progcaster: Progcaster<TInner>,
        pointstamp_tracker: reachability::Tracker<TInner>,
        shared_progress: SharedProgressCell<TOuter>,
        scope_summary: Connectivity<TInner::Summary>,
        progress_mode: ProgressMode,
        notify_me: Vec<FrontierInterest>,
        tables_ok: Ghost<bool>,
    ) -> (r: Self)
        ensures r.wf(),
            // [D3, G13] trusted: the log starts empty at the scope's initial view; [R8, IOMatch-in] the
            // progcaster passed in is fresh (`build`), so it has handed the transport nothing and been
            // delivered nothing (`logs` says so)
            r.logs(), r.log_of().len() == 0, r.spec_exact(),
            // [D3] the scope's dataflow is its tracker's (the field is stored as given)
            r.dataflow() == dataflow_of(pointstamp_tracker),
            // [G1] the tracker's check flag is stored as given (it is `build_tracker`'s tracker)
            r.acyclic() == pointstamp_tracker.spec_acyclic(),
            // [D4, G13] trusted: no records yet (`build` passes fresh buffers and a fresh tracker,
            // G11), so the log's first view is the initial view with no records
            r.spec_records() == ZMset::<(int, TInner)>::empty(), r.init_ready(),
            // [D7] the table flag is stored as given (it is `build_tracker`'s, whose contract ties it to
            // the tracker's tables and the scope summary passed here)
            r.spec_tables_ok() == tables_ok@,
    {
        Subgraph {
            name,
            path,
            inputs,
            outputs,
            incomplete,
            incomplete_count,
            activations,
            temp_active,
            maybe_shutdown,
            children,
            input_messages,
            output_capabilities,
            local_pointstamp,
            final_pointstamp,
            progcaster,
            pointstamp_tracker,
            shared_progress,
            scope_summary,
            progress_mode,
            notify_me,
            log: Tracked::assume_new(),
            gscope: Tracked::assume_new(), // [TM-CH] trusted with the constructor (G13)
            exact: Ghost::assume_new(),
            records: Ghost::assume_new(),
            tables_ok,
        }
    }
}

impl<TOuter, TInner> Schedule for Subgraph<TOuter, TInner>
where
    TOuter: Timestamp,
    TInner: Timestamp+Refines<TOuter>,
{
    // [port, D2, T13] `&self.name` / `&self.path[..]`: through the opaque types, trusted.
    #[verifier::external_body]
    fn name(&self) -> &str { &self.name }

    #[verifier::external_body]
    fn path(&self) -> &[usize] { self.path.as_slice() }

    // [port, D2, T13] The trait method is the host's entry point: a trait method cannot carry a
    // precondition in Verus, so it is the trusted shell around `step`, which requires and
    // ensures `wf` (the host schedules only scopes it built: the host contract).
    #[verifier::external_body]
    fn schedule(&mut self) -> bool {
        self.step()
    }
}

impl<TOuter, TInner> Subgraph<TOuter, TInner>
where
    TOuter: Timestamp,
    TInner: Timestamp+Refines<TOuter>,
{
    /// The body of `Schedule::schedule`, verified.
    // [port, D2] No measure for the active-children loop: an activation can enqueue further
    // children (`extract_progress`); it terminates because the processed indices strictly
    // increase and are bounded by the children count, a liveness fact outside D2.
    #[verifier::exec_allows_no_decreases_clause]
    // [D3] One `schedule()` is one segment of the ghost log: the RecvUpd entries of the messages
    // received, the Propagate, the PerformOp of each child scheduled, the SendUpd if sent.
    pub fn step(&mut self) -> bool
        requires old(self).wf(), old(self).logs(),
        ensures self.wf(), self.logs(),
            old(self).log_of().is_prefix_of(self.log_of()), // [R2] the log only grows; every segment closed
            // [§8.6] crate::protocol::ghost_log_io::Match at the step, half 1: the two records gained what the call handed to the transport and
            // what the transport delivered to it (their gains; the call returns neither)
            crate::protocol::ghost_log_io::sent_gains(old(self).spec_sent(), self.spec_sent(), crate::protocol::ghost_log_io::gain(old(self).spec_sent(), self.spec_sent())),
            crate::protocol::ghost_log_io::recvd_gains(old(self).spec_received(), self.spec_received(), crate::protocol::ghost_log_io::gain(old(self).spec_received(), self.spec_received())),
            // [§8.6] half 2, against the log, while the bindings hold before and after (`io_bound`: the guard of
            // `logs_core`): the batches handed over are the log's new `Send`s, the messages delivered the log's new
            // `RecvUpd`s, each in order (`sent_equal`, `recvd_equal`, read as they are)
            old(self).io_bound() && self.io_bound() ==> self.io_step(*old(self)),
    {
        let ghost lh = laws_hold::<TInner>();
        let ghost s_in = *self; // [§8.6]

        // This method performs several actions related to progress tracking
        // and child operator scheduling. The actions have been broken apart
        // into atomic actions that should be able to be safely executed in
        // isolation, by a potentially clueless user (yours truly).

        self.accept_frontier();         // Accept supplied frontier changes.
        self.harvest_inputs();          // Count records entering the scope.

        // Receive post-exchange progress updates.
        let ghost before_recv = self.final_pointstamp@;
        let ghost s0 = *self;
        let recs = self.progcaster.recv(&mut self.final_pointstamp);
        proof { self.lemma_recv_keeps_wf(before_recv); }
        // [D3] the messages received are RecvUpd steps of the log
        let ghost shape = self.pointstamp_tracker.shape();
        let ghost g = self.dataflow();
        proof {
            if s0.logs() && lh && self.gate() && self.view_exact() {
                assert(s0.view_exact());
                reveal(laws_hold);
                lemma_key_laws_location();
                lemma_key_laws_pair::<Location, TInner>();
                let v0 = s0.lview();
                let f = reloc_loc::<TInner>(shape);
                let tr = self.pointstamp_tracker;
                let c = pconfig_of(tr);
                let e = self.ext();
                let pf = pending_view(tr).add(inner_part(e, batch_msg(shape, s0.final_pointstamp@)));
                // the post-exchange buffer gained the messages' multiset; its inner part the messages' inner parts
                assert(zmset_of(self.final_pointstamp@) == zmset_of(s0.final_pointstamp@).add(recs_sum(recs@)));
                lemma_image_add_zmset(f, zmset_of(s0.final_pointstamp@), recs_sum(recs@));
                lemma_image_recs_sum(shape, recs@);
                lemma_inner_part_add(e, batch_msg(shape, s0.final_pointstamp@), recs_msgs_sum(shape, recs@));
                lemma_pconfig_shape_ok(tr);
                lemma_pconfig_entries_wf(tr);
                lemma_cm_all_add(g, c, pf, inner_part(e, recs_msgs_sum(shape, recs@)));
                lemma_add_assoc(pending_view(tr), inner_part(e, batch_msg(shape, s0.final_pointstamp@)), inner_part(e, recs_msgs_sum(shape, recs@)));
                assert(self.lview().prop == cm_all(g, v0.prop, inner_part(e, recs_msgs_sum(shape, recs@))));
                assert(self.lview().temp == v0.temp);
                s0.lemma_lview_wf();
                lemma_recv_run(g, e, v0, shape, recs@);
                let vs = recv_views(g, e, v0, shape, recs@);
                assert(vs.last() == self.lview());
                gl::lemma_recv_segs(self.consts(), self.init_lview(), s0.log@@, self.me(), v0, shape, recs@); // [R2]
            }
        }
        proof { let hx = gl::recv_segs(s0.log@@, self.me(), g, self.ext(), s0.lview(), shape, recs@); gl::lemma_recv_segs_closed(s0.log@@, self.me(), g, self.ext(), s0.lview(), shape, recs@); assert(self.log@@.is_prefix_of(hx)) by { assert(self.log@@ =~= hx.subrange(0, self.log@@.len() as int)); } self.log.borrow_mut().extend_to(hx); } // [A21]
        proof {
            gl::lemma_recv_segs_closed(s0.log@@, self.me(), g, self.ext(), s0.lview(), shape, recs@); // [R2]
            assert(s0.log@@.is_prefix_of(self.log@@)) by { assert(s0.log@@ =~= self.log@@.subrange(0, s0.log@@.len() as int)); }
            if s0.logs() { assert(self.logs()); }
        }

        // Commit and propagate final pointstamps.
        let ghost sp = *self; // [R3]
        self.propagate_pointstamps();
        proof {
            gl::lemma_action_seg_closed(sp.log@@, sp.me(), LAction::Propagate, self.lview());
            lemma_prefix_trans(sp.log@@, gl::action_seg(sp.log@@, sp.me(), LAction::Propagate, self.lview()), self.log@@);
        }

        {   // Enqueue active children; scoped to let borrow drop.
            // [port, D2, T13] `for_extensions(path, |index| temp_active.push(Reverse(index)))`,
            // through the activations handle.
            self.activations.for_extensions_into(self.path.as_slice(), &mut self.temp_active);
        }

        // Schedule child operators.
        //
        // We should be able to schedule arbitrary subsets of children, as
        // long as we eventually schedule all children that need to do work.
        let ghost s1 = *self;
        let mut previous = 0;
        while let Some(Reverse(index)) = self.temp_active.pop()
            invariant self.wf(), self.logs(), s1.log@@.is_prefix_of(self.log@@), self.progcaster == s1.progcaster,
        {
            // De-duplicate, and don't revisit.
            if index > previous {
                // TODO: This is a moment where a scheduling decision happens.
                let ghost s2 = *self;
                self.activate_child(index);
                proof {
                    gl::lemma_action_after_marks_prefix(s2.log@@, self.log@@, s2.me(), LAction::PerformOp { child: index as int, delta: self.lview().temp.sub(s2.lview().temp) }, self.lview());
                    lemma_prefix_trans(s1.log@@, s2.log@@, self.log@@);
                }
                previous = index;
            }
        }

        // Transmit produced progress updates.
        let ghost s3 = *self;
        self.send_progress();
        proof { lemma_prefix_trans(s1.log@@, s3.log@@, self.log@@); }
        let ghost s4 = *self;

        // If child scopes surface more final pointstamp updates we must re-execute.
        if !self.final_pointstamp.is_empty() {
            self.activations.activate(self.path.as_slice());
        }
        proof {
            // `is_empty` compacts the post-exchange buffer: its multiset (the view) is kept
            if lh && self.gate() && self.view_exact() {
                reveal(laws_hold);
                lemma_key_laws_location();
                lemma_key_laws_pair::<Location, TInner>();
                assert(zmset_of(self.final_pointstamp@) == zmset_of(s4.final_pointstamp@));
                assert(self.lview() == s4.lview());
            }
            assert(self.logs());
        }

        // A subgraph is incomplete if any child is incomplete, or there are outstanding messages.
        let incomplete = self.incomplete_count > 0;
        let ghost s5 = *self;
        let tracking = self.pointstamp_tracker.tracking_anything();
        proof {
            if lh && self.gate() && self.view_exact() {
                assert(pending_view(self.pointstamp_tracker) == pending_view(s5.pointstamp_tracker));
                assert(self.lview() == s5.lview());
            }
            Self::lemma_out_pending_frame(s5, *self);
            assert(self.logs());
        }
        // [D3, R2] every action closed its own segment: nothing to close here
        proof { lemma_prefix_trans(old(self).log@@, s0.log@@, self.log@@); }
        proof { // [§8.6] the records only grew over the call (the receive at `recv`, the send at `send_progress`); half 2
            // from the bindings before and after
            let (a0, a1) = (s_in.spec_sent(), self.spec_sent());
            let (b0, b1) = (s_in.spec_received(), self.spec_received());
            assert(b0.is_prefix_of(b1)) by { assert(b0 =~= b1.subrange(0, b0.len() as int)); }
            assert(a0.is_prefix_of(a1)) by {
                if crate::protocol::ghost_log_io::sent_same(a0, a1) {
                    assert(a0 =~= a1.subrange(0, a0.len() as int));
                } else {
                    let m = choose|m: ZMset<(int, TInner)>| #[trigger] crate::protocol::ghost_log_io::sent_gains(a0, a1, seq![m]);
                    crate::protocol::ghost_log_io::lemma_crossed_grows(a0, a1, seq![m]);
                }
            }
            crate::protocol::ghost_log_io::lemma_gain_crossed(a0, a1);
            crate::protocol::ghost_log_io::lemma_gain_crossed(b0, b1);
            if s_in.io_bound() && self.io_bound() { self.lemma_io_step(s_in); }
        }

        incomplete || tracking
    }

    /// [D2] After `recv`: the received keys are locations of this dataflow (the channel's shape is
    /// the tracker's), so the pending final pointstamps stay in range.
    proof fn lemma_recv_keeps_wf(&self, before: Seq<((Location, TInner), i64)>)
        requires
            self.pointstamp_tracker.wf(),
            self.progcaster.shape() == self.pointstamp_tracker.shape(),
            forall|i: int| 0 <= i < before.len() ==> Tracker::<TInner>::loc_ok(self.pointstamp_tracker.shape(), (#[trigger] before[i]).0.0),
            forall|i: int| 0 <= i < self.final_pointstamp@.len() ==>
                ChangeBatch::<(Location, TInner)>::key_in(before, (#[trigger] self.final_pointstamp@[i]).0)
                || Tracker::<TInner>::loc_ok(self.progcaster.shape(), self.final_pointstamp@[i].0.0),
        ensures
            forall|i: int| 0 <= i < self.final_pointstamp@.len() ==> Tracker::<TInner>::loc_ok(self.pointstamp_tracker.shape(), (#[trigger] self.final_pointstamp@[i]).0.0),
    {
        let shape = self.pointstamp_tracker.shape();
        assert forall|i: int| 0 <= i < self.final_pointstamp@.len() implies Tracker::<TInner>::loc_ok(shape, (#[trigger] self.final_pointstamp@[i]).0.0) by {
            let k = self.final_pointstamp@[i].0;
            if ChangeBatch::<(Location, TInner)>::key_in(before, k) {
                let j = choose|j: int| 0 <= j < before.len() && (#[trigger] before[j]).0 == k;
                assert(Tracker::<TInner>::loc_ok(shape, before[j].0.0));
            }
        }
    }

    /// Schedules a child operator and collects progress statements.
    ///
    /// The return value indicates that the child task cannot yet shut down.
    // [D3] The log's PerformOp: the child's reported change enters the pre-exchange buffer
    // (its legality is the operator contract, G5, checked at composition).
    fn activate_child(&mut self, child_index: usize) -> bool
        requires old(self).wf(), child_index < old(self).children@.len(),
        ensures self.wf(),
            self.progcaster == old(self).progcaster, // [§8.6] no I/O: both records as they were
            // [R5b] the `RecvCap` marks of the messages the child consumed (the trusted hook in
            // `extract_progress`), then the PerformOp segment
            gl::action_after_marks(old(self).log@@, self.log@@, old(self).me(), LAction::PerformOp { child: child_index as int, delta: self.lview().temp.sub(old(self).lview().temp) }, self.lview()),
            old(self).logs() ==> self.logs(),
            // [IOMatch] the PerformOp's delta is the report the child exposed at this activation
            // (drained from its shared cell by `extract_progress`), as pointstamp changes
            laws_hold::<TInner>() && self.gate() && self.view_exact() ==> exists|r: ChildReport<TInner>|
                old(self).children@[child_index as int].report_shaped(r)
                && self.lview().temp.sub(old(self).lview().temp)
                    == #[trigger] batch_msg(old(self).pointstamp_tracker.shape(), old(self).children@[child_index as int].report_upds(r)),
    {
        let ghost shape = self.pointstamp_tracker.shape();
        proof { self.pointstamp_tracker.lemma_shape_len(); }
        let ghost lh = laws_hold::<TInner>();
        let ghost s0 = *self;

        // [port, D2, T3] the child is re-borrowed after the flag update (which is its own
        // function here); the original holds one borrow across both.
        let incomplete = {
            let child = &mut self.children[child_index];
            child.schedule()
        };

        self.note_incomplete(child_index, incomplete);
        let ghost s_a = *self;
        proof { assert(s_a.children@[child_index as int].local == s0.children@[child_index as int].local); }

        let child = &mut self.children[child_index];

        if !incomplete {
            // Consider shutting down the child, if neither capabilities nor input frontier.
            let child_state = self.pointstamp_tracker.node_state(child_index);
            let frontiers_empty = child_state.targets.iter().all(|x| x.implications.is_empty());
            let no_capabilities = child_state.sources.iter().all(|x| x.pointstamps.is_empty());
            if frontiers_empty && no_capabilities {
                child.shut_down();
            }
        }
        else {
            // In debug mode, check that the progress statements do not violate invariants.
            // [port, D2, T3] `#[cfg(debug_assertions)] { .. }` as `if cfg!(debug_assertions)`.
            if cfg!(debug_assertions) {
                child.validate_progress(self.pointstamp_tracker.node_state(child_index));
            }
        }

        // Extract progress statements into either pre- or post-exchange buffers.
        // [IOMatch] `rep`: the report drained (what the pre-exchange buffer gained, when local)
        let ghost mut rep = ChildReport::<TInner> { consumeds: Seq::empty(), internals: Seq::empty(), produceds: Seq::empty() };
        if child.local {
            let ghost before = self.local_pointstamp@;
            let ghost queued = self.temp_active@;
            let out = child.extract_progress(&mut self.local_pointstamp, &mut self.temp_active, Ghost(shape), Ghost(self.log@@));
            proof { let hx = out@.0; assert(self.log@@.is_prefix_of(hx)) by { assert(self.log@@ =~= hx.subrange(0, self.log@@.len() as int)); } self.log.borrow_mut().extend_to(hx); } // [A21]
            proof {
                rep = out@.1;
                Self::lemma_extract_keeps_range(*child, child_index as int, shape, before, self.local_pointstamp@, queued, self.temp_active@);
                // the child keeps its shape (`same_shape`), so the report reads as at the start
                assert(before == s0.local_pointstamp@);
                assert(child.report_upds(rep) == s0.children@[child_index as int].report_upds(rep));
                assert(child.report_shaped(rep) == s0.children@[child_index as int].report_shaped(rep));
            }
        }
        else {
            let ghost before = self.final_pointstamp@;
            let ghost queued = self.temp_active@;
            let out = child.extract_progress(&mut self.final_pointstamp, &mut self.temp_active, Ghost(shape), Ghost(self.log@@));
            proof { let hx = out@.0; assert(self.log@@.is_prefix_of(hx)) by { assert(self.log@@ =~= hx.subrange(0, self.log@@.len() as int)); } self.log.borrow_mut().extend_to(hx); } // [A21]
            proof { Self::lemma_extract_keeps_range(*child, child_index as int, shape, before, self.final_pointstamp@, queued, self.temp_active@); }
        }
        // [D3] the PerformOp step of the log: the buffer's view gained the child's change
        let ghost delta = self.lview().temp.sub(s0.lview().temp);
        let ghost l1 = self.log@@; // [R5b] the log with the hook's RecvCap marks
        proof {
            if s0.logs() { gl::lemma_env_marks_keep(self.consts(), self.init_lview(), s0.log@@, l1); }
            // the child keeps its locality (`same_shape`), so the gate is as before
            assert(self.children@.len() == s0.children@.len());
            assert(self.children@[child_index as int].local == s_a.children@[child_index as int].local);
            assert forall|n: int| 0 <= n < self.children@.len() implies (#[trigger] self.children@[n]).local == s0.children@[n].local by {
                if n != child_index { assert(self.children@[n] == s_a.children@[n]); assert(s_a.children@[n] == s0.children@[n]); }
            }
            assert(self.inputs == s0.inputs && self.outputs == s0.outputs);
            if s0.gate() {
                assert forall|n: int| 0 <= n < self.children@.len() implies (#[trigger] self.children@[n]).local by { assert(s0.children@[n].local); }
                assert(self.gate());
            }
            if self.gate() {
                assert forall|n: int| 0 <= n < s0.children@.len() implies (#[trigger] s0.children@[n]).local by { assert(self.children@[n].local); }
                assert(s0.gate());
            }
            assert(self.gate() == s0.gate());
            if s0.logs() && lh && self.gate() && self.view_exact() {
                assert(s0.view_exact());
                let v0 = s0.lview();
                assert(self.children@[child_index as int].local);
                // the pre-exchange buffer alone changed: the tracker and the post-exchange buffer are as before
                assert(self.lview().prop == v0.prop);
                lemma_image_wf(reloc_loc::<TInner>(shape), zmset_of(self.local_pointstamp@));
                lemma_add_sub_round(self.lview().temp, v0.temp);
                assert(local_step(self.dataflow(), self.ext(), v0, LAction::PerformOp { child: child_index as int, delta }, self.lview()));
                gl::lemma_action_seg(self.consts(), self.init_lview(), l1, self.me(), LAction::PerformOp { child: child_index as int, delta }, self.lview()); // [R2]
            }
        }
        // [IOMatch] inside the gate the child is local: the delta is the report drained, as changes
        proof {
            if lh && self.gate() && self.view_exact() {
                assert(self.children@[child_index as int].local);
                reveal(laws_hold);
                lemma_key_laws_location();
                lemma_key_laws_pair::<Location, TInner>();
                let c0 = s0.children@[child_index as int];
                let z = zmset_of(c0.report_upds(rep));
                let z0 = zmset_of(s0.local_pointstamp@);
                let f = reloc_loc::<TInner>(shape);
                assert(zmset_of(self.local_pointstamp@) == z0.add(z));
                lemma_image_add_zmset(f, z0, z);
                lemma_add_comm(image(f, z0), image(f, z));
                lemma_image_wf(f, z);
                lemma_add_sub_cancel(image(f, z), image(f, z0));
                assert(delta == batch_msg(shape, c0.report_upds(rep)));
                assert(c0.report_shaped(rep));
            }
        }
        proof { let hx = gl::action_seg(self.log@@, self.me(), LAction::PerformOp { child: child_index as int, delta }, self.lview()); assert(self.log@@.is_prefix_of(hx)) by { assert(self.log@@ =~= hx.subrange(0, self.log@@.len() as int)); } self.log.borrow_mut().extend_to(hx); } // [A21]
        proof {
            gl::lemma_action_seg_closed(l1, self.me(), LAction::PerformOp { child: child_index as int, delta }, self.lview());
            assert(gl::action_after_marks(s0.log@@, self.log@@, self.me(), LAction::PerformOp { child: child_index as int, delta }, self.lview())) by {
                assert(gl::env_marks_after(s0.log@@, l1) && self.log@@ == gl::action_seg(l1, self.me(), LAction::PerformOp { child: child_index as int, delta }, self.lview()));
            }
        }

        incomplete
    }

    /// [D2] The flag update of `activate_child` (its own function: the count lemmas and the
    /// scope's invariant together are heavy for the solver).
    fn note_incomplete(&mut self, child_index: usize, incomplete: bool)
        requires old(self).wf(), child_index < old(self).children@.len(),
        ensures self.wf(), *self == (Self { incomplete: self.incomplete, incomplete_count: self.incomplete_count, ..*old(self) }),
    {
        if incomplete != self.incomplete[child_index] {
            proof {
                vstd::std_specs::vec::axiom_spec_len(&self.incomplete);
                lemma_count_true_bounds(self.incomplete@);
                lemma_count_true_update(self.incomplete@, child_index as int, incomplete);
                lemma_count_true_bounds(self.incomplete@.update(child_index as int, incomplete));
            }
            if incomplete { self.incomplete_count += 1; }
            else          { self.incomplete_count -= 1; }
            self.incomplete[child_index] = incomplete;
        }
    }

    /// [D2] What a child emits (§ `PerOperatorState::emits_ok`) is a location of this dataflow,
    /// and the children it activates are children of this scope.
    proof fn lemma_extract_keeps_range(
        child: PerOperatorState<TInner>, n: int, shape: Seq<(int, int)>,
        before: Seq<((Location, TInner), i64)>, after: Seq<((Location, TInner), i64)>,
        queued: Seq<Reverse<usize>>, queued_after: Seq<Reverse<usize>>,
    )
        requires
            child.wf_at(n, shape),
            forall|i: int| 0 <= i < before.len() ==> Tracker::<TInner>::loc_ok(shape, (#[trigger] before[i]).0.0),
            forall|i: int| 0 <= i < after.len() ==>
                ChangeBatch::<(Location, TInner)>::key_in(before, (#[trigger] after[i]).0) || child.emits_ok(after[i].0.0),
            forall|i: int| 0 <= i < queued.len() ==> ((#[trigger] queued[i]).0 as int) < shape.len(),
            forall|i: int| 0 <= i < queued_after.len() ==> queued.contains(#[trigger] queued_after[i]) || child.activates(queued_after[i].0),
        ensures
            forall|i: int| 0 <= i < after.len() ==> Tracker::<TInner>::loc_ok(shape, (#[trigger] after[i]).0.0),
            forall|i: int| 0 <= i < queued_after.len() ==> ((#[trigger] queued_after[i]).0 as int) < shape.len(),
    {
        assert forall|i: int| 0 <= i < after.len() implies Tracker::<TInner>::loc_ok(shape, (#[trigger] after[i]).0.0) by {
            let k = after[i].0;
            if ChangeBatch::<(Location, TInner)>::key_in(before, k) {
                let j = choose|j: int| 0 <= j < before.len() && (#[trigger] before[j]).0 == k;
                assert(Tracker::<TInner>::loc_ok(shape, before[j].0.0));
            } else {
                child.lemma_emits_ok_loc_ok(n, shape, k.0);
            }
        }
        assert forall|i: int| 0 <= i < queued_after.len() implies ((#[trigger] queued_after[i]).0 as int) < shape.len() by {
            if queued.contains(queued_after[i]) {
                let j = choose|j: int| 0 <= j < queued.len() && queued[j] == queued_after[i];
            } else {
                child.lemma_activates_in_range(n, shape, queued_after[i].0);
            }
        }
    }

    /// Move frontier changes from parent into progress statements.
    // [D7] The log's Accept: the parent's frontier changes enter the tracker's source changes at
    // child 0, which the view applies as a received message (`cm_all`); `d` is what the pending
    // view gained. The action's guards and premise are the host's (`compose::sched_ok`).
    fn accept_frontier(&mut self)
        requires old(self).wf(),
        ensures self.wf(), self.inputs == 0 ==> *self == *old(self),
            self.progcaster == old(self).progcaster, // [§8.6] no I/O: both records as they were
            old(self).log@@.is_prefix_of(self.log@@), self.exact == old(self).exact,
            self.gate() == old(self).gate(),
            old(self).logs() ==> self.logs(),
    {
        let ghost s0 = *self;
        let ghost tr0 = self.pointstamp_tracker;
        let ghost shape = tr0.shape();
        let ghost lh = laws_hold::<TInner>();
        // [port, D2, T3 / T13] `for (port, changes) in self.shared_progress.borrow_mut().frontiers.iter_mut().enumerate()`
        // as an index loop over the cell's guard.
        let mut shared = self.shared_progress.borrow_mut();
        let n = shared.frontiers.len();
        for port in 0..n
            invariant self.wf(), n == self.inputs, shared.inputs() == self.inputs, shared.outputs() == self.outputs,
                self.inputs == old(self).inputs, self.inputs == 0 ==> *self == *old(self),
                self.children == old(self).children, self.outputs == old(self).outputs,
                self.log == old(self).log, self.exact == old(self).exact, self.progcaster == old(self).progcaster,
                self.records == s0.records, self.output_capabilities == s0.output_capabilities,
                self.local_pointstamp == s0.local_pointstamp, self.final_pointstamp == s0.final_pointstamp,
                self.pointstamp_tracker.shape() == shape, Tracker::<TInner>::same_view(tr0, self.pointstamp_tracker),
                self.pointstamp_tracker.spec_pushed() == tr0.spec_pushed(), self.pointstamp_tracker.pushed_exact() == tr0.pushed_exact(),
                self.pointstamp_tracker.pending_exact() ==> tr0.pending_exact(),
        {
            let source = Source::new(0, port);
            for (time, value) in shared.frontiers[port].drain()
                invariant self.wf(), source.node == 0, source.port == port, port < self.inputs,
                    self.inputs == old(self).inputs, self.children == old(self).children, self.outputs == old(self).outputs,
                    self.log == old(self).log, self.exact == old(self).exact, self.progcaster == old(self).progcaster,
                    self.records == s0.records, self.output_capabilities == s0.output_capabilities,
                    self.local_pointstamp == s0.local_pointstamp, self.final_pointstamp == s0.final_pointstamp,
                    self.pointstamp_tracker.shape() == shape, Tracker::<TInner>::same_view(tr0, self.pointstamp_tracker),
                    self.pointstamp_tracker.spec_pushed() == tr0.spec_pushed(), self.pointstamp_tracker.pushed_exact() == tr0.pushed_exact(),
                    self.pointstamp_tracker.pending_exact() ==> tr0.pending_exact(),
            {
                self.pointstamp_tracker.update_source(
                    source,
                    TInner::to_inner(time),
                    value
                );
            }
        }
        // [D7] the Accept step of the log: the pending view gained `d`
        let ghost tr1 = self.pointstamp_tracker;
        let ghost d = pending_view(tr1).sub(pending_view(tr0));
        proof {
            if s0.logs() && lh && self.gate() && self.view_exact() {
                assert(s0.view_exact());
                let v0 = s0.lview();
                let g = self.dataflow();
                let e = self.ext();
                let pv0 = pending_view(tr0);
                let pv1 = pending_view(tr1);
                lemma_pending_view_wf(tr1);
                lemma_add_sub_round(pv1, pv0);
                let fin = inner_part(e, batch_msg(shape, s0.final_pointstamp@));
                // pv1 + fin == (pv0 + fin) + d
                lemma_add_comm(pv0, d);
                lemma_add_assoc(d, pv0, fin);
                lemma_add_comm(d, pv0.add(fin));
                lemma_pconfig_shape_ok(tr1);
                lemma_pconfig_entries_wf(tr1);
                lemma_cm_all_add(g, pconfig_of(tr1), pv0.add(fin), d);
                assert(pconfig_of(tr1) == pconfig_of(tr0));
                assert(dataflow_of(tr1) == g);
                assert(self.lview().prop == cm_all(g, v0.prop, d));
                assert(self.lview().temp == v0.temp);
                assert(local_step(g, e, v0, LAction::Accept { d }, self.lview()));
                gl::lemma_action_seg(self.consts(), self.init_lview(), s0.log@@, self.me(), LAction::Accept { d }, self.lview()); // [R2]
                // the output coupling is as before: the implications are untouched
                assert(self.lview().prop.imp == v0.prop.imp);
            }
        }
        if n > 0 {
            proof { let hx = gl::action_seg(self.log@@, self.me(), LAction::Accept { d }, self.lview()); assert(self.log@@.is_prefix_of(hx)) by { assert(self.log@@ =~= hx.subrange(0, self.log@@.len() as int)); } self.log.borrow_mut().extend_to(hx); } // [A21]
            proof { gl::lemma_action_seg_closed(s0.log@@, self.me(), LAction::Accept { d }, self.lview()); }
        }
        proof {
            assert(s0.log@@.is_prefix_of(self.log@@)) by { assert(s0.log@@ =~= self.log@@.subrange(0, s0.log@@.len() as int)); }
            if s0.logs() {
                if n > 0 {
                    assert(self.gate() == s0.gate());
                    Self::lemma_out_pending_frame(s0, *self);
                    assert(self.logs());
                } else {
                    assert(*self == s0);
                }
            }
        }
    }

    /// Collects counts of records entering the scope.
    ///
    /// This method moves message counts from the output of child zero to the inputs to
    /// attached operators. This is a bit of a hack, because normally one finds capabilities
    /// at an operator output, rather than message counts. These counts are used only at
    /// mark [XXX] where they are reported upwards to the parent scope.
    // [D7] The log's PerformOp of operator 0 (the parent): the records that entered are the
    // pre-exchange buffer's gain, `+δ` at every target of the input's edges and `−δ` at the input
    // itself (the latter reported to the parent as consumed, when it comes back exchanged). The
    // capabilities it draws on (the delivered records, `RecvCap`) are the host's (`compose::sched_ok`).
    fn harvest_inputs(&mut self)
        requires old(self).wf(),
        ensures self.wf(), self.inputs == 0 ==> *self == *old(self),
            self.progcaster == old(self).progcaster, // [§8.6] no I/O: both records as they were
            old(self).log@@.is_prefix_of(self.log@@), self.exact == old(self).exact,
            self.gate() == old(self).gate(),
            old(self).logs() ==> self.logs(),
    {
        let ghost s0 = *self;
        let ghost shape = self.pointstamp_tracker.shape();
        let ghost lh = laws_hold::<TInner>();
        let ninputs = self.inputs;
        for input in 0 .. self.inputs
            invariant self.wf(), shape == self.pointstamp_tracker.shape(), ninputs == self.inputs,
                self.inputs == old(self).inputs, self.inputs == 0 ==> *self == *old(self),
                self.children == old(self).children, self.outputs == old(self).outputs,
                gl::env_marks_after(old(self).log@@, self.log@@), self.exact == old(self).exact, self.progcaster == old(self).progcaster,
                self.records == s0.records,
                self.pointstamp_tracker == s0.pointstamp_tracker, self.final_pointstamp == s0.final_pointstamp,
                self.local_pointstamp.exact() ==> s0.local_pointstamp.exact(),
        {
            let source = Location::new_source(0, input);
            let mut borrowed = self.input_messages[input].borrow_mut();
            for (time, delta) in borrowed.drain()
                invariant self.wf(), shape == self.pointstamp_tracker.shape(), input < self.inputs, ninputs == self.inputs,
                    source == (Location { node: 0, port: Port::Source(input) }),
                    self.inputs == old(self).inputs, self.children == old(self).children, self.outputs == old(self).outputs,
                    gl::env_marks_after(old(self).log@@, self.log@@), self.exact == old(self).exact, self.progcaster == old(self).progcaster,
                    self.records == s0.records,
                    self.pointstamp_tracker == s0.pointstamp_tracker, self.final_pointstamp == s0.final_pointstamp,
                    self.local_pointstamp.exact() ==> s0.local_pointstamp.exact(),
            {
                // [port, D2, T3] `for target in &self.children[0].edges[input]` as an index loop.
                let edges = &self.children[0].edges[input];
                for k in 0..edges.len()
                    invariant self.wf(), shape == self.pointstamp_tracker.shape(), input < self.inputs, ninputs == self.inputs,
                        edges@ == self.children@[0].edges@[input as int]@,
                        self.inputs == old(self).inputs, self.children == old(self).children, self.outputs == old(self).outputs,
                        gl::env_marks_after(old(self).log@@, self.log@@), self.exact == old(self).exact, self.progcaster == old(self).progcaster,
                        self.records == s0.records,
                        self.pointstamp_tracker == s0.pointstamp_tracker, self.final_pointstamp == s0.final_pointstamp,
                        self.local_pointstamp.exact() ==> s0.local_pointstamp.exact(),
                {
                    let target = edges[k];
                    self.local_pointstamp.update((Location::from(target), time.clone()), delta);
                }
                // [R5b, trusted hook] `delta` records entered the scope at this input at `time`
                // (`input_messages`, counted by the parent's pushers): the Combined model's `Deliver`
                // of each (the parent puts the record on this worker's scope input, G16) and then its
                // `RecvCap` (operator 0 takes the record up), before the `PerformOp` of operator 0
                // that consumes them. A zero or negative count records nothing.
                let ghost x = (loc_index(shape, source), time);
                let ghost lb = self.log@@;
                let ghost la = lb + gl::rep_mark(gl::LMark::<TInner>::Deliver { x }, delta as int);
                let ghost lc = la + gl::rep_mark(gl::LMark::<TInner>::RecvCap { x }, delta as int);
                proof {
                    gl::lemma_rep_mark_env(lb, gl::LMark::<TInner>::Deliver { x }, delta as int);
                    gl::lemma_rep_mark_env(la, gl::LMark::<TInner>::RecvCap { x }, delta as int);
                    gl::lemma_env_marks_trans(lb, la, lc);
                    gl::lemma_env_marks_trans(old(self).log@@, lb, lc);
                }
                proof { let hx = lc; assert(self.log@@.is_prefix_of(hx)) by { assert(self.log@@ =~= hx.subrange(0, self.log@@.len() as int)); } self.log.borrow_mut().extend_to(hx); } // [A21]
                // [port, D2, T8] `-delta` wraps as the original's does in release (finding D2-1).
                self.local_pointstamp.update((source, time), crate::ports::timely::shims::num::wrapping_neg_i64(delta));
            }
        }
        // [D7] the PerformOp step of the log: the pre-exchange buffer's view gained the records
        let ghost delta = self.lview().temp.sub(s0.lview().temp);
        let ghost l1 = self.log@@; // [R5b] the log with the hook's Deliver / RecvCap marks
        proof {
            if s0.logs() { gl::lemma_env_marks_keep(self.consts(), self.init_lview(), s0.log@@, l1); }
            if s0.logs() && lh && self.gate() && self.view_exact() {
                assert(s0.view_exact());
                let v0 = s0.lview();
                let g = self.dataflow();
                let e = self.ext();
                assert(self.lview().prop == v0.prop);
                lemma_image_wf(reloc_loc::<TInner>(shape), zmset_of(self.local_pointstamp@));
                lemma_add_sub_round(self.lview().temp, v0.temp);
                assert(local_step(g, e, v0, LAction::PerformOp { child: 0, delta }, self.lview()));
                gl::lemma_action_seg(self.consts(), self.init_lview(), l1, self.me(), LAction::PerformOp { child: 0, delta }, self.lview()); // [R2]
            }
        }
        if ninputs > 0 {
            proof { let hx = gl::action_seg(self.log@@, self.me(), LAction::PerformOp { child: 0, delta }, self.lview()); assert(self.log@@.is_prefix_of(hx)) by { assert(self.log@@ =~= hx.subrange(0, self.log@@.len() as int)); } self.log.borrow_mut().extend_to(hx); } // [A21]
            proof { gl::lemma_action_seg_closed(l1, self.me(), LAction::PerformOp { child: 0, delta }, self.lview()); }
        }
        proof {
            if ninputs > 0 {
                lemma_prefix_trans(s0.log@@, l1, self.log@@);
            } else {
                assert(s0.log@@.is_prefix_of(self.log@@)) by { assert(s0.log@@ =~= self.log@@.subrange(0, s0.log@@.len() as int)); }
            }
            if s0.logs() {
                if ninputs > 0 {
                    assert(self.gate() == s0.gate());
                    assert(self.logs());
                } else {
                    assert(*self == s0);
                }
            }
        }
    }

    /// Commits pointstamps in `self.final_pointstamp`.
    ///
    /// [port, D4, T18] `initialize`'s injection of the children's initial capabilities into the
    /// post-exchange buffer, as a method so that it carries the ghost log's start (G15): with no
    /// action logged yet, the log's one view becomes the initial view with the records injected
    /// (the tracker is untouched and fresh, G11, so the view's configuration is the spec's
    /// `cm_all` of the records over the empty configuration).
    fn inject_initial(&mut self)
        requires old(self).wf(), old(self).logs(), old(self).init_ready(),
        ensures self.wf(), self.logs(), self.init_ready(),
    {
        let ghost s0 = *self;
        let ghost shape = self.pointstamp_tracker.shape();
        let n = self.children.len();
        let mut index: usize = 0;
        while index < n
            invariant
                self.wf(), index <= n, n == self.children@.len(),
                shape == self.pointstamp_tracker.shape(),
                self.pointstamp_tracker == s0.pointstamp_tracker,
                self.local_pointstamp == s0.local_pointstamp,
                gl::env_marks_after(s0.log@@, self.log@@), self.exact == s0.exact, self.records == s0.records,
                self.children == s0.children, self.output_capabilities == s0.output_capabilities, self.progcaster == s0.progcaster,
                self.final_pointstamp.exact() ==> s0.final_pointstamp.exact(),
                self.inputs == s0.inputs && self.outputs == s0.outputs,
            decreases n - index,
        {
            // (`extract_progress` takes `&self`: the child is read, the buffers written)
            let child = &self.children[index];
            let ghost before = self.final_pointstamp@;
            let ghost queued = self.temp_active@;
            let ghost lb = self.log@@;
            let out = child.extract_progress(&mut self.final_pointstamp, &mut self.temp_active, Ghost(shape), Ghost(self.log@@));
            proof { let hx = out@.0; assert(self.log@@.is_prefix_of(hx)) by { assert(self.log@@ =~= hx.subrange(0, self.log@@.len() as int)); } self.log.borrow_mut().extend_to(hx); } // [A21]
            proof {
                Self::lemma_extract_keeps_range(*child, index as int, shape, before, self.final_pointstamp@, queued, self.temp_active@);
                gl::lemma_env_marks_trans(s0.log@@, lb, self.log@@);
            }
            index += 1;
        }
        let ghost tr = self.pointstamp_tracker;
        let ghost m = pending_view(tr).add(inner_part(self.ext(), batch_msg(shape, self.final_pointstamp@)));
        self.records = Ghost(m);
        proof { Self::lemma_inject_initial_end(s0, *self); }
    }

    /// [D4, R7] The end of `inject_initial`, as its own query (the function is at the solver's limit
    /// in a full-crate run): with the records set to what the injection put in the post-exchange
    /// buffer, the view is the initial view of those records, the log (the hooks' marks only) is
    /// certified from it, and the output coupling is as before.
    proof fn lemma_inject_initial_end(s0: Self, s1: Self)
        requires
            s0.wf(), s0.logs(), s0.init_ready(), s1.wf(),
            s1.pointstamp_tracker == s0.pointstamp_tracker, s1.local_pointstamp == s0.local_pointstamp,
            gl::env_marks_after(s0.log@@, s1.log@@), s1.exact == s0.exact, s1.children == s0.children,
            s1.output_capabilities == s0.output_capabilities, s1.progcaster == s0.progcaster,
            s1.inputs == s0.inputs && s1.outputs == s0.outputs,
            s1.final_pointstamp.exact() ==> s0.final_pointstamp.exact(),
            s1.records@ == pending_view(s1.pointstamp_tracker).add(inner_part(s1.ext(), batch_msg(s1.pointstamp_tracker.shape(), s1.final_pointstamp@))),
        ensures s1.logs(), s1.init_ready(),
    {
        let tr = s1.pointstamp_tracker;
        let m = s1.records@;
        assert(s1.lview() == init_view(s1.dataflow(), m)) by {
            assert(s1.lview().temp == s0.lview().temp);
            assert(s1.lview().prop == cm_all(s1.dataflow(), pconfig_of(tr), m));
        }
        // [R2] the empty log is certified from the initial view, and replays to it; [R5b] the
        // hooks' marks before any action keep that (no segment yet, `init_ready`)
        assert(s1.logs_core() && s1.init_ready()) by {
            gl::lemma_marks_only_log(s1.consts(), s1.init_lview(), s0.log@@, s1.log@@);
        }
        // [D4] the output coupling is as before: the tracker (and so the implications) and `told` are untouched
        assert(s1.view_exact() ==> s0.view_exact());
        assert(s1.gate() == s0.gate());
        assert(s1.outputs_ok()) by {
            assert(s1.lview().prop.imp == s0.lview().prop.imp);
            gl::lemma_env_marks_keep(s1.consts(), s1.init_lview(), s0.log@@, s1.log@@); // the marks tell nothing
            assert(s0.outputs_ok());
        }
        assert(s1.scope_out_ok());
    }

    /// This method performs several steps that for reasons of correctness must
    /// be performed atomically, before control is returned. These are:
    ///
    /// 1. Changes to child zero's outputs are reported as consumed messages.
    /// 2. Changes to child zero's inputs are reported as produced messages.
    /// 3. Frontiers for child inputs are determined and communicated.
    ///
    /// The main risk is that a child's frontier is determined without accounting
    /// for the message changes, which is why we keep this method together.
    // [D3] The log's Propagate: the post-exchange buffer moves into the tracker (the view is
    // unchanged: the received changes were already applied in it), then `propagate_all` is the
    // spec's `propagate_all` from the view's configuration (the tracker's contract).
    #[verifier::rlimit(40)]
    fn propagate_pointstamps(&mut self)
        requires old(self).wf(),
        ensures self.wf(),
            self.progcaster == old(self).progcaster, // [§8.6] no I/O: both records as they were
            // [R3] the Propagate segment, then the marks of what each input was told
            gl::marks_after(gl::action_seg(old(self).log@@, old(self).me(), LAction::Propagate, self.lview()), self.log@@),
            old(self).logs() ==> self.logs(),
            // [TM-CH] IOMatch of the report to the parent: what crossed into the shared cell is the batch's child-0
            // entries, in order, then changes of the output capabilities
            Self::scope_step(*old(self), *self),
    {
        let ghost shape = self.pointstamp_tracker.shape();
        proof { self.pointstamp_tracker.lemma_shape_len(); }
        let ghost lh = laws_hold::<TInner>();
        let ghost s0 = *self;
        let ghost tr0 = self.pointstamp_tracker;
        let ghost g = dataflow_of(tr0);
        let ghost f = reloc_loc::<TInner>(shape);
        let ghost e = self.ext();
        proof {
            if lh {
                reveal(laws_hold);
                lemma_key_laws_location();
                lemma_key_laws_pair::<Location, TInner>();
            }
        }

        // Process each final pointstamp change.
        // [port, D2, T14] `for ((location, timestamp), delta) in self.final_pointstamp.drain()`: the
        // entries read in place from the compacted batch, then cleared (what `drain` does).
        self.final_pointstamp.compact();
        proof {
            if lh && self.final_pointstamp.exact() {
                assert(zmset_of(self.final_pointstamp@) == zmset_of(s0.final_pointstamp@));
            }
            if lh && self.pointstamp_tracker.pending_exact() {
                assert(batch_msg(shape, self.final_pointstamp@.take(0)) == ZMset::<(int, TInner)>::empty()) by {
                    assert(self.final_pointstamp@.take(0) =~= Seq::<((Location, TInner), i64)>::empty());
                    lemma_image_empty_zmset::<(Location, TInner), (int, TInner)>(f);
                }
                lemma_inner_part_single(e, (0, self.final_pointstamp@[0].0.1), 0);
                crate::protocol::Timely::zmset::lemma_empty_wf::<(int, TInner)>();
                lemma_inner_part_empty(e);
                lemma_pending_view_wf(tr0);
                lemma_add_empty_right(pending_view(tr0));
            }
        }
        let ghost mut gitems: Seq<((Location, TInner), i64)> = Seq::empty(); // [TM-CH]
        proof { assert(self.gscope@@ =~= s0.gscope@@ + scope_reports::<TOuter, TInner>(self.final_pointstamp@.take(0))); }
        {
            let items = self.final_pointstamp.unstable_internal_updates();
            for k in 0..items.len()
                invariant self.wf(), shape == self.pointstamp_tracker.shape(), items@ == self.final_pointstamp@,
                    // [D3] frame: everything but the tracker's pending batches (and, outside the
                    // root scope, the parent's cells) is as before; the pending view grows by the
                    // entries processed
                    self.local_pointstamp == s0.local_pointstamp, self.children == s0.children,
                    self.inputs == s0.inputs, self.outputs == s0.outputs, e == ext_of::<TInner>(shape),
                    self.log == s0.log, self.exact == s0.exact, self.progcaster == s0.progcaster,
                    self.records == s0.records,
                    self.output_capabilities == s0.output_capabilities,
                    // [TM-CH] the record gained the reports of the entries processed
                    self.gscope@@ == s0.gscope@@ + scope_reports::<TOuter, TInner>(items@.take(k as int)),
                    self.pointstamp_tracker.spec_pushed() == tr0.spec_pushed(), self.pointstamp_tracker.pushed_exact() == tr0.pushed_exact(),
                    Tracker::<TInner>::same_view(tr0, self.pointstamp_tracker),
                    self.pointstamp_tracker.pending_exact() ==> tr0.pending_exact(),
                    lh == laws_hold::<TInner>(), f == reloc_loc::<TInner>(shape), shape == tr0.shape(),
                    // [D7] the pending view gains the inner part of the entries processed: a child-0 entry
                    // is reported to the parent, not applied
                    lh && self.pointstamp_tracker.pending_exact()
                        ==> pending_view(self.pointstamp_tracker) == pending_view(tr0).add(inner_part(e, batch_msg(shape, items@.take(k as int)))),
            {
                let location = items[k].0.0;
                // [port, D3, T16] `.clone()` as the shim `clone_of` (G10: the clone is the value)
                let timestamp = clone_of(&items[k].0.1);
                let delta = items[k].1;
                let ghost trk = self.pointstamp_tracker;
                let ghost x = (loc_index(shape, location), timestamp);
                let ghost gts = timestamp; // [TM-CH]
                let ghost gs_k = self.gscope@@; // [TM-CH]
                proof {
                    assert(items@.take(k + 1) =~= items@.take(k as int).push(items@[k as int]));
                    lemma_zmset_of_push(items@.take(k as int), items@[k as int]);
                    lemma_image_add_zmset(f, zmset_of(items@.take(k as int)), ZMset::single(items@[k as int].0, delta as int));
                    lemma_image_single_zmset(f, items@[k as int].0, delta as int);
                    assert(f(items@[k as int].0) == x);
                    assert(Tracker::<TInner>::loc_ok(shape, location));
                    lemma_ext_of_loc::<TInner>(shape, location, timestamp);
                    lemma_inner_part_add(e, batch_msg(shape, items@.take(k as int)), ZMset::<(int, TInner)>::single(x, delta as int));
                    lemma_inner_part_single(e, x, delta as int);
                }

                // Child zero corresponds to the parent scope and has special handling.
                if location.node == 0 {
                    match location.port {
                        // [XXX] Report child 0's capabilities as consumed messages.
                        //       Note the re-negation of delta, to make counts positive.
                        Port::Source(scope_input) => {
                            // [port, D2, T8] `-delta` wraps as the original's does in release.
                            self.shared_progress
                                .borrow_mut()
                                .consumeds[scope_input]
                                .update(timestamp.to_outer(), crate::ports::timely::shims::num::wrapping_neg_i64(delta));
                            proof { self.gscope.borrow_mut().cross(seq![ScopeIo::Consumed { port: scope_input, time: gts.spec_to_outer(), diff: neg_wrap(delta) }]); } // [TM-CH] the report crosses
                        },
                        // [YYY] Report child 0's input messages as produced messages.
                        //       Do not negate delta, to make counts positive.
                        Port::Target(scope_output) => {
                            self.shared_progress
                                .borrow_mut()
                                .produceds[scope_output]
                                .update(timestamp.to_outer(), delta);
                            proof { self.gscope.borrow_mut().cross(seq![ScopeIo::Produced { port: scope_output, time: gts.spec_to_outer(), diff: delta }]); } // [TM-CH] the report crosses
                        },
                    }
                }
                else {
                    self.pointstamp_tracker.update(location, timestamp, delta);
                    proof {
                        if lh && self.pointstamp_tracker.pending_exact() {
                            lemma_add_assoc(pending_view(tr0), inner_part(e, batch_msg(shape, items@.take(k as int))), ZMset::single(x, delta as int));
                        }
                    }
                }
                proof { // [TM-CH] the record gained this entry's report
                    reveal_with_fuel(scope_reports, 2);
                    let tk = items@.take(k as int);
                    let tk1 = items@.take(k + 1);
                    assert(tk1.drop_last() =~= tk && tk1.last() == items@[k as int]);
                    assert(self.gscope@@ =~= s0.gscope@@ + scope_reports::<TOuter, TInner>(tk1));
                }
                proof {
                    if location.node == 0 {
                        // [D7] a pointstamp of the scope's own ports: reported, and absent from the inner part
                        if lh && self.pointstamp_tracker.pending_exact() {
                            lemma_pending_view_wf(tr0);
                            lemma_image_wf(f, zmset_of(items@.take(k as int)));
                            crate::protocol::Timely::zmset::lemma_from_counts_wf(batch_msg(shape, items@.take(k as int)).support(), |t: (int, TInner)| if e.is_ext(t) { 0 } else { batch_msg(shape, items@.take(k as int)).zcount(t) });
                            lemma_add_empty_right(inner_part(e, batch_msg(shape, items@.take(k as int))));
                        }
                    }
                }
            }
            proof { assert(items@.take(items@.len() as int) =~= items@); gitems = items@; }
        }
        let ghost mid = self.gscope@@; // [TM-CH] the record after the batch's reports
        let ghost tr1 = self.pointstamp_tracker;
        // [D3] the post-exchange buffer's exactness is captured before it is cleared
        let ghost e1 = self.exact@ && self.final_pointstamp.exact();
        self.exact = Ghost(e1);
        self.final_pointstamp.clear();

        // Propagate implications of outstanding work.
        self.pointstamp_tracker.propagate_all();
        // [D3] the Propagate step of the log
        let ghost tr2 = self.pointstamp_tracker;
        // [D7] the output side moved in step with the pointstamps: the capabilities plus the output
        // batches are the output view's image
        proof { if s0.logs() { Self::lemma_out_propagate(s0, tr1, *self); } }
        let ghost s_p = *self;
        // [D4] the pushed changes' exactness joins the scope's sticky flag (captured before they are
        // handed out and cleared)
        let ghost e2 = self.exact@ && tr2.pushed_exact();
        self.exact = Ghost(e2);
        proof {
            if s0.logs() && lh && self.gate() && self.view_exact() {
                // the gate and the exactness were as they are (sticky flags, captured before the clear)
                assert(s0.gate());
                assert(s0.view_exact());
                assert(tr1.pending_exact());
                let v0 = s0.lview();
                // the view's configuration is the tracker's pending changes applied
                assert(pconfig_of(tr1) == pconfig_of(tr0));
                assert(dataflow_of(tr1) == g);
                assert(pending_view(tr1) == pending_view(tr0).add(inner_part(e, batch_msg(shape, s0.final_pointstamp@))));
                assert(v0.prop == cm_all(g, pconfig_of(tr1), pending_view(tr1)));
                // and the new view is the tracker's configuration (nothing pending)
                assert(dataflow_of(tr2) == g);
                lemma_pconfig_shape_ok(tr2);
                lemma_pconfig_entries_wf(tr2);
                assert(pending_view(tr2) == ZMset::<(int, TInner)>::empty()) by {
                    lemma_zmset_of_empty::<(Target, TInner)>();
                    lemma_zmset_of_empty::<(Source, TInner)>();
                    assert(tr2.spec_target_changes() =~= Seq::<((Target, TInner), i64)>::empty());
                    assert(tr2.spec_source_changes() =~= Seq::<((Source, TInner), i64)>::empty());
                    lemma_image_empty_zmset::<(Target, TInner), (int, TInner)>(crate::ports::timely::refine::reloc_target::<TInner>(shape));
                    lemma_image_empty_zmset::<(Source, TInner), (int, TInner)>(crate::ports::timely::refine::reloc_source::<TInner>(shape));
                    crate::protocol::Timely::zmset::lemma_empty_wf::<(int, TInner)>();
                    lemma_add_empty_right(ZMset::<(int, TInner)>::empty());
                }
                assert(batch_msg(shape, self.final_pointstamp@) == ZMset::<(int, TInner)>::empty()) by {
                    assert(self.final_pointstamp@ =~= Seq::<((Location, TInner), i64)>::empty());
                    lemma_zmset_of_empty::<(Location, TInner)>();
                    lemma_image_empty_zmset::<(Location, TInner), (int, TInner)>(f);
                }
                crate::protocol::Timely::zmset::lemma_empty_wf::<(int, TInner)>();
                lemma_inner_part_empty(e);
                lemma_add_empty_right(ZMset::<(int, TInner)>::empty());
                lemma_cm_all_empty(g, pconfig_of(tr2));
                assert(self.lview().prop == pconfig_of(tr2));
                assert(self.lview().temp == v0.temp);
                assert(spec_propagate_all(g, v0.prop, self.lview().prop));
                assert(local_step(g, self.ext(), v0, LAction::Propagate, self.lview()));
                gl::lemma_action_seg(self.consts(), self.init_lview(), s0.log@@, self.me(), LAction::Propagate, self.lview()); // [R2]
            }
        }
        proof { let hx = gl::action_seg(self.log@@, self.me(), LAction::Propagate, self.lview()); assert(self.log@@.is_prefix_of(hx)) by { assert(self.log@@ =~= hx.subrange(0, self.log@@.len() as int)); } self.log.borrow_mut().extend_to(hx); } // [A21]
        proof { gl::lemma_action_seg_closed(s0.log@@, self.me(), LAction::Propagate, self.lview()); }
        let ghost s2 = *self;
        proof { if s0.logs() { assert(self.logs_core()); } }

        // Drain propagated information into shared progress structure.
        // [port, D2, T3] `let (pushed, operators) = self.pointstamp_tracker.pushed(); for (..) in pushed.drain()`:
        // the pushed changes read in place through the tracker's accessors (the operator states are
        // read at the same time), then cleared.
        self.pointstamp_tracker.pushed_compact();
        // [D4] the output coupling: each change handed to a child's input is accounted in `told`
        let ghost tr2c = self.pointstamp_tracker;
        let ghost logb = self.log@@; // [R3] the log before the hand-out: what each input had been told
        let ghost pv = tr2c.spec_pushed();
        let ghost nl = num_locations(shape);
        let ghost ok0 = s0.logs() && s0.gate();
        proof {
            if ok0 {
                assert(self.gate() == s0.gate());
                assert(pv.take(0) =~= Seq::<((Location, TInner), i64)>::empty());
                lemma_zmset_of_empty::<(Location, TInner)>();
                lemma_image_empty_zmset::<(Location, TInner), (int, TInner)>(f);
                assert forall|i: int| 0 <= i < nl && (loc_of_index(shape, i).port is Target)
                    implies #[trigger] gl::told_at(self.log@@, i) == gl::told_at(logb, i).add(msg_at(batch_msg(shape, pv.take(0)), i)) by {
                    lemma_msg_at_empty::<TInner>(i);
                    gl::lemma_told_at_wf(logb, i);
                    lemma_add_empty(gl::told_at(logb, i));
                }
            }
        }
        {
            let pushed = self.pointstamp_tracker.pushed_entries();
            for k in 0..pushed.len()
                invariant self.wf(), shape == self.pointstamp_tracker.shape(), pushed@ == self.pointstamp_tracker.spec_pushed(),
                    self.gscope@@ == mid, // [TM-CH]
                    forall|i: int| 0 <= i < pushed@.len() ==> Tracker::<TInner>::loc_ok(shape, (#[trigger] pushed@[i]).0.0),
                    self.pointstamp_tracker == tr2c, pushed@ == pv,
                    self.output_capabilities == s_p.output_capabilities, self.outputs == s_p.outputs,
                    Self::view_frame_marks(s2, *self),
                    nl == num_locations(shape), f == reloc_loc::<TInner>(shape),
                    ok0 == (s0.logs() && s0.gate()),
                    ok0 ==> forall|i: int| 0 <= i < nl && (loc_of_index(shape, i).port is Target)
                        ==> #[trigger] gl::told_at(self.log@@, i) == gl::told_at(logb, i).add(msg_at(batch_msg(shape, pv.take(k as int)), i)),
            {
                let location = pushed[k].0.0;
                // [port, D4, T16] `.clone()` as the shim `clone_of` (G10), so that the accounting names the time
                let time = clone_of(&pushed[k].0.1);
                let diff = pushed[k].1;
                let ghost idx = loc_index(shape, location);
                proof {
                    assert(pv.take(k + 1) =~= pv.take(k as int).push(pv[k as int]));
                    lemma_zmset_of_push(pv.take(k as int), pv[k as int]);
                    lemma_image_add_zmset(f, zmset_of(pv.take(k as int)), ZMset::<(Location, TInner)>::single(pv[k as int].0, diff as int));
                    lemma_image_single_zmset(f, pv[k as int].0, diff as int);
                    assert(f(pv[k as int].0) == (idx, time));
                    lemma_loc_index_inverse(shape, location);
                }

                // Targets are actionable, sources are not.
                self.maybe_shutdown.push(location.node);
                let ghost log_k = self.log@@;
                if let Port::Target(port) = location.port {
                    let activate = match self.children[location.node].notify[port] {
                        FrontierInterest::Always => true,
                        FrontierInterest::IfCapability => { self.pointstamp_tracker.node_state(location.node).cap_counts > 0 }
                        FrontierInterest::Never => false,
                    };
                    if activate { self.temp_active.push(Reverse(location.node)); }
                    // Update the per-child frontier for the operator to consult.
                    self.children[location.node]
                        .shared_progress
                        .borrow_mut()
                        .frontiers[port]
                        .update(time, diff);
                    // [D4, R3] the frontier told to that input gains the change: a mark of the log
                    proof { self.log.borrow_mut().push(crate::protocol::ghost_log_core::mark_entry(gl::LMark::Told { loc: idx, time, diff: diff as int })); } // [A21]
                    proof {
                        assert(log_k =~= self.log@@.subrange(0, log_k.len() as int));
                        assert(s2.log@@ =~= self.log@@.subrange(0, s2.log@@.len() as int));
                    }
                }
                proof {
                    if ok0 {
                        let single_k = ZMset::<(int, TInner)>::single((idx, time), diff as int);
                        assert(batch_msg(shape, pv.take(k + 1)) == batch_msg(shape, pv.take(k as int)).add(single_k));
                        assert forall|i: int| 0 <= i < nl && (loc_of_index(shape, i).port is Target)
                            implies #[trigger] gl::told_at(self.log@@, i) == gl::told_at(logb, i).add(msg_at(batch_msg(shape, pv.take(k + 1)), i)) by {
                            gl::lemma_told_at_wf(logb, i);
                            gl::lemma_told_at_wf(log_k, i);
                            lemma_msg_at_add(batch_msg(shape, pv.take(k as int)), single_k, i);
                            lemma_msg_at_single((idx, time), diff as int, i);
                            match location.port {
                                Port::Target(port) => {
                                    if i == idx {
                                        assert(loc_of_index(shape, i) == location);
                                        assert(gl::told_at(self.log@@, i) == gl::told_at(log_k, idx).add(ZMset::<TInner>::single(time, diff as int)));
                                        lemma_add_assoc(gl::told_at(logb, i), msg_at(batch_msg(shape, pv.take(k as int)), i), ZMset::<TInner>::single(time, diff as int));
                                    } else {
                                        assert(gl::told_at(self.log@@, i) == gl::told_at(log_k, i));
                                        lemma_msg_at_wf(batch_msg(shape, pv.take(k as int)), i);
                                        lemma_add_empty(msg_at(batch_msg(shape, pv.take(k as int)), i));
                                    }
                                }
                                Port::Source(_) => {
                                    assert(loc_of_index(shape, idx) == location);
                                    assert(i != idx);
                                    assert(self.log@@ == log_k);
                                    lemma_msg_at_wf(batch_msg(shape, pv.take(k as int)), i);
                                    lemma_add_empty(msg_at(batch_msg(shape, pv.take(k as int)), i));
                                }
                            }
                        }
                    }
                }
            }
        }
        proof { assert(pv.take(pv.len() as int) =~= pv); }
        self.pointstamp_tracker.pushed_clear();
        let ghost s3 = *self;
        proof {
            if s0.logs() {
                Self::lemma_view_frame_marks_logs(s2, *self);
                // [D4] the output coupling after the hand-out: what each input was told is the frontier of
                // the new implications there (the old frontier plus the frontier change pushed)
                assert(self.gate() == s0.gate());
                if self.gate() && lh && self.view_exact() {
                    assert(s0.exact@);
                    assert(tr2.pushed_exact());
                    assert(tr0.spec_exact());
                    assert(tr1.pending_exact());
                    assert(tr0.pending_exact());
                    assert(s0.view_exact());
                    assert(pushes_since(tr1, tr2));
                    assert(zmset_of(tr2c.spec_pushed()) == zmset_of(tr2.spec_pushed()));
                    assert(batch_msg(shape, pv) == pushed_view(tr2));
                    assert(tr1.spec_pushed() =~= Seq::<((Location, TInner), i64)>::empty());
                    lemma_zmset_of_empty::<(Location, TInner)>();
                    lemma_image_empty_zmset::<(Location, TInner), (int, TInner)>(f);
                    assert(pushed_view(tr1) == ZMset::<(int, TInner)>::empty());
                    assert(pconfig_of(tr1).imp == pconfig_of(tr0).imp);
                    assert(s0.lview().prop.imp == pconfig_of(tr0).imp);
                    assert(self.lview().prop.imp == pconfig_of(tr2).imp);
                    assert forall|i: int| 0 <= i < nl && (loc_of_index(shape, i).port is Target)
                        implies #[trigger] gl::told_at(self.log@@, i) == frontier_mset(po_of::<TInner>(), self.lview().prop.imp[i]) by {
                        let po = po_of::<TInner>();
                        let imp1 = pconfig_of(tr1).imp[i];
                        let imp2 = pconfig_of(tr2).imp[i];
                        assert(gl::told_at(logb, i) == frontier_mset(po, imp1));
                        assert(msg_at(pushed_view(tr2), i) == msg_at(pushed_view(tr1), i).add(frontier_changes(po, imp2, imp1)));
                        lemma_msg_at_empty::<TInner>(i);
                        lemma_sub_wf(frontier_mset(po, imp2), frontier_mset(po, imp1));
                        lemma_add_comm(ZMset::<TInner>::empty(), frontier_changes(po, imp2, imp1));
                        lemma_add_empty(frontier_changes(po, imp2, imp1));
                        lemma_from_counts_wf(crate::protocol::Timely::order::frontier(po, imp2), |t: TInner| 1int);
                        lemma_add_sub_round(frontier_mset(po, imp2), frontier_mset(po, imp1));
                    }
                }
                assert(self.outputs_ok());
                // [D7] the output side is still in flight (drained below)
                Self::lemma_out_pending_frame(s_p, *self);
                assert(self.out_pending());
            }
        }

        // Consider scheduling each recipient of a frontier update, if now shutdown-able.
        // [port, D2, T3 / T6] `sort_unstable()` + `dedup()` as the shim's; `drain(..)` as a swap and an index loop.
        crate::ports::timely::shims::collections::sort_unstable_dedup(&mut self.maybe_shutdown);
        let mut maybe_shutdown: Vec<usize> = Vec::new();
        core::mem::swap(&mut self.maybe_shutdown, &mut maybe_shutdown);
        for k in 0..maybe_shutdown.len()
            invariant self.wf(), shape == self.pointstamp_tracker.shape(),
                self.gscope@@ == mid, // [TM-CH]
                forall|i: int| 0 <= i < maybe_shutdown@.len() ==> ((#[trigger] maybe_shutdown@[i]) as int) < self.children@.len(),
                Self::view_frame(s3, *self),
        {
            let child_index = maybe_shutdown[k];
            let child_state = self.pointstamp_tracker.node_state(child_index);
            let frontiers_empty = child_state.targets.iter().all(|x| x.implications.is_empty());
            let no_capabilities = child_state.cap_counts == 0;
            if frontiers_empty && no_capabilities {
                self.temp_active.push(Reverse(child_index));
            }
        }
        // [port, T6, perf 2026-11-02] the emptied buffer goes back, as `drain(..)` keeps its capacity
        // (without this every call allocated, grew and freed it: perf.md §6.5)
        maybe_shutdown.clear();
        core::mem::swap(&mut self.maybe_shutdown, &mut maybe_shutdown);

        // Extract child zero frontier changes and report as internal capability changes.
        // [port, D2, T3] the iterator chain (`drain().map(..).filter_through(..).for_each(..)`) as a loop
        // over the cell's guard, with `ToOuter` standing for the `map` closure.
        let ghost s4 = *self;
        proof {
            if s0.logs() { Self::lemma_out_pending_frame(s3, *self); }
            assert(Self::view_frame_noout(s3, *self));
        }
        let mut shared = self.shared_progress.borrow_mut();
        let n = shared.internals.len();
        for output in 0..n
            invariant self.wf(), shape == self.pointstamp_tracker.shape(), n == self.outputs,
                shared.inputs() == self.inputs, shared.outputs() == self.outputs,
                // [TM-CH] past the batch's reports the record holds capability changes only
                mid.is_prefix_of(self.gscope@@),
                forall|j: int| mid.len() <= j < self.gscope@@.len() ==> (#[trigger] self.gscope@@[j]) is Internal,
                Self::view_frame_noout(s3, *self),
                // [D7] the outputs drained so far are empty, and the output side is accounted
                s0.logs() ==> self.out_pending(),
                forall|o: int| 0 <= o < output ==> (#[trigger] self.pointstamp_tracker.spec_out_batch(o)).len() == 0,
        {
            let ghost pre = self.pointstamp_tracker;
            let ghost s_pre = *self;
            let outer = ToOuter::<TInner, TOuter> { inner: self.pointstamp_tracker.drain_output_at(output), _outer: core::marker::PhantomData };
            let ghost drained = vstd::std_specs::iter::IteratorSpec::remaining(&outer.inner);
            let changes = outer.filter_through(&mut self.output_capabilities[output]);
            // [TM-CH] `changes` holds the capability's borrow, so the reports are gathered in a ghost local and cross
            // right after the loop
            let ghost mut gout: Seq<ScopeIo<TOuter>> = Seq::empty();
            for (time, diff) in changes
                invariant shared.inputs() == self.inputs, shared.outputs() == self.outputs, output < self.outputs,
                    forall|j: int| 0 <= j < gout.len() ==> (#[trigger] gout[j]) is Internal,
            {
                let ghost gt = time; // [TM-CH]
                shared.internals[output].update(time, diff);
                proof { gout = gout.push(ScopeIo::Internal { port: output, time: gt, diff }); }
            }
            proof { // [TM-CH] the reports cross
                let g_pre = self.gscope@@;
                self.gscope.borrow_mut().cross(gout);
                assert(mid.is_prefix_of(self.gscope@@)) by {
                    assert forall|x: int| 0 <= x < mid.len() implies mid[x] == #[trigger] self.gscope@@[x] by { assert(g_pre[x] == mid[x]); }
                }
                assert forall|x: int| mid.len() <= x < self.gscope@@.len() implies (#[trigger] self.gscope@@[x]) is Internal by {
                    if x >= g_pre.len() { assert(self.gscope@@[x] == gout[x - g_pre.len()]); } else { assert(self.gscope@@[x] == g_pre[x]); }
                }
            }
            // [D3] the drain touched the tracker's output batch only: its refinement is as before;
            // [D7] the capability gained the batch's image
            proof {
                crate::ports::timely::progress::reachability::Tracker::lemma_out_only(pre, self.pointstamp_tracker);
                assert(Self::view_frame_noout(s3, *self));
                if s0.logs() { Self::lemma_out_drain_step(s_pre, *self, output as int, drained); }
            }
        }
        proof {
            if s0.logs() {
                Self::lemma_view_frame_noout_logs(s3, *self);
                assert(self.scope_out_ok());
            }
        }
        proof { // [TM-CH] the report to the parent, as a whole
            let caps = self.gscope@@.skip(mid.len() as int);
            assert(self.gscope@@ =~= s0.gscope@@ + scope_reports::<TOuter, TInner>(gitems) + caps);
            assert(Self::scope_gain_ok(s0, *self, gitems, caps));
        }
    }

    /// [TM-CH] What the scope reported to its parent over one `propagate_pointstamps`: the record gained the reports of
    /// a batch `items` (its child-0 entries, in order: consumed and produced counts), then `caps`, changes of the
    /// output capabilities; with the batch laws and an exact buffer, `items` is the final pointstamp batch as a
    /// multiset (the compaction reorders and merges it).
    spec fn scope_gain_ok(a: Self, b: Self, items: Seq<((Location, TInner), i64)>, caps: Seq<ScopeIo<TOuter>>) -> bool {
        &&& b.gscope@@ == a.gscope@@ + scope_reports::<TOuter, TInner>(items) + caps
        &&& forall|j: int| 0 <= j < caps.len() ==> (#[trigger] caps[j]) is Internal
        &&& laws_hold::<TInner>() && a.final_pointstamp.exact() ==> zmset_of(items) == zmset_of(a.final_pointstamp@)
    }

    /// [TM-CH] IOMatch of the scope's report to its parent, for one `propagate_pointstamps`.
    spec fn scope_step(a: Self, b: Self) -> bool {
        exists|items: Seq<((Location, TInner), i64)>, caps: Seq<ScopeIo<TOuter>>| #[trigger] Self::scope_gain_ok(a, b, items, caps)
    }

    /// Sends local progress updates to all workers.
    ///
    /// This method does not guarantee that all of `self.local_pointstamps` are
    /// sent, but that no blocking pointstamps remain
    // [D3] The log's SendUpd, when the updates are sent: the whole pre-exchange buffer goes out
    // (the spec's `gamma` is all of `temp`, so what remains is trivially justified).
    fn send_progress(&mut self)
        requires old(self).wf(),
        ensures self.wf(),
            // [§8.6] half 1: nothing handed in; the send record as it was, or it gained the one batch handed over
            self.spec_received() == old(self).spec_received(),
            crate::protocol::ghost_log_io::sent_same(old(self).spec_sent(), self.spec_sent())
                || exists|m: ZMset<(int, TInner)>| #[trigger] crate::protocol::ghost_log_io::sent_gains(old(self).spec_sent(), self.spec_sent(), seq![m]),
            old(self).log@@.is_prefix_of(self.log@@),
            old(self).logs() ==> self.logs(),
    {
        let ghost lh = laws_hold::<TInner>();
        let ghost s0 = *self;
        let ghost shape = self.pointstamp_tracker.shape();

        // If we are requested to eagerly send progress updates, or if there are
        // updates visible in the scope-wide frontiers, we must send all updates.
        let must_send = self.progress_mode == ProgressMode::Eager || {
            // [port, D2, T3] `let tracker = &mut self.pointstamp_tracker; self.local_pointstamp.iter().any(|((location, time), diff)| ..)`
            // as a loop over the compacted batch (`iter()` compacts), calling the tracker directly:
            // `is_global` has a precondition the closure's body could not carry.
            self.local_pointstamp.compact();
            proof {
                // the compaction keeps the buffer's multiset (while exact): the view is as before
                if lh && self.local_pointstamp.exact() {
                    reveal(laws_hold);
                    lemma_key_laws_location();
                    lemma_key_laws_pair::<Location, TInner>();
                    assert(zmset_of(self.local_pointstamp@) == zmset_of(s0.local_pointstamp@));
                }
            }
            let items = self.local_pointstamp.unstable_internal_updates();
            let mut any = false;
            for k in 0..items.len()
                invariant self.wf(), items@ == self.local_pointstamp@,
            {
                let e = &items[k];
                assert(*e == self.local_pointstamp@[k as int]);
                assert(Tracker::<TInner>::loc_ok(self.pointstamp_tracker.shape(), self.local_pointstamp@[k as int].0.0));
                if self.pointstamp_tracker.is_global(e.0.0, &e.0.1) && e.1 < 0 || e.0.0.node == 0 {
                    any = true;
                    break;
                }
            }
            any
        };

        let ghost s1 = *self;
        proof {
            assert(s1.children == s0.children && s1.inputs == s0.inputs && s1.outputs == s0.outputs);
            assert(s1.pointstamp_tracker == s0.pointstamp_tracker && s1.final_pointstamp == s0.final_pointstamp);
            assert(s1.log == s0.log);
            if lh && s1.view_exact() {
                assert(s1.lview() == s0.lview());
            }
        }
        if must_send {
            // [D3] the pre-exchange buffer's exactness is captured before it is emptied
            let ghost e1 = self.exact@ && self.local_pointstamp.exact();
            self.exact = Ghost(e1);
            let ghost sb = self.local_pointstamp@;
            // [SB-3] The `SendUpd` is recorded before the batch is handed to the transport, and the send requires the
            // batch to read as the recorded message. The record is provisional: whether a batch goes out is decided
            // inside `send` (after the compaction), so the assignment below keeps it when one went out and takes it
            // back when none did (nothing left the worker).
            let ghost lb = self.log@@;
            let ghost auth = self.lview().temp;
            let tracked cp = self.log.borrow().checkpoint(); // [A21] the point the provisional record is taken back to
            proof { let hx = gl::action_seg(lb, self.me(), LAction::SendUpd { msg: auth }, LView { temp: ZMset::empty(), prop: self.lview().prop }); assert(lb.is_prefix_of(hx)) by { assert(lb =~= hx.subrange(0, lb.len() as int)); } self.log.borrow_mut().extend_to(hx); } // [A21]
            proof {
                // [SR] certified before the batch is handed out: sending the whole buffer is the model's `SendUpd` from
                // this view, so the log with the record still refines (for a lawful type, inside the gate, while exact)
                if s0.logs() && lh && self.gate() && self.view_exact() {
                    assert(s0.view_exact());
                    reveal(laws_hold);
                    lemma_key_laws_location();
                    lemma_key_laws_pair::<Location, TInner>();
                    let v0 = s0.lview();
                    let vp = LView { temp: ZMset::<(int, TInner)>::empty(), prop: v0.prop };
                    assert(self.lview() == v0);
                    assert(local_step(self.dataflow(), self.ext(), v0, LAction::SendUpd { msg: v0.temp }, vp));
                    gl::lemma_action_seg(self.consts(), self.init_lview(), lb, self.me(), LAction::SendUpd { msg: v0.temp }, vp);
                    assert(gl::log_inv(self.consts(), self.init_lview(), self.log@@));
                }
            }
            proof {
                // the log's send is the message the transport is asked to carry
                assert(self.log@@[self.log@@.len() - 2] == gl::Entry::<TInner>::Send(self.me(), auth));
                assert(auth == batch_msg(self.progcaster.shape(), self.local_pointstamp@));
            }
            let pushed = self.progcaster.send(&mut self.local_pointstamp, Ghost(auth));
            // [D3] the SendUpd step of the log: the buffer's view goes out, the buffer is empty.
            // [R8] Recorded only when a batch went to the transport: when the compacted buffer was
            // empty nothing was sent, the buffer's multiset was zero, and the view is as before.
            proof {
                if s0.logs() && lh && self.gate() && self.view_exact() {
                    assert(s0.view_exact());
                    reveal(laws_hold);
                    lemma_key_laws_location();
                    lemma_key_laws_pair::<Location, TInner>();
                    let v0 = s0.lview();
                    assert(self.lview().prop == v0.prop);
                    assert(self.local_pointstamp@ =~= Seq::<((Location, TInner), i64)>::empty());
                    lemma_zmset_of_empty::<(Location, TInner)>();
                    lemma_image_empty_zmset::<(Location, TInner), (int, TInner)>(reloc_loc::<TInner>(shape));
                    assert(self.lview().temp == ZMset::<(int, TInner)>::empty());
                    if pushed@ {
                        assert(local_step(self.dataflow(), self.ext(), v0, LAction::SendUpd { msg: v0.temp }, self.lview()));
                        gl::lemma_action_seg(self.consts(), self.init_lview(), s0.log@@, self.me(), LAction::SendUpd { msg: v0.temp }, self.lview()); // [R2]
                        // the transport got the buffer as the spec's multiset: the segment's `Send`
                        assert(self.progcaster.sent() == s0.progcaster.sent().push(batch_msg(shape, sb)));
                        assert(batch_msg(shape, sb) == v0.temp);
                    } else {
                        // nothing went out: the buffer was zero, so the view is unchanged and no segment is due
                        assert(zmset_of(sb) == ZMset::<(Location, TInner)>::empty());
                        assert(v0.temp == ZMset::<(int, TInner)>::empty());
                        assert(self.lview() == v0);
                    }
                }
            }
            proof {   // [A21] the provisional record is taken back (a rollback), and recorded with the view after the send when a batch went out
                self.log.borrow_mut().rollback(cp);
                if pushed@ { let hx = gl::action_seg(lb, self.me(), LAction::SendUpd { msg: s0.lview().temp }, self.lview()); assert(lb.is_prefix_of(hx)) by { assert(lb =~= hx.subrange(0, lb.len() as int)); } self.log.borrow_mut().extend_to(hx); }
            } // [SB-3] the provisional record, kept (the same segment, while the view is exact) or taken back
            proof {
                if pushed@ { gl::lemma_action_seg_closed(s0.log@@, self.me(), LAction::SendUpd { msg: s0.lview().temp }, self.lview()); }
                assert(s0.log@@ =~= self.log@@.subrange(0, s0.log@@.len() as int));
            }
        } else {
            proof { assert(s0.log@@ =~= self.log@@.subrange(0, s0.log@@.len() as int)); }
        }
    }
}

/// [port, D2, T3] The `map(|(time, diff)| (time.to_outer(), diff))` of `propagate_pointstamps`,
/// as an iterator over a drain of inner-timestamp changes.
#[verifier::reject_recursive_types(TInner)]
#[verifier::reject_recursive_types(TOuter)]
pub struct ToOuter<'a, TInner: Timestamp, TOuter: Timestamp> {
    pub inner: crate::ports::timely::shims::smallvec::Drain<'a, [(TInner, i64); 2]>,
    pub _outer: core::marker::PhantomData<TOuter>,
}

/// [D7] The map `ToOuter` applies to an entry.
pub open spec fn outer_entry<TInner: Timestamp + Refines<TOuter>, TOuter: Timestamp>() -> spec_fn((TInner, i64)) -> (TOuter, i64) {
    |e: (TInner, i64)| (e.0.spec_to_outer(), e.1)
}

// [D7] What the iterator yields is the drained entries with their times mapped (`to_outer`), in
// order: the prophetic laws of the inner drain, through the map.
impl<'a, TInner: Timestamp + Refines<TOuter>, TOuter: Timestamp> vstd::std_specs::iter::IteratorSpecImpl for ToOuter<'a, TInner, TOuter> {
    open spec fn obeys_prophetic_iter_laws(&self) -> bool { true }
    #[verifier::prophetic]
    open spec fn remaining(&self) -> Seq<Self::Item> { vstd::std_specs::iter::IteratorSpec::remaining(&self.inner).map_values(outer_entry::<TInner, TOuter>()) }
    #[verifier::prophetic]
    open spec fn produces(&self) -> Seq<bool> { vstd::std_specs::iter::IteratorSpec::produces(&self.inner) }
    open spec fn decrease(&self) -> Option<nat> { vstd::std_specs::iter::IteratorSpec::decrease(&self.inner) }
    open spec fn peek(&self, index: int) -> Option<Self::Item> { None }
}

impl<'a, TInner: Timestamp + Refines<TOuter>, TOuter: Timestamp> Iterator for ToOuter<'a, TInner, TOuter> {
    type Item = (TOuter, i64);
    fn next(&mut self) -> (r: Option<(TOuter, i64)>) {
        match self.inner.next() {
            Some((time, diff)) => Some((time.to_outer(), diff)),
            None => None,
        }
    }
}

} // verus!



// [port, D2, T13] The `Operate` impl stays outside `verus!` (`Box<Self>`, `Box<dyn Schedule>`,
// `Rc<RefCell<_>>` in its signature): it is the parent-facing construction interface.
impl<TOuter, TInner> Operate<TOuter> for Subgraph<TOuter, TInner>
where
    TOuter: Timestamp,
    TInner: Timestamp+Refines<TOuter>,
{
    fn local(&self) -> bool { false }
    fn inputs(&self)  -> usize { self.inputs }
    fn outputs(&self) -> usize { self.outputs }

    // produces connectivity summaries from inputs to outputs, and reports initial internal
    // capabilities on each of the outputs (projecting capabilities from contained scopes).
    fn initialize(mut self: Box<Self>) -> (Connectivity<TOuter::Summary>, Rc<RefCell<SharedProgress<TOuter>>>, Box<dyn Schedule>) {

        // double-check that child 0 (the outside world) is correctly shaped.
        assert_eq!(self.children[0].outputs, self.inputs());
        assert_eq!(self.children[0].inputs, self.outputs());

        // Note that we need to have `self.inputs()` elements in the summary
        // with each element containing `self.outputs()` antichains regardless
        // of how long `self.scope_summary` is
        let mut internal_summary = vec![PortConnectivityBuilder::default(); self.inputs()];
        for (input_idx, input) in std::mem::take(&mut self.scope_summary).into_iter().enumerate() {
            for (output_idx, output) in input {
                for outer in output.into_iter().map(TInner::summarize) {
                    internal_summary[input_idx].insert(output_idx, outer);
                }
            }
        }
        let internal_summary: Connectivity<_> = internal_summary.into_iter().map(|b| b.freeze()).collect();

        debug_assert_eq!(
            internal_summary.len(),
            self.inputs(),
            "the internal summary should have as many elements as there are inputs",
        );
        debug_assert!(
            internal_summary.iter().all(|os| os.iter_ports().all(|(o,_)| o < self.outputs())),
            "each element of the internal summary should only reference valid outputs",
        );

        // Each child has expressed initial capabilities (their `shared_progress.internals`).
        // We introduce these into the progress tracker to determine the scope's initial
        // internal capabilities.
        // [port, D4, T18] `for child in self.children.iter_mut() { child.extract_progress(&mut
        // self.final_pointstamp, &mut self.temp_active); }` as the method `inject_initial`
        // (inside `verus!`): the same loop, plus the ghost log's start (G15).
        self.inject_initial();

        self.propagate_pointstamps();  // Propagate expressed capabilities to output frontiers.

        // Return summaries and shared progress information.
        (internal_summary, self.shared_progress.rc(), self) // [port, D2, T13] the cell's `Rc`
    }

    fn notify_me(&self) -> &[FrontierInterest] { &self.notify_me }
}

verus! {

impl<T: Timestamp> PerOperatorState<T> {
    /// [D3, G14] The child's declared summary has one row per input and names only its outputs
    /// (`PerOperatorState::new`'s two runtime asserts; `Builder::add_node`'s precondition).
    spec fn summary_ok(&self) -> bool {
        &&& self.internal_summary@.len() == self.inputs
        &&& forall|i: int, j: int| 0 <= i < self.internal_summary@.len() && 0 <= j < self.internal_summary@[i].spec_entries().len()
            ==> (#[trigger] self.internal_summary@[i].spec_entries()[j]).0 < self.outputs
    }

    /// [D3] The fields `build_tracker` leaves alone.
    spec fn same_core(&self, before: Self) -> bool {
        &&& self.index == before.index && self.id == before.id && self.local == before.local
        &&& self.notify@ == before.notify@ && self.inputs == before.inputs && self.outputs == before.outputs
        &&& self.shared_progress == before.shared_progress
    }

    /// [D3] After `build_tracker` took the child's summary (children `1..`).
    spec fn summary_taken(&self, before: Self) -> bool {
        &&& self.same_core(before)
        &&& self.edges == before.edges
        &&& self.internal_summary@.len() == 0
    }

    /// [D3] After `build_tracker` appended the stashed edges from the child's outputs.
    spec fn edges_added(&self, before: Self, n: int, stash: Seq<(Source, Target)>) -> bool {
        &&& self.same_core(before)
        &&& self.internal_summary == before.internal_summary
        &&& self.edges@.len() == before.edges@.len()
        &&& forall|o: int| 0 <= o < self.edges@.len() ==> (#[trigger] self.edges@[o])@ == before.edges@[o]@ + stash_edges(stash, n, o)
    }

    /// [D3] Both: what `build_tracker` does to child `n`.
    spec fn wired(&self, before: Self, n: int, stash: Seq<(Source, Target)>) -> bool {
        &&& self.same_core(before)
        &&& self.edges@.len() == before.edges@.len()
        &&& forall|o: int| 0 <= o < self.edges@.len() ==> (#[trigger] self.edges@[o])@ == before.edges@[o]@ + stash_edges(stash, n, o)
        &&& if n == 0 { self.internal_summary == before.internal_summary } else { self.internal_summary@.len() == 0 }
    }
}

/// [D3] The shape of a scope's children: `(inputs, outputs)` per child.
spec fn children_shape<T: Timestamp>(cs: Seq<PerOperatorState<T>>) -> Seq<(int, int)> {
    Seq::new(cs.len(), |n: int| (cs[n].inputs as int, cs[n].outputs as int))
}

/// [D3, G14] A stashed edge names an existing output and an existing input (the builder's two
/// debug asserts, as a precondition of `build_tracker`).
spec fn edge_ok<T: Timestamp>(cs: Seq<PerOperatorState<T>>, e: (Source, Target)) -> bool {
    &&& e.0.node < cs.len() && e.0.port < cs[e.0.node as int].outputs
    &&& e.1.node < cs.len() && e.1.port < cs[e.1.node as int].inputs
}

/// [G1] An entry of `stash_edges(stash, n, o)` is the target of a stashed edge from `(n, o)`.
proof fn lemma_stash_edges_mem(stash: Seq<(Source, Target)>, n: int, o: int, k: int)
    requires 0 <= k < stash_edges(stash, n, o).len(),
    ensures exists|x: int| 0 <= x < stash.len() && stash[x].0.node == n && stash[x].0.port == o && #[trigger] stash[x].1 == stash_edges(stash, n, o)[k],
    decreases stash.len(),
{
    let rest = stash_edges(stash.drop_last(), n, o);
    let e = stash.last();
    if e.0.node == n && e.0.port == o && k == rest.len() {
        assert(stash[stash.len() - 1].1 == stash_edges(stash, n, o)[k]);
    } else {
        lemma_stash_edges_mem(stash.drop_last(), n, o, k);
        let x = choose|x: int| 0 <= x < stash.drop_last().len() && stash.drop_last()[x].0.node == n && stash.drop_last()[x].0.port == o && #[trigger] stash.drop_last()[x].1 == rest[k];
        assert(stash[x] == stash.drop_last()[x]);
        assert(stash[x].1 == stash_edges(stash, n, o)[k]);
    }
}

/// [port, D3, T17] The lines of `SubgraphBuilder::build` that fill the reachability builder and
/// build the tracker, as one function inside `verus!` so that they carry a contract: the
/// tracker refines the spec from its initial configuration (G11) and its dataflow is the graph
/// the builder describes, whose tables are child 0's empty connectivity, the children's declared
/// summaries (`internal_summary`, taken), and the stashed edges (also appended to the children's
/// own edge lists, as before). The ghost builder is returned so that the caller can name that
/// graph (`builder_dataflow`).
fn build_tracker<T: Timestamp>(
    children: &mut Vec<PerOperatorState<T>>,
    edge_stash: Vec<(Source, Target)>,
    inputs: usize,
    outputs: usize,
    logger: Option<reachability::logging::TrackerLogger<T>>,
) -> (r: (Tracker<T>, Connectivity<T::Summary>, Ghost<reachability::Builder<T>>, Ghost<bool>))
    requires
        1 <= old(children)@.len() < usize::MAX,
        old(children)@[0].inputs == outputs,
        old(children)@[0].outputs == inputs,
        forall|n: int| 1 <= n < old(children)@.len() ==> (#[trigger] old(children)@[n]).summary_ok(),
        forall|n: int| 0 <= n < old(children)@.len() ==> (#[trigger] old(children)@[n]).edges@.len() == old(children)@[n].outputs,
        forall|k: int| 0 <= k < edge_stash@.len() ==> edge_ok(old(children)@, #[trigger] edge_stash@[k]),
        // [G1, G14] the locations are countable in a `usize` (the check's in-degree table)
        num_locations(children_shape(old(children)@)) <= usize::MAX,
    ensures
        r.0.wf(), r.0.refines(), r.0.spec_exact(), r.0.spec_guarded(),
        // [G1] the gated `build` checked the graph: no cycle of zero summaries
        r.0.spec_acyclic(),
        r.2@.wf(), tables_of(r.0, r.2@),
        dataflow_of(r.0) == builder_dataflow(r.2@),
        builder_shape(r.2@) == children_shape(old(children)@),
        r.2@.nodes@[0]@.len() == outputs,
        forall|p: int| 0 <= p < outputs ==> (#[trigger] r.2@.nodes@[0]@[p]).spec_entries().len() == 0,
        // [D7] the same in the tracker's tables: node 0 is blank
        node0_rows_empty::<T>(r.0.shape(), r.0.spec_nodes()),
        // [D7] the scope's table is complete when the flag is set: the laws, the builder's
        // single-source edges (G14) and the summaries' exactness (G3)
        r.3@ == (laws_hold::<T>() && single_source(r.2@) && r.0.spec_tables_exact()),
        tables_ok_parts::<T>(r.3@, r.0.shape(), r.0.spec_nodes(), r.0.spec_edges(), r.0.spec_tsums(), r.0.spec_ssums(), r.1@),
        forall|n: int| 1 <= n < old(children)@.len() ==> #[trigger] r.2@.nodes@[n] == old(children)@[n].internal_summary,
        forall|n: int, o: int| 0 <= n < old(children)@.len() && 0 <= o < old(children)@[n].outputs
            ==> (#[trigger] r.2@.edges@[n]@[o])@ == stash_edges(edge_stash@, n, o),
        children@.len() == old(children)@.len(),
        forall|n: int| 0 <= n < children@.len() ==> (#[trigger] children@[n]).wired(old(children)@[n], n, edge_stash@),
{
    let len = children.len();
    let mut builder = reachability::Builder::new();

    // Child 0 has `inputs` outputs and `outputs` inputs, not yet connected.
    // [port, D3, T3] `(0..outputs).map(|_| PortConnectivity::default()).collect()` as a loop.
    let mut summary: Connectivity<T::Summary> = Vec::new();
    for p in 0..outputs
        invariant
            summary@.len() == p,
            forall|q: int| 0 <= q < summary@.len() ==> (#[trigger] summary@[q]).spec_entries().len() == 0,
    {
        summary.push(PortConnectivity::default());
    }
    builder.add_node(0, outputs, inputs, summary);

    // [port, D3, T3] `for (index, child) in children.iter_mut().enumerate().skip(1)` as an index
    // loop; `std::mem::take` as a swap with a fresh list.
    let mut index: usize = 1;
    while index < len
        invariant
            1 <= index <= len, len == children@.len(), len == old(children)@.len(), len < usize::MAX,
            old(children)@[0].inputs == outputs, old(children)@[0].outputs == inputs,
            forall|n: int| 1 <= n < len ==> (#[trigger] old(children)@[n]).summary_ok(),
            forall|n: int| 0 <= n < len ==> (#[trigger] old(children)@[n]).edges@.len() == old(children)@[n].outputs,
            builder.wf(), builder.shape@.len() == index,
            forall|n: int| 0 <= n < index ==> #[trigger] builder.shape@[n] == (old(children)@[n].inputs, old(children)@[n].outputs),
            builder.nodes@[0]@.len() == outputs,
            forall|p: int| 0 <= p < outputs ==> (#[trigger] builder.nodes@[0]@[p]).spec_entries().len() == 0,
            forall|n: int| 1 <= n < index ==> #[trigger] builder.nodes@[n] == old(children)@[n].internal_summary,
            forall|n: int| 0 <= n < index ==> (#[trigger] builder.edges@[n])@.len() == old(children)@[n].outputs,
            forall|n: int, o: int| 0 <= n < index && 0 <= o < old(children)@[n].outputs ==> (#[trigger] builder.edges@[n]@[o])@.len() == 0,
            children@[0] == old(children)@[0],
            forall|n: int| index <= n < len ==> #[trigger] children@[n] == old(children)@[n],
            forall|n: int| 1 <= n < index ==> (#[trigger] children@[n]).summary_taken(old(children)@[n]),
        decreases len - index,
    {
        let child = &mut children[index];
        let mut summary: Connectivity<T::Summary> = Vec::new();
        core::mem::swap(&mut summary, &mut child.internal_summary);
        builder.add_node(index, child.inputs, child.outputs, summary);
        index += 1;
    }

    let ghost c1 = children@;
    let ghost b1 = builder;
    let stash_len = edge_stash.len();
    for k in 0..stash_len
        invariant
            stash_len == edge_stash@.len(),
            len == children@.len(), len == c1.len(), len == old(children)@.len(),
            forall|k: int| 0 <= k < edge_stash@.len() ==> edge_ok(old(children)@, #[trigger] edge_stash@[k]),
            forall|n: int| 0 <= n < len ==> (#[trigger] c1[n]).inputs == old(children)@[n].inputs
                && c1[n].outputs == old(children)@[n].outputs && c1[n].edges@.len() == old(children)@[n].outputs,
            builder.wf(), builder.shape@ == b1.shape@, builder.nodes@ == b1.nodes@,
            b1.shape@.len() == len,
            forall|n: int| 0 <= n < len ==> #[trigger] b1.shape@[n] == (old(children)@[n].inputs, old(children)@[n].outputs),
            builder.edges@.len() == len,
            forall|n: int| 0 <= n < len ==> (#[trigger] builder.edges@[n])@.len() == old(children)@[n].outputs,
            forall|n: int, o: int| 0 <= n < len && 0 <= o < old(children)@[n].outputs
                ==> (#[trigger] builder.edges@[n]@[o])@ == stash_edges(edge_stash@.take(k as int), n, o),
            forall|n: int| 0 <= n < len ==> (#[trigger] children@[n]).edges_added(c1[n], n, edge_stash@.take(k as int)),
    {
        let e = edge_stash[k];
        let source = e.0;
        let target = e.1;
        let ghost stash_k = edge_stash@.take(k as int);
        let ghost stash_k1 = edge_stash@.take(k as int + 1);
        let ghost children_k = children@;
        let ghost builder_k = builder;
        children[source.node].edges[source.port].push(target);
        builder.add_edge(source, target);
        proof {
            assert(stash_k1.drop_last() =~= stash_k);
            assert(stash_k1.last() == e);
            assert forall|n: int, o: int| 0 <= n < len && 0 <= o < old(children)@[n].outputs
                implies (#[trigger] builder.edges@[n]@[o])@ == stash_edges(stash_k1, n, o) by {
                if n == source.node && o == source.port {
                    assert(builder.edges@[n]@[o]@ == builder_k.edges@[n]@[o]@.push(target));
                } else {
                    assert(builder.edges@[n]@[o] == builder_k.edges@[n]@[o]);
                }
            }
            assert forall|n: int| 0 <= n < len implies (#[trigger] children@[n]).edges_added(c1[n], n, stash_k1) by {
                if n == source.node {
                    assert forall|o: int| 0 <= o < children@[n].edges@.len()
                        implies (#[trigger] children@[n].edges@[o])@ == c1[n].edges@[o]@ + stash_edges(stash_k1, n, o) by {
                        if o == source.port {
                            assert(children@[n].edges@[o]@ == children_k[n].edges@[o]@.push(target));
                            assert(c1[n].edges@[o]@ + stash_edges(stash_k, n, o).push(target) =~= (c1[n].edges@[o]@ + stash_edges(stash_k, n, o)).push(target));
                        } else {
                            assert(children@[n].edges@[o] == children_k[n].edges@[o]);
                        }
                    }
                } else {
                    assert(children@[n] == children_k[n]);
                }
            }
        }
    }
    proof {
        assert(edge_stash@.take(stash_len as int) =~= edge_stash@);
    }

    let ghost b = builder;
    proof {
        // [G1] what the gated `build` needs: index bounds and edges in range (each stashed edge
        // names an existing input, G14)
        assert(builder_shape(b) =~= children_shape(old(children)@));
        assert forall|n: int, o: int, k: int| 0 <= n < builder_shape(b).len() && 0 <= o < builder_shape(b)[n].1 && 0 <= k < b.edges@[n]@[o]@.len()
            implies Tracker::<T>::target_ok(builder_shape(b), #[trigger] b.edges@[n]@[o]@[k]) by {
            lemma_stash_edges_mem(edge_stash@, n, o, k);
            let x = choose|x: int| 0 <= x < edge_stash@.len() && edge_stash@[x].0.node == n && edge_stash@[x].0.port == o && #[trigger] edge_stash@[x].1 == stash_edges(edge_stash@, n, o)[k];
            assert(edge_ok(old(children)@, edge_stash@[x]));
        }
        assert(check_pre(b));
    }
    let (tracker, scope_summary) = builder.build(logger);
    proof {
        assert(crate::ports::timely::refine::structural(tracker));
        lemma_builder_dataflow(tracker, b);
        assert(builder_shape(b) =~= children_shape(old(children)@));
        assert forall|n: int| 0 <= n < len implies (#[trigger] children@[n]).wired(old(children)@[n], n, edge_stash@) by {
            assert(children@[n].edges_added(c1[n], n, edge_stash@));
            if n == 0 {
                assert(c1[n] == old(children)@[n]);
            } else {
                assert(c1[n].summary_taken(old(children)@[n]));
            }
        }
    }
    proof {
        // [D7] node 0's rows are the builder's, flattened: empty
        assert forall|p: int| 0 <= p < tracker.shape()[0].0 implies (#[trigger] tracker.spec_nodes().spec_entries(0, p)).len() == 0 by {
            assert(b.nodes@[0]@[p].spec_entries().len() == 0);
            assert(tracker.spec_nodes().spec_entries(0, p) == conn_flat(b.nodes@[0]@[p].spec_entries()));
        }
    }
    proof {
        // node 0 is blank in the builder (its rows are empty), so the builder's flag is this one
        assert(crate::ports::timely::outputs::node0_blank(b));
    }
    let ghost flag = laws_hold::<T>() && single_source(b) && tracker.spec_tables_exact();
    (tracker, scope_summary, Ghost(b), Ghost(flag))
}

/// [IOMatch] A child's progress report as one activation drains it from the child's shared cell
/// (what each batch's `drain()` yields): per input the consumed counts, per output the internal
/// capability changes and the produced counts.
pub struct ChildReport<T> {
    pub consumeds: Seq<Seq<(T, i64)>>,
    pub internals: Seq<Seq<(T, i64)>>,
    pub produceds: Seq<Seq<(T, i64)>>,
}

/// [IOMatch] `-d` as the port computes it (`wrapping_neg_i64`: `i64::MIN` is its own negation).
pub open spec fn neg_wrap(d: i64) -> i64 {
    if d > i64::MIN { (-d) as i64 } else { d }
}

/// [IOMatch] One batch as pointstamp changes at one location, negated or not.
pub open spec fn at_loc<T>(k: Location, s: Seq<(T, i64)>, neg: bool) -> Seq<((Location, T), i64)> {
    s.map_values(|e: (T, i64)| ((k, e.0), if neg { neg_wrap(e.1) } else { e.1 }))
}

/// [IOMatch] One produced count at every target of its output's edges, in the edges' order.
pub open spec fn at_targets<T>(targets: Seq<Target>, e: (T, i64)) -> Seq<((Location, T), i64)> {
    targets.map_values(|tg: Target| ((Location { node: tg.node, port: Port::Target(tg.port) }, e.0), e.1))
}

/// [IOMatch] A produced batch at the targets of its output's edges.
pub open spec fn at_edges<T>(targets: Seq<Target>, s: Seq<(T, i64)>) -> Seq<((Location, T), i64)>
    decreases s.len(),
{
    if s.len() == 0 { Seq::empty() } else { at_edges(targets, s.drop_last()) + at_targets(targets, s.last()) }
}

/// [IOMatch] The consumed batches of node `n`'s inputs `0..cs.len()`, negated at those inputs.
pub open spec fn consumed_upds<T>(n: usize, cs: Seq<Seq<(T, i64)>>) -> Seq<((Location, T), i64)>
    decreases cs.len(),
{
    if cs.len() == 0 { Seq::empty() } else {
        consumed_upds(n, cs.drop_last()) + at_loc(Location { node: n, port: Port::Target((cs.len() - 1) as usize) }, cs.last(), true)
    }
}

/// [IOMatch] The internal batches of node `n`'s outputs `0..xs.len()`, at those outputs.
pub open spec fn internal_upds<T>(n: usize, xs: Seq<Seq<(T, i64)>>) -> Seq<((Location, T), i64)>
    decreases xs.len(),
{
    if xs.len() == 0 { Seq::empty() } else {
        internal_upds(n, xs.drop_last()) + at_loc(Location { node: n, port: Port::Source((xs.len() - 1) as usize) }, xs.last(), false)
    }
}

/// [IOMatch] The produced batches of outputs `0..ps.len()`, at their edges' targets.
pub open spec fn produced_upds<T>(edges: Seq<Vec<Target>>, ps: Seq<Seq<(T, i64)>>) -> Seq<((Location, T), i64)>
    decreases ps.len(),
{
    if ps.len() == 0 { Seq::empty() } else {
        produced_upds(edges, ps.drop_last()) + at_edges(edges[ps.len() - 1]@, ps.last())
    }
}

/// [IOMatch] One more update in the buffer is one more entry in the gained multiset.
proof fn lemma_gain_step<K>(base: ZMset<K>, before: ZMset<K>, acc: Seq<(K, i64)>, e: (K, i64))
    requires before == base.add(zmset_of(acc)),
    ensures crate::ports::timely::alpha::zmset_step(before, e) == base.add(zmset_of(acc.push(e))),
{
    lemma_zmset_of_push(acc, e);
    lemma_add_assoc(base, zmset_of(acc), ZMset::single(e.0, e.1 as int));
}

/// [port, D2, G7] A child's optional logger, opaque to the verifier (used inside the trusted
/// `schedule` / `shut_down` only).
#[verifier::external_body]
pub struct ChildLogger {
    inner: Option<Logger>,
}

#[verifier::reject_recursive_types(T)]
struct PerOperatorState<T: Timestamp> {

    name: String,       // name of the operator
    index: usize,       // index of the operator within its parent scope
    id: usize,          // worker-unique identifier

    local: bool,        // indicates whether the operator will exchange data or not
    notify: Vec<FrontierInterest>,
    inputs: usize,      // number of inputs to the operator
    outputs: usize,     // number of outputs from the operator

    operator: Option<Box<dyn Schedule>>,

    edges: Vec<Vec<Target>>,    // edges from the outputs of the operator

    // [port, D2, T13] `Rc<RefCell<SharedProgress<T>>>`, as an opaque cell.
    shared_progress: SharedProgressCell<T>,

    internal_summary: Connectivity<T::Summary>,   // from initialize; moved into the reachability builder.

    logging: ChildLogger,
}

impl<T: Timestamp> PerOperatorState<T> {
    /// [D2] The child at position `n` of a scope whose tracker has `shape`: its row of the shape
    /// is its port counts, its per-input interests and per-output edge lists have those lengths,
    /// every edge target is a location of the dataflow, and its shared cell has its port counts.
    spec fn wf_at(&self, n: int, shape: Seq<(int, int)>) -> bool {
        &&& self.index == n
        &&& 0 <= n < shape.len()
        &&& shape[n] == (self.inputs as int, self.outputs as int)
        &&& self.notify@.len() == self.inputs
        &&& self.edges@.len() == self.outputs
        &&& forall|o: int, j: int| 0 <= o < self.edges@.len() && 0 <= j < self.edges@[o]@.len()
            ==> Tracker::<T>::target_ok(shape, (#[trigger] self.edges@[o]@[j]))
        &&& self.shared_progress.inputs() == self.inputs
        &&& self.shared_progress.outputs() == self.outputs
    }

    /// [D2] A location `extract_progress` may add a pointstamp at: one of this operator's own
    /// ports, or the target of one of its edges.
    spec fn emits_ok(&self, k: Location) -> bool {
        ||| (k.node == self.index && match k.port {
                Port::Target(p) => p < self.shared_progress.inputs(),
                Port::Source(p) => p < self.shared_progress.outputs(),
            })
        ||| exists|o: int, j: int| 0 <= o < self.edges@.len() && 0 <= j < self.edges@[o]@.len()
            && k == (Location { node: (#[trigger] self.edges@[o]@[j]).node, port: Port::Target(self.edges@[o]@[j].port) })
    }

    /// [D2] A child `extract_progress` may activate: the node of one of its edge targets.
    spec fn activates(&self, c: usize) -> bool {
        exists|o: int, j: int| 0 <= o < self.edges@.len() && 0 <= j < self.edges@[o]@.len()
            && c == (#[trigger] self.edges@[o]@[j]).node
    }

    /// [IOMatch] A report of this child's shape: one batch per input, two per output.
    spec fn report_shaped(&self, r: ChildReport<T>) -> bool {
        &&& r.consumeds.len() == self.shared_progress.inputs()
        &&& r.internals.len() == self.shared_progress.outputs()
        &&& r.produceds.len() == self.shared_progress.outputs()
    }

    /// [IOMatch] The pointstamp changes a report makes, in the order `extract_progress` applies
    /// them: consumed counts negated at the child's inputs, internal changes at its outputs,
    /// produced counts at every target of the output's edges.
    spec fn report_upds(&self, r: ChildReport<T>) -> Seq<((Location, T), i64)> {
        consumed_upds(self.index, r.consumeds) + internal_upds(self.index, r.internals) + produced_upds(self.edges@, r.produceds)
    }

    proof fn lemma_emits_ok_loc_ok(&self, n: int, shape: Seq<(int, int)>, k: Location)
        requires self.wf_at(n, shape), self.emits_ok(k),
        ensures Tracker::<T>::loc_ok(shape, k),
    {
        if !(k.node == self.index && match k.port {
                Port::Target(p) => p < self.shared_progress.inputs(),
                Port::Source(p) => p < self.shared_progress.outputs(),
            }) {
            let (o, j) = choose|o: int, j: int| 0 <= o < self.edges@.len() && 0 <= j < self.edges@[o]@.len()
                && k == (Location { node: (#[trigger] self.edges@[o]@[j]).node, port: Port::Target(self.edges@[o]@[j].port) });
            assert(Tracker::<T>::target_ok(shape, self.edges@[o]@[j]));
        }
    }

    proof fn lemma_activates_in_range(&self, n: int, shape: Seq<(int, int)>, c: usize)
        requires self.wf_at(n, shape), self.activates(c),
        ensures (c as int) < shape.len(),
    {
        let (o, j) = choose|o: int, j: int| 0 <= o < self.edges@.len() && 0 <= j < self.edges@[o]@.len()
            && c == (#[trigger] self.edges@[o]@[j]).node;
        assert(Tracker::<T>::target_ok(shape, self.edges@[o]@[j]));
    }

    /// [D2] The fields the verified scope relies on, unchanged by a child call.
    spec fn same_shape(&self, other: &Self) -> bool {
        &&& self.index == other.index
        &&& self.inputs == other.inputs
        &&& self.outputs == other.outputs
        &&& self.local == other.local
        &&& self.notify == other.notify
        &&& self.edges == other.edges
        &&& self.shared_progress.inputs() == other.shared_progress.inputs()
        &&& self.shared_progress.outputs() == other.shared_progress.outputs()
    }

    // [port, D2, T13] The child call: `operator.schedule()` runs the operator's own code, with
    // the logging around it and the premature-shutdown check (its `panic!` is the one assertion
    // of this module not turned into an obligation: the condition is a progress invariant, D3).
    // Trusted; the child's structural fields are unchanged.
    #[verifier::external_body]
    fn schedule(&mut self) -> bool
        ensures self.same_shape(old(self)), self.operator is Some <==> old(self).operator is Some,
    {
        if let Some(ref mut operator) = self.operator {

            if let Some(l) = self.logging.inner.as_mut() {
                let cell = self.shared_progress.rc();
                let frontiers = &mut cell.borrow_mut().frontiers[..];
                if frontiers.iter_mut().any(|buffer| !buffer.is_empty()) {
                    l.log(crate::ports::timely::shims::logging::PushProgressEvent { op_id: self.id })
                }
                l.log(crate::ports::timely::shims::logging::ScheduleEvent::start(self.id));
            }

            let incomplete = operator.schedule();

            if let Some(l) = self.logging.inner.as_mut() {
                l.log(crate::ports::timely::shims::logging::ScheduleEvent::stop(self.id));
            }

            incomplete
        }
        else {

            // If the operator is closed and we are reporting progress at it, something has surely gone wrong.
            let cell = self.shared_progress.rc();
            if cell.borrow_mut().frontiers.iter_mut().any(|x| !x.is_empty()) {
                println!("Operator prematurely shut down: {}", self.name);
                println!("  {:?}", self.notify);
                println!("  {:?}", cell.borrow_mut().frontiers);
                std::panic!();
            }

            // A closed operator shouldn't keep anything open.
            false
        }
    }

    // [port, D2, T13] Trusted (logging); the child's structural fields are unchanged.
    #[verifier::external_body]
    fn shut_down(&mut self)
        ensures self.same_shape(old(self)), self.operator is None,
    {
        if self.operator.is_some() {
            if let Some(l) = self.logging.inner.as_mut() {
                l.log(crate::ports::timely::shims::logging::ShutdownEvent{ id: self.id });
            }
            self.operator = None;
        }
    }

    /// Extracts shared progress information and converts to pointstamp changes.
    // [R5b] The two ghost arguments and the ghost result are the scope's log (T35): the consumed
    // counts the child reports are the `RecvCap` events of the Combined model, recorded here by a
    // trusted hook before the `PerformOp` the caller closes.
    // [IOMatch] The ghost result also carries the report drained (`ChildReport`: the entries each
    // batch's `drain()` yields, collected as the loops take them): the buffer gains exactly that
    // report as pointstamp changes (`report_upds`).
    fn extract_progress(&self, pointstamps: &mut ChangeBatch<(Location, T)>, temp_active: &mut BinaryHeap<Reverse<usize>>,
                        Ghost(shape): Ghost<Seq<(int, int)>>, Ghost(log0): Ghost<Seq<gl::Entry<T>>>) -> (out: Ghost<(Seq<gl::Entry<T>>, ChildReport<T>)>)
        requires old(pointstamps).wf() && old(pointstamps).wf_ord(), self.edges@.len() == self.shared_progress.outputs(),
        ensures pointstamps.wf() && pointstamps.wf_ord(),
            gl::env_marks_after(log0, out@.0), // [R5b] the RecvCap marks of the consumed messages
            pointstamps.exact() ==> old(pointstamps).exact(),
            forall|i: int| 0 <= i < pointstamps@.len() ==>
                ChangeBatch::<(Location, T)>::key_in(old(pointstamps)@, (#[trigger] pointstamps@[i]).0) || self.emits_ok(pointstamps@[i].0.0),
            forall|i: int| 0 <= i < temp_active@.len() ==> old(temp_active)@.contains(#[trigger] temp_active@[i]) || self.activates(temp_active@[i].0),
            // [IOMatch] the buffer gained the report drained, as pointstamp changes
            self.report_shaped(out@.1),
            pointstamps.exact() && key_laws::<(Location, T)>() ==>
                zmset_of(pointstamps@) == zmset_of(old(pointstamps)@).add(zmset_of(self.report_upds(out@.1))),
    {
        // [port, D2, T3 / T13] `&mut *self.shared_progress.borrow_mut()`, then `iter_mut().enumerate()`
        // over each of the three batch lists, as the cell's guard and index loops.
        let mut shared_progress = self.shared_progress.borrow_mut();
        let ghost mut log: Seq<gl::Entry<T>> = log0;
        proof { gl::lemma_env_marks_refl(log0); }
        // [IOMatch] the batches drained so far (per input / output), the updates applied so far
        let ghost kl = key_laws::<(Location, T)>();
        let ghost base = zmset_of(old(pointstamps)@);
        let ghost mut rc: Seq<Seq<(T, i64)>> = Seq::empty();
        let ghost mut ri: Seq<Seq<(T, i64)>> = Seq::empty();
        let ghost mut rp: Seq<Seq<(T, i64)>> = Seq::empty();
        let ghost mut acc: Seq<((Location, T), i64)> = Seq::empty();
        proof {
            lemma_zmset_of_empty::<(Location, T)>();
            crate::ports::timely::alpha::lemma_zmset_of_wf(old(pointstamps)@);
            lemma_add_empty_right(base);
        }

        // Record consumed messages.
        let n_in = shared_progress.consumeds.len();
        for input in 0..n_in
            invariant pointstamps.wf() && pointstamps.wf_ord(), pointstamps.exact() ==> old(pointstamps).exact(), n_in == self.shared_progress.inputs(),
                shared_progress.inputs() == self.shared_progress.inputs(), shared_progress.outputs() == self.shared_progress.outputs(),
                forall|i: int| 0 <= i < pointstamps@.len() ==>
                    ChangeBatch::<(Location, T)>::key_in(old(pointstamps)@, (#[trigger] pointstamps@[i]).0) || self.emits_ok(pointstamps@[i].0.0),
                temp_active@ == old(temp_active)@,
                gl::env_marks_after(log0, log),
                kl == key_laws::<(Location, T)>(), base == zmset_of(old(pointstamps)@),
                rc.len() == input, ri.len() == 0, rp.len() == 0,
                acc == consumed_upds(self.index, rc),
                pointstamps.exact() && kl ==> zmset_of(pointstamps@) == base.add(zmset_of(acc)),
        {
            let target = Location::new_target(self.index, input);
            // [IOMatch] `ys`: the entries drained from this batch so far
            let ghost a0 = acc;
            let ghost mut ys: Seq<(T, i64)> = Seq::empty();
            proof { assert(a0 + at_loc(target, ys, true) =~= a0); }
            for (time, delta) in shared_progress.consumeds[input].drain()
                invariant pointstamps.wf() && pointstamps.wf_ord(), pointstamps.exact() ==> old(pointstamps).exact(), input < self.shared_progress.inputs(),
                    target == (Location { node: self.index, port: Port::Target(input) }),
                    forall|i: int| 0 <= i < pointstamps@.len() ==>
                        ChangeBatch::<(Location, T)>::key_in(old(pointstamps)@, (#[trigger] pointstamps@[i]).0) || self.emits_ok(pointstamps@[i].0.0),
                    gl::env_marks_after(log0, log),
                    kl == key_laws::<(Location, T)>(), base == zmset_of(old(pointstamps)@),
                    acc == a0 + at_loc(target, ys, true),
                    pointstamps.exact() && kl ==> zmset_of(pointstamps@) == base.add(zmset_of(acc)),
            {
                // [IOMatch] the entry drained, as the update it makes
                let ghost e = ((target, time), neg_wrap(delta));
                let ghost before = zmset_of(pointstamps@);
                let ghost y0 = ys;
                proof { ys = ys.push((time, delta)); }
                // [R5b, trusted hook] `delta` messages reached the child at `(target, time)`, each
                // carrying that capability: the Combined model's `RecvCap`, one per message, recorded
                // before the `PerformOp` that consumes them (G5's consumeds clause). A zero or negative
                // count records nothing.
                proof {
                    let m = gl::LMark::<T>::RecvCap { x: (loc_index(shape, target), time) };
                    gl::lemma_rep_mark_env(log, m, delta as int);
                    gl::lemma_env_marks_trans(log0, log, log + gl::rep_mark(m, delta as int));
                    log = log + gl::rep_mark(m, delta as int);
                }
                // [port, D2, T8] `-delta` wraps as the original's does in release (finding D2-1).
                pointstamps.update((target, time), crate::ports::timely::shims::num::wrapping_neg_i64(delta));
                proof {
                    if pointstamps.exact() && kl { lemma_gain_step(base, before, acc, e); }
                    assert(at_loc(target, ys, true) =~= at_loc(target, y0, true).push(e));
                    acc = acc.push(e);
                    assert(acc =~= a0 + at_loc(target, ys, true));
                }
            }
            proof {
                assert(rc.push(ys).drop_last() =~= rc);
                rc = rc.push(ys);
                assert(acc == consumed_upds(self.index, rc));
            }
        }

        // Record internal capability changes.
        let n_out = shared_progress.internals.len();
        proof { assert(acc + internal_upds(self.index, ri) =~= acc); }
        for output in 0..n_out
            invariant pointstamps.wf() && pointstamps.wf_ord(), pointstamps.exact() ==> old(pointstamps).exact(), n_out == self.shared_progress.outputs(),
                shared_progress.inputs() == self.shared_progress.inputs(), shared_progress.outputs() == self.shared_progress.outputs(),
                forall|i: int| 0 <= i < pointstamps@.len() ==>
                    ChangeBatch::<(Location, T)>::key_in(old(pointstamps)@, (#[trigger] pointstamps@[i]).0) || self.emits_ok(pointstamps@[i].0.0),
                temp_active@ == old(temp_active)@,
                gl::env_marks_after(log0, log),
                kl == key_laws::<(Location, T)>(), base == zmset_of(old(pointstamps)@),
                rc.len() == self.shared_progress.inputs(), ri.len() == output, rp.len() == 0,
                acc == consumed_upds(self.index, rc) + internal_upds(self.index, ri),
                pointstamps.exact() && kl ==> zmset_of(pointstamps@) == base.add(zmset_of(acc)),
        {
            let source = Location::new_source(self.index, output);
            // [IOMatch] `ys`: the entries drained from this batch so far
            let ghost a0 = acc;
            let ghost mut ys: Seq<(T, i64)> = Seq::empty();
            proof { assert(a0 + at_loc(source, ys, false) =~= a0); }
            for (time, delta) in shared_progress.internals[output].drain()
                invariant pointstamps.wf() && pointstamps.wf_ord(), pointstamps.exact() ==> old(pointstamps).exact(), output < self.shared_progress.outputs(),
                    source == (Location { node: self.index, port: Port::Source(output) }),
                    forall|i: int| 0 <= i < pointstamps@.len() ==>
                        ChangeBatch::<(Location, T)>::key_in(old(pointstamps)@, (#[trigger] pointstamps@[i]).0) || self.emits_ok(pointstamps@[i].0.0),
                    kl == key_laws::<(Location, T)>(), base == zmset_of(old(pointstamps)@),
                    acc == a0 + at_loc(source, ys, false),
                    pointstamps.exact() && kl ==> zmset_of(pointstamps@) == base.add(zmset_of(acc)),
            {
                // [IOMatch] the entry drained, as the update it makes
                let ghost e = ((source, time), delta);
                let ghost before = zmset_of(pointstamps@);
                let ghost y0 = ys;
                proof { ys = ys.push((time, delta)); }
                pointstamps.update((source, time), delta);
                proof {
                    if pointstamps.exact() && kl { lemma_gain_step(base, before, acc, e); }
                    assert(at_loc(source, ys, false) =~= at_loc(source, y0, false).push(e));
                    acc = acc.push(e);
                    assert(acc =~= a0 + at_loc(source, ys, false));
                }
            }
            proof {
                assert(ri.push(ys).drop_last() =~= ri);
                ri = ri.push(ys);
                assert(internal_upds(self.index, ri) == internal_upds(self.index, ri.drop_last()) + at_loc(source, ys, false));
                assert(acc =~= consumed_upds(self.index, rc) + internal_upds(self.index, ri));
            }
        }

        // Translate output produced reports into message updates.
        proof { assert(acc + produced_upds(self.edges@, rp) =~= acc); }
        for output in 0..n_out
            invariant pointstamps.wf() && pointstamps.wf_ord(), pointstamps.exact() ==> old(pointstamps).exact(), n_out == self.shared_progress.outputs(), n_out == self.edges@.len(),
                shared_progress.inputs() == self.shared_progress.inputs(), shared_progress.outputs() == self.shared_progress.outputs(),
                forall|i: int| 0 <= i < pointstamps@.len() ==>
                    ChangeBatch::<(Location, T)>::key_in(old(pointstamps)@, (#[trigger] pointstamps@[i]).0) || self.emits_ok(pointstamps@[i].0.0),
                forall|i: int| 0 <= i < temp_active@.len() ==> old(temp_active)@.contains(#[trigger] temp_active@[i]) || self.activates(temp_active@[i].0),
                kl == key_laws::<(Location, T)>(), base == zmset_of(old(pointstamps)@),
                rc.len() == self.shared_progress.inputs(), ri.len() == self.shared_progress.outputs(), rp.len() == output,
                acc == consumed_upds(self.index, rc) + internal_upds(self.index, ri) + produced_upds(self.edges@, rp),
                pointstamps.exact() && kl ==> zmset_of(pointstamps@) == base.add(zmset_of(acc)),
        {
            // [IOMatch] `ys`: the entries drained from this batch so far
            let ghost a0 = acc;
            let ghost all = self.edges@[output as int]@;
            let ghost mut ys: Seq<(T, i64)> = Seq::empty();
            proof { assert(a0 + at_edges(all, ys) =~= a0); }
            for (time, delta) in shared_progress.produceds[output].drain()
                invariant pointstamps.wf() && pointstamps.wf_ord(), pointstamps.exact() ==> old(pointstamps).exact(), output < self.edges@.len(),
                    forall|i: int| 0 <= i < pointstamps@.len() ==>
                        ChangeBatch::<(Location, T)>::key_in(old(pointstamps)@, (#[trigger] pointstamps@[i]).0) || self.emits_ok(pointstamps@[i].0.0),
                    forall|i: int| 0 <= i < temp_active@.len() ==> old(temp_active)@.contains(#[trigger] temp_active@[i]) || self.activates(temp_active@[i].0),
                    kl == key_laws::<(Location, T)>(), base == zmset_of(old(pointstamps)@),
                    all == self.edges@[output as int]@,
                    acc == a0 + at_edges(all, ys),
                    pointstamps.exact() && kl ==> zmset_of(pointstamps@) == base.add(zmset_of(acc)),
            {
                // [IOMatch] the entry drained, as the updates it makes (one per edge target)
                let ghost t = time;
                let ghost a1 = acc;
                let ghost y0 = ys;
                proof { ys = ys.push((time, delta)); }
                // Each produced message is a pointstamp at every edge target; the last target
                // takes the time by value.
                if let Some((last, rest)) = self.edges[output].split_last() {
                    assert(rest@ == all.take(all.len() - 1));
                    assert(*last == all[all.len() - 1]);
                    proof { assert(a1 + at_targets(all.take(0), (t, delta)) =~= a1); }
                    // [port, D2, T3] `for target in rest` as an index loop.
                    for k in 0..rest.len()
                        invariant pointstamps.wf() && pointstamps.wf_ord(), pointstamps.exact() ==> old(pointstamps).exact(), output < self.edges@.len(),
                            all == self.edges@[output as int]@, all.len() >= 1, rest@ == all.take(all.len() - 1),
                            forall|i: int| 0 <= i < pointstamps@.len() ==>
                                ChangeBatch::<(Location, T)>::key_in(old(pointstamps)@, (#[trigger] pointstamps@[i]).0) || self.emits_ok(pointstamps@[i].0.0),
                            forall|i: int| 0 <= i < temp_active@.len() ==> old(temp_active)@.contains(#[trigger] temp_active@[i]) || self.activates(temp_active@[i].0),
                            kl == key_laws::<(Location, T)>(), base == zmset_of(old(pointstamps)@),
                            t == time,
                            acc == a1 + at_targets(all.take(k as int), (t, delta)),
                            pointstamps.exact() && kl ==> zmset_of(pointstamps@) == base.add(zmset_of(acc)),
                    {
                        let target = rest[k];
                        assert(target == all.take(all.len() - 1)[k as int]);
                        assert(target == self.edges@[output as int]@[k as int]);
                        let ghost e = ((Location { node: target.node, port: Port::Target(target.port) }, t), delta);
                        let ghost before = zmset_of(pointstamps@);
                        // [port, D2, T16] `.clone()` as the shim `clone_of` (G10: the clone is the value)
                        pointstamps.update((Location::from(target), clone_of(&time)), delta);
                        proof {
                            if pointstamps.exact() && kl { lemma_gain_step(base, before, acc, e); }
                            assert(at_targets(all.take(k + 1), (t, delta)) =~= at_targets(all.take(k as int), (t, delta)).push(e));
                            acc = acc.push(e);
                            assert(acc =~= a1 + at_targets(all.take(k + 1), (t, delta)));
                        }
                        temp_active.push(Reverse(target.node));
                    }
                    let ghost e = ((Location { node: last.node, port: Port::Target(last.port) }, t), delta);
                    let ghost before = zmset_of(pointstamps@);
                    pointstamps.update((Location::from(*last), time), delta);
                    proof {
                        if pointstamps.exact() && kl { lemma_gain_step(base, before, acc, e); }
                        assert(at_targets(all, (t, delta)) =~= at_targets(all.take(all.len() - 1), (t, delta)).push(e));
                        acc = acc.push(e);
                        assert(acc =~= a1 + at_targets(all, (t, delta)));
                    }
                    temp_active.push(Reverse(last.node));
                }
                proof {
                    // no edges: nothing was added
                    if all.len() == 0 { assert(a1 + at_targets(all, (t, delta)) =~= a1); }
                    assert(ys.drop_last() =~= y0);
                    assert(at_edges(all, ys) == at_edges(all, y0) + at_targets(all, (t, delta)));
                    assert(acc =~= a0 + at_edges(all, ys));
                }
            }
            proof {
                assert(rp.push(ys).drop_last() =~= rp);
                rp = rp.push(ys);
                assert(produced_upds(self.edges@, rp) == produced_upds(self.edges@, rp.drop_last()) + at_edges(all, ys));
                assert(acc =~= consumed_upds(self.index, rc) + internal_upds(self.index, ri) + produced_upds(self.edges@, rp));
            }
        }
        let ghost rep = ChildReport { consumeds: rc, internals: ri, produceds: rp };
        proof { assert(acc == self.report_upds(rep)); }
        Ghost((log, rep))
    }

    // [port, D2, G7] The debug validator (D8 replays #654 through it); trusted, outside the proof.
    #[allow(dead_code)]
    #[verifier::external_body]
    fn validate_progress(&self, child_state: &reachability::PerOperator<T>) {
        let cell = self.shared_progress.rc();
        let shared_progress = &mut *cell.borrow_mut();

        // Increments to internal capabilities require a consumed input message, a
        for (output, internal) in shared_progress.internals.iter_mut().enumerate() {
            for (time, diff) in internal.iter() {
                if *diff > 0 {
                    let consumed = shared_progress.consumeds.iter_mut().any(|x| x.iter().any(|(t,d)| *d > 0 && t.less_equal(time)));
                    let internal = child_state.sources[output].implications.less_equal(time);
                    if !consumed && !internal {
                        println!("Increment at {:?}, not supported by\n\tconsumed: {:?}\n\tinternal: {:?}", time, shared_progress.consumeds, child_state.sources[output].implications);
                        std::panic!("Progress error; internal {:?}", self.name);
                    }
                }
            }
        }
        for (output, produced) in shared_progress.produceds.iter_mut().enumerate() {
            for (time, diff) in produced.iter() {
                if *diff > 0 {
                    let consumed = shared_progress.consumeds.iter_mut().any(|x| x.iter().any(|(t,d)| *d > 0 && t.less_equal(time)));
                    let internal = child_state.sources[output].implications.less_equal(time);
                    if !consumed && !internal {
                        println!("Increment at {:?}, not supported by\n\tconsumed: {:?}\n\tinternal: {:?}", time, shared_progress.consumeds, child_state.sources[output].implications);
                        std::panic!("Progress error; produced {:?}", self.name);
                    }
                }
            }
        }
    }
}

} // verus!

impl ChildLogger {
    pub fn new(inner: Option<Logger>) -> Self {
        ChildLogger { inner }
    }
}

// [port, D2, T13] The constructors are plain Rust (they take the `Box<dyn Operate>` and the
// `Rc<RefCell<_>>` cell the child hands back).
impl<T: Timestamp> PerOperatorState<T> {

    fn empty(inputs: usize, outputs: usize) -> PerOperatorState<T> {
        PerOperatorState {
            name:       "External".to_owned(),
            operator:   None,
            index:      0,
            id:         usize::MAX,
            local:      false,
            notify:     vec![FrontierInterest::IfCapability; inputs],
            inputs,
            outputs,

            edges: vec![Vec::new(); outputs],

            logging: ChildLogger::new(None),

            shared_progress: SharedProgressCell::from_rc(Rc::new(RefCell::new(SharedProgress::new(inputs,outputs)))),
            internal_summary: Vec::new(),
        }
    }

    pub fn new(
        scope: Box<dyn Operate<T>>,
        index: usize,
        identifier: usize,
        logging: Option<Logger>,
        summary_logging: &mut Option<SummaryLogger<T::Summary>>,
    ) -> PerOperatorState<T>
    {
        let local = scope.local();
        let inputs = scope.inputs();
        let outputs = scope.outputs();
        let notify = scope.notify_me().to_vec();

        let (internal_summary, shared_progress, operator) = scope.initialize();

        if let Some(l) = summary_logging {
            l.log(crate::ports::timely::shims::logging::OperatesSummaryEvent {
                id: identifier,
                summary: internal_summary.clone(),
            })
        }

        assert_eq!(
            internal_summary.len(),
            inputs,
            "operator summary has {} inputs when {} were expected",
            internal_summary.len(),
            inputs,
        );
        assert!(
            internal_summary.iter().all(|os| os.iter_ports().all(|(o,_)| o < outputs)),
            "operator summary references invalid output port",
        );

        PerOperatorState {
            name:               operator.name().to_owned(),
            operator:           Some(operator),
            index,
            id:                 identifier,
            local,
            notify,
            inputs,
            outputs,
            edges:              vec![vec![]; outputs],

            logging: ChildLogger::new(logging),

            shared_progress: SharedProgressCell::from_rc(shared_progress),
            internal_summary,
        }
    }
}

// Explicitly shut down the operator to get logged information.
#[verifier::external]
impl<T: Timestamp> Drop for PerOperatorState<T> {
    fn drop(&mut self) {
        self.shut_down();
    }
}
