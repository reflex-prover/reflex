//! [QD5a] The host's driver of the consensus state machine (docs/ghost-log/qdrant/host.md §2). Qdrant's
//! `ConsensusManager` as far as the driver reads it (`lib/storage/src/content_manager/consensus_manager.rs`), the
//! `CollectionContainer` methods it calls (`content_manager/mod.rs`), the driver (`state_machine.rs`), and the storage
//! contract C1 (`action_applier.rs`, `read_cluster_state`). Port changes are marked `[port, QT-Hn]` (port-audit.md,
//! QD5a). The theorem, `applied_one`, is the driver's postcondition.
#![allow(unused_imports)]
use vstd::prelude::*;
use std::collections::HashMap;

use crate::ports::qdrant::deps::*;
use crate::ports::qdrant::ops::*;
use crate::ports::qdrant::couple::*;
use crate::ports::qdrant::csm::{Action, ClusterState, NodeContext, Plan};
use crate::protocol::Qdrant::model as qm;
use crate::protocol::Qdrant::types as m;
use crate::protocol::Qdrant::safety as qs;
use crate::protocol::Qdrant::actions as qa;
use crate::ports::qdrant::replay as rp;
use crate::ports::qdrant::wide; // [QD17-5]

pub mod action_applier;
pub mod entry; // [QD5b] `apply_normal_entry`; [QD5c] `apply_entries`
pub mod entry_queue; // [QD5c] the range of committed entries still to apply
pub mod handles; // [A21, QD11] the node's log behind an interface
pub mod agreement; // [QD9] the node's agreement log: a peer of the apply layer's distributed spec
pub mod dist_bridge; // [QD9-5] the run-model bridge and the end-to-end theorem (agreement) against the apply layer's spec
pub mod events; // [QD5d] the node's event log, grouping (paper §4)
pub mod p3; // [QD5c-3] P3 over a run of committed entries
pub mod retry; // [QD5a-2] the retry, verified
pub mod state_machine;
pub mod validation;

pub use self::state_machine::{CachedStateMachine, read_cluster_state};
pub use self::entry_queue::{EntryApplyProgressQueue, EntryId};
use crate::ports::raftrs::eraftpb::{Entry as RaftEntry, EntryType};

verus! {

/// `consensus::persistent::Persistent`: Raft's state on disk, the peers' addresses and metadata, the cluster metadata.
/// [port, QT-H3] Opaque except the apply queue (QD5c): the driver reads the rest only through `read_cluster_state` and
/// the debug-build check.
pub struct Persistent {
    pub apply_progress_queue: EntryApplyProgressQueue,
    pub rest: PersistentRest,
}

/// [port, QT-H3] The persistent state's other fields, opaque.
pub struct PersistentRest {
    _opaque: u64,
}

impl Persistent {
    pub fn current_unapplied_entry(&self) -> (r: Option<EntryId>)
        ensures r == self.apply_progress_queue.spec_current(),
    {
        self.apply_progress_queue.current()
    }

    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub fn entry_applied(&mut self) -> (r: Result<(), StorageError>)
        requires
            old(self).apply_progress_queue.0 is Some ==> old(self).apply_progress_queue.0.unwrap().0 < u64::MAX,
        ensures
            final(self).rest == old(self).rest,
            final(self).apply_progress_queue.0 == match old(self).apply_progress_queue.0 {
                Some((current_index, last_index)) => Some(((current_index + 1) as u64, last_index)),
                None => None,
            },
    {
        self.apply_progress_queue.applied();
        self.save()
    }

    /// [port, QT-H3] trusted: the write of the state file (C3, category 1a)
    #[verifier::external_body]
    pub fn save(&self) -> Result<(), StorageError> {
        unimplemented!("the state file stays with the host (C3)")
    }

    /// [port, QT-H3] trusted: the write of the state file if it changed in memory (C3)
    #[verifier::external_body]
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub fn save_if_dirty(&mut self) -> (r: Result<(), StorageError>)
        ensures *final(self) == *old(self),
    {
        unimplemented!("the state file stays with the host (C3)")
    }
}

/// `consensus::consensus_wal::ConsensusOpWal`: the raft log on disk. [port, QT-H3] Opaque; read through the trusted
/// `entry` (C3).
pub struct ConsensusOpWal {
    _opaque: u64,
}

/// [QD5c] The entry the WAL holds at a raft index (`None`: none there, or compacted).
pub uninterp spec fn spec_wal_entry(w: ConsensusOpWal, raft_index: u64) -> Option<RaftEntry>;

impl ConsensusOpWal {
    /// [port, QT-H3] trusted (C3); [port, QT-H10] `raft::Result` and the caller's `.context(..)` as a service error
    #[verifier::external_body]
    pub fn entry(&self, raft_index: u64) -> (r: StorageResult<RaftEntry>)
        ensures
            r is Ok ==> spec_wal_entry(*self, raft_index) == Some(r.unwrap()),
            r is Err ==> r->Err_0 is ServiceError,
    {
        unimplemented!("the WAL stays with the host (C3)")
    }
}

/// The table of contents as the driver calls it (`content_manager/mod.rs`). [port, QT-H2] the methods the driver
/// calls; the implementation (the ToC) stays with the host.
pub trait CollectionContainer {
    /// [QD5a] This node's context: it is built from the node's storage configuration and does not change.
    spec fn spec_node_context(&self) -> NodeContext;

    fn node_context(&self) -> (r: NodeContext)
        ensures r == self.spec_node_context();

    /// [QD5d] The collections the ToC holds (C1: part of the applied state).
    spec fn spec_collections(&self) -> HashMap<CollectionId, State>;

    fn collection_state(&self, collection: &str) -> (r: Option<State>)
        ensures // [QD5d] C1: the collection's applied state, if it exists
            r is Some <==> self.spec_collections()@.contains_key(crate::ports::qdrant::support_specs::str_key(collection@)),
            r is Some ==> r.unwrap() == self.spec_collections()@[crate::ports::qdrant::support_specs::str_key(collection@)];

    /// [port, QT-H4] the dirty names as a `Vec` (a `BTreeSet`: the driver only iterates it, in order). [QD5d] D1
    /// lifted: a partial snapshot recovery marks its collection dirty, so any names may come back.
    fn take_dirty_collections(&self) -> (r: Vec<CollectionId>);
}

pub struct ConsensusManager<C: CollectionContainer> {
    pub(crate) persistent: Persistent, // [port, QT-H1] `RwLock<Persistent>`
    pub(crate) toc: C, // [port, QT-H1] `Arc<C>`; [port, QT-H5] public
    pub(crate) state_machine: CachedStateMachine, // [port, QT-H1] `Mutex<CachedStateMachine>`; [port, QT-H5] public
    pub(crate) wal: ConsensusOpWal, // [QD5c] [port, QT-H1] `Mutex<ConsensusOpWal>`; [port, QT-H5] public
    /// [QD5b, port-owned] IOMatch's output record: the results the driver handed the notifier, with their operations
    /// (`notify_operation`). It is the side P4 compares with what storage did, so it is not computed from storage.
    pub(crate) responses: Tracked<crate::protocol::ghost_log_io::IoRec<(ConsensusOperations, StorageResult<bool>)>>, // [A24] an I/O record: extended by `notify_operation` only (`scripts/io_boundary_lint.py`)
    /// [QD14, port-owned] IOMatch's input record: the committed entries handed to the operation applier, each with the
    /// apply layer's message the peer read it as (`agreement::QIo`, host.md §8).
    pub(crate) recvd: Tracked<crate::protocol::ghost_log_io::IoRec<self::agreement::QIo>>, // [A24] an I/O record: extended by `apply_normal_entry` only
    /// [QD5d, QD11, port-owned] THE NODE'S LOG (paper §4): the consensus thread's writes, the environment's writes,
    /// and the applications' closes, in the order they happened; the compared part where it starts and the peer's
    /// index (constants). It is the node's one log. Its readings: the model-level history (`events::hist`, P2's
    /// StateMatch and LogRefines, `node_inv`), a ticket history of the common library (`events_inv`, LogLegal with
    /// the recoveries interleaved), and the peer's agreement log (`agreement::ard`, P3, `agree_inv`).
    pub(crate) events: Tracked<self::handles::EventLogH>, // [A21] changed only by an extension of its events
    // [port, QT-H2] the fields the driver does not read (the WAL, the soft state, the apply notifiers, the proposal
    // sender, the thread status, the diagnostics) are left out
}

// [QD15] The manager's fields are the crate's, not the host's: a host in another crate reaches the manager through its
// entry points only. Their contracts read the fields through these accessors (open inside the crate).
impl<C: CollectionContainer> ConsensusManager<C> {
    pub open(crate) spec fn persistent_s(&self) -> Persistent { self.persistent }
    pub open(crate) spec fn toc_s(&self) -> C { self.toc }
    pub open(crate) spec fn state_machine_s(&self) -> CachedStateMachine { self.state_machine }
    pub open(crate) spec fn wal_s(&self) -> ConsensusOpWal { self.wal }
    pub open(crate) spec fn responses_s(&self) -> Tracked<crate::protocol::ghost_log_io::IoRec<(ConsensusOperations, StorageResult<bool>)>> { self.responses }
    pub open(crate) spec fn recvd_s(&self) -> Tracked<crate::protocol::ghost_log_io::IoRec<self::agreement::QIo>> { self.recvd }
    pub open(crate) spec fn events_s(&self) -> Tracked<self::handles::EventLogH> { self.events }
}

// ---------------------------------------------------------------------------------------------
// [QD5a] Storage, and what the driver keeps of it
// ---------------------------------------------------------------------------------------------

/// The applied state in storage: what `read_cluster_state` returns from the ToC and the persistent state (C1). [QD5c]
/// It reads the persistent state's fields other than the apply queue. [QD5d] Its collections are the ToC's.
pub open spec fn applied<C: CollectionContainer>(toc: C, persistent: PersistentRest) -> ClusterState {
    ClusterState { collections: toc.spec_collections(), ..applied_rest(toc, persistent) }
}

/// [QD5d] The applied state's other parts (aliases, peers, metadata, quota).
pub uninterp spec fn applied_rest<C>(toc: C, persistent: PersistentRest) -> ClusterState;

/// The cache agrees with storage on the compared part (`couple.rs`, `hview`), and both are inside the first slice.
pub open spec fn coupled(cache: ClusterState, storage: ClusterState) -> bool {
    gate_w(cache) && gate_w(storage) && hview(cache) == hview(storage)
}

/// Storage `t` is where the first `k` of actions `acts` lead from storage `s` (C1 applies an action whole or not at
/// all).
pub open spec fn on_trajectory(s: ClusterState, acts: Seq<Action>, k: int, t: ClusterState) -> bool {
    0 <= k <= acts.len() && gate_w(t) && hview(t) == hsteps(hview(s), acts.take(k))
}

/// The execution of a plan that refines the model's operation `op` on storage `s` stopped at `t`.
pub open spec fn crashed(s: ClusterState, op: qm::Op, t: ClusterState) -> bool {
    exists|acts: Seq<Action>, k: int| refines_w(s, op, acts) && #[trigger] on_trajectory(s, acts, k, t)
}

/// The plans' actions are all in the first slice.
pub open(crate) spec fn plans_in_slice(plans: Seq<Plan>) -> bool {
    forall|i: int| 0 <= i < plans.len() ==> in_slice_w(#[trigger] plans[i].actions@)
}

/// The plans' actions, plan after plan, on the compared part.
pub open(crate) spec fn hsteps_plans(h: HView, plans: Seq<Plan>) -> HView
    decreases plans.len(),
{
    if plans.len() == 0 { h } else { hsteps(hsteps_plans(h, plans.drop_last()), plans.last().actions@) }
}

impl<C: CollectionContainer> ConsensusManager<C> {
    pub open(crate) spec fn storage(self) -> ClusterState {
        applied(self.toc, self.persistent.rest)
    }

    pub open(crate) spec fn cache(self) -> ClusterState {
        self.state_machine.machine.spec_state()
    }

    /// The driver's invariant: storage is inside the first slice, and a cache not marked for reloading is coupled with
    /// it and carries this node's context. [StateMatch] The code's own invariant (`code_inv` in the format): it reads
    /// no replay field.
    pub open(crate) spec fn host_inv(self) -> bool {
        &&& gate_w(self.storage())
        &&& !self.state_machine.needs_reload ==> coupled(self.cache(), self.storage())
            && self.state_machine.machine.spec_context() == self.toc.spec_node_context()
    }
}

/// [QD5a-1] The theorem, for one committed operation `o` of the first slice. From a state where the driver's invariant
/// holds, storage satisfies P2's invariant, and the operation's premises hold:
/// - the invariant holds again;
/// - on success, storage took the model's step;
/// - on failure, either the plan was rejected and storage is unchanged, or an action failed: the cache is marked for
///   reloading and storage stopped on the trajectory of a plan that refines the step (P1 takes it from there).
pub open(crate) spec fn applied_one<C: CollectionContainer>(
    m0: ConsensusManager<C>,
    m1: ConsensusManager<C>,
    o: ConsensusOperations,
    r: StorageResult<bool>,
) -> bool {
    let s0 = m0.storage();
    let s1 = m1.storage();
    let op = op_view_w(s0, o);
    m0.host_inv() && qs::inv(view(s0)) && op is Some && premises_w(s0, op.unwrap()) ==> {
        &&& m1.host_inv()
        &&& r is Ok ==> qm::step(view(s0), op.unwrap()) is Some && view(s1) == qm::step(view(s0), op.unwrap()).unwrap()
        &&& r is Err ==> s1 == s0 || m1.state_machine.needs_reload && crashed(s0, op.unwrap(), s1)
    }
}

/// [QD5a-2] One attempt at an operation P1 covers (`replay.rs`, `p1_scope`), from any state where the driver's
/// invariant holds, a retry after a crash included:
/// - the invariant holds again;
/// - on success, the plan was accepted and storage took the plan's state-changing actions;
/// - on failure, either the plan was rejected, storage is unchanged and the cache is not marked; or an action failed,
///   the cache is marked for reloading, and storage stopped on the trajectory of the plan's state-changing actions.
/// A success and a crash keep the aliases and the peers (`p1_kept`).
pub open(crate) spec fn retried_one<C: CollectionContainer>(
    m0: ConsensusManager<C>,
    m1: ConsensusManager<C>,
    o: ConsensusOperations,
    r: StorageResult<bool>,
) -> bool {
    let s0 = m0.storage();
    let s1 = m1.storage();
    let ctx = m0.toc.spec_node_context();
    let acts = rp::p1_acts(s0, o);
    m0.host_inv() && rp::p1_scope(s0, ctx, o) ==> {
        &&& m1.host_inv()
        &&& r is Ok ==> rp::p1_accepts(s0, ctx, o) && view(s1) == qa::apply_all(view(s0), acts) && rp::p1_kept(s0, s1, o)
        &&& r is Err ==> (s1 == s0 && !rp::p1_accepts(s0, ctx, o) && !m1.state_machine.needs_reload)
            || (m1.state_machine.needs_reload && rp::p1_accepts(s0, ctx, o)
                && rp::traj_point(view(s0), acts, view(s1)) && rp::p1_kept(s0, s1, o))
    }
}

/// [QD17-5] One attempt at an operation of the wide scope (`wide.rs`, `w_scope`: a resharding operation, an operation
/// on a move, a replica-state change, one replica removal, with moves registered, under the operation's premise),
/// from any state where the driver's invariant holds, a retry after a crash included:
/// - the invariant holds again;
/// - on success, the plan was accepted and storage's collection is where the plan leads;
/// - on failure, either the plan was rejected, storage is unchanged and the cache is not marked; or an action failed,
///   the cache is marked for reloading, and storage stopped at a crash point of the plan (`w_at`: a state from which
///   the replay is fine).
/// A success and a crash keep the aliases and the peers.
pub open(crate) spec fn retried_w<C: CollectionContainer>(
    m0: ConsensusManager<C>,
    m1: ConsensusManager<C>,
    o: ConsensusOperations,
    r: StorageResult<bool>,
) -> bool {
    let s0 = m0.storage();
    let s1 = m1.storage();
    let ctx = m0.toc.spec_node_context();
    m0.host_inv() && wide::w_scope(s0, ctx, o) ==> {
        &&& m1.host_inv()
        &&& r is Ok ==> wide::w_ok(s0, ctx, o) && view(s1) == wide::w_end(s0, ctx, o) && wide::w_kept(s0, s1)
        &&& r is Err ==> (s1 == s0 && !wide::w_ok(s0, ctx, o) && !m1.state_machine.needs_reload)
            || (m1.state_machine.needs_reload && wide::w_ok(s0, ctx, o)
                && wide::w_at(s0, ctx, o, view(s1)) && wide::w_kept(s0, s1))
    }
}

/// [QD18] P2 at the first attempt of an operation P1 covers that the model reads as a step whose premises hold: where
/// one successful attempt leads (the plan's state-changing actions, `rp::p1_acts`) satisfies P2's invariant, because
/// the plan refines the model's step. It is what a replay after a failed attempt ends at (P1), so P2 holds there too.
pub open(crate) spec fn p2_one<C: CollectionContainer>(m0: ConsensusManager<C>, o: ConsensusOperations) -> bool {
    let s0 = m0.storage();
    let ctx = m0.toc.spec_node_context();
    let op = op_view_w(s0, o);
    m0.host_inv() && qs::inv(view(s0)) && op is Some && premises_w(s0, op.unwrap()) && rp::p1_scope(s0, ctx, o)
        && rp::p1_accepts(s0, ctx, o) ==> qs::inv(qa::apply_all(view(s0), rp::p1_acts(s0, o)))
}

/// [QD5a-3] One attempt at an operation the model does not see (`couple.rs`, `local_op`: the peers' and the cluster's
/// metadata, the quota, aliases, payload indexes, named vectors, `Nop`), from any state where the driver's invariant
/// holds: whatever the outcome, the invariant holds again and storage's view is unchanged. With `applied_one` and
/// `retried_one`, a run of such operations and the first slice's keeps the cache coupled with storage.
pub open spec fn stuttered_one<C: CollectionContainer>(
    m0: ConsensusManager<C>,
    m1: ConsensusManager<C>,
    o: ConsensusOperations,
    r: StorageResult<bool>,
) -> bool {
    m0.host_inv() && local_op(o) ==> m1.host_inv() && view(m1.storage()) == view(m0.storage())
}

/// [QD5b] The operation a committed entry carries (`serde_cbor::from_slice` of its data; `None`: it does not decode).
pub uninterp spec fn spec_entry_op(data: Seq<u8>) -> Option<ConsensusOperations>;

/// [QD5b] P4, the responses (IOMatch, output), for one committed normal entry. An entry that does not decode, or that
/// carries a peer change, stops consensus with a service error, and no client is answered. Any other entry's operation
/// is applied and its result is handed to the operation's waiting clients (`responses`), and:
/// - a success means storage took the operation (`applied_one`, `retried_one`, `stuttered_one`), with the plan's
///   result;
/// - an error that is not a service error means the plan rejected the operation, and storage is unchanged;
/// - a service error makes no claim: the entry is applied again after a restart (L6, as Qdrant's own test
///   `state_machine_service_error_notifies_and_reloads_for_replay` expects).
pub open(crate) spec fn responded_one<C: CollectionContainer>(
    m0: ConsensusManager<C>,
    m1: ConsensusManager<C>,
    data: Seq<u8>,
    r: StorageResult<bool>,
) -> bool {
    match spec_entry_op(data) {
        None => r is Err && r->Err_0 is ServiceError && m1.responses == m0.responses && m1.events == m0.events
            && m1.storage() == m0.storage(),
        Some(o) => if o is AddPeer || o is RemovePeer {
            r is Err && r->Err_0 is ServiceError && m1.responses == m0.responses && m1.events == m0.events
                && m1.storage() == m0.storage()
        } else {
            &&& m1.responses@@ == m0.responses@@.push((o, r))
            // [QD5c, QD11] the history gains the operation's segment, with the result its clients were told
            &&& self::events::hist(m1.events@@.ev) == self::events::hist(m0.events@@.ev).push(Seg { op: o, label: reading(m0, o, r), r })
            &&& r is Err && !(r->Err_0 is ServiceError) ==> m1.storage() == m0.storage()
            &&& applied_one(m0, m1, o, r) && retried_one(m0, m1, o, r) && stuttered_one(m0, m1, o, r)
        },
    }
}

// ---------------------------------------------------------------------------------------------
// [QD5c] The node's history: StateMatch, LogRefines, IOMatch
// ---------------------------------------------------------------------------------------------

/// The model's reading of one applied committed operation: a step of the model (the first slice, under its premises),
/// a stutter (a rejection by the plan, or an operation the model does not see), or unknown (anything else: from there
/// on the history claims nothing about storage).
pub enum Label {
    Step(qm::Op),
    Stutter,
    Unknown,
}

/// One segment: an application of a committed operation, with its reading and the result its waiting clients were
/// told ([QD11]: the answer the log certifies).
pub struct Seg {
    pub op: ConsensusOperations,
    pub label: Label,
    pub r: StorageResult<bool>,
}

/// The answers the history's applications gave, in order.
pub open spec fn resps(h: Seq<Seg>) -> Seq<(ConsensusOperations, StorageResult<bool>)> {
    h.map_values(|s: Seg| (s.op, s.r))
}

/// [QD14] The answers to the operations a history gained after `h0`: what a run of applications handed out.
pub open spec fn answers_since(h0: Seq<Seg>, h1: Seq<Seg>) -> Seq<(ConsensusOperations, StorageResult<bool>)> {
    resps(h1.skip(h0.len() as int))
}

/// [§8.6] How an answer of the send record is read against the history: as itself (the operation and its result).
pub open spec fn resp_id() -> spec_fn((ConsensusOperations, StorageResult<bool>)) -> (ConsensusOperations, StorageResult<bool>) {
    |x: (ConsensusOperations, StorageResult<bool>)| x
}

/// [§8.6] A send record that gained `out` gained it as read: the library's `sent_equal`.
pub proof fn lemma_sent_equal_gains(s0: Seq<(ConsensusOperations, StorageResult<bool>)>, s1: Seq<(ConsensusOperations, StorageResult<bool>)>,
    out: Seq<(ConsensusOperations, StorageResult<bool>)>)
    requires crate::protocol::ghost_log_io::sent_gains(s0, s1, out),
    ensures crate::protocol::ghost_log_io::sent_equal(s0, s1, resp_id(), out),
{
    crate::protocol::ghost_log_io::lemma_gain_of(s0, s1, out);
    assert(crate::protocol::ghost_log_io::gain(s0, s1).map_values(resp_id()) =~= out);
}

/// [§8.6] An application that answered nothing and recorded nothing (an entry with no operation, a peer change): the
/// send half against the history holds, both gains empty.
pub proof fn lemma_quiet_answer<C: CollectionContainer>(m0: ConsensusManager<C>, m1: ConsensusManager<C>)
    requires m1.responses_s()@@ == m0.responses_s()@@, m1.history() == m0.history(),
    ensures crate::protocol::ghost_log_io::sent_equal(m0.responses_s()@@, m1.responses_s()@@, resp_id(), answers_since(m0.history(), m1.history())),
{
    let (h0, h1) = (m0.history(), m1.history());
    assert(h1.skip(h0.len() as int) =~= Seq::<Seg>::empty());
    assert(answers_since(h0, h1) =~= Seq::empty());
    assert(m1.responses@@ =~= m0.responses@@ + Seq::empty());
    lemma_sent_equal_gains(m0.responses@@, m1.responses@@, Seq::empty());
}

/// [§8.6] One application's send half against the history: the answer handed to the notifier is the answer of the
/// segment the history gained.
pub proof fn lemma_one_answer<C: CollectionContainer>(m0: ConsensusManager<C>, m1: ConsensusManager<C>, s: Seg)
    requires m1.responses_s()@@ == m0.responses_s()@@.push((s.op, s.r)), m1.history() == m0.history().push(s),
    ensures crate::protocol::ghost_log_io::sent_equal(m0.responses_s()@@, m1.responses_s()@@, resp_id(), answers_since(m0.history(), m1.history())),
{
    let (h0, h1) = (m0.history(), m1.history());
    assert(h1.skip(h0.len() as int) =~= seq![s]);
    assert(answers_since(h0, h1) =~= seq![(s.op, s.r)]);
    assert(m1.responses@@ =~= m0.responses@@ + seq![(s.op, s.r)]);
    lemma_sent_equal_gains(m0.responses@@, m1.responses@@, seq![(s.op, s.r)]);
}

/// [QD14] One more application's answer.
pub proof fn lemma_answers_push(h0: Seq<Seg>, h: Seq<Seg>, s: Seg)
    requires h0.is_prefix_of(h),
    ensures answers_since(h0, h.push(s)) == answers_since(h0, h).push((s.op, s.r)),
{
    assert(h.push(s).skip(h0.len() as int) =~= h.skip(h0.len() as int).push(s));
    assert(resps(h.push(s).skip(h0.len() as int)) =~= resps(h.skip(h0.len() as int)).push((s.op, s.r)));
}

/// [QD14] A record that kept its start gained what follows it.
pub broadcast proof fn lemma_prefix_gains<M>(a: Seq<M>, b: Seq<M>)
    requires a.is_prefix_of(b),
    ensures #[trigger] crate::protocol::ghost_log_io::recvd_gains(a, b, b.skip(a.len() as int)),
{
    assert(a + b.skip(a.len() as int) =~= b);
}

/// [QD14] No application, no answer.
pub proof fn lemma_answers_none(h: Seq<Seg>)
    ensures answers_since(h, h) == Seq::<(ConsensusOperations, StorageResult<bool>)>::empty(),
{
    assert(resps(h.skip(h.len() as int)) =~= Seq::<(ConsensusOperations, StorageResult<bool>)>::empty());
}

/// The model's run of a history from `v`.
pub open spec fn run(v: m::CState, h: Seq<Seg>) -> m::CState
    decreases h.len(),
{
    if h.len() == 0 {
        v
    } else {
        let w = run(v, h.drop_last());
        match h.last().label {
            Label::Step(op) => qm::step(w, op).unwrap(),
            _ => w,
        }
    }
}

/// Every segment has a reading.
pub open spec fn known(h: Seq<Seg>) -> bool {
    forall|i: int| 0 <= i < h.len() ==> !(#[trigger] h[i].label is Unknown)
}

/// LogRefines: every step the history reads, after a known prefix, is a step the model takes there.
pub open(crate) spec fn log_refines(v: m::CState, h: Seq<Seg>) -> bool {
    forall|i: int| 0 <= i < h.len() && known(h.take(i)) && (#[trigger] h[i]).label is Step
        ==> qm::step(run(v, h.take(i)), h[i].label->Step_0) is Some
}

/// What a segment's reading says of the response its operation got: a step was a success; a stutter, a success (an
/// operation the model does not see) or the plan's rejection; unknown, anything.
pub open(crate) spec fn reads(label: Label, r: StorageResult<bool>) -> bool {
    match label {
        Label::Step(_) => r is Ok,
        Label::Stutter => r is Ok || !(r->Err_0 is ServiceError),
        Label::Unknown => true,
    }
}

impl<C: CollectionContainer> ConsensusManager<C> {
    /// [QD11] The model-level history: the closes of the node's log, from the model's view of its start.
    pub open(crate) spec fn history(self) -> Seq<Seg> {
        self::events::hist(self.events@@.ev)
    }

    pub open(crate) spec fn view0(self) -> m::CState {
        self.events@@.h0.0
    }

    /// IOMatch, the output half, between the log and the host's record: the answers the notifier was handed are
    /// the answers the log's closes name, in order.
    pub open(crate) spec fn io_inv(self) -> bool {
        self.responses@@ == resps(self.history())
    }

    /// The node's invariant: the framework's three properties over the history.
    /// - StateMatch: while every segment has a reading, the driver's invariant holds and storage's view is the model's
    ///   run of the history;
    /// - LogRefines: `log_refines`;
    /// - IOMatch: the responses are the history's answers (`io_inv`), and every answer is one its segment's reading
    ///   admits.
    pub open spec fn node_inv(self) -> bool {
        &&& known(self.history()) ==> self.host_inv() && view(self.storage()) == run(self.view0(), self.history())
            && replay_fields_inv(self.storage(), run(self.view0(), self.history())) // [StateMatch] the ties (none)
        &&& log_refines(self.view0(), self.history())
        &&& self.io_inv()
        &&& forall|i: int| 0 <= i < self.history().len() ==> reads((#[trigger] self.history()[i]).label, self.history()[i].r)
    }
}

/// The reading of one application of `o` from manager `m0` that returned `r`, as `apply_normal_entry` records it.
pub open(crate) spec fn reading<C: CollectionContainer>(m0: ConsensusManager<C>, o: ConsensusOperations, r: StorageResult<bool>) -> Label {
    let s0 = m0.storage();
    let op = op_view_w(s0, o);
    if m0.host_inv() && qs::inv(view(s0)) && op is Some && premises_w(s0, op.unwrap()) && r is Ok {
        Label::Step(op.unwrap())
    } else if m0.host_inv() && local_op(o) && r is Ok {
        Label::Stutter
    } else if r is Err && !(r->Err_0 is ServiceError) {
        Label::Stutter
    } else {
        Label::Unknown
    }
}

/// [QD5c-3] One completed application (a success, or a rejection by the plan) of an operation P3 covers, from a state
/// where the driver's invariant holds: the invariant holds again, and storage's compared part is `p3_next` of the
/// state before.
pub open(crate) spec fn p3_one<C: CollectionContainer>(
    m0: ConsensusManager<C>,
    m1: ConsensusManager<C>,
    o: ConsensusOperations,
    r: StorageResult<bool>,
) -> bool {
    let s0 = m0.storage();
    let ctx = m0.toc.spec_node_context();
    m0.host_inv() && crate::ports::qdrant::agree::p3_scope(s0, ctx, o) && (r is Ok || !(r->Err_0 is ServiceError))
        ==> m1.host_inv() && hview(m1.storage()) == crate::ports::qdrant::agree::p3_next(s0, ctx, o)
}

/// [QD5d] C4, the environment: the partial snapshot recoveries that ran (on API threads) while the consensus thread
/// was in an executor call, observed at that call's lock boundary. Each changes nothing the compared part keeps
/// (host.md §4: the shard's data, the payload index schema, the local disabled mark), which C1's contract already
/// allows.
pub uninterp spec fn env_ops<C: CollectionContainer>(m0: ConsensusManager<C>, m1: ConsensusManager<C>) -> Seq<self::events::EnvOp>;

impl<C: CollectionContainer> ConsensusManager<C> {
    /// [QD5d] The node's invariant over its event log, at entry boundaries, while the log reads as the model
    /// (`ev_ok`): the driver's invariant; StateMatch (storage's compared part is the replay of the log); no open
    /// operation; and LogLegal ([QD10] the log reads as a legal ticket history of the common library: every closed
    /// operation certified at its ticket's place, the recoveries' stutters around it).
    pub open(crate) spec fn events_inv(self) -> bool {
        let e = self.events@@;
        self::events::ev_ok(e.ev) ==> {
            &&& self.host_inv()
            &&& hview(self.storage()) == self::events::ereplay(e.h0, e.ev)
            &&& replay_fields_inv(self.storage(), self::events::ereplay(e.h0, e.ev).0) // [StateMatch] the ties (none)
            &&& self::events::ev_idle(e.h0, e.ev)
            &&& self::events::ev_tick_ok(e.h0, e.ev)
        }
    }
}

} // verus!
