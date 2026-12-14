//! [QD5b, QD5c] lib/storage/src/content_manager/consensus_manager.rs at the pin: `apply_entries` and
//! `apply_entries_impl` (the committed entries applied in index order) and `apply_normal_entry` (one committed normal
//! entry applied and its waiting clients answered). Port changes are marked `[port, QT-Hn]` (port-audit.md, QD5b and
//! QD5c). `apply_conf_change_entry` is not in QD5 (R1: a fixed peer set) and stays trusted.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::*;
use super::p3::*;
use super::events;
use super::events::Event;
use crate::ports::qdrant::deps::*;
use crate::ports::qdrant::support_specs::clone_result;
use crate::ports::qdrant::ops::ConsensusOperations;
use crate::ports::raftrs::eraftpb::{Entry as RaftEntry, EntryType};
use crate::ports::raftrs::raw_node::RawNode;
use crate::ports::raftrs::storage::Storage;
use crate::ports::qdrant::log;
use crate::protocol::Qdrant::model as qm;
use super::agreement::*; // [QD9]
use crate::protocol::Qdrant::dist::AMsg;

verus! {

broadcast use super::lemma_prefix_gains; // [QD14]

/// [port, QT-H8] `ConsensusOperations::try_from(&RaftEntry)` (`serde_cbor::from_slice` of the entry's data) and the
/// `?` conversion of its error (`From<serde_cbor::Error> for StorageError`, a service error). Trusted: serde_cbor.
#[verifier::external_body]
pub fn operation_of_entry(entry: &RaftEntry) -> (r: StorageResult<ConsensusOperations>)
    ensures
        r is Ok ==> spec_entry_op(entry.data@) == Some(r.unwrap()),
        r is Err ==> spec_entry_op(entry.data@) is None && r->Err_0 is ServiceError,
{
    unimplemented!("serde_cbor stays with the host")
}

/// [QD5c] The operation a committed entry contributes to the history: a non-empty normal entry whose data decode to an
/// operation that is not a peer change (`apply_normal_entry` appends its segment); nothing otherwise.
pub open spec fn op_at(w: ConsensusOpWal, i: u64) -> Seq<ConsensusOperations> {
    match spec_wal_entry(w, i) {
        Some(e) => if e.data@.len() > 0 && e.entry_type == EntryType::EntryNormal {
            match spec_entry_op(e.data@) {
                Some(o) => if o is AddPeer || o is RemovePeer { Seq::empty() } else { seq![o] },
                None => Seq::empty(),
            }
        } else {
            Seq::empty()
        },
        None => Seq::empty(),
    }
}

/// The operations the entries at raft indices `lo` up to `hi` (excluded) contribute, in index order.
pub open spec fn entry_ops(w: ConsensusOpWal, lo: int, hi: int) -> Seq<ConsensusOperations>
    decreases hi - lo,
{
    if hi <= lo || hi - 1 > u64::MAX { Seq::empty() } else { entry_ops(w, lo, hi - 1) + op_at(w, (hi - 1) as u64) }
}

/// [QD14] The entry at a WAL index that `apply_entries` hands to the operation applier: a non-empty normal entry.
pub open spec fn handed_at(w: ConsensusOpWal, i: u64) -> Seq<RaftEntry> {
    match spec_wal_entry(w, i) {
        Some(e) => if e.data@.len() > 0 && e.entry_type == EntryType::EntryNormal { seq![e] } else { Seq::empty() },
        None => Seq::empty(),
    }
}

/// [QD14] The entries of the WAL's range `[lo, hi)` handed to the operation applier, in index order.
pub open spec fn wal_handed(w: ConsensusOpWal, lo: int, hi: int) -> Seq<RaftEntry>
    decreases hi - lo,
{
    if hi <= lo || hi - 1 > u64::MAX { Seq::empty() } else { wal_handed(w, lo, hi - 1) + handed_at(w, (hi - 1) as u64) }
}

/// The history's operations.
pub open spec fn ops(h: Seq<Seg>) -> Seq<ConsensusOperations> {
    h.map_values(|s: Seg| s.op)
}

/// Scope (R1, 3a): no configuration-change entry in the queued range (the peer set is fixed).
pub open spec fn no_conf_changes(w: ConsensusOpWal, q: EntryApplyProgressQueue) -> bool {
    match q.0 {
        Some((first, last)) => forall|i: u64| first <= i <= last && #[trigger] spec_wal_entry(w, i) is Some
            ==> spec_wal_entry(w, i).unwrap().entry_type != EntryType::EntryConfChangeV2,
        None => true,
    }
}

/// [QD18] What a call of `apply_entries` asks of the manager (D8: raft indices below `u64::MAX`) and the scope of
/// its statements (R1: no configuration change in the queued range).
pub open(crate) spec fn entries_pre<C: CollectionContainer>(a: ConsensusManager<C>) -> bool {
    &&& a.persistent.apply_progress_queue.0 is Some ==> a.persistent.apply_progress_queue.0.unwrap().1 < u64::MAX
    &&& no_conf_changes(a.wal, a.persistent.apply_progress_queue)
}

/// [QD18] THE DRIVER'S STEP CONTRACT, as the run theorem reads it (`dist_bridge.rs`, `p_step`): what a call of
/// `apply_entries` from `a`, in scope, guarantees of the manager `b` it returns, whatever it returns. The node's
/// context and the log's constants stay; the log grows; the coupling of the agreement log (StateMatch, with the
/// replays, and P2: `agree_inv`) and IOMatch's two halves over the lifetime (`io_inv`, `rx_inv`) hold again.
pub open(crate) spec fn applied_entries<C: CollectionContainer>(a: ConsensusManager<C>, b: ConsensusManager<C>) -> bool {
    &&& b.toc.spec_node_context() == a.toc.spec_node_context()
    &&& b.events@@.h0 == a.events@@.h0 && b.events@@.me == a.events@@.me
    &&& a.events@@.ev.is_prefix_of(b.events@@.ev)
    &&& a.agree_inv() ==> b.agree_inv()
    &&& a.io_inv() ==> b.io_inv()
    &&& a.rx_inv() ==> b.rx_inv()
}

/// [QD18] A send record that gained the history's new answers still holds the history's answers.
pub proof fn lemma_io_kept(s0: Seq<(ConsensusOperations, StorageResult<bool>)>, s1: Seq<(ConsensusOperations, StorageResult<bool>)>,
    h0: Seq<Seg>, h1: Seq<Seg>)
    requires crate::protocol::ghost_log_io::sent_gains(s0, s1, answers_since(h0, h1)), h0.is_prefix_of(h1), s0 == resps(h0),
    ensures s1 == resps(h1),
{
    assert(resps(h0) + resps(h1.skip(h0.len() as int)) =~= resps(h1));
}

/// [port, QT17] `anyhow!("Unexpected entry type: {ty:?}")`, as a service error (QT-H10)
#[verifier::external_body]
fn err_unexpected_entry_type(ty: EntryType) -> (r: StorageError)
    ensures r is ServiceError,
{
    StorageError::service_error(format!("Unexpected entry type: {ty:?}"))
}

impl<C: CollectionContainer> ConsensusManager<C> {
    /// Process the consensus operation, which are already committed.
    /// If return Error - consensus should be stopped with error.
    /// Return `true` if consensus should be stopped (peer removed)
    /// Return `false` if everything is ok.
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub fn apply_entries<T: Storage>(
        &mut self, // [port, QT-H1] `&self`
        raw_node: &mut RawNode<T>,
    ) -> (r: StorageResult<bool>) // [port, QT-H10] `anyhow::Result<bool>`
        requires
            old(self).persistent_s().apply_progress_queue.0 is Some
                ==> old(self).persistent_s().apply_progress_queue.0.unwrap().1 < u64::MAX, // [QD5c] raft indices
        ensures
            final(self).toc_s().spec_node_context() == old(self).toc_s().spec_node_context(),
            final(self).wal_s() == old(self).wal_s(),
            final(self).view0() == old(self).view0(),
            old(self).history().is_prefix_of(final(self).history()), // [QD5c] the history only grows
            // [QD14, A24] IOMatch at the step, the send record: the answers to the operations it applied, in order;
            // with no configuration change in range (R1: upstream's configuration change notifies its submitter itself)
            no_conf_changes(old(self).wal_s(), old(self).persistent_s().apply_progress_queue) ==>
                crate::protocol::ghost_log_io::sent_gains(old(self).responses_s()@@, final(self).responses_s()@@, answers_since(old(self).history(), final(self).history())),
            // [§8.6] half 2, the send record against the history, in the library's words: the gain is the history's new answers
            no_conf_changes(old(self).wal_s(), old(self).persistent_s().apply_progress_queue) ==>
                crate::protocol::ghost_log_io::sent_equal(old(self).responses_s()@@, final(self).responses_s()@@, super::resp_id(), answers_since(old(self).history(), final(self).history())),
            // [QD14, A24] IOMatch at the step, the receive record: it gained the entries handed to the operation applier,
            // with their readings (`rx_inv` ties the readings to the agreement log); after a full pass, the queued range's
            // non-empty normal entries, in index order; with no configuration change in range (R1)
            no_conf_changes(old(self).wal_s(), old(self).persistent_s().apply_progress_queue) ==>
                crate::protocol::ghost_log_io::recvd_gains(old(self).recvd_s()@@, final(self).recvd_s()@@, final(self).recvd_s()@@.skip(old(self).recvd_s()@@.len() as int)),
            r == Ok::<bool, StorageError>(false) && no_conf_changes(old(self).wal_s(), old(self).persistent_s().apply_progress_queue)
                && old(self).persistent_s().apply_progress_queue.0 is Some ==> {
                let (first, last) = old(self).persistent_s().apply_progress_queue.0.unwrap();
                io_entries(final(self).recvd_s()@@.skip(old(self).recvd_s()@@.len() as int)) == wal_handed(old(self).wal_s(), first as int, last + 1)
            },
            // [QD5c] the node's invariant, with no configuration change in the queued range (R1)
            old(self).node_inv() && no_conf_changes(old(self).wal_s(), old(self).persistent_s().apply_progress_queue)
                ==> final(self).node_inv(),
            // [QD5c] every queued entry applied: the history gained their operations, in index order
            r == Ok::<bool, StorageError>(false) && no_conf_changes(old(self).wal_s(), old(self).persistent_s().apply_progress_queue)
                && old(self).persistent_s().apply_progress_queue.0 is Some ==> {
                let (first, last) = old(self).persistent_s().apply_progress_queue.0.unwrap();
                ops(final(self).history()) == ops(old(self).history()) + entry_ops(old(self).wal_s(), first as int, last + 1)
            },
            // [QD5d] the event log, with no configuration change in range (R1): it grows, and a full pass keeps the
            // node's invariant over it
            final(self).events_s()@@.h0 == old(self).events_s()@@.h0 && final(self).events_s()@@.me == old(self).events_s()@@.me,
            old(self).events_s()@@.ev.is_prefix_of(final(self).events_s()@@.ev), // [QD11] unconditional: a configuration change keeps the log
            r is Ok && old(self).events_inv() && no_conf_changes(old(self).wal_s(), old(self).persistent_s().apply_progress_queue)
                ==> final(self).events_inv(),
            // [QD5c-3] P3's run: the node's storage ends at the run of the queued entries' operations
            old(self).host_inv() && no_conf_changes(old(self).wal_s(), old(self).persistent_s().apply_progress_queue)
                && old(self).persistent_s().apply_progress_queue.0 is Some && r == Ok::<bool, StorageError>(false) && ({
                let (first, last) = old(self).persistent_s().apply_progress_queue.0.unwrap();
                super::p3::p3_scoped(hview(old(self).storage()), old(self).toc_s().spec_node_context(),
                    entry_ops(old(self).wal_s(), first as int, last + 1))
            }) ==> final(self).host_inv() && hview(final(self).storage()) == {
                let (first, last) = old(self).persistent_s().apply_progress_queue.0.unwrap();
                super::p3::p3_run(hview(old(self).storage()), old(self).toc_s().spec_node_context(),
                    entry_ops(old(self).wal_s(), first as int, last + 1))
            },
            // [QD9, QD11] the agreement log (a reading of the node's log), with no configuration change in range (R1):
            // its coupling is kept; after a full pass that left it alive, it gained the queued entries' operations,
            // in order
            old(self).agree_inv() && no_conf_changes(old(self).wal_s(), old(self).persistent_s().apply_progress_queue)
                ==> final(self).agree_inv(),
            old(self).rx_inv() ==> final(self).rx_inv(), // [QD14] the receive record's readings are the agreement log's
            // [§8.6] half 2, the receive record against the agreement log: every entry the log gained reads an entry the
            // record gained (`recvd_among`), and the readings gained are those entries, in order (`rx_step`)
            old(self).rx_inv() && no_conf_changes(old(self).wal_s(), old(self).persistent_s().apply_progress_queue) ==>
                super::agreement::rx_step(old(self).recvd_s()@@, final(self).recvd_s()@@, final(self).events_s()@@.me, old(self).aread().node.ops, final(self).aread().node.ops),
            r == Ok::<bool, StorageError>(false) && no_conf_changes(old(self).wal_s(), old(self).persistent_s().apply_progress_queue)
                && old(self).persistent_s().apply_progress_queue.0 is Some && final(self).aread().alive ==> {
                let (first, last) = old(self).persistent_s().apply_progress_queue.0.unwrap();
                final(self).aread().node.ops == old(self).aread().node.ops + entry_ops(old(self).wal_s(), first as int, last + 1)
            },
            // [QD18] the step contract the run theorem reads (the clauses above, as one predicate)
            no_conf_changes(old(self).wal_s(), old(self).persistent_s().apply_progress_queue) ==> applied_entries(*old(self), *final(self)),
    {
        let ghost m0 = *self; // [§8.6]
        let result = self.apply_entries_impl(raw_node);
        let ghost m1 = *self; // [QD18]

        // Consensus reapplies a failed entry after restart.
        //
        // The handler or action applier may have persisted only part of the operation,
        // while the in-memory state machine has applied it completely.
        // Reload the state those writes left behind before planning the retry.
        if result.is_err() {
            self.invalidate_state_machine();
        }
        proof { // [QD18] a cache marked for reloading keeps the agreement log's coupling
            reveal(super::agreement::agree_core);
            assert(m1.agree_inv() ==> self.agree_inv());
        }
        proof { // [§8.6] half 2 from half 1 and the lifetime forms (`rx_inv` before and after)
            if no_conf_changes(m0.wal, m0.persistent.apply_progress_queue) {
                super::lemma_sent_equal_gains(m0.responses@@, self.responses@@, answers_since(m0.history(), self.history()));
                if m0.rx_inv() {
                    super::agreement::lemma_rx_step(m0.recvd@@, self.recvd@@, self.recvd@@.skip(m0.recvd@@.len() as int), self.events@@.me,
                        m0.aread().node.ops, self.aread().node.ops);
                }
                if m0.io_inv() { // [QD18]
                    lemma_io_kept(m0.responses@@, self.responses@@, m0.history(), self.history());
                }
            }
        }

        result
    }

    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    #[verifier::rlimit(60)] // [QD12-5] the loop unfolds the view, which now splits the registered transfers; the default is not enough
    fn apply_entries_impl<T: Storage>(
        &mut self, // [port, QT-H1] `&self`
        raw_node: &mut RawNode<T>,
    ) -> (r: StorageResult<bool>) // [port, QT-H10] `anyhow::Result<bool>`
        requires
            old(self).persistent.apply_progress_queue.0 is Some
                ==> old(self).persistent.apply_progress_queue.0.unwrap().1 < u64::MAX,
        ensures
            final(self).toc.spec_node_context() == old(self).toc.spec_node_context(),
            final(self).wal == old(self).wal,
            final(self).view0() == old(self).view0(),
            old(self).history().is_prefix_of(final(self).history()),
            // [QD14, A24] IOMatch at the step, the send record: the answers to the operations it applied, in order;
            // with no configuration change in range (R1: upstream's configuration change notifies its submitter itself)
            no_conf_changes(old(self).wal, old(self).persistent.apply_progress_queue) ==>
                crate::protocol::ghost_log_io::sent_gains(old(self).responses@@, final(self).responses@@, answers_since(old(self).history(), final(self).history())),
            // [QD14, A24] IOMatch at the step, the receive record: it gained the entries handed to the operation applier,
            // with their readings (`rx_inv` ties the readings to the agreement log); after a full pass, the queued range's
            // non-empty normal entries, in index order; with no configuration change in range (R1)
            no_conf_changes(old(self).wal, old(self).persistent.apply_progress_queue) ==>
                crate::protocol::ghost_log_io::recvd_gains(old(self).recvd@@, final(self).recvd@@, final(self).recvd@@.skip(old(self).recvd@@.len() as int)),
            r == Ok::<bool, StorageError>(false) && no_conf_changes(old(self).wal, old(self).persistent.apply_progress_queue)
                && old(self).persistent.apply_progress_queue.0 is Some ==> {
                let (first, last) = old(self).persistent.apply_progress_queue.0.unwrap();
                io_entries(final(self).recvd@@.skip(old(self).recvd@@.len() as int)) == wal_handed(old(self).wal, first as int, last + 1)
            },
            old(self).node_inv() && no_conf_changes(old(self).wal, old(self).persistent.apply_progress_queue)
                ==> final(self).node_inv(),
            r == Ok::<bool, StorageError>(false) && no_conf_changes(old(self).wal, old(self).persistent.apply_progress_queue)
                && old(self).persistent.apply_progress_queue.0 is Some ==> {
                let (first, last) = old(self).persistent.apply_progress_queue.0.unwrap();
                ops(final(self).history()) == ops(old(self).history()) + entry_ops(old(self).wal, first as int, last + 1)
            },
            // [QD5d] the event log, with no configuration change in range (R1): it grows, and a full pass keeps the
            // node's invariant over it
            final(self).events@@.h0 == old(self).events@@.h0 && final(self).events@@.me == old(self).events@@.me,
            old(self).events@@.ev.is_prefix_of(final(self).events@@.ev), // [QD11] unconditional: a configuration change keeps the log
            r is Ok && old(self).events_inv() && no_conf_changes(old(self).wal, old(self).persistent.apply_progress_queue)
                ==> final(self).events_inv(),
            // [QD5c-3] P3's run: the node's storage ends at the run of the queued entries' operations
            old(self).host_inv() && no_conf_changes(old(self).wal, old(self).persistent.apply_progress_queue)
                && old(self).persistent.apply_progress_queue.0 is Some && r == Ok::<bool, StorageError>(false) && ({
                let (first, last) = old(self).persistent.apply_progress_queue.0.unwrap();
                super::p3::p3_scoped(hview(old(self).storage()), old(self).toc.spec_node_context(),
                    entry_ops(old(self).wal, first as int, last + 1))
            }) ==> final(self).host_inv() && hview(final(self).storage()) == {
                let (first, last) = old(self).persistent.apply_progress_queue.0.unwrap();
                super::p3::p3_run(hview(old(self).storage()), old(self).toc.spec_node_context(),
                    entry_ops(old(self).wal, first as int, last + 1))
            },
            // [QD9, QD11] the agreement log (a reading of the node's log), with no configuration change in range (R1):
            // its coupling is kept; after a full pass that left it alive, it gained the queued entries' operations,
            // in order
            old(self).agree_inv() && no_conf_changes(old(self).wal, old(self).persistent.apply_progress_queue)
                ==> final(self).agree_inv(),
            old(self).rx_inv() ==> final(self).rx_inv(), // [QD14] the receive record's readings are the agreement log's
            r == Ok::<bool, StorageError>(false) && no_conf_changes(old(self).wal, old(self).persistent.apply_progress_queue)
                && old(self).persistent.apply_progress_queue.0 is Some && final(self).aread().alive ==> {
                let (first, last) = old(self).persistent.apply_progress_queue.0.unwrap();
                final(self).aread().node.ops == old(self).aread().node.ops + entry_ops(old(self).wal, first as int, last + 1)
            },
    {
        let ghost m0 = *self;
        let ghost q0 = self.persistent.apply_progress_queue;
        let ghost scoped = no_conf_changes(self.wal, q0);
        let ghost ctx = self.toc.spec_node_context();
        let ghost h0 = hview(self.storage());
        let ghost p3c = self.host_inv() && scoped && q0.0 is Some && super::p3::p3_scoped(h0, ctx,
            entry_ops(self.wal, q0.0.unwrap().0 as int, q0.0.unwrap().1 + 1)); // [QD5c-3]
        self.persistent.save_if_dirty()?; // [port, QT-H10] `.context(..)` dropped
        proof {
            if q0.0 is Some {
                let (first, last) = q0.0.unwrap();
                assert(entry_ops(m0.wal, first as int, first as int) == Seq::<ConsensusOperations>::empty());
                assert(ops(m0.history()) + Seq::<ConsensusOperations>::empty() =~= ops(m0.history()));
            }
            assert(m0.history().is_prefix_of(self.history())) by {
                assert(self.history() =~= m0.history());
            }
            // [QD9]
            assert(m0.aread().node.ops + Seq::<ConsensusOperations>::empty() =~= m0.aread().node.ops);
            assert(m0.events@@.ev.is_prefix_of(self.events@@.ev)) by { assert(self.events@@.ev =~= m0.events@@.ev); }
            lemma_answers_none(m0.history()); // [QD14]
            assert(m0.responses@@ + Seq::<(ConsensusOperations, StorageResult<bool>)>::empty() =~= m0.responses@@);
            assert(m0.recvd@@.is_prefix_of(self.recvd@@)) by { assert(self.recvd@@ =~= m0.recvd@@); } // [QD14]
            if q0.0 is Some {
                let (first, last) = q0.0.unwrap();
                assert(io_entries(self.recvd@@.skip(m0.recvd@@.len() as int)) =~= Seq::<RaftEntry>::empty());
                assert(wal_handed(m0.wal, first as int, first as int) == Seq::<RaftEntry>::empty());
            }
        }

        loop
            invariant
                m0 == *old(self),
                self.toc.spec_node_context() == m0.toc.spec_node_context(),
                self.wal == m0.wal,
                self.view0() == m0.view0(),
                m0.history().is_prefix_of(self.history()),
                q0 == m0.persistent.apply_progress_queue,
                scoped == no_conf_changes(m0.wal, q0),
                // the queue only moves its cursor, inside the first range
                q0.0 is None ==> self.persistent.apply_progress_queue.0 is None,
                q0.0 is Some ==> self.persistent.apply_progress_queue.0 is Some && {
                    let (first, last) = q0.0.unwrap();
                    let (cur, l) = self.persistent.apply_progress_queue.0.unwrap();
                    &&& l == last && first <= cur && (cur <= last + 1 || cur == first) && last < u64::MAX
                    &&& scoped ==> ops(self.history()) == ops(m0.history()) + entry_ops(m0.wal, first as int, cur as int)
                    // [QD9]
                    &&& scoped && self.aread().alive ==> self.aread().node.ops == m0.aread().node.ops + entry_ops(m0.wal, first as int, cur as int)
                },
                // [QD9]
                m0.agree_inv() && scoped ==> self.agree_inv(),
                m0.rx_inv() ==> self.rx_inv(), // [QD14]
                m0.node_inv() && scoped ==> self.node_inv(),
                // [QD5d]
                self.events@@.h0 == m0.events@@.h0 && self.events@@.me == m0.events@@.me,
                m0.events@@.ev.is_prefix_of(self.events@@.ev),
                m0.events_inv() && scoped ==> self.events_inv(),
                scoped ==> self.responses@@ == m0.responses@@ + answers_since(m0.history(), self.history()), // [QD14]
                scoped ==> m0.recvd@@.is_prefix_of(self.recvd@@), // [QD14]
                scoped && q0.0 is Some ==> io_entries(self.recvd@@.skip(m0.recvd@@.len() as int))
                    == wal_handed(m0.wal, q0.0.unwrap().0 as int, self.persistent.apply_progress_queue.0.unwrap().0 as int), // [QD14]
                // [QD5c-3]
                ctx == m0.toc.spec_node_context(),
                h0 == hview(m0.storage()),
                p3c == (m0.host_inv() && scoped && q0.0 is Some && super::p3::p3_scoped(h0, ctx,
                    entry_ops(m0.wal, q0.0.unwrap().0 as int, q0.0.unwrap().1 + 1))),
                p3c ==> self.host_inv() && hview(self.storage()) == super::p3::p3_run(h0, ctx,
                    entry_ops(m0.wal, q0.0.unwrap().0 as int, self.persistent.apply_progress_queue.0.unwrap().0 as int)),
            ensures
                // [QD5c] the loop ends when the cursor passed the last queued entry
                q0.0 is Some ==> self.persistent.apply_progress_queue.0.unwrap().0 > q0.0.unwrap().1,
            decreases (match self.persistent.apply_progress_queue.0 {
                Some((c, l)) => if c > l { 0int } else { l - c + 1 },
                None => 0int,
            }),
        {
            let unapplied_index = self.persistent.current_unapplied_entry();

            let Some(entry_index) = unapplied_index else {
                break;
            };

            log::debug!("Applying committed entry with index {entry_index}");

            let entry = self.wal.entry(entry_index)?; // [port, QT-H10] `.lock()` (QT-H1) and `.context(..)` dropped

            // [port, QT-H2] `let apply_started = Instant::now();`: diagnostics, dropped
            let ghost before = *self;

            let stop_consensus: bool = if entry.data.is_empty() {
                // Empty entry, when the peer becomes Leader it will send an empty entry.
                false
            } else {
                match entry.get_entry_type() {
                    EntryType::EntryNormal => {
                        let operation_result = self.apply_normal_entry(&entry);
                        proof { // [QD9, QD11] the reading is alive only if it was
                            lemma_ard_grows(self.events@@.me, ctx, self.events@@.h0, before.events@@.ev, self.events@@.ev);
                        }
                        proof { // [QD14] the record kept its start (for the returns below)
                            if scoped {
                                assert(m0.recvd@@.is_prefix_of(self.recvd@@)) by {
                                    assert forall|i: int| 0 <= i < m0.recvd@@.len() implies m0.recvd@@[i] == #[trigger] self.recvd@@[i] by {
                                        assert(before.recvd@@[i] == m0.recvd@@[i]);
                                    }
                                }
                            }
                        }
                        proof { // [QD14] the answer handed out, if any, is the history's new segment's
                            if scoped {
                                let ans = answers_since(m0.history(), before.history());
                                match spec_entry_op(entry.data@) {
                                    Some(o) => if !(o is AddPeer || o is RemovePeer) {
                                        let sg = self.history().last();
                                        assert(self.history() == before.history().push(sg));
                                        lemma_answers_push(m0.history(), before.history(), sg);
                                        assert((m0.responses@@ + ans).push((o, operation_result)) =~= m0.responses@@ + ans.push((o, operation_result)));
                                    } else {
                                        assert(self.history() == before.history());
                                    },
                                    None => { assert(self.history() == before.history()); },
                                }
                            }
                        }
                        proof { // [QD5c-3] a completed application moves the compared part by the run's next step
                            if p3c && (operation_result is Ok || !(operation_result->Err_0 is ServiceError)) {
                                let (first, last) = q0.0.unwrap();
                                let w = m0.wal;
                                let o = spec_entry_op(entry.data@).unwrap();
                                assert(spec_wal_entry(w, entry_index) == Some(entry));
                                assert(entry.entry_type != EntryType::EntryConfChangeV2);
                                assert(op_at(w, entry_index) =~= seq![o]);
                                let pre_ops = entry_ops(w, first as int, entry_index as int);
                                assert(entry_ops(w, first as int, entry_index as int + 1) =~= pre_ops.push(o));
                                super::p3::lemma_entry_ops_split(w, first as int, entry_index as int + 1, last + 1);
                                super::p3::lemma_p3_scoped_prefix(h0, ctx, entry_ops(w, first as int, entry_index as int + 1),
                                    entry_ops(w, entry_index as int + 1, last + 1));
                                super::p3::lemma_p3_run_push(h0, ctx, pre_ops, o, before.storage());
                            }
                        }

                        match operation_result {
                            Ok(status) => {
                                log::debug!(
                                    "Successfully applied consensus operation entry. \
                                     Index: {}, status: {status}",
                                    entry.index,
                                );

                                false
                            }

                            Err(err @ StorageError::ServiceError { .. }) => {
                                // This is a service error - stop consensus. Peer can be restarted when the problem is fixed.
                                return Err(err); // [port, QT-H10] `.context(..)` dropped
                            }

                            Err(err) => {
                                log::warn!(
                                    "Failed to apply collection meta operation entry with user error: {err}",
                                );

                                // This is a user error so we can safely consider it applied but with error as it was incorrect.
                                false
                            }
                        }
                    }

                    EntryType::EntryConfChangeV2 => {
                        let stop_consensus = self.apply_conf_change_entry(&entry, raw_node)?; // [port, QT-H10]

                        log::debug!(
                            "Successfully applied configuration change entry. \
                             Index: {}, stop consensus: {stop_consensus}",
                            entry.index,
                        );

                        stop_consensus
                    }

                    ty @ EntryType::EntryConfChange => {
                        return Err(err_unexpected_entry_type(ty)); // [port, QT17, QT-H10] `anyhow!(..)`
                    }
                }
            };

            if stop_consensus {
                return Ok(stop_consensus);
            }

            proof {
                // the entry's operation joined the history (or it had none)
                let (first, last) = q0.0.unwrap();
                if scoped { // [QD14] and the entry handed to the applier joined the receive record
                    let w = m0.wal;
                    let k0 = m0.recvd@@.len() as int;
                    assert(wal_handed(w, first as int, entry_index as int + 1)
                        == wal_handed(w, first as int, entry_index as int) + handed_at(w, entry_index));
                    assert(spec_wal_entry(w, entry_index) == Some(entry));
                    if entry.data@.len() > 0 && entry.entry_type == EntryType::EntryNormal {
                        assert(self.recvd@@.skip(k0) =~= before.recvd@@.skip(k0).push(self.recvd@@.last()));
                        assert(io_entries(self.recvd@@.skip(k0)) =~= io_entries(before.recvd@@.skip(k0)).push(entry));
                        assert(handed_at(w, entry_index) =~= seq![entry]);
                    } else {
                        assert(self.recvd@@ == before.recvd@@);
                        assert(handed_at(w, entry_index) =~= Seq::<RaftEntry>::empty());
                        assert(wal_handed(w, first as int, entry_index as int + 1) =~= wal_handed(w, first as int, entry_index as int));
                    }
                    assert(m0.recvd@@.is_prefix_of(self.recvd@@)) by {
                        assert forall|i: int| 0 <= i < m0.recvd@@.len() implies m0.recvd@@[i] == #[trigger] self.recvd@@[i] by {
                            assert(before.recvd@@[i] == m0.recvd@@[i]);
                        }
                    }
                }
                if scoped {
                    let w = m0.wal;
                    assert(entry_ops(w, first as int, entry_index as int + 1)
                        == entry_ops(w, first as int, entry_index as int) + op_at(w, entry_index));
                    assert(spec_wal_entry(w, entry_index) == Some(entry));
                    assert(spec_wal_entry(w, entry_index) is Some);
                    assert(entry.entry_type != EntryType::EntryConfChangeV2);
                    if !(entry.data@.len() > 0 && entry.entry_type == EntryType::EntryNormal) && p3c { // [QD5c-3]
                        assert(op_at(w, entry_index) =~= Seq::<ConsensusOperations>::empty());
                        assert(entry_ops(w, first as int, entry_index as int + 1) =~= entry_ops(w, first as int, entry_index as int));
                    }
                    if entry.data@.len() > 0 && entry.entry_type == EntryType::EntryNormal {
                        let o = spec_entry_op(entry.data@).unwrap();
                        assert(self.history() =~= before.history().push(self.history().last()));
                        assert(ops(self.history()) =~= ops(before.history()).push(o));
                    } else {
                        assert(op_at(w, entry_index) =~= Seq::<ConsensusOperations>::empty());
                    }
                    // [QD9] the agreement log gained the entry's operation, if it is still live
                    if self.aread().alive {
                        let a0 = m0.aread().node.ops;
                        let e0 = entry_ops(w, first as int, entry_index as int);
                        if !(entry.data@.len() > 0 && entry.entry_type == EntryType::EntryNormal) {
                            assert(self.aread() == before.aread());
                            assert(before.aread().node.ops + Seq::<ConsensusOperations>::empty() =~= before.aread().node.ops);
                        }
                        assert(self.aread().node.ops == before.aread().node.ops + op_at(w, entry_index));
                        assert((a0 + e0) + op_at(w, entry_index) =~= a0 + (e0 + op_at(w, entry_index)));
                    }
                }
            }

            self.persistent.entry_applied()?; // [port, QT-H1, QT-H10] `.write()` and `.context(..)` dropped

            // [port, QT-H2] `self.applied_log.record(&entry, apply_started.elapsed())`: diagnostics, dropped
        }

        proof {
            // every queued entry was applied: the cursor passed the last one
            if q0.0 is Some && scoped {
                let (first, last) = q0.0.unwrap();
                let (cur, l) = self.persistent.apply_progress_queue.0.unwrap();
                assert(cur > last);
                if cur != last + 1 {
                    assert(entry_ops(m0.wal, first as int, cur as int) == Seq::<ConsensusOperations>::empty());
                    assert(entry_ops(m0.wal, first as int, last + 1) == Seq::<ConsensusOperations>::empty());
                    assert(wal_handed(m0.wal, first as int, cur as int) == Seq::<RaftEntry>::empty()); // [QD14]
                    assert(wal_handed(m0.wal, first as int, last + 1) == Seq::<RaftEntry>::empty());
                }
            }
        }
        Ok(false) // do not stop consensus
    }

    /// [QD5c, R1] Configuration changes are not in QD5 (a fixed peer set). Trusted; its contract keeps the node's
    /// context, the WAL, the node's log and the apply queue, and nothing else.
    #[verifier::external_body]
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub fn apply_conf_change_entry<T: Storage>(
        &mut self, // [port, QT-H1] `&self`
        entry: &RaftEntry,
        raw_node: &mut RawNode<T>,
    ) -> (r: Result<bool, StorageError>)
        ensures
            final(self).toc_s().spec_node_context() == old(self).toc_s().spec_node_context(),
            final(self).wal_s() == old(self).wal_s(),
            final(self).events_s() == old(self).events_s(), // [QD5c, QD5d, QD11] the node's log (its history and its readings)
            final(self).persistent_s().apply_progress_queue == old(self).persistent_s().apply_progress_queue,
            final(self).recvd_s() == old(self).recvd_s(), // [QD14] a configuration change is the consensus layer's, not the apply layer's message
    {
        unimplemented!("configuration changes are not in QD5 (R1)")
    }

    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub fn apply_normal_entry(&mut self, entry: &RaftEntry) -> (r: Result<bool, StorageError>) // [port, QT-H1] `&self`
        ensures
            final(self).toc_s().spec_node_context() == old(self).toc_s().spec_node_context(),
            responded_one(*old(self), *final(self), entry.data@, r), // [QD5b] P4
            // [QD14, A24] IOMatch at the step, the receive record: the entry it was handed, with its reading
            crate::protocol::ghost_log_io::recvd_gains(old(self).recvd_s()@@, final(self).recvd_s()@@, seq![QIo { entry: *entry, msg: rx_reading(*old(self), *final(self)) }]),
            // [QD14, A24] IOMatch at the step, the send record: the answer handed to the notifier, if any
            match spec_entry_op(entry.data@) {
                Some(o) => if o is AddPeer || o is RemovePeer { crate::protocol::ghost_log_io::sent_same(old(self).responses_s()@@, final(self).responses_s()@@) }
                    else { crate::protocol::ghost_log_io::sent_gains(old(self).responses_s()@@, final(self).responses_s()@@, seq![(o, r)]) },
                None => crate::protocol::ghost_log_io::sent_same(old(self).responses_s()@@, final(self).responses_s()@@),
            },
            old(self).node_inv() ==> final(self).node_inv(), // [QD5c] StateMatch, LogRefines, IOMatch
            final(self).wal_s() == old(self).wal_s(), // [QD5c]
            final(self).persistent_s().apply_progress_queue == old(self).persistent_s().apply_progress_queue,
            final(self).view0() == old(self).view0(),
            // [QD5d] the event log: it only grows; a completed application keeps the node's invariant over it
            final(self).events_s()@@.h0 == old(self).events_s()@@.h0 && final(self).events_s()@@.me == old(self).events_s()@@.me,
            old(self).events_s()@@.ev.is_prefix_of(final(self).events_s()@@.ev),
            old(self).events_inv() && !(r is Err && r->Err_0 is ServiceError) ==> final(self).events_inv(),
            // [QD5c-3] a completed application of the entry's operation, if P3 covers it
            match spec_entry_op(entry.data@) {
                Some(o) => !(o is AddPeer || o is RemovePeer) ==> p3_one(*old(self), *final(self), o, r),
                None => true,
            },
            // [QD9, QD11] the agreement log: its coupling is kept; while alive, it gained the entry's operation (an
            // entry with none, or a peer change, leaves it)
            old(self).agree_inv() ==> final(self).agree_inv(),
            old(self).rx_inv() ==> final(self).rx_inv(), // [QD14] the receive record's readings are the agreement log's
            // [§8.6] half 2 in the library's words. Send: the record's gain is the history's new answers (`sent_equal`).
            // Receive: every entry the agreement log gained reads the entry handed in (`recvd_among`, in `rx_step`)
            crate::protocol::ghost_log_io::sent_equal(old(self).responses_s()@@, final(self).responses_s()@@, super::resp_id(), answers_since(old(self).history(), final(self).history())),
            old(self).rx_inv() ==>
                super::agreement::rx_step(old(self).recvd_s()@@, final(self).recvd_s()@@, final(self).events_s()@@.me, old(self).aread().node.ops, final(self).aread().node.ops),
            // [QD18] the reading gains the operation when its application completes (a failed attempt leaves it waiting)
            final(self).aread().alive ==> final(self).aread().node.ops == old(self).aread().node.ops + (match spec_entry_op(entry.data@) {
                Some(o) => if o is AddPeer || o is RemovePeer || !completed(r) { Seq::<ConsensusOperations>::empty() } else { seq![o] },
                None => Seq::<ConsensusOperations>::empty(),
            }),
    {
        let ghost m0 = *self;
        proof {
            assert(m0.aread().node.ops + Seq::<ConsensusOperations>::empty() =~= m0.aread().node.ops);
        }
        // [port, QT-H8] `entry.try_into()?`; [QD14, T3] the `?` spelled out, so that the receive record crosses
        // before the error's return (the error is the same `StorageError`, so `?`'s conversion is the identity)
        let operation: ConsensusOperations = match operation_of_entry(entry) {
            Ok(o) => o,
            Err(e) => {
                proof { // [QD14] the receive wrapper: the entry joins the record, with its reading (none: the log is unchanged)
                    let x = QIo { entry: *entry, msg: rx_reading(m0, *self) };
                    assert(self.aread() == m0.aread());
                    let r0 = self.recvd@@;
                    self.recvd.borrow_mut().cross(seq![x]);
                    crate::protocol::ghost_log_io::lemma_crossed_one(r0, self.recvd@@, x);
                    if m0.rx_inv() { lemma_rx_push(r0, x, m0.events@@.me, m0.aread().node.ops, m0.aread().node.ops); }
                    if m0.rx_inv() { super::agreement::lemma_rx_step(r0, self.recvd@@, seq![x], m0.events@@.me, m0.aread().node.ops, m0.aread().node.ops); } // [§8.6]
                    super::lemma_quiet_answer(m0, *self); // [§8.6]
                }
                return Err(e);
            },
        };

        if matches!(
            operation,
            ConsensusOperations::AddPeer { .. } | ConsensusOperations::RemovePeer(_)
        ) {
            proof { // [QD14] the receive wrapper: the entry joins the record, with its reading (none: the log is unchanged)
                let x = QIo { entry: *entry, msg: rx_reading(m0, *self) };
                assert(self.aread() == m0.aread());
                let r0 = self.recvd@@;
                self.recvd.borrow_mut().cross(seq![x]);
                crate::protocol::ghost_log_io::lemma_crossed_one(r0, self.recvd@@, x);
                if m0.rx_inv() { lemma_rx_push(r0, x, m0.events@@.me, m0.aread().node.ops, m0.aread().node.ops); }
                if m0.rx_inv() { super::agreement::lemma_rx_step(r0, self.recvd@@, seq![x], m0.events@@.me, m0.aread().node.ops, m0.aread().node.ops); } // [§8.6]
                super::lemma_quiet_answer(m0, *self); // [§8.6]
            }
            return Err(StorageError::service_error(
                "Peer changes must be committed as configuration entries",
            ));
        }

        let result = self.apply_with_state_machine(&operation);
        let ghost applied = *self;
        // [QD5c, QD11] The application's close, with its reading and the result. [SB-1] Recorded before the result is
        // handed out: `notify_operation` requires the log's last record to be this close. It is recorded whether the
        // application completed or not (after a service error it reads `Unknown`, and the readings claim nothing
        // from there on).
        let ghost seg = Seg { op: operation, label: reading(m0, operation, result), r: result };
        let ghost ev0 = m0.events@@.ev;
        let ghost ev_mid = self.events@@.ev;
        let ghost e = ev_mid.skip(ev0.len() as int);
        proof {   // [A21] the log is extended by the close
            let el = events::EventLog { ev: ev_mid.push(Event::Close(seg)), ..self.events@@ };
            assert(ev_mid.is_prefix_of(el.ev));
            self.events.borrow_mut().update(el, ());
        }
        self.notify_operation(&operation, clone_result(&result)); // [port, QS9] `result.clone()`
        let ghost completed = result is Ok || !(result->Err_0 is ServiceError);
        proof {
            let h0 = m0.events@@.h0;
            assert(self.storage() == applied.storage());
            assert(self.host_inv() == applied.host_inv());
            assert(ev_mid =~= ev0 + e);
            assert(self.events@@.ev == ev_mid.push(Event::Close(seg)));
            // growth
            assert(ev0.is_prefix_of(self.events@@.ev)) by {
                assert forall|i: int| 0 <= i < ev0.len() implies ev0[i] == #[trigger] self.events@@.ev[i] by {
                    assert(ev_mid[i] == ev0[i]);
                }
            }
            // [QD11] the history gained the application's segment
            events::lemma_hist_noclose(ev0, e);
            events::lemma_hist_close(ev_mid, seg);
            let hs0 = m0.history();
            let hs1 = self.history();
            assert(hs1 == hs0.push(seg));
            // [QD5d, QD10] the operation's ticket closes
            if m0.events_inv() && completed && events::ev_ok(self.events@@.ev) {
                events::lemma_ev_ok_prefix(ev_mid, self.events@@.ev);
                events::lemma_ev_ok_prefix(ev0, ev_mid);
                assert(self.events@@.ev[self.events@@.ev.len() - 1] == Event::Close(seg));
                assert(!(seg.label is Unknown));
                assert(hview(applied.storage()) == events::ereplay(h0, ev_mid));
                // its reading is legal between the compared parts where it began (the storage before) and ended
                // (the storage after its writes)
                assert(events::seg_legal(events::ereplay(h0, ev0), events::ereplay(h0, ev0 + e), seg));
                events::lemma_close_seg(h0, ev0, e, seg);
                assert(self.events@@.ev =~= (ev0 + e).push(Event::Close(seg)));
            }
            // [QD5c] StateMatch, LogRefines, IOMatch over the history
            if m0.node_inv() {
                let v0 = m0.view0();
                assert(hs1.drop_last() =~= hs0);
                assert(hs1.take(hs0.len() as int) =~= hs0);
                assert forall|i: int| 0 <= i < hs1.len() && known(hs1.take(i)) && (#[trigger] hs1[i]).label is Step
                    implies qm::step(run(v0, hs1.take(i)), hs1[i].label->Step_0) is Some by {
                    if i < hs0.len() {
                        assert(hs1.take(i) =~= hs0.take(i));
                        assert(hs1[i] == hs0[i]);
                    }
                }
                assert(resps(hs1) =~= resps(hs0).push((operation, result)));
                assert forall|i: int| 0 <= i < hs1.len() implies reads((#[trigger] hs1[i]).label, hs1[i].r) by {
                    if i < hs0.len() { assert(hs1[i] == hs0[i]); }
                }
                if known(hs1) {
                    assert forall|i: int| 0 <= i < hs0.len() implies !(#[trigger] hs0[i].label is Unknown) by {
                        assert(hs1[i] == hs0[i]);
                    }
                    assert(!(hs1[hs0.len() as int].label is Unknown));
                }
            }
            // [QD9, QD11, QD18] The agreement log's reading gains the application's `Apply` segment if the application
            // completed, in P3's scope at the reading's state: then storage's compared part moved by the machine's
            // step (`p3_one`; after failed attempts, P1). A failed attempt of an operation P1 covers leaves the
            // reading waiting for the replay. Otherwise the reading is not alive.
            lemma_adones_close(ev_mid, seg);
            assert(adones(ev_mid) =~= adones(ev0));
            lemma_agree_step(m0, applied, *self, operation, result, seg);
        }
        proof { // [QD14] the receive wrapper: the entry joins the record, with its reading
            let x = QIo { entry: *entry, msg: rx_reading(m0, *self) };
            let r0 = self.recvd@@;
            self.recvd.borrow_mut().cross(seq![x]);
            crate::protocol::ghost_log_io::lemma_crossed_one(r0, self.recvd@@, x);
            if m0.rx_inv() {
                // the agreement log took the operation, or took none (`lemma_aread_push`, above)
                lemma_rx_push(r0, x, m0.events@@.me, m0.aread().node.ops, self.aread().node.ops);
                super::agreement::lemma_rx_step(r0, self.recvd@@, seq![x], m0.events@@.me, m0.aread().node.ops, self.aread().node.ops); // [§8.6]
            }
            super::lemma_one_answer(m0, *self, Seg { op: operation, label: reading(m0, operation, result), r: result }); // [§8.6]
        }
        result
    }
}

} // verus!
