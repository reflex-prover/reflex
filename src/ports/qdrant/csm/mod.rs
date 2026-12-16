//! [QD1-4, QD2-b] lib/storage/src/content_manager/consensus_state_machine/mod.rs at the pin (port-audit.md §1, §4).
//! `NodeContext::from_storage_config` stays with the host (it reads the node's `StorageConfig`): QT11.
#![allow(unused_imports, unused_variables)]
use std::num::NonZeroU32;
use vstd::prelude::*;

use crate::ports::qdrant::deps::*;
use crate::ports::qdrant::ops::*;
use crate::ports::qdrant::support_specs::*;
use crate::ports::qdrant::couple::*;
use crate::protocol::Qdrant::actions as qa;
use crate::protocol::Qdrant::safety as qs;
use crate::ports::qdrant::replay as rp;
use crate::ports::qdrant::agree;
use crate::ports::qdrant::wide; // [QD17-5]
use crate::ports::qdrant::reshard::{rs_eff, mv_eff, set_eff};
use crate::ports::qdrant::support_specs::spec_aliases_of;

pub mod action;
pub mod aliases;
pub mod state;

pub use self::action::{Action, CollectionConfigDiff, LocalShardInitMode, TransferOutcome, apply_collection_config_diffs};
pub use self::state::ClusterState;

verus! {


broadcast use crate::ports::hash_wf::group_tables_wf; // [trusted, Verus 0.2026.12] see ports/hash_wf.rs
#[derive(Clone, Debug)]
pub struct ConsensusStateMachine {
    state: ClusterState,
    context: NodeContext,
}

impl ConsensusStateMachine {
    pub fn new(state: ClusterState, context: NodeContext) -> (r: Self)
        ensures r.spec_state() == state, r.spec_context() == context, // [QD5a]
    {
        Self { state, context }
    }

    pub fn state(&self) -> (r: &ClusterState)
        ensures *r == self.spec_state(), // [QD15, query] the state the coupling reads (`couple::view`); with the manager's invariants it is the replay's (host.md §10)
    {
        &self.state
    }

    pub fn context(&self) -> (r: &NodeContext)
        ensures *r == self.spec_context(), // [QD15, query] the node's constants
    {
        &self.context
    }

    /// Replace collection state after an external change
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub fn resync_collection(
        &mut self,
        collection: &CollectionId,
        state: Option<State>,
    )
        ensures // [QD5d]
            final(self).spec_state() == (ClusterState {
                collections: final(self).spec_state().collections, ..old(self).spec_state() }),
            final(self).spec_context() == old(self).spec_context(),
            final(self).spec_state().collections@ == match state {
                Some(st) => old(self).spec_state().collections@.insert(*collection, st),
                None => old(self).spec_state().collections@.remove(*collection),
            },
    {
        broadcast use crate::ports::qdrant::support_specs::group_string_keys,
            crate::ports::qdrant::support_specs::axiom_qdrant_keys, vstd::std_specs::hash::group_hash_axioms;
        match state {
            Some(state) => self.state.collections.insert(collection.clone(), state),
            None => self.state.collections.remove(collection),
        };
    }

    /// [QD3-3] The cached cluster state (the field is private).
    pub closed spec fn spec_state(self) -> ClusterState {
        self.state
    }

    /// [QD3-3] This node's context (the field is private).
    pub closed spec fn spec_context(self) -> NodeContext {
        self.context
    }

    /// Advance the state through actions whose storage execution completed successfully
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub fn apply_actions(&mut self, actions: &[Action])
        ensures
            // [QD3-3] the cached state follows the model's actions, and stays in the first slice
            gate_w(old(self).spec_state()) && in_slice_w(actions@) ==> gate_w(final(self).spec_state())
                && view(final(self).spec_state()) == qa::apply_all(view(old(self).spec_state()), acts_view_w(actions@)),
            // [QD5a] the part the host compares with storage
            gate_w(old(self).spec_state()) && in_slice_w(actions@) ==>
                hview(final(self).spec_state()) == hsteps(hview(old(self).spec_state()), actions@),
            final(self).spec_context() == old(self).spec_context(),
    {
        // [port, QT16] `for action in actions`: by index
        let mut i: usize = 0;
        while i < actions.len()
            invariant
                0 <= i <= actions.len(),
                self.context == old(self).context,
                gate_w(old(self).state) && in_slice_w(actions@) ==> gate_w(self.state)
                    && view(self.state) == qa::apply_all(view(old(self).state), acts_view_w(actions@.take(i as int))),
                gate_w(old(self).state) && in_slice_w(actions@) ==> // [QD5a]
                    hview(self.state) == hsteps(hview(old(self).state), actions@.take(i as int)),
            decreases actions.len() - i,
        {
            proof {
                if gate_w(old(self).state) && in_slice_w(actions@) {
                    assert(act_view_w(actions@[i as int]) is Some);
                    lemma_acts_take_w(view(old(self).state), actions@, i as int);
                    lemma_hsteps_take(hview(old(self).state), actions@, i as int); // [QD5a]
                }
            }
            let ghost before = self.state; // [QD5a]
            self.state.apply_action(&actions[i]);
            proof { // [QD5a] the compared part moves by the action
                if gate_w(old(self).state) && in_slice_w(actions@) {
                    assert(hview(self.state) == hstep(hview(before), actions@[i as int]));
                }
            }
            i += 1;
        }
        proof { assert(actions@.take(actions@.len() as int) =~= actions@); }
    }

    /// Plan an operation without changing state, preserving its response even for cleanup actions
    pub fn plan(&self, operation: &ConsensusOperations) -> (r: Result<Plan, StorageError>)
        ensures
            // [QD3-3] the refinement: an accepted operation of the first slice, under the premises, plans actions that
            // lead where the model's step does
            r is Ok && gate_w(self.spec_state()) && qs::inv(view(self.spec_state()))
                && op_view_w(self.spec_state(), *operation) is Some
                && premises_w(self.spec_state(), op_view_w(self.spec_state(), *operation).unwrap())
                ==> refines_w(self.spec_state(), op_view_w(self.spec_state(), *operation).unwrap(), r.unwrap().actions@),
            // [QD12-5] the same with moves registered: resharding and the moves anywhere, the first slice where no
            // move is registered (`premises_w`)
            r is Ok && gate_w(self.spec_state()) && qs::inv(view(self.spec_state()))
                && op_view_w(self.spec_state(), *operation) is Some
                && premises_w(self.spec_state(), op_view_w(self.spec_state(), *operation).unwrap())
                ==> refines_w(self.spec_state(), op_view_w(self.spec_state(), *operation).unwrap(), r.unwrap().actions@),
            // [QD5a-2] P1 (QD4-2), at any state of the slice: when the plan accepts an operation P1 covers, and what
            // it does
            gate_w(self.spec_state()) && rp::p1_scope(self.spec_state(), self.spec_context(), *operation) ==> {
                &&& r is Ok <==> rp::p1_accepts(self.spec_state(), self.spec_context(), *operation)
                &&& r is Ok ==> in_slice_w(r.unwrap().actions@)
                    && rp::strip(acts_view_w(r.unwrap().actions@)) == rp::p1_acts(self.spec_state(), *operation)
                    && rp::p1_keeps(*operation, r.unwrap().actions@)
            },
            // [QD17-5] P1 with moves registered (`wide.rs`): when the plan accepts an operation of the wide scope, what
            // it does, and every crash point of it a state from which the replay is fine
            gate_w(self.spec_state()) && wide::w_scope(self.spec_state(), self.spec_context(), *operation) ==> {
                &&& r is Ok <==> wide::w_ok(self.spec_state(), self.spec_context(), *operation)
                &&& r is Ok ==> in_slice_w(r.unwrap().actions@)
                    && qa::apply_all(view(self.spec_state()), acts_view_w(r.unwrap().actions@))
                        == qa::on_coll(view(self.spec_state()), wide::w_view(self.spec_state(), *operation).unwrap().0,
                            wide::w_goal(self.spec_state(), *operation))
                    && crate::ports::qdrant::reshard::traj_by(view(self.spec_state()), wide::w_view(self.spec_state(), *operation).unwrap().0,
                        r.unwrap().actions@, wide::w_pts(self.spec_state(), self.spec_context(), *operation))
                    && rp::keeps_aliases_and_peers(r.unwrap().actions@)
            },
            // [QD5a-3] the operations the model does not see plan only local actions
            local_op(*operation) && r is Ok ==> all_local(r.unwrap().actions@),
            // [QD19] the shard-key and peer operations: under their premises, the model's step (`keys.rs`)
            r is Ok ==> crate::ports::qdrant::keys::keys_refines(self.spec_state(), self.spec_context().is_distributed, *operation,
                r.unwrap().actions@),
            // [QD5c-3] P3's determinism: a completed plan's effect on the compared part
            gate_w(self.spec_state()) && agree::p3_scope(self.spec_state(), self.spec_context(), *operation) ==> {
                &&& r is Ok ==> in_slice_w(r.unwrap().actions@) && hsteps(hview(self.spec_state()), r.unwrap().actions@)
                    == agree::p3_next(self.spec_state(), self.spec_context(), *operation)
                &&& r is Err ==> agree::p3_next(self.spec_state(), self.spec_context(), *operation) == hview(self.spec_state())
            },
    {
        proof { reveal(agree::rs_next); reveal(agree::mv_next); reveal(agree::w_next); } // [QD12-6], [QD13-1], [QD13-3] a rejected operation leaves the view
        // [port, QT10] a let chain with an `else`, as a match
        let result = match operation {
            ConsensusOperations::CollectionMeta(operation) => match operation.as_ref() {
                // Deleting an absent collection still emits cleanup, but returns false to the caller.
                CollectionMetaOperations::DeleteCollection(operation) => self.state.has_collection(&operation.0),
                _ => true,
            },
            _ => true,
        };

        let actions = match operation {
            ConsensusOperations::CollectionMeta(operation) => {
                self.plan_collection_meta(operation)?
            }

            ConsensusOperations::UpdatePeerMetadata { peer_id, metadata } => {
                self.state.plan_update_peer_metadata(*peer_id, metadata)
            }

            ConsensusOperations::UpdateClusterMetadata { key, value } => {
                self.state.plan_update_cluster_metadata(key, value)
            }

            ConsensusOperations::SetQuotaConfig(config) => self.state.plan_set_quota_config(config),

            ConsensusOperations::AddPeer { peer_id, uri } => {
                self.state.plan_add_peer(*peer_id, uri)?
            }

            ConsensusOperations::RemovePeer(peer_id) => {
                self.state.plan_remove_peer(&self.context, *peer_id)?
            }

            // Internal signals belong to the consensus thread, never to the committed-entry path.
            ConsensusOperations::RequestSnapshot | ConsensusOperations::ReportSnapshot { .. } => {
                return Err(err_internal_signal());
            }
        };

        proof { // [QD19] the shard-key operations' refinements, with the peers' actions in scope
            let d = self.context.is_distributed;
            if *operation is CollectionMeta && crate::ports::qdrant::keys::keys_view(self.state, d, *operation) is Some
                && crate::ports::qdrant::keys::keys_pre(self.state, d, *operation) {
                crate::ports::qdrant::keys::lemma_refines_w_p(self.state,
                    crate::ports::qdrant::keys::keys_view(self.state, d, *operation).unwrap(), actions@);
            }
        }
        proof { // [QD5c-3]
            let st = self.state;
            let ctx = self.context;
            let h = hview(st);
            let acts = actions@;
            if gate_w(st) && agree::p3_scope(st, ctx, *operation) {
                if (agree::rs_scope(st, *operation) || agree::mv_scope(st, *operation)) && !rp::p1_scope(st, ctx, *operation) {
                    // [QD12-6] a resharding operation: the refinement gives the model's step; the aliases and the
                    // metadata stay
                    let opv = op_view_w(st, *operation).unwrap();
                    assert(refines_w(st, opv, acts));
                    lemma_hsteps_view(h, acts);
                    lemma_hsteps_parts(h, acts);
                    assert forall|i: int| 0 <= i < acts.len() implies
                        !(#[trigger] acts[i] is UpdateAliases || acts[i] is SetPeerMetadata) by {
                        assert(!(acts[i] is UpdateAliases || acts[i] is AddPeer || acts[i] is RemovePeer
                            || acts[i] is SetPeerMetadata));
                    }
                    lemma_after_keeps(h.1, h.3, acts);
                } else if agree::w_scope(st, *operation) && !rp::p1_scope(st, ctx, *operation) {
                    // [QD13-3] one of the first slice's operations, with moves registered: the refinement gives the
                    // model's step; a deletion takes its aliases, the others touch neither the aliases nor the peers
                    let opv = op_view_w(st, *operation).unwrap();
                    assert(refines_w(st, opv, acts));
                    lemma_hsteps_view(h, acts);
                    lemma_hsteps_parts(h, acts);
                    if !rp::p1_deletes(*operation) {
                        assert forall|i: int| 0 <= i < acts.len() implies
                            !(#[trigger] acts[i] is UpdateAliases || acts[i] is SetPeerMetadata) by {
                            assert(!(acts[i] is UpdateAliases || acts[i] is AddPeer || acts[i] is RemovePeer
                                || acts[i] is SetPeerMetadata));
                        }
                        lemma_after_keeps(h.1, h.3, acts);
                    }
                } else if rp::p1_scope(st, ctx, *operation) {
                    if rp::p1_deletes(*operation) {
                        agree::lemma_p1_effect(h, acts, rp::p1_acts(st, *operation),
                            h.1.remove_keys(spec_aliases_of(h.1, agree::deleted(*operation))), h.3);
                    } else {
                        assert forall|i: int| 0 <= i < acts.len() implies
                            !(#[trigger] acts[i] is UpdateAliases || acts[i] is SetPeerMetadata) by {
                            assert(!(acts[i] is UpdateAliases || acts[i] is AddPeer || acts[i] is RemovePeer
                                || acts[i] is SetPeerMetadata));
                        }
                        lemma_after_keeps(h.1, h.3, acts);
                        agree::lemma_p1_effect(h, acts, rp::p1_acts(st, *operation), h.1, h.3);
                    }
                } else {
                    if *operation is UpdatePeerMetadata {
                        let peer_id = operation->UpdatePeerMetadata_peer_id;
                        let metadata = operation->UpdatePeerMetadata_metadata;
                        lemma_all_local(h.0, acts, acts.len() as int); // [QD12-5] local actions are in both scopes
                        lemma_slice_w(acts);
                        if acts.len() == 0 {
                            assert(h.3.insert(peer_id, metadata) =~= h.3);
                        } else {
                            let a = acts[0];
                            assert(acts.drop_last() =~= Seq::<Action>::empty());
                            assert(hsteps(h, Seq::<Action>::empty()) == h);
                            assert(acts.last() == a);
                            assert(hsteps(h, acts) == hstep(h, a));
                            assert(qa::apply(h.0, qa::Act::Local) == h.0);
                        }
                    } else if *operation is CollectionMeta && *(operation->CollectionMeta_0) is ChangeAliases {
                        lemma_all_local(h.0, acts, acts.len() as int);
                        assert(acts.take(acts.len() as int) =~= acts);
                        lemma_slice_w(acts); // [QD12-5]
                        lemma_hsteps_view(h, acts);
                        lemma_hsteps_parts(h, acts);
                        agree::lemma_metadata_keeps(h.3, acts);
                    } else {
                        agree::lemma_inert(h, acts);
                    }
                }
            }
        }
        Ok(Plan { actions, result })
    }

    fn plan_collection_meta(
        &self,
        operation: &CollectionMetaOperations,
    ) -> (r: Result<Vec<Action>, StorageError>)
        ensures
            // [QD3-3]
            r is Ok && gate_w(self.state) && qs::inv(view(self.state)) && meta_op_view_w(self.state, *operation) is Some
                && premises_w(self.state, meta_op_view_w(self.state, *operation).unwrap())
                ==> refines_w(self.state, meta_op_view_w(self.state, *operation).unwrap(), r.unwrap()@),
            // [QD12-5]
            r is Ok && gate_w(self.state) && qs::inv(view(self.state)) && meta_op_view_w(self.state, *operation) is Some
                && premises_w(self.state, meta_op_view_w(self.state, *operation).unwrap())
                ==> refines_w(self.state, meta_op_view_w(self.state, *operation).unwrap(), r.unwrap()@),
            // [QD19]
            r is Ok ==> crate::ports::qdrant::keys::meta_keys_refines(self.state, self.context.is_distributed, *operation, r.unwrap()@),
            // [QD5a-2]
            gate_w(self.state) && rp::meta_p1_scope(self.state, self.context, *operation) ==> {
                &&& r is Ok <==> rp::meta_p1_accepts(self.state, self.context, *operation)
                &&& r is Ok ==> in_slice_w(r.unwrap()@) && rp::strip(acts_view_w(r.unwrap()@)) == rp::meta_p1_acts(self.state, *operation)
                    && (*operation is DeleteCollection || rp::keeps_aliases_and_peers(r.unwrap()@))
            },
            meta_local_op(*operation) && r is Ok ==> all_local(r.unwrap()@), // [QD5a-3]
            // [QD5c-3] a deletion's alias and metadata effects; the alias change, a function of what it reads; the
            // other local plans touch neither the aliases nor the peers
            r is Ok && *operation is DeleteCollection ==>
                aliases_after(self.state.aliases.0@, r.unwrap()@)
                    == self.state.aliases.0@.remove_keys(spec_aliases_of(self.state.aliases.0@, operation->DeleteCollection_0.0@))
                && metadata_after(self.state.peer_metadata_by_id@, r.unwrap()@) == self.state.peer_metadata_by_id@,
            *operation is ChangeAliases ==>
                r == spec_plan_change_aliases(self.state.aliases.0@, self.state.collections@.dom(), operation->ChangeAliases_0)
                && (r is Ok ==> forall|i: int| 0 <= i < r.unwrap()@.len() ==> #[trigger] r.unwrap()@[i] is UpdateAliases),
            meta_local_op(*operation) && !(*operation is ChangeAliases) && r is Ok ==> rp::keeps_aliases_and_peers(r.unwrap()@),
            // [QD12-6] a resharding operation: when it is accepted; it touches neither the aliases nor the peers
            *operation is Resharding ==> {
                &&& r is Ok <==> crate::ports::qdrant::reshard::rs_accepts(view(self.state), self.context.is_distributed,
                        meta_op_view_w(self.state, *operation).unwrap())
                &&& r is Ok ==> rp::keeps_aliases_and_peers(r.unwrap()@)
            },
            // [QD13-3] the first slice's operations of `meta_w_scope`, with moves registered: when one is accepted; but
            // a deletion, it touches neither the aliases nor the peers
            gate_w(self.state) && rp::meta_w_scope(self.state, *operation) && qs::inv(view(self.state))
                && meta_op_view_w(self.state, *operation) is Some
                && premises_w(self.state, meta_op_view_w(self.state, *operation).unwrap()) ==> {
                &&& r is Ok <==> rp::meta_w_accepts(self.state, self.context, *operation)
                &&& r is Ok && !(*operation is DeleteCollection) ==> rp::keeps_aliases_and_peers(r.unwrap()@)
            },
            // [QD13-1] an operation on a move, from a state that satisfies P2: when it is accepted; it touches neither
            // the aliases nor the peers
            *operation is TransferShard && move_op_view(self.state, operation->TransferShard_0@, operation->TransferShard_1) is Some ==> {
                &&& gate_w(self.state) && qs::inv(view(self.state)) ==> (r is Ok <==> crate::ports::qdrant::reshard::mv_accepts(
                        view(self.state), self.context.is_distributed, meta_op_view_w(self.state, *operation).unwrap()))
                &&& r is Ok ==> rp::keeps_aliases_and_peers(r.unwrap()@)
            },
            // [QD17-5] P1 with moves registered (`wide.rs`)
            gate_w(self.state) && wide::w_scope(self.state, self.context, ConsensusOperations::CollectionMeta(Box::new(*operation))) ==> ({
                let o = ConsensusOperations::CollectionMeta(Box::new(*operation));
                &&& r is Ok <==> wide::w_ok(self.state, self.context, o)
                &&& r is Ok ==> in_slice_w(r.unwrap()@)
                    && qa::apply_all(view(self.state), acts_view_w(r.unwrap()@))
                        == qa::on_coll(view(self.state), wide::w_view(self.state, o).unwrap().0, wide::w_goal(self.state, o))
                    && crate::ports::qdrant::reshard::traj_by(view(self.state), wide::w_view(self.state, o).unwrap().0,
                        r.unwrap()@, wide::w_pts(self.state, self.context, o))
                    && rp::keeps_aliases_and_peers(r.unwrap()@)
            }),
    {
        proof { // [QD12-5] with no move registered, the wide scope is the narrow one the first slice's plans are proved in
            if gate_w(self.state) && calm(view(self.state)) { lemma_gate_calm(self.state); }
        }
        // [port, QT16] the result bound to a name
        let r = match operation {
            CollectionMetaOperations::Nop { .. } => Ok(Vec::new()),

            CollectionMetaOperations::CreateCollection(operation) => {
                self.state.plan_create_collection(&self.context, operation)
            }

            CollectionMetaOperations::UpdateCollection(operation) => {
                self.state.plan_update_collection(&self.context, operation)
            }

            CollectionMetaOperations::DeleteCollection(operation) => {
                Ok(self.state.plan_delete_collection(operation))
            }

            CollectionMetaOperations::ChangeAliases(operation) => {
                self.state.plan_change_aliases(operation)
            }

            CollectionMetaOperations::Resharding(collection, operation) => self
                .state
                .plan_resharding(&self.context, collection, operation),

            CollectionMetaOperations::TransferShard(collection, operation) => self
                .state
                .plan_transfer(&self.context, collection, operation),

            CollectionMetaOperations::SetShardReplicaState(operation) => self
                .state
                .plan_set_shard_replica_state(&self.context, operation),

            CollectionMetaOperations::CreateShardKey(operation) => {
                self.state.plan_create_shard_key(&self.context, operation)
            }
            CollectionMetaOperations::DropShardKey(operation) => {
                self.state.plan_drop_shard_key(&self.context, operation)
            }

            CollectionMetaOperations::CreateNamedVector(operation) => {
                self.state.plan_create_named_vector(operation)
            }
            CollectionMetaOperations::DeleteNamedVector(operation) => {
                self.state.plan_delete_named_vector(operation)
            }

            CollectionMetaOperations::CreatePayloadIndex(operation) => {
                self.state.plan_create_payload_index(operation)
            }
            CollectionMetaOperations::DropPayloadIndex(operation) => {
                self.state.plan_drop_payload_index(operation)
            }
        };
        proof { // [QD12-5] the first slice's operations where no move is registered: the narrow scope's refinement
            let st = self.state;
            if r is Ok && gate_w(st) && qs::inv(view(st)) && meta_op_view_w(st, *operation) is Some
                && premises_w(st, meta_op_view_w(st, *operation).unwrap()) {
                let opv = meta_op_view_w(st, *operation).unwrap();
                if !wide_op(opv) { // [QD12-5d] the first slice's plans are proved with moves registered
                    assert(meta_op_view(st, *operation) == Some(opv));
                    if in_slice(r.unwrap()@) { lemma_slice_w(r.unwrap()@); }
                }
            }
            // and the narrow scope's actions are the wide scope's
            if r is Ok && in_slice(r.unwrap()@) { lemma_slice_w(r.unwrap()@); }
        }
        proof { // [QD17-5] the four kinds' trajectories, in the one form
            let st = self.state;
            let o = ConsensusOperations::CollectionMeta(Box::new(*operation));
            if gate_w(st) && wide::w_scope(st, self.context, o) {
                let c = wide::w_view(st, o).unwrap().0;
                let fixed = cancellation_fixed(st);
                let d = self.context.is_distributed;
                let mo = *operation;
                match mo {
                    CollectionMetaOperations::Resharding(name, op) => {
                        let cs = resolve(st, name@);
                        lemma_collections_view(st.collections@, cs);
                        lemma_view_coll(st, cs);
                        if r is Ok {
                            let ov = rs_op_view(cs@, op);
                            wide::lemma_w_rs(view(st), cs@, fixed, ov, rs_eff(coll_view(st.collections@[cs]), ov), r.unwrap()@);
                        }
                    },
                    CollectionMetaOperations::TransferShard(name, op) => {
                        let cs = resolve(st, name@);
                        lemma_collections_view(st.collections@, cs);
                        lemma_view_coll(st, cs);
                        if r is Ok {
                            let ov = move_op_view(st, name@, op).unwrap();
                            wide::lemma_w_mv(view(st), cs@, fixed, ov, mv_eff(coll_view(st.collections@[cs]), ov), r.unwrap()@);
                        }
                    },
                    CollectionMetaOperations::SetShardReplicaState(op) => {
                        let cs = resolve(st, op.collection_name@);
                        lemma_collections_view(st.collections@, cs);
                        lemma_view_coll(st, cs);
                        if r is Ok {
                            let sv = rstate_view(op.state);
                            wide::lemma_w_set(view(st), cs@, d, fixed, op.shard_id, op.peer_id, sv, opt_rstate_view(op.from_state),
                                set_eff(coll_view(st.collections@[cs]), op.shard_id, op.peer_id, sv), r.unwrap()@);
                        }
                    },
                    CollectionMetaOperations::UpdateCollection(op) => {
                        let cs = resolve(st, op.collection_name@);
                        lemma_collections_view(st.collections@, cs);
                        lemma_view_coll(st, cs);
                        if r is Ok {
                            let ch = op.shard_replica_changes.unwrap()@[0];
                            wide::lemma_w_rm(view(st), cs@, d, change_shard(ch), change_peer(ch), coll_view(st.collections@[cs]), r.unwrap()@);
                        }
                    },
                    _ => {},
                }
            }
        }
        r
    }
}

/// Node-local values operations read.
///
/// These come from this node's config, not from consensus, so two peers can read different values
/// for the same operation. Values scraped from `StorageConfig` keep the names they have there.
#[derive(Clone, Debug, PartialEq)]
pub struct NodeContext {
    pub peer_id: PeerId,
    pub is_distributed: bool,
    /// Collection defaults from this node's storage config
    pub collection_defaults: Option<CollectionConfigDefaults>,
    /// Transfer method this node picks when an operation does not name one
    pub default_shard_transfer_method: Option<ShardTransferMethod>,
    pub max_collections: Option<usize>,
    pub wal: WalConfig,
    pub optimizers: OptimizersConfig,
    pub optimizers_overwrite: Option<OptimizersConfigDiff>,
    pub hnsw_index: HnswConfig,
    pub payload: Option<PayloadStorageParams>,
    /// Mirrors the deprecated storage config flag of the same name, which `payload` overrides
    pub on_disk_payload: bool,
}

impl NodeContext {
    /// Shards a new collection starts with.
    ///
    /// The proposer picks them and the operation carries them. An operation proposed without a
    /// distribution comes from a single node, which puts every shard on itself.
    #[verifier::external_body] // [QD2-b] not yet verified
    pub fn shard_distribution(
        &self,
        op: &CreateCollectionOperation,
    ) -> (r: Vec<(ShardId, Vec<PeerId>)>)
        ensures op.distribution is Some ==> r@ == op.distribution.unwrap().distribution@, // [QD3-3] the proposer's
    {
        if let Some(distribution) = op.distribution() {
            return distribution.distribution.clone();
        }

        match op.create_collection.sharding_method.unwrap_or_default() {
            ShardingMethod::Auto => {
                let shard_number = op.create_collection.shard_number.or_else(|| {
                    let defaults = self.collection_defaults.as_ref()?;
                    Some(defaults_shard_number(defaults)) // [port, QT6] `defaults.get_shard_number(1, 1)`
                });

                (0..shard_number.unwrap_or(1))
                    .map(|shard_id| (shard_id, vec![self.peer_id]))
                    .collect()
            }

            // Custom sharding creates shards with the shard key, not with the collection
            ShardingMethod::Custom => Vec::new(),
        }
    }

    /// Resolve the config of a new collection from the operation and this node's defaults.
    ///
    /// `shards` is how many shards the collection starts with, which auto sharding stores as the
    /// shard number when the operation names none.
    // [port, QT6] configuration resolution (defaults merging over opaque configuration types): trusted
    #[verifier::external_body]
    pub fn collection_config(
        &self,
        op: &CreateCollection,
        shards: usize,
    ) -> (r: Result<CollectionConfigInternal, StorageError>)
        ensures
            r == spec_collection_config(ctx_shared(*self), *op, shards), // [QD4-2] a function of its inputs; [QD5c-3] not of `peer_id`
            // [QD12-4] the new collection's sharding method is the operation's
            r is Ok ==> r.unwrap().params.sharding_method == op.sharding_method,
    {
        node_collection_config(self, op, shards)
    }
}

/// [QD4-2] What `NodeContext::collection_config` returns: a function of the node's context, the operation and the
/// shard count (the configuration merging stays opaque).
/// [QD5c-3] A node's context without its `peer_id`: what L5's premise says every peer shares.
pub open spec fn ctx_shared(context: NodeContext) -> NodeContext {
    NodeContext { peer_id: 0, ..context }
}

pub uninterp spec fn spec_collection_config(context: NodeContext, op: CreateCollection, shards: usize)
    -> Result<CollectionConfigInternal, StorageError>;

/// Ordered storage actions and the response returned after they complete
#[derive(Clone, Debug, PartialEq)]
pub struct Plan {
    pub actions: Vec<Action>,
    pub result: bool,
}

} // verus!
