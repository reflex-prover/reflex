//! [QD2-c] lib/storage/src/content_manager/consensus_state_machine/state/plan.rs at the pin. Every function starts as
//! `external_body` (compiled, trusted) and is verified one at a time (port-audit.md §4).
#![allow(unused_imports, unused_variables, unused_mut)]
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::num::NonZeroU32;
use vstd::prelude::*;
use vstd::std_specs::iter::IteratorSpec; // [QD18] `remaining` of the std iterators the loops run over

use crate::ports::qdrant::deps::*;
use crate::ports::qdrant::ops::*;
use crate::ports::qdrant::support_specs::*;
use crate::ports::qdrant::csm::action::*;
use crate::ports::qdrant::csm::state::ClusterState;
use crate::ports::qdrant::csm::{NodeContext, Plan};
use crate::ports::qdrant::csm::aliases::apply_alias_actions;
use crate::ports::qdrant::log;
use crate::ports::qdrant::couple::*;
use crate::ports::qdrant::reshard::*;
use crate::ports::qdrant::replay::*;
use crate::ports::qdrant::keys::*; // [QD19]
use crate::protocol::Qdrant::actions as qa;
use crate::protocol::Qdrant::model as qm;
use crate::protocol::Qdrant::types as qt;
use crate::protocol::Qdrant::safety as qs;

verus! {

broadcast use {vstd::std_specs::hash::group_hash_axioms, crate::ports::qdrant::support_specs::axiom_qdrant_keys,
    crate::ports::qdrant::support_specs::group_string_keys, crate::ports::hash_wf::group_tables_wf}; // group_tables_wf: [trusted, Verus 0.2026.12] see ports/hash_wf.rs

type Actions = Vec<Action>;

/// [QD2-c] An action that creates or drops a collection.
pub open spec fn creates_or_drops(a: Action) -> bool {
    a is CreateCollection || a is DropCollection
}

/// [QD2-c] No action of `acts` creates or drops a collection: applying them keeps which collections exist.
pub open spec fn keeps_collections(acts: Seq<Action>) -> bool {
    forall|i: int| 0 <= i < acts.len() ==> !creates_or_drops(#[trigger] acts[i])
}

#[derive(Copy, Clone, Debug, Default)]
struct AbortReshardingScope {
    skip_replica: Option<(ShardId, PeerId)>,
    skip_transfer: Option<ShardTransferKey>,
}

#[derive(Clone, Copy, Debug, Default)]
struct AbortTransferScope {
    skip_replica: Option<(ShardId, PeerId)>,
}

impl ClusterState {
    /// One action: `Collection::new` saves the config as its last step, and a collection whose
    /// config is missing does not load, so creation is atomic already.
    ///
    /// The config is resolved here, from the operation and node-local defaults, because
    /// `TableOfContent::create_collection` resolves it before it writes anything.
    pub fn plan_create_collection(
        &self,
        context: &NodeContext,
        op: &CreateCollectionOperation,
    ) -> (r: StorageResult<Actions>)
        ensures
            // [QD3-3] a proposer-placed collection, under the premises: the model's creation
            r is Ok && create_op_view(*op) is Some && premises(*self, create_op_view(*op).unwrap())
                ==> refines(*self, create_op_view(*op).unwrap(), r.unwrap()@),
            // [QD4-2] for P1: when it is accepted (a function of the state, the context and the operation), and
            // what it does
            op.distribution is Some ==> (r is Ok <==> create_accepts(*self, *context, *op)),
            r is Ok ==> !self.collections@.contains_key(op.collection_name),
            r is Ok && op.distribution is Some ==> r.unwrap()@.len() == 1 && in_slice(r.unwrap()@)
                && strip(acts_view(r.unwrap()@)) == create_acts(*op),
            r is Ok ==> keeps_aliases_and_peers(r.unwrap()@), // [QD5a-2]
    {
        let collection = &op.collection_name;

        if self.has_collection(collection) {
            return Err(err_collection_exists(collection)); // [port, QT17]
        }

        if let Some(max_collections) = context.max_collections { // [port, QT10] a let chain, nested
            if self.collections.len() >= max_collections {
                return Err(err_max_collections(collection, max_collections)); // [port, QT17]
            }
        }

        if self.aliases.get(collection).is_some() {
            return Err(err_alias_exists(collection)); // [port, QT17]
        }

        let distribution = context.shard_distribution(op);
        let config = context.collection_config(&op.create_collection, distribution.len())?;
        let ghost d = distribution@;

        // Every replica of a new collection starts `Initializing`, and the peer that has a local
        // one proposes `SetShardReplicaState` once the shard is built
        let shards = initializing_shards(distribution); // [port, QT8] `.into_iter().map(..).collect()`

        let state = State {
            config,
            shards,
            resharding: None,
            transfers: Default::default(),
            // Shard keys are set up after the collection is created
            // [port, QT16] `Default::default()`: the derived default, written out
            shards_key_mapping: ShardKeyMapping { shard_key_to_shard_ids: std::collections::HashMap::new() },
            payload_index_schema: Default::default(),
        };
        proof { // [QD3-3]
            if create_op_view(*op) is Some && premises(*self, create_op_view(*op).unwrap()) {
                assert(str_key(collection@) == *collection);
                lemma_new_coll(state, d);
                lemma_create_refines(*self, *collection, state, create_op_view(*op).unwrap());
            }
            if op.distribution is Some { // [QD4-2]
                lemma_new_coll(state, d);
                lemma_create_acts(*collection, state, coll_view(state));
            }
        }

        Ok(vec![Action::CreateCollection {
            collection: collection.clone(),
            state: Box::new(state),
        }])
    }

    pub fn plan_delete_collection(&self, op: &DeleteCollectionOperation) -> (r: Actions)
        ensures
            gate_w(*self) ==> refines(*self, qm::Op::DeleteCollection { c: op.0@ }, r@), // [QD3-3], [QD12-5d]
            in_slice(r@) && strip(acts_view(r@)) == seq![qa::Act::DropCollection { c: op.0@ }], // [QD4-2]
            // [QD5c-3] the collection's aliases dropped, the peers' metadata untouched
            aliases_after(self.aliases.0@, r@) == self.aliases.0@.remove_keys(spec_aliases_of(self.aliases.0@, op.0@)),
            metadata_after(self.peer_metadata_by_id@, r@) == self.peer_metadata_by_id@,
    {
        let ghost g0 = view(*self);
        let DeleteCollectionOperation(collection) = op;

        // Collection name is *not* resolved through aliases, `DeleteCollection` must name existing
        // collection directly
        let remove: BTreeSet<_> = aliases_of(&self.aliases, collection); // [port, QT8] `.collection_aliases(collection).collect()`

        // Remove aliases first, then collection itself.
        // Either order is fine, this one simply follows the order `ToC::delete_collection` uses.
        let mut actions = Actions::new();
        proof { lemma_acts_empty(g0, actions@); }

        // Collection without aliases does not produce an empty `UpdateAliases` action
        // (similar to `plan_change_aliases`)
        if !remove.is_empty() {
            let ghost before = actions@;
            actions.push(Action::UpdateAliases {
                set: Default::default(),
                remove,
            });
            proof { lemma_pushed(g0, before, actions@, actions@.last()); }
        }

        // Produce `DropCollection` action, even if collection does not exist:
        // it removes leftover aliases and storage directory
        let ghost before = actions@;
        actions.push(Action::DropCollection {
            collection: collection.clone(),
        });
        proof {
            lemma_pushed(g0, before, actions@, actions@.last());
            assert(strip(acts_view(actions@)) =~= seq![qa::Act::DropCollection { c: op.0@ }]); // [QD4-2]
            // [QD5c-3]
            let al = self.aliases.0@;
            let md = self.peer_metadata_by_id@;
            let rm = spec_aliases_of(al, op.0@);
            assert(actions@.drop_last() =~= before);
            assert(aliases_after(al, actions@) == aliases_after(al, before));
            assert(metadata_after(md, actions@) == metadata_after(md, before));
            if before.len() > 0 {
                let ua = before[0];
                assert(before.drop_last() =~= Seq::<Action>::empty());
                assert(aliases_after(al, before) == alias_step(aliases_after(al, Seq::<Action>::empty()), ua));
                assert(metadata_after(md, before) == metadata_after(md, Seq::<Action>::empty()));
                assert(ua->UpdateAliases_remove@ == rm);
                assert(ua->UpdateAliases_set@ == Map::<String, CollectionId>::empty());
                assert(al.remove_keys(rm).union_prefer_right(Map::<String, CollectionId>::empty()) =~= al.remove_keys(rm));
            } else {
                assert(before =~= Seq::<Action>::empty());
                assert(rm =~= Set::<String>::empty());
                assert(al.remove_keys(rm) =~= al);
            }
        }

        actions
    }

    pub fn plan_update_collection(
        &self,
        context: &NodeContext,
        op: &UpdateCollectionOperation,
    ) -> (r: StorageResult<Actions>)
        ensures
            // [QD3-3] one replica removal (with any configuration changes), with the cancellation fix, in the first
            // slice, under the premises: the model's removal
            r is Ok && gate_w(*self) && qs::inv(view(*self)) && cancellation_fixed(*self) && update_op_view(*self, *op) is Some
                && op_premises(view(*self), update_op_view(*self, *op).unwrap())
                ==> refines_w(*self, update_op_view(*self, *op).unwrap(), r.unwrap()@),
            // [QD4-2] for P1: one removal with no configuration change, at any state of the slice
            gate(*self) && coll_ok(view(*self), resolve(*self, op.collection_name@)@) && cancellation_fixed(*self)
                && update_is_empty(op.update_collection) && update_op_view(*self, *op) is Some ==> {
                let c = resolve(*self, op.collection_name@)@;
                let ch = op.shard_replica_changes.unwrap()@[0];
                &&& r is Ok <==> remove_accepts(view(*self), c, change_shard(ch), change_peer(ch))
                &&& r is Ok ==> in_slice(r.unwrap()@)
                    && strip(acts_view(r.unwrap()@)) == remove_acts(view(*self), c, change_shard(ch), change_peer(ch))
                    && keeps_aliases_and_peers(r.unwrap()@)
            },
            // [QD5a-3] a configuration change alone plans only local actions
            r is Ok && op.shard_replica_changes is None ==> all_local(r.unwrap()@)
                && keeps_aliases_and_peers(r.unwrap()@), // [QD5c-3]
            // [QD13-3b] for P3, with moves registered: one removal with no configuration change, from a state that
            // satisfies P2, under the premises
            gate_w(*self) && qs::inv(view(*self)) && cancellation_fixed(*self) && update_is_empty(op.update_collection)
                && update_op_view(*self, *op) is Some && op_premises(view(*self), update_op_view(*self, *op).unwrap()) ==> {
                let ch = op.shard_replica_changes.unwrap()@[0];
                r is Ok <==> remove_accepts_w(view(*self), resolve(*self, op.collection_name@)@, change_shard(ch), change_peer(ch))
            },
            r is Ok ==> keeps_aliases_and_peers(r.unwrap()@),
            r is Ok ==> self.collections@.contains_key(resolve(*self, op.collection_name@)), // [QD17-4d]
            // [QD17-4d] P1 for one removal with no configuration change, with moves registered, under its premise (no
            // ordinary transfer; the replica in no move, or in one, on a shard a scale-up does not fill): when it is
            // accepted, what the plan does, and every crash point a state from which the replay is fine
            gate_w(*self) && cancellation_fixed(*self) && update_is_empty(op.update_collection) && update_op_view(*self, *op) is Some
                && self.collections@.contains_key(resolve(*self, op.collection_name@))
                && rm_pre(coll_view(self.collections@[resolve(*self, op.collection_name@)]),
                    change_shard(op.shard_replica_changes.unwrap()@[0]), change_peer(op.shard_replica_changes.unwrap()@[0])) ==> ({
                let c = resolve(*self, op.collection_name@)@;
                let shard = change_shard(op.shard_replica_changes.unwrap()@[0]);
                let peer = change_peer(op.shard_replica_changes.unwrap()@[0]);
                let goal = rm_eff(coll_view(self.collections@[resolve(*self, op.collection_name@)]), shard, peer);
                &&& r is Ok <==> remove_accepts_w(view(*self), c, shard, peer)
                &&& r is Ok ==> in_slice_w(r.unwrap()@)
                    && qa::apply_all(view(*self), acts_view_w(r.unwrap()@)) == qa::on_coll(view(*self), c, goal)
                    && traj_by(view(*self), c, r.unwrap()@, rm_good(view(*self), c, shard, peer, goal))
            }),
    {
        let ghost g0 = view(*self);
        proof { lemma_collections_view(self.collections@, resolve(*self, op.collection_name@)); } // [QD4-2]
        let UpdateCollectionOperation {
            collection_name,
            update_collection,
            shard_replica_changes,
        } = op;

        let collection = self.resolve_collection(collection_name)?;

        // Validate operation by updating a copy of the config,
        // so that `plan` and `apply_action` are always in sync.
        //
        // `ToC::update_collection` checks the operation with the same call, against a copy of
        // the config it applies nothing to on rejection.
        let mut config = self
            .collection(&collection)
            .expect("collection exists")
            .config
            .clone();

        // One action per diff `apply_collection_config_diffs` applies.
        //
        // Every diff kind is idempotent, except `Metadata` on a collection that has none.
        //
        // The first apply saves the whole payload as-is, `null`s included, because there is
        // nothing to merge it into. A replay then merges the payload into what the first apply
        // saved, and a merge *drops* every key set to `null`.
        //
        // E.g., take `{"a": 1, "b": null}` on a collection without metadata.
        //
        // The first apply saves it whole, leaving `{"a": 1, "b": null}`.
        // A replay merges it into itself, leaving `{"a": 1}`.
        //
        // `replay_may_diverge` in `tests/replay.rs` exempts it.

        let diffs = apply_collection_config_diffs(&mut config, update_collection)?;
        // [port, QT16] `diffs.iter().position(|diff| matches!(..)).unwrap_or(diffs.len())`: a loop
        let mut split: usize = 0;
        while split < diffs.len()
            invariant 0 <= split <= diffs.len(),
            decreases diffs.len() - split,
        {
            if matches!(
                diffs[split],
                CollectionConfigDiff::StrictMode(_) | CollectionConfigDiff::Metadata(_)
            ) {
                break;
            }
            split += 1;
        }
        // [port, QT16] the closure `config_action` and `diffs[..split].iter().map(&config_action).collect()`: a loop
        let mut planned: Actions = Vec::new();
        proof { lemma_acts_empty(g0, planned@); }
        let mut i: usize = 0;
        while i < split
            invariant
                0 <= i <= split <= diffs.len(),
                in_slice(planned@) && qa::apply_all(g0, acts_view(planned@)) == g0, // [QD3-3] configuration only
                diffs@.len() == 0 ==> planned@.len() == 0, // [QD4-2]
                all_local(planned@), // [QD5a-3]
                keeps_aliases_and_peers(planned@), // [QD5c-3]
            decreases split - i,
        {
            let ghost before = planned@;
            planned.push(Action::UpdateCollectionConfig {
                collection: collection.clone(),
                diff: Box::new(diffs[i].clone()),
            });
            proof {
                lemma_pushed(g0, before, planned@, planned@.last());
                lemma_local_push(before, planned@, planned@.last()); // [QD5a-3]
                lemma_keeps_push(before, planned@, planned@.last()); // [QD5c-3]
            }
            i += 1;
        }

        let ghost before = planned@;
        proof { lemma_view_coll(*self, collection); lemma_slice_w(before); } // [QD4-2], [QD12-5f]
        proof { assert(str_key(collection@) == collection); } // [QD17-4d]
        if let Some(changes) = shard_replica_changes {
            let rc = self.plan_replica_changes(context, &collection, changes)?; // [port, QT16] bound to a name
            let ghost rcs = rc@;
            extend_vec(&mut planned, rc); // [port, QT16]
            proof { lemma_keeps_extend(before, rcs); assert(planned@ =~= before + rcs); } // [QD13-3b]
            proof {
                lemma_extended(g0, before, planned@);
                if before.len() == 0 { // [QD4-2] no configuration action before
                    assert(planned@.subrange(0, planned@.len() as int) =~= planned@);
                    assert(planned@ =~= rcs); // [QD17-4d]
                }
                lemma_extended2(g0, before, rcs); // [QD12-5f] the removal's actions may be in the wide scope only
                assert(planned@ =~= before + rcs);
            }
        }
        let ghost gm = qa::apply_all(g0, acts_view(planned@));
        let ghost mid_in_slice = in_slice(planned@);
        let ghost mid = planned@;
        let ghost gmw = qa::apply_all(g0, acts_view_w(planned@));
        let ghost mid_w = in_slice_w(planned@);

        // [port, QT16] `planned.extend(diffs[split..].iter().map(config_action))`: a loop
        let mut i: usize = split;
        while i < diffs.len()
            invariant
                split <= i <= diffs.len(),
                mid_in_slice ==> in_slice(planned@) && qa::apply_all(g0, acts_view(planned@)) == gm, // [QD3-3]
                mid_w ==> in_slice_w(planned@) && qa::apply_all(g0, acts_view_w(planned@)) == gmw, // [QD12-5f]
                diffs@.len() == 0 ==> planned@ == mid, // [QD4-2]
                op.shard_replica_changes is None ==> all_local(planned@), // [QD5a-3]
                keeps_aliases_and_peers(planned@), // [QD5c-3], [QD13-3b]
            decreases diffs.len() - i,
        {
            let ghost before = planned@;
            planned.push(Action::UpdateCollectionConfig {
                collection: collection.clone(),
                diff: Box::new(diffs[i].clone()),
            });
            proof {
                lemma_pushed(g0, before, planned@, planned@.last());
                lemma_pushed_w(g0, before, planned@, planned@.last()); // [QD12-5f]
                if op.shard_replica_changes is None { // [QD5a-3]
                    lemma_local_push(before, planned@, planned@.last());
                }
                lemma_keeps_push(before, planned@, planned@.last()); // [QD5c-3], [QD13-3b]
            }
            i += 1;
        }
        proof {
            if gate_w(*self) && qs::inv(view(*self)) && cancellation_fixed(*self) && update_op_view(*self, *op) is Some
                && op_premises(g0, update_op_view(*self, *op).unwrap()) {
                assert(str_key(collection@) == collection);
                lemma_coll_refines_w(*self, collection, update_op_view(*self, *op).unwrap(), planned@);
            }
        }

        Ok(planned)
    }

    fn plan_replica_changes(
        &self,
        context: &NodeContext,
        collection: &str,
        changes: &[Change],
    ) -> (r: StorageResult<Actions>)
        requires self.collections@.contains_key(str_key(collection@)), // [QD2-c] the `expect`s below
        ensures
            // [QD3-3] one removal, with the cancellation fix, in the first slice, under the premises: the model's
            r is Ok && gate_w(*self) && qs::inv(view(*self)) && changes@.len() == 1 && cancellation_fixed(*self)
                && op_premises(view(*self), qm::Op::RemoveReplica {
                    c: collection@, shard: change_shard(changes@[0]), peer: change_peer(changes@[0]) })
                ==> coll_refines_w(*self, str_key(collection@), qm::Op::RemoveReplica {
                    c: collection@, shard: change_shard(changes@[0]), peer: change_peer(changes@[0]) }, r.unwrap()@),
            // [QD4-2] for P1, at any state of the slice: when one removal is accepted, and what it does
            gate(*self) && coll_ok(view(*self), collection@) && changes@.len() == 1 && cancellation_fixed(*self) ==> {
                let shard = change_shard(changes@[0]);
                let peer = change_peer(changes@[0]);
                &&& r is Ok <==> remove_accepts(view(*self), collection@, shard, peer)
                &&& r is Ok ==> in_slice(r.unwrap()@) && strip(acts_view(r.unwrap()@)) == remove_acts(view(*self), collection@, shard, peer)
                    && keeps_aliases_and_peers(r.unwrap()@)
            },
            // [QD13-3b] for P3, with moves registered: when one removal is accepted, from a state that satisfies P2,
            // under the premises
            gate_w(*self) && qs::inv(view(*self)) && changes@.len() == 1 && cancellation_fixed(*self)
                && op_premises(view(*self), qm::Op::RemoveReplica {
                    c: collection@, shard: change_shard(changes@[0]), peer: change_peer(changes@[0]) })
                ==> (r is Ok <==> remove_accepts_w(view(*self), collection@, change_shard(changes@[0]), change_peer(changes@[0]))),
            r is Ok ==> keeps_aliases_and_peers(r.unwrap()@),
            // [QD17-4d] P1 for one removal with moves registered, under its premise: when it is accepted, what the plan
            // does, and every crash point a state from which the replay is fine
            gate_w(*self) && changes@.len() == 1 && cancellation_fixed(*self)
                && rm_pre(coll_view(self.collections@[str_key(collection@)]), change_shard(changes@[0]), change_peer(changes@[0])) ==> ({
                let shard = change_shard(changes@[0]);
                let peer = change_peer(changes@[0]);
                let goal = rm_eff(coll_view(self.collections@[str_key(collection@)]), shard, peer);
                &&& r is Ok <==> remove_accepts_w(view(*self), collection@, shard, peer)
                &&& r is Ok ==> in_slice_w(r.unwrap()@)
                    && qa::apply_all(view(*self), acts_view_w(r.unwrap()@)) == qa::on_coll(view(*self), collection@, goal)
                    && traj_by(view(*self), collection@, r.unwrap()@, rm_good(view(*self), collection@, shard, peer, goal))
            }),
    {
        let ghost g0 = view(*self);
        let ghost cs = str_key(collection@);
        let ghost coll0 = coll_view(self.collections@[cs]);
        let ghost slice0 = gate_at(*self, str_key(collection@), change_shard(changes@[0]), change_peer(changes@[0])) && qs::inv(view(*self)) && changes@.len() == 1 && cancellation_fixed(*self);
        proof {
            lemma_view_coll(*self, cs);
            assert(cs@ == collection@);
            // [QD12-5d] the narrow scope is this replica's scope
            reveal(touch_free);
            if gate(*self) { lemma_gate_at(*self, cs, change_shard(changes@[0]), change_peer(changes@[0])); }
            if slice0 {
                assert(qs::coll_transfers_ok(coll0));
            }
        }
        // [QD4-2] what the plan needs: the gate, well-formed transfers in this collection, one removal, the fix
        let ghost slice = gate_at(*self, str_key(collection@), change_shard(changes@[0]), change_peer(changes@[0])) && qs::coll_transfers_ok(coll0) && changes@.len() == 1 && cancellation_fixed(*self);
        proof {
            if slice {
                assert(coll_gate_at(self.collections@[cs], change_shard(changes@[0]), change_peer(changes@[0])));
            }
        }
        let state = self.collection(collection).expect("collection exists");
        let fixed_cancellation =
            self.all_peers_at_version(&abort_transfers_on_shard_drop_fix_from_version()); // [port, QT13]
        let mut validated = Vec::with_capacity(changes.len());

        // TODO: Validate each removal against earlier removals in the same batch.
        //
        // Checking each removal against the initial replica set lets a batch remove
        // the last source of truth even though every removal passes validation.
        // [port, QT16] `for change in changes`: by index
        let mut c: usize = 0;
        while c < changes.len()
            invariant
                0 <= c <= changes.len(),
                // [QD3-3] one validated entry per change; the first one's facts
                validated@.len() == c,
                *state == self.collections@[cs],
                c > 0 ==> validated_ok(self.collections@[cs], fixed_cancellation, changes@[0], validated@[0]),
                // [QD4-2] the view, and the first removal's guard
                g0 == view(*self), cs == str_key(collection@), coll0 == coll_view(self.collections@[cs]),
                cs@ == collection@, g0.collections.contains_key(collection@), g0.collections[collection@] == coll0,
                fixed_cancellation == cancellation_fixed(*self),
                c > 0 ==> !(self.collections@[cs].shards@[change_shard(changes@[0])].replicas@.len() == 1
                    || last_source_code(self.collections@[cs].shards@[change_shard(changes@[0])].replicas@, change_peer(changes@[0]))),
            decreases changes.len() - c,
        {
            let Change::Remove(shard_id, peer_id) = changes[c]; // [port, QT14] `let &Change::Remove(..) = change`
            let Some(shard) = state.shards.get(&shard_id) else {
                return Err(err_shard_of_collection_missing(shard_id, collection)); // [port, QT17]
            };
            proof { // [QD4-2] the guard, on the view
                lemma_last_source_view(shard.replicas@, peer_id);
                assert(replicas_view(shard.replicas@).dom() =~= shard.replicas@.dom());
            }

            if !shard.replicas.contains_key(&peer_id) {
                return Err(err_no_replica(peer_id, shard_id)); // [port, QT17]
            }

            if shard.replicas.len() == 1 || is_last_source_of_truth(&shard.replicas, peer_id) {
                return Err(err_must_keep_active(shard_id, peer_id)); // [port, QT17]
            }

            // [port, QT8] `.transfers.iter().filter(..).map(ShardTransfer::key).collect()`
            let mut transfers: Vec<_> = transfers_of_removed_replica(&state.transfers, peer_id, shard_id, fixed_cancellation);
            let ghost unsorted = transfers@;
            sort_transfer_keys(&mut transfers); // [port, QT8] `transfers.sort_by_key(|&key| transfer_sort_key(key))`
            proof { // [QD3-3] the sorted list names the same transfers
                let st = self.collections@[cs];
                assert forall|k: int| 0 <= k < transfers@.len() implies
                    #[trigger] removed_replica_key(st.transfers@, transfers@[k], peer_id, shard_id, fixed_cancellation) by {
                    assert(transfers@.contains(transfers@[k]));
                    let idx = choose|idx: int| 0 <= idx < unsorted.len() && unsorted[idx] == transfers@[k];
                    assert(removed_replica_key(st.transfers@, unsorted[idx], peer_id, shard_id, fixed_cancellation));
                }
                assert forall|t: ShardTransfer| #[trigger] st.transfers@.contains(t)
                    && removed_replica_filter(t, peer_id, shard_id, fixed_cancellation) implies transfers@.contains(spec_key(t)) by {
                    assert(unsorted.contains(spec_key(t)));
                }
            }
            validated.push((shard_id, peer_id, transfers));
            proof {
                if c == 0 {
                    assert(validated@[0] == (shard_id, peer_id, transfers));
                    assert(validated_ok(self.collections@[cs], fixed_cancellation, changes@[0], validated@[0]));
                }
            }
            c += 1;
        }

        let mut planned = self.clone();
        let mut actions = Actions::new();
        proof { lemma_acts_empty(g0, actions@); }
        let ghost shard0 = change_shard(changes@[0]);
        let ghost peer0 = change_peer(changes@[0]);
        // [QD12-5f], [QD12-5g] the case of moves: the removed replica takes part in moves and in nothing else
        // (`touch_ok`); `cm` is what the aborts so far left, `c2m` what they all leave, `fin` the removal's result
        let ghost tm = gate_w(*self) && qs::inv(g0) && changes@.len() == 1 && cancellation_fixed(*self)
            && op_premises(g0, qm::Op::RemoveReplica { c: collection@, shard: shard0, peer: peer0 })
            && touch_ok(coll0, shard0, peer0);
        let ghost mut cm = coll0;
        // [QD13-3b] P3's scope for a removal: the replica is in no move (`slice`) or in moves (`tm`)
        let ghost w3 = (gate_w(*self) && qs::inv(g0) && changes@.len() == 1 && cancellation_fixed(*self)
                && op_premises(g0, qm::Op::RemoveReplica { c: collection@, shard: change_shard(changes@[0]), peer: change_peer(changes@[0]) }));
        proof {
            if w3 {
                reveal(touch_free);
                crate::protocol::Qdrant::p2::lemma_inv_colls(g0);
                assert(qs::coll_transfers_ok(coll0));
                assert(slice || tm);
            }
        }
        // [QD17-4d] P1's wide case: no ordinary transfer; the replica in no move, or in one (`one5`, the move `mv5`),
        // whose abort (`acts5`, done once: `done5`) leaves `c5`
        let ghost p5 = gate_w(*self) && changes@.len() == 1 && cancellation_fixed(*self) && rm_pre(coll0, shard0, peer0);
        let ghost one5 = qm::touched(coll0, shard0, peer0);
        let ghost mv5 = qm::touching(coll0, shard0, peer0);
        let ghost c5 = if one5 { mv_abort_eff(coll0, mv5) } else { coll0 };
        let ghost mut acts5 = Seq::<Action>::empty();
        let ghost mut done5 = false;
        proof {
            if p5 {
                let st0 = self.collections@[cs];
                let keys = validated@[0].2@;
                assert(coll_gate_w(st0));
                assert(fixed_cancellation);
                assert forall|i: int| #![trigger keys[i]] 0 <= i < keys.len() implies replica_key(st0.transfers@, keys[i], peer0, shard0, true) by {
                    assert(removed_replica_key(st0.transfers@, validated@[0].2@[i], peer0, shard0, true));
                    let t = choose|t: ShardTransfer| #[trigger] st0.transfers@.contains(t) && spec_key(t) == validated@[0].2@[i]
                        && removed_replica_filter(t, peer0, shard0, true);
                    assert(replica_filter(t, peer0, shard0, true));
                }
                assert forall|t: ShardTransfer| #[trigger] st0.transfers@.contains(t) && replica_filter(t, peer0, shard0, true)
                    implies keys.contains(spec_key(t)) by {
                    assert(removed_replica_filter(t, peer0, shard0, true));
                }
                if one5 {
                    lemma_rm_listed(st0, shard0, peer0, keys);
                } else {
                    lemma_none_listed(st0, shard0, peer0, true, keys);
                }
                // the guard, on the view
                let rr = st0.shards@[shard0].replicas@;
                lemma_last_source_view(rr, peer0);
                assert(replicas_view(rr).dom() =~= rr.dom());
                assert(remove_accepts(g0, cs@, shard0, peer0));
            }
        }
        let ghost c2m = match qm::abort_touching(coll0, shard0, peer0) { Some(x) => x, None => coll0 };
        let ghost fin = if c2m.shards.contains_key(shard0) { qm::remove_after(c2m, shard0, peer0) } else { c2m };
        proof {
            if tm {
                crate::protocol::Qdrant::p2::lemma_inv_colls(g0);
                assert(crate::protocol::Qdrant::p2::coll_inv(g0.collections[cs@]));
                lemma_on_coll_same(g0, cs@);
                reveal(touch_free);
                let st = self.collections@[cs];
                let keys = validated@[0].2@;
                assert forall|k: int| 0 <= k < keys.len() implies listed_ok(coll0, shard0, peer0, #[trigger] keys[k]) by {
                    assert(removed_replica_key(st.transfers@, validated@[0].2@[k], peer0, shard0, true));
                    let t = choose|t: ShardTransfer| #[trigger] st.transfers@.contains(t) && spec_key(t) == validated@[0].2@[k]
                        && removed_replica_filter(t, peer0, shard0, true);
                    lemma_touch_key(st, shard0, peer0, t);
                }
                assert forall|mv: qt::Move| #![trigger coll0.moves.contains(mv)] coll0.moves.contains(mv) && qm::touches(mv, shard0, peer0)
                    implies named(keys, keys.len() as int, mv) by {
                    lemma_move_pre(st.transfers@, mv);
                    let t = move_pre(st.transfers@, mv);
                    lemma_move_in_view(st, t);
                    assert(removed_replica_filter(t, peer0, shard0, true));
                    assert(keys.contains(spec_key(t)));
                    let k = choose|k: int| 0 <= k < keys.len() && keys[k] == spec_key(t);
                    assert(keys[k].to_shard_id is Some && mkey_view(keys[k]) == mv);
                }
                if qm::involved(coll0, shard0, peer0) {
                    let x = qm::involving(coll0, shard0, peer0);
                    lemma_view_pre(st.transfers@, x);
                    let e = view_pre(st.transfers@, x);
                    lemma_filters(e, peer0, shard0, true);
                    assert(keys.contains(spec_key(e)));
                    let k = choose|k: int| 0 <= k < keys.len() && keys[k] == spec_key(e);
                    assert(keys[k].to_shard_id is None);
                }
                lemma_listing(coll0, shard0, peer0, keys);
            }
        }

        // [port, QT16] `for (shard_id, peer_id, transfers) in validated` and `for key in transfers`: by index
        let mut v: usize = 0;
        while v < validated.len()
            invariant
                0 <= v <= validated.len(),
                planned.collections@.contains_key(str_key(collection@)),
                // [QD17-4d] what the ghost names stand for; the listed names are the one move's
                p5 == (gate_w(*self) && changes@.len() == 1 && cancellation_fixed(*self) && rm_pre(coll0, shard0, peer0)),
                one5 == qm::touched(coll0, shard0, peer0), mv5 == qm::touching(coll0, shard0, peer0),
                c5 == (if one5 { mv_abort_eff(coll0, mv5) } else { coll0 }),
                p5 ==> validated@.len() == 1 && validated@[0].0 == shard0 && validated@[0].1 == peer0 && self.collections@.contains_key(cs)
                    && remove_accepts(g0, cs@, shard0, peer0),
                p5 && !one5 ==> validated@[0].2@.len() == 0,
                p5 && one5 ==> validated@[0].2@.len() >= 1 && set_one(coll0, shard0, peer0)
                    && (forall|k: int| 0 <= k < validated@[0].2@.len() ==> (#[trigger] validated@[0].2@[k]).to_shard_id is Some
                        && mkey_view(validated@[0].2@[k]) == mv5)
                    && (exists|e: ShardTransfer| #[trigger] self.collections@[cs].transfers@.contains(e) && spec_key(e) == validated@[0].2@[0]),
                p5 && v == 0 ==> !done5 && planned == *self && actions@.len() == 0,
                p5 && v > 0 ==> remove_accepts_w(g0, cs@, shard0, peer0) && in_slice_w(actions@)
                    && qa::apply_all(g0, acts_view_w(actions@)) == qa::on_coll(g0, cs@, rm_eff(coll0, shard0, peer0))
                    && traj_by(g0, cs@, actions@, rm_good(g0, cs@, shard0, peer0, rm_eff(coll0, shard0, peer0))),
                // [QD12-5f] what the ghost names stand for
                c2m == (match qm::abort_touching(coll0, shard0, peer0) { Some(x) => x, None => coll0 }),
                fin == (if c2m.shards.contains_key(shard0) { qm::remove_after(c2m, shard0, peer0) } else { c2m }),
                // [QD12-5f], [QD12-5g] the replica's moves: the listed names are theirs
                tm ==> validated@.len() == 1 && validated@[0].0 == shard0 && validated@[0].1 == peer0
                    && touch_listing(coll0, shard0, peer0, validated@[0].2@) && crate::protocol::Qdrant::p2::coll_inv(coll0)
                    && (coll0.resharding is Some ==> abort_wf(coll0, coll0.resharding.unwrap().k))
                    && self.collections@.contains_key(cs),
                tm ==> forall|k: int| 0 <= k < validated@[0].2@.len()
                    ==> #[trigger] removed_replica_key(self.collections@[cs].transfers@, validated@[0].2@[k], peer0, shard0, true),
                tm ==> gate_w(planned) && in_slice_w(actions@) && view(planned) == qa::apply_all(g0, acts_view_w(actions@)),
                tm && v == 0 ==> planned == *self && actions@.len() == 0 && cm == coll0,
                keeps_aliases_and_peers(actions@), tm ==> qm::touched(coll0, shard0, peer0), // [QD13-3b]
                w3 == (gate_w(*self) && qs::inv(g0) && changes@.len() == 1 && cancellation_fixed(*self)
                        && op_premises(g0, qm::Op::RemoveReplica { c: collection@, shard: change_shard(changes@[0]), peer: change_peer(changes@[0]) })),
                w3 ==> slice || tm, shard0 == change_shard(changes@[0]) && peer0 == change_peer(changes@[0]), // [QD13-3b]
                tm && v > 0 ==> stage_ok(coll0), // [QD13-3b] the move's abort was accepted
                tm && v > 0 ==> view(planned) == qa::on_coll(g0, cs@, fin)
                    && qm::abort_touching(coll0, shard0, peer0) == Some(c2m),
                // [QD4-2] the guard passed; the actions so far
                cs@ == collection@, g0.collections.contains_key(collection@), g0.collections[collection@] == coll0,
                slice ==> !(self.collections@[cs].shards@[shard0].replicas@.len() == 1
                    || last_source_code(self.collections@[cs].shards@[shard0].replicas@, peer0)),
                slice && v > 0 ==> strip(acts_view(actions@)) == remove_acts(g0, collection@, shard0, peer0)
                    && keeps_aliases_and_peers(actions@),
                // [QD3-3] the one removal of the slice: its transfers aborted, then the replica removed
                g0 == view(*self), cs == str_key(collection@), coll0 == coll_view(self.collections@[cs]),
                validated@.len() == changes@.len(),
                slice == (gate_at(*self, str_key(collection@), change_shard(changes@[0]), change_peer(changes@[0])) && qs::coll_transfers_ok(coll0) && changes@.len() == 1 && cancellation_fixed(*self)),
                slice ==> coll_gate_at(self.collections@[cs], change_shard(changes@[0]), change_peer(changes@[0])) && qs::coll_transfers_ok(coll0) && fixed_cancellation,
                slice ==> shard0 == change_shard(changes@[0]) && peer0 == change_peer(changes@[0]),
                slice ==> validated_ok(self.collections@[cs], fixed_cancellation, changes@[0], validated@[0]),
                slice ==> gate_at(planned, cs, shard0, peer0) && in_slice(actions@) && view(planned) == qa::apply_all(g0, acts_view(actions@)),
                slice && v == 0 ==> planned == *self && actions@.len() == 0,
                slice && v > 0 ==> view(planned) == qa::on_coll(g0, cs@, qm::remove_after(coll0, shard0, peer0)),
            decreases validated.len() - v,
        {
            let shard_id = validated[v].0;
            let peer_id = validated[v].1;
            proof {
                if tm { lemma_on_coll_same(g0, cs@); }
                if slice {
                    lemma_at(self.collections@[cs], shard0, peer0); // [QD12-5d]
                    // the keys the removal aborts are those of the transfers the replica takes part in
                    let st = self.collections@[cs];
                    assert forall|k: int| 0 <= k < validated@[0].2@.len()
                        implies #[trigger] involving_key(st, validated@[0].2@[k], shard0, peer0) by {
                        assert(removed_replica_key(st.transfers@, validated@[0].2@[k], peer0, shard0, true));
                        let t = choose|t: ShardTransfer| #[trigger] st.transfers@.contains(t) && spec_key(t) == validated@[0].2@[k]
                            && removed_replica_filter(t, peer0, shard0, true);
                        lemma_filters(t, peer0, shard0, true);
                    }
                }
            }
            let mut t: usize = 0;
            while t < validated[v].2.len()
                invariant
                    0 <= v < validated.len(),
                    0 <= t <= validated@[v as int].2.len(),
                    planned.collections@.contains_key(str_key(collection@)),
                    // [QD17-4d] what the ghost names stand for; the listed names are the one move's
                    p5 == (gate_w(*self) && changes@.len() == 1 && cancellation_fixed(*self) && rm_pre(coll0, shard0, peer0)),
                    one5 == qm::touched(coll0, shard0, peer0), mv5 == qm::touching(coll0, shard0, peer0),
                    c5 == (if one5 { mv_abort_eff(coll0, mv5) } else { coll0 }),
                    p5 ==> validated@.len() == 1 && validated@[0].0 == shard0 && validated@[0].1 == peer0 && self.collections@.contains_key(cs)
                        && remove_accepts(g0, cs@, shard0, peer0),
                    p5 && !one5 ==> validated@[0].2@.len() == 0,
                    p5 && one5 ==> validated@[0].2@.len() >= 1 && set_one(coll0, shard0, peer0)
                        && (forall|k: int| 0 <= k < validated@[0].2@.len() ==> (#[trigger] validated@[0].2@[k]).to_shard_id is Some
                            && mkey_view(validated@[0].2@[k]) == mv5)
                        && (exists|e: ShardTransfer| #[trigger] self.collections@[cs].transfers@.contains(e) && spec_key(e) == validated@[0].2@[0]),
                    p5 ==> v == 0 && shard_id == shard0 && peer_id == peer0,
                    p5 && !done5 ==> planned == *self && actions@.len() == 0,
                    p5 && t > 0 ==> done5,
                    p5 && done5 ==> one5 && actions@ == acts5 && in_slice_w(acts5) && gate_w(planned)
                        && view(planned) == qa::on_coll(g0, cs@, c5) && qa::apply_all(g0, acts_view_w(acts5)) == qa::on_coll(g0, cs@, c5)
                        && stage_ok(coll0) && (coll0.resharding is Some ==> abort_live(coll0, coll0.resharding.unwrap().k))
                        && traj_by(g0, cs@, acts5, mv_abort_pt(coll0, mv5)),
                    // [QD12-5f] what the ghost names stand for
                    c2m == (match qm::abort_touching(coll0, shard0, peer0) { Some(x) => x, None => coll0 }),
                    fin == (if c2m.shards.contains_key(shard0) { qm::remove_after(c2m, shard0, peer0) } else { c2m }),
                    // [QD12-5f], [QD12-5g] the replica's moves: the listed names are theirs; `cm` is what the aborts so far left
                    tm ==> validated@.len() == 1 && validated@[0].0 == shard0 && validated@[0].1 == peer0
                        && touch_listing(coll0, shard0, peer0, validated@[0].2@) && crate::protocol::Qdrant::p2::coll_inv(coll0)
                        && (coll0.resharding is Some ==> abort_wf(coll0, coll0.resharding.unwrap().k))
                        && self.collections@.contains_key(cs),
                    tm ==> forall|k: int| 0 <= k < validated@[0].2@.len()
                        ==> #[trigger] removed_replica_key(self.collections@[cs].transfers@, validated@[0].2@[k], peer0, shard0, true),
                    tm ==> gate_w(planned) && in_slice_w(actions@) && view(planned) == qa::apply_all(g0, acts_view_w(actions@)),
                    tm ==> v == 0 && shard_id == shard0 && peer_id == peer0,
                    tm ==> cm == mixed_n(coll0, validated@[0].2@, t as int, ord_key(coll0, shard0, peer0), Some((shard0, peer0)))
                        && view(planned) == qa::on_coll(g0, cs@, cm)
                        && crate::protocol::Qdrant::p2::coll_inv(aborted_n(coll0, validated@[0].2@, t as int)),
                    tm && t == 0 ==> planned == *self,
                    keeps_aliases_and_peers(actions@), tm ==> qm::touched(coll0, shard0, peer0), // [QD13-3b]
                    w3 == (gate_w(*self) && qs::inv(g0) && changes@.len() == 1 && cancellation_fixed(*self)
                            && op_premises(g0, qm::Op::RemoveReplica { c: collection@, shard: change_shard(changes@[0]), peer: change_peer(changes@[0]) })),
                    w3 ==> slice || tm, shard0 == change_shard(changes@[0]) && peer0 == change_peer(changes@[0]), // [QD13-3b]
                    tm && any_move(validated@[0].2@, t as int) ==> stage_ok(coll0), // [QD13-3b]
                    tm && any_move(validated@[0].2@, t as int) ==> aborted_n(coll0, validated@[0].2@, t as int).resharding is None
                        && (coll0.resharding is Some ==> qm::abort_resharding(coll0, None) is Some),
                    // [QD4-2] the actions so far are the abort
                    cs@ == collection@, g0.collections.contains_key(collection@), g0.collections[collection@] == coll0,
                    slice && t > 0 ==> strip(acts_view(actions@))
                        == abort_acts(coll0, cs@, qm::involving(coll0, shard0, peer0), Some((shard0, peer0)))
                        && keeps_aliases_and_peers(actions@),
                    // [QD3-3] at most one transfer is aborted: the one the replica takes part in
                    g0 == view(*self), cs == str_key(collection@), coll0 == coll_view(self.collections@[cs]),
                    validated@.len() == changes@.len(),
                    slice == (gate_at(*self, str_key(collection@), change_shard(changes@[0]), change_peer(changes@[0])) && qs::coll_transfers_ok(coll0) && changes@.len() == 1 && cancellation_fixed(*self)),
                    slice ==> v == 0 && shard_id == shard0 && peer_id == peer0,
                    slice ==> coll_gate_at(self.collections@[cs], change_shard(changes@[0]), change_peer(changes@[0])) && qs::coll_transfers_ok(coll0) && fixed_cancellation,
                    slice ==> shard0 == change_shard(changes@[0]) && peer0 == change_peer(changes@[0]),
                    slice ==> validated_ok(self.collections@[cs], fixed_cancellation, changes@[0], validated@[0]),
                    slice ==> forall|k: int| 0 <= k < validated@[0].2@.len()
                        ==> #[trigger] involving_key(self.collections@[cs], validated@[0].2@[k], shard0, peer0),
                    slice ==> gate_at(planned, cs, shard0, peer0) && in_slice(actions@) && view(planned) == qa::apply_all(g0, acts_view(actions@)),
                    slice && t == 0 ==> planned == *self && actions@.len() == 0,
                    slice && t > 0 ==> view(planned)
                        == qa::on_coll(g0, cs@, qm::abort_involving(coll0, shard0, peer0, Some((shard0, peer0))))
                        && !qm::involved(coll_view(planned.collections@[cs]), shard0, peer0),
                decreases validated@[v as int].2.len() - t,
            {
                let key = validated[v].2[t];
                let transfer = transfer_by_key(
                    planned.collection(collection).expect("collection exists"),
                    key,
                );

                if transfer.is_none() {
                    proof { // [QD17-4d] the first listed name is registered; after its abort the others are passed over
                        if p5 && !done5 {
                            assert(key == validated@[0].2@[0]);
                            assert(false);
                        }
                    }
                    proof { // [QD12-5f] the first name is registered
                        if tm { // [QD12-5g], [QD12-5h] a name an abort before it unregistered: passed over
                            let keys = validated@[0].2@;
                            let tk = ord_key(coll0, shard0, peer0);
                            let ts = planned.collections@[cs].transfers@;
                            assert(key == keys[t as int]);
                            lemma_view_coll(planned, cs);
                            assert(coll_view(planned.collections@[cs]) == cm);
                            lemma_mixed_wf(coll0, shard0, peer0, keys, t as int, Some((shard0, peer0)));
                            if key.to_shard_id is Some {
                                if cm.moves.contains(mkey_view(key)) {
                                    lemma_move_pre(ts, mkey_view(key));
                                    let u = move_pre(ts, mkey_view(key));
                                    lemma_move_in_view(planned.collections@[cs], u);
                                    assert(spec_key(u) == key);
                                    assert(false);
                                }
                                lemma_touch_skip(coll0, keys, t as int, tk, Some((shard0, peer0)));
                            } else {
                                if !ord_done(keys, t as int) {
                                    let x = qm::involving(coll0, shard0, peer0);
                                    assert(cm.transfers.contains(x) && x.key() == key_view(key));
                                    lemma_view_pre(ts, x);
                                    let e = view_pre(ts, x);
                                    assert(spec_key(e) == key);
                                    assert(false);
                                }
                                lemma_ord_step(coll0, keys, t as int, tk, Some((shard0, peer0)));
                            }
                        }
                    }
                    proof { // [QD3-3] the first key names a registered transfer
                        if slice && t == 0 {
                            assert(involving_key(self.collections@[cs], validated@[0].2@[0], shard0, peer0));
                            let u = choose|u: ShardTransfer| #[trigger] self.collections@[cs].transfers@.contains(u)
                                && spec_key(u) == key && transfer_view(u).involves(shard0, peer0);
                            assert(planned.collections@[cs].transfers@.contains(u));
                            assert(false);
                        }
                    }
                    t += 1;
                    continue;
                }
                proof { // [QD3-3] a later key names no registered transfer
                    if slice {
                        lemma_at(self.collections@[cs], shard0, peer0); // [QD12-5d]
                        assert(involving_key(self.collections@[cs], validated@[0].2@[t as int], shard0, peer0));
                        let u = choose|u: ShardTransfer| #[trigger] self.collections@[cs].transfers@.contains(u)
                            && spec_key(u) == key && transfer_view(u).involves(shard0, peer0);
                        assert(ordinary(u) && key.to_shard_id is None); // [QD12-5d]
                        if t > 0 {
                            lemma_no_second(planned.collections@[cs], self.collections@[cs], shard0, peer0, key);
                        }
                    }
                }

                proof { // [QD12-5f] the move is aborted once: after that its name is registered no more
                    if tm { // [QD12-5g], [QD12-5h] a registered name: aborted from what the aborts before it left
                        let keys = validated@[0].2@;
                        let tk = ord_key(coll0, shard0, peer0);
                        assert(key == keys[t as int]);
                        let u = *transfer.unwrap();
                        lemma_view_coll(planned, cs);
                        assert(coll_view(planned.collections@[cs]) == cm);
                        lemma_mixed_wf(coll0, shard0, peer0, keys, t as int, Some((shard0, peer0)));
                        if key.to_shard_id is Some {
                            assert(rmove(u));
                            lemma_move_in_view(planned.collections@[cs], u);
                            lemma_abort_move_free(view(planned), cs@, mkey_view(key));
                            // [QD13-3b] the abort is rejected only where the resharding of the start state cannot be aborted
                            if !any_move(keys, t as int) { assert(cm.resharding == coll0.resharding); }
                        } else {
                            assert(ordinary(u));
                            lemma_transfer_in_view(planned.collections@[cs], u);
                            assert(key_view(key) == tk);
                            if ord_done(keys, t as int) {
                                lemma_ord_gone(coll0, keys, t as int, tk, Some((shard0, peer0)));
                                assert(false);
                            }
                        }
                    }
                }
                proof { // [QD17-4d] the move is aborted once: after that its name is registered no more
                    if p5 {
                        let u = *transfer.unwrap();
                        lemma_view_coll(planned, cs);
                        assert(key == validated@[0].2@[t as int] && key.to_shard_id is Some && mkey_view(key) == mv5);
                        assert(coll0.moves.contains(mv5) && qm::touches(mv5, shard0, peer0));
                        if done5 {
                            assert(coll_gate_w(planned.collections@[cs]));
                            assert(rmove(u));
                            lemma_move_in_view(planned.collections@[cs], u);
                            assert(qa::on_coll(g0, cs@, c5).collections[cs@] == c5);
                            assert(false);
                        }
                        assert(fit(coll0));
                        if coll0.resharding is Some {
                            assert(coll0.resharding.unwrap().k == rkey_view(spec_rkey(self.collections@[cs].resharding.unwrap())));
                        }
                    }
                }
                proof { // [QD13-3b] the name is registered: the abort is rejected only where a move's abort finds the
                    // resharding of the start state past the stage where it can be aborted
                    assert(planned.collections@[cs].transfers@.contains(*transfer.unwrap()) && spec_key(*transfer.unwrap()) == key);
                    if w3 {
                        assert(gate_w(planned));
                        if slice { assert(key.to_shard_id is None); }
                        if tm && key.to_shard_id is Some && planned.collections@[cs].resharding is Some {
                            let keys = validated@[0].2@;
                            lemma_view_coll(planned, cs);
                            assert(cm.resharding is Some);
                            assert(!any_move(keys, t as int));
                            assert(cm.resharding == coll0.resharding);
                            let k = rkey_view(spec_rkey(planned.collections@[cs].resharding.unwrap()));
                            assert(cm.resharding.unwrap().k == k);
                            assert(rs_coll_accepts(cm, qm::Op::AbortResharding { c: cs@, k }) == stage_ok(coll0));
                        }
                    }
                }
                let abort = planned.plan_abort_transfer_scoped(
                    context,
                    collection.to_owned(), // [port, QT14] `collection.into()`
                    key,
                    AbortTransferScope {
                        skip_replica: Some((shard_id, peer_id)),
                    },
                )?;
                let ghost abt = abort@;
                let ghost before = actions@;
                proof {
                    if slice {
                        lemma_at(self.collections@[cs], shard0, peer0); // [QD12-5d]
                        lemma_first_abort(self.collections@[cs], shard0, peer0, key, Some((shard0, peer0)));
                    }
                    if tm {
                        let keys = validated@[0].2@;
                        let tk = ord_key(coll0, shard0, peer0);
                        if ord_done(keys, t as int) {
                            let j = choose|j: int| 0 <= j < t && (#[trigger] keys[j]).to_shard_id is None;
                            assert(qm::involved(coll0, shard0, peer0));
                        }
                        if key.to_shard_id is Some {
                            let mop = qm::Op::AbortMove { c: cs@, mv: mkey_view(key) };
                            assert(mv_refines(planned, cs, mop, abt));
                            assert(qm::move_step(cm, mop) is Some);
                            lemma_touch_step(coll0, cs@, shard0, peer0, keys, t as int, Some((shard0, peer0)));
                            assert(stage_ok(coll0)); // [QD13-3b]
                        } else {
                            lemma_ord_step(coll0, keys, t as int, tk, Some((shard0, peer0)));
                            lemma_slice_w(abt);
                        }
                    }
                }
                apply_actions(&mut planned, &abort);
                extend_vec(&mut actions, abort); // [port, QT16] `actions.extend(abort)`
                proof { lemma_keeps_extend(before, abt); assert(actions@ =~= before + abt); } // [QD13-3b]
                proof { // [QD17-4d] the move's abort: its crash points as they are
                    if p5 {
                        assert(actions@ =~= abt);
                        acts5 = actions@;
                        done5 = true;
                        assert(stage_ok(coll0));
                    }
                }
                proof {
                    if slice {
                        lemma_at(self.collections@[cs], shard0, peer0); // [QD12-5d]
                        assert(actions@.subrange(0, actions@.len() as int) =~= actions@);
                        lemma_view_coll(planned, cs);
                        // [QD12-5d] the abort leaves the moves alone
                        crate::protocol::Qdrant::p2::lemma_abort_involving_frame(coll0, shard0, peer0, Some((shard0, peer0)));
                    }
                    if tm { // [QD12-5f] the move's abort, from what the aborts before it left
                        lemma_extended2(g0, before, abt);
                        assert(actions@ =~= before + abt);
                        let nxt = mixed_n(coll0, validated@[0].2@, t as int + 1, ord_key(coll0, shard0, peer0), Some((shard0, peer0)));
                        lemma_on_coll_twice(g0, cs@, cm, nxt);
                        cm = nxt;
                        lemma_view_coll(planned, cs);
                    }
                }
                t += 1;
            }
            proof {
                if tm { // [QD12-5g] every move of the replica aborted: the model's `abort_touching`
                    lemma_touch_all(coll0, shard0, peer0, validated@[0].2@, Some((shard0, peer0)));
                    assert(cm == qm::abort_involving(c2m, shard0, peer0, Some((shard0, peer0))));
                    // [QD13-3b] the replica takes part in a move, so a move's abort was planned
                    assert(any_move(validated@[0].2@, validated@[0].2@.len() as int)) by {
                        reveal(touch_free);
                        let mv0 = qm::touching(coll0, shard0, peer0);
                        assert(coll0.moves.contains(mv0) && qm::touches(mv0, shard0, peer0));
                        assert(named(validated@[0].2@, validated@[0].2@.len() as int, mv0));
                    }
                }
                if slice {
                    lemma_at(self.collections@[cs], shard0, peer0); // [QD12-5d]
                    if validated@[0].2@.len() == 0 {
                        let st = self.collections@[cs];
                        assert forall|x: ShardTransfer| #[trigger] st.transfers@.contains(x) && transfer_view(x).involves(shard0, peer0)
                            implies validated@[0].2@.contains(spec_key(x)) by {
                            lemma_filters(x, peer0, shard0, true);
                        }
                        lemma_none_involved(st, shard0, peer0, validated@[0].2@);
                        lemma_on_coll_same(g0, cs@);
                    } else { // [QD4-2] the replica takes part in a transfer
                        let st = self.collections@[cs];
                        assert(involving_key(st, validated@[0].2@[0], shard0, peer0));
                        let x = choose|x: ShardTransfer| #[trigger] st.transfers@.contains(x)
                            && spec_key(x) == validated@[0].2@[0] && transfer_view(x).involves(shard0, peer0);
                        lemma_transfer_in_view(st, x);
                        assert(coll0.transfers.contains(transfer_view(x)) && transfer_view(x).involves(shard0, peer0));
                    }
                }
            }

            let remove = Action::RemoveReplica {
                collection: collection.to_owned(), // [port, QT14] `collection.into()`
                shard_id,
                peer_id,
            };
            let ghost gp = view(planned);
            let ghost before = actions@;
            planned.apply_action(&remove);
            actions.push(remove);
            proof { lemma_keeps_push(before, actions@, actions@.last()); } // [QD13-3b]
            proof { // [QD17-4d] the removal after what was aborted, if anything
                if p5 {
                    let goal = rm_eff(coll0, shard0, peer0);
                    let q = rm_good(g0, cs@, shard0, peer0, goal);
                    assert(remove_accepts_w(g0, cs@, shard0, peer0));
                    if one5 {
                        assert(done5);
                        lemma_rm_move_traj(g0, cs@, coll0, shard0, peer0, before);
                    } else {
                        lemma_start2(g0, cs@, before);
                        lemma_rm_points(g0, cs@, coll0, shard0, peer0);
                        lemma_by_start(g0, cs@, before, q);
                    }
                    lemma_step2(g0, cs@, c5, before, actions@, actions@.last());
                    assert(act_view_w(actions@.last()) == Some(qa::Act::RemoveReplica { c: cs@, shard: shard0, peer: peer0 }));
                    assert(coll_apply(c5, act_view_w(actions@.last()).unwrap()) == goal);
                    lemma_by_push(g0, cs@, q, goal, before, actions@, actions@.last());
                }
            }
            proof {
                if slice {
                    lemma_at(self.collections@[cs], shard0, peer0); // [QD12-5d]
                    let c1 = qm::abort_involving(coll0, shard0, peer0, Some((shard0, peer0)));
                    assert(gp == qa::on_coll(g0, cs@, c1));
                    lemma_pushed(g0, before, actions@, actions@.last());
                    lemma_on_coll_twice(g0, cs@, c1, qm::drop_replica(c1, shard0, peer0));
                    assert(strip(acts_view(actions@)) =~= remove_acts(g0, collection@, shard0, peer0)); // [QD4-2]
                    // [QD12-5d] the removal leaves the moves alone
                    crate::protocol::Qdrant::p2::lemma_abort_involving_frame(coll0, shard0, peer0, Some((shard0, peer0)));
                    lemma_view_coll(planned, cs);
                    assert(coll_view(planned.collections@[cs]).moves == coll0.moves);
                }
                if tm { // [QD12-5f] the removal, from what the move's abort left
                    assert(shard_id == shard0 && peer_id == peer0);
                    assert(gp == qa::on_coll(g0, cs@, cm));
                    lemma_step2(g0, cs@, cm, before, actions@, actions@.last());
                    lemma_coll_apply(g0, cs@, cm, act_view_w(actions@.last()).unwrap());
                    assert(act_view_w(actions@.last()) == Some(qa::Act::RemoveReplica { c: cs@, shard: shard0, peer: peer0 }));
                    assert(cm.shards.dom() =~= c2m.shards.dom());
                    assert(coll_apply(cm, act_view_w(actions@.last()).unwrap()) == fin);
                }
            }
            v += 1;
        }
        proof {
            let opv = qm::Op::RemoveReplica { c: collection@, shard: change_shard(changes@[0]), peer: change_peer(changes@[0]) };
            if slice && op_premises(g0, opv) {
                lemma_view_coll(*self, cs);
                assert(cs@ == collection@);
                assert(!qm::touched(coll0, shard0, peer0)); // [QD12-5e] the removed replica is in no move
                lemma_slice_w(actions@); // [QD12-5f]
            }
            if tm { // [QD12-5f] the model's removal: the move aborted, then the replica removed
                lemma_view_coll(*self, cs);
                assert(qm::remove_outcome(coll0, shard0, peer0) == Some(fin));
            }
            if slice || tm { // [QD4-2] the guard, on the view; [QD13-3b] with moves registered too
                let rr = self.collections@[cs].shards@[shard0].replicas@;
                lemma_last_source_view(rr, peer0);
                assert(replicas_view(rr).dom() =~= rr.dom());
            }
        }

        Ok(actions)
    }

    pub fn plan_create_named_vector(&self, op: &CreateNamedVector) -> (r: StorageResult<Actions>)
        ensures r is Ok ==> all_local(r.unwrap()@) && keeps_aliases_and_peers(r.unwrap()@), // [QD5a-3, QD5c-3]
    {
        let CreateNamedVector {
            collection_name,
            vector_name,
            config,
        } = op;

        let collection = self.resolve_collection(collection_name)?;

        // Reject vector that already exists with different config.
        //
        // Validate by adding vector to the config, so that `plan` and `apply_action`
        // are always in sync.

        let mut params = self
            .collection(&collection)
            .expect("collection exists")
            .config
            .params
            .clone();

        add_vector_to_config(&mut params, vector_name, config)?;

        Ok(vec![Action::AddNamedVector {
            collection,
            vector_name: vector_name.clone(),
            config: Box::new(config.clone()),
        }])
    }

    pub fn plan_delete_named_vector(&self, op: &DeleteNamedVector) -> (r: StorageResult<Actions>)
        ensures r is Ok ==> all_local(r.unwrap()@) && keeps_aliases_and_peers(r.unwrap()@), // [QD5a-3, QD5c-3]
    {
        let DeleteNamedVector {
            collection_name,
            vector_name,
        } = op;

        let collection = self.resolve_collection(collection_name)?;

        // Deleting vector that does not exist is a no-op, not an error

        Ok(vec![Action::DropNamedVector {
            collection,
            vector_name: vector_name.clone(),
        }])
    }

    #[verifier::external_body] // [QD2-c] not yet verified
    pub fn plan_change_aliases(&self, op: &ChangeAliasesOperation) -> (r: StorageResult<Actions>)
        ensures
            r is Ok ==> all_local(r.unwrap()@), // [QD5a-3, QT19] none or one `UpdateAliases`
            r is Ok ==> forall|i: int| 0 <= i < r.unwrap()@.len() ==> #[trigger] r.unwrap()@[i] is UpdateAliases, // [QD5c-3, QT19]
            r == spec_plan_change_aliases(self.aliases.0@, self.collections@.dom(), *op), // [QD5c-3, QT19] a function of what it reads
    {
        let ChangeAliasesOperation { actions } = op;

        // Validate all `actions` before emitting anything, and emit a single `UpdateAliases`,
        // which the applier writes in one go. So either all `actions` apply, or none of them do.
        //
        // `ToC::update_aliases` runs the same actions against a copy of the mapping it saves
        // once, and owns the function both call.

        let mut aliases = self.aliases.clone();

        apply_alias_actions(&mut aliases, actions, |collection| {
            self.has_collection(collection)
        })?;

        let set: BTreeMap<_, _> = aliases
            .iter()
            .filter(|(alias, collection)| self.aliases.get(alias) != Some(collection))
            .map(|(alias, collection)| (alias.clone(), collection.clone()))
            .collect();

        let remove: BTreeSet<_> = self
            .aliases
            .iter()
            .map(|(alias, _)| alias)
            .filter(|alias| aliases.get(alias).is_none())
            .cloned()
            .collect();

        if set.is_empty() && remove.is_empty() {
            return Ok(Actions::new());
        }

        Ok(vec![Action::UpdateAliases { set, remove }])
    }

    pub fn plan_create_payload_index(&self, op: &CreatePayloadIndex) -> (r: StorageResult<Actions>)
        ensures r is Ok ==> all_local(r.unwrap()@) && keeps_aliases_and_peers(r.unwrap()@), // [QD5a-3, QD5c-3]
    {
        let CreatePayloadIndex {
            collection_name,
            field_name,
            field_schema,
        } = op;

        let collection = self.resolve_collection(collection_name)?;

        Ok(vec![Action::SetPayloadIndex {
            collection,
            field_name: field_name.clone(),
            field_schema: field_schema.clone(),
        }])
    }

    pub fn plan_drop_payload_index(&self, op: &DropPayloadIndex) -> (r: StorageResult<Actions>)
        ensures r is Ok ==> all_local(r.unwrap()@) && keeps_aliases_and_peers(r.unwrap()@), // [QD5a-3, QD5c-3]
    {
        let DropPayloadIndex {
            collection_name,
            field_name,
        } = op;

        let collection = self.resolve_collection(collection_name)?;

        Ok(vec![Action::DropPayloadIndex {
            collection,
            field_name: field_name.clone(),
        }])
    }

    pub fn plan_create_shard_key(
        &self,
        context: &NodeContext,
        op: &CreateShardKey,
    ) -> (r: StorageResult<Actions>)
        ensures
            // [QD19] the model's `CreateShardKey`, under the premises (`keys.rs`)
            r is Ok && create_key_pre(*self, context.is_distributed, *op)
                ==> refines_w(*self, create_key_view(*self, context.is_distributed, *op), r.unwrap()@),
            r is Ok ==> r.unwrap()@.len() == 1 && r.unwrap()@[0] is CreateAndRegisterShards,
    {
        let CreateShardKey {
            collection_name,
            shard_key,
            placement,
            initial_state,
        } = op;

        let collection = self.resolve_collection(collection_name)?;
        let collection_state = self.collection(&collection).expect("collection exists");

        // [port, QT16] `.unwrap_or_default()`: the default is `Auto`
        let sharding_method = match collection_state.config.params.sharding_method {
            Some(sharding_method) => sharding_method,
            None => ShardingMethod::Auto,
        };

        if sharding_method != ShardingMethod::Custom {
            return Err(err_key_on_auto(shard_key)); // [port, QT17]
        }

        if collection_state.shards_key_mapping.shard_key_to_shard_ids.contains_key(shard_key) { // [port, QT3]
            return Err(err_key_exists(shard_key)); // [port, QT17]
        }

        // TODO: Check that nested *replica* placement lists are not empty (e.g., `[[], [], []]`)

        if placement.is_empty() {
            return Err(err_key_placement_empty(shard_key)); // [port, QT17]
        }

        // [port, QT23] `placement.iter().flatten().filter(|peer_id| !self.peer_address_by_id.contains_key(peer_id)).collect()`
        let unknown_peers: Vec<_> = unknown_peers(placement, &self.peer_address_by_id);

        if !unknown_peers.is_empty() {
            return Err(err_key_unknown_peers(shard_key, &unknown_peers)); // [port, QT17]
        }

        // [port, QT23] `collection_state.shards_key_mapping.iter_shard_ids().max()`
        let max_id = max_shard_id(&collection_state.shards_key_mapping)
            .unwrap_or(0);

        let base_id = shard_id_add(max_id, 1); // [port, QT21] `max_id + 1`

        // [port, QT16] `initial_state.unwrap_or_else(|| { .. })`
        let init_state = match *initial_state {
            Some(init_state) => init_state,
            None => {
                let use_initializing = context.is_distributed
                    && self.all_peers_at_version(&create_custom_shards_in_initializing_state() /* [port, QT13] */);

                if use_initializing {
                    ReplicaState::Initializing
                } else {
                    ReplicaState::Active
                }
            }
        };

        // [port, QT23] `placement.iter().enumerate().map(|(idx, replicas)| (base_id + idx as ShardId, replicas.clone(), init_state)).collect()`
        let shards: Vec<_> = new_key_shards(placement, base_id, init_state);
        let ghost sh = shards@;

        let r = vec![Action::CreateAndRegisterShards { // [port, QT16] the result bound to a name
            collection,
            shard_key: Some(clone_shard_key(shard_key)), // [port, QT18] `shard_key.clone()`
            shards,
        }];
        proof { // [QD19]
            if create_key_pre(*self, context.is_distributed, *op) {
                let base = key_base(self.collections@[collection]);
                assert(base == base_id);
                assert(r@ =~= seq![r@[0]]);
                assert forall|i: int| 0 <= i < op.placement@.len() implies (#[trigger] sh[i]).0 == base + i by {
                    assert(base_id + i <= u32::MAX);
                }
                lemma_create_key_refines(*self, context.is_distributed, *op, collection, r@[0]);
            }
        }
        Ok(r)
    }

    pub fn plan_drop_shard_key(
        &self,
        context: &NodeContext,
        op: &DropShardKey,
    ) -> (r: StorageResult<Actions>)
        ensures
            // [QD19] the model's `DropShardKey`, under the premises (`keys.rs`)
            r is Ok && gate_w(*self) && drop_key_pre(*self, *op) ==> refines_w(*self, drop_key_view(*self, *op), r.unwrap()@),
            r is Ok ==> keeps_collections(r.unwrap()@),
    {
        let DropShardKey {
            collection_name,
            shard_key,
        } = op;

        let collection = self.resolve_collection(collection_name)?;
        let collection_state = self.collection(&collection).expect("collection exists");
        let ghost g0 = view(*self);
        let ghost cs = collection;
        let ghost st = self.collections@[cs];
        let ghost coll = coll_view(st);
        let ghost kid = skey_id(*shard_key);
        let ghost km = st.shards_key_mapping.shard_key_to_shard_ids@;
        let ghost ok = gate_w(*self) && drop_key_pre(*self, *op);
        let ghost mop = drop_key_view(*self, *op);
        let ghost target = qm::remove_key(coll, kid);
        proof { lemma_view_coll(*self, cs); lemma_keys_view(km, *shard_key); }

        // [port, QT16] `.unwrap_or_default()`: the default is `Auto`
        let sharding_method = match collection_state.config.params.sharding_method {
            Some(sharding_method) => sharding_method,
            None => ShardingMethod::Auto,
        };

        if sharding_method != ShardingMethod::Custom {
            return Err(err_key_drop_on_auto(shard_key)); // [port, QT17]
        }

        let mut planned = self.clone();
        let mut actions = Actions::new();

        if let Some(resharding) = &collection_state.resharding { // [port, QT10] a let chain, nested
            if let Some(resharding_shard_key) = &resharding.shard_key {
                if shard_key_eq(resharding_shard_key, shard_key) { // [port, QT18] `resharding_shard_key == shard_key`
                    proof { assert(!ok) by { if ok { assert(coll.resharding.unwrap().k.key == Some(kid)); } } }
                    let abort = self.plan_abort_resharding(
                        context,
                        collection.clone(),
                        &resharding.key(),
                        true,
                        // [port, QT16] `AbortReshardingScope::default()`: the fields written out
                        AbortReshardingScope { skip_replica: None, skip_transfer: None },
                    )?;

                    apply_actions(&mut planned, &abort);
                    extend_vec(&mut actions, abort); // [port, QT16] `actions.extend(abort)`
                }
            }
        }

        let collection_state = planned.collection(&collection).expect("collection exists");
        proof {
            if ok {
                assert(*collection_state == st);
                assert(actions@.len() == 0);
                lemma_start2(g0, cs@, actions@);
                assert(qm::coll_step(g0, coll, mop) == Some(target));
            }
        }

        // [port, QT3] `collection_state.shards_key_mapping.get(shard_key)`
        let Some(shard_ids) = collection_state.shards_key_mapping.shard_key_to_shard_ids.get(shard_key) else {
            proof { if ok { lemma_coll_refines_w(*self, cs, mop, actions@); } }
            return Ok(actions);
        };

        // [port, QT23] `shard_ids.iter().copied().collect()`, then `shard_ids.sort_unstable()`
        let shard_ids: Vec<_> = sorted_shard_ids(shard_ids);
        let ghost ids = shard_ids@;

        // [port, QT16] `actions.extend([..])`: one push each
        let ghost a0 = actions@;
        actions.push(Action::InvalidateCleanLocalShards {
            collection: collection.clone(),
            shard_ids: shard_ids.clone(),
        });
        let ghost a1 = actions@;
        actions.push(Action::RemoveShardKey {
            collection: collection.clone(),
            shard_key: clone_shard_key(shard_key), // [port, QT18] `shard_key.clone()`
        });
        proof {
            assert forall|q: int| 0 <= q < actions@.len() implies !creates_or_drops(#[trigger] actions@[q]) by {
                if q < a0.len() { assert(actions@[q] == a0[q]); }
            }
            if ok {
                lemma_step2(g0, cs@, coll, a0, a1, a1.last());
                lemma_step2(g0, cs@, coll, a1, actions@, actions@.last());
                assert(coll.keys.contains_key(kid) && coll.keys[kid] == km[*shard_key]@);
            }
        }

        // [port, QT23] `actions.extend(shard_ids.into_iter().map(|shard_id| Action::DropShard { .. }))`: one push each
        let mut j: usize = 0;
        while j < shard_ids.len()
            invariant
                0 <= j <= shard_ids.len(),
                ids == shard_ids@, g0 == view(*self), target == qm::remove_key(coll, kid), cs == collection,
                keeps_collections(actions@),
                ok ==> coll.keys.contains_key(kid) && (forall|x: ShardId| #[trigger] ids.contains(x) <==> coll.keys[kid].contains(x)),
                ok ==> in_slice_w(actions@) && qa::apply_all(g0, acts_view_w(actions@)) == qa::on_coll(g0, cs@, target),
            decreases shard_ids.len() - j,
        {
            let shard_id = shard_ids[j];
            let ghost before = actions@;
            actions.push(Action::DropShard {
                collection: collection.clone(),
                shard_id,
            });
            proof {
                assert forall|q: int| 0 <= q < actions@.len() implies !creates_or_drops(#[trigger] actions@[q]) by {
                    if q < before.len() { assert(actions@[q] == before[q]); }
                }
                if ok {
                    assert(ids.contains(ids[j as int]));
                    lemma_step2(g0, cs@, target, before, actions@, actions@.last());
                    lemma_drop_dropped(coll, kid, shard_id);
                    assert(coll_apply(target, act_view_w(actions@.last()).unwrap())
                        == coll_apply(target, qa::Act::DropShard { c: Seq::empty(), shard: shard_id }));
                }
            }
            j += 1;
        }

        proof { if ok { lemma_coll_refines_w(*self, cs, mop, actions@); } }
        Ok(actions)
    }

    pub fn plan_resharding(
        &self,
        context: &NodeContext,
        collection_name: &str,
        op: &ReshardingOperation,
    ) -> (r: StorageResult<Actions>)
        ensures
            // [QD12-3] the resharding operations refine the model's, with ordinary transfers, under the premises
            r is Ok && gate_w(*self) && qs::inv(view(*self))
                && premises(*self, rs_op_view(resolve(*self, collection_name@)@, *op))
                ==> refines_w(*self, rs_op_view(resolve(*self, collection_name@)@, *op), r.unwrap()@),
            // [QD12-5] with ordinary transfers only, the plan touches no transfer: the narrow scope's refinement
            r is Ok && gate(*self) && qs::inv(view(*self))
                && premises(*self, rs_op_view(resolve(*self, collection_name@)@, *op))
                ==> refines(*self, rs_op_view(resolve(*self, collection_name@)@, *op), r.unwrap()@),
            // [QD12-6] when it is accepted (a function of the view, the deployment and the operation), and that
            // it touches neither the aliases nor the peers
            r is Ok <==> rs_accepts(view(*self), context.is_distributed, rs_op_view(resolve(*self, collection_name@)@, *op)),
            r is Ok ==> keeps_aliases_and_peers(r.unwrap()@),
            // [QD17] P1 for the five operations: what the plan does at any state of the scope (`rs_does`; for the abort,
            // where the resharding's key fits the sharding method, `rs_pre`), and every crash point of it a state from
            // which the replay is fine (`rs_traj`)
            r is Ok ==> self.collections@.contains_key(resolve(*self, collection_name@)),
            r is Ok && rs_p1_op(rs_op_view(resolve(*self, collection_name@)@, *op)) && gate_w(*self)
                && rs_pre(coll_view(self.collections@[resolve(*self, collection_name@)]), rs_op_view(resolve(*self, collection_name@)@, *op)) ==> ({
                let c = resolve(*self, collection_name@);
                let o = rs_op_view(c@, *op);
                &&& rs_does(*self, c, o, r.unwrap()@)
                &&& rs_traj(view(*self), c@, o, rs_eff(coll_view(self.collections@[c]), o), r.unwrap()@)
            }),
    {
        proof { // [QD12-6]
            lemma_collections_view(self.collections@, resolve(*self, collection_name@));
            reveal(rs_free);
        }
        let collection = self.resolve_collection(collection_name)?;
        let ghost cs = collection;
        let ghost g0p = view(*self); // [QD17]

        if !context.is_distributed {
            return Err(StorageError::service_error(
                "Can't handle resharding, this is a single node deployment",
            ));
        }
        proof { // [QD12-3] P2 of the cluster is P2 of this collection
            lemma_view_coll(*self, collection);
            if qs::inv(view(*self)) {
                assert(qs::coll_resharding_ok(view(*self).collections[collection@]));
            }
        }

        // [port, QT16] the result bound to a name
        let r = match op {
            ReshardingOperation::Start(key) => self.plan_start_resharding(collection, key),

            ReshardingOperation::CommitRead(key) => {
                self.plan_commit_read_resharding(collection, key)
            }

            ReshardingOperation::CommitWrite(key) => {
                self.plan_commit_write_resharding(collection, key)
            }

            ReshardingOperation::Finish(key) => self.plan_finish_resharding(collection, key),

            ReshardingOperation::Abort(key) => self.plan_abort_resharding(
                context,
                collection,
                key,
                false,
                // [port, QT16] `AbortReshardingScope::default()`: its fields written out
                AbortReshardingScope { skip_replica: None, skip_transfer: None },
            ),
        };
        proof {
            if r is Ok && rs_p1_op(rs_op_view(cs@, *op)) && gate_w(*self) && rs_pre(coll_view(self.collections@[cs]), rs_op_view(cs@, *op)) { // [QD17] the sub-plan's
                assert(rs_does(*self, cs, rs_op_view(cs@, *op), r.unwrap()@));
                assert(rs_traj(g0p, cs@, rs_op_view(cs@, *op), rs_eff(coll_view(self.collections@[cs]), rs_op_view(cs@, *op)), r.unwrap()@));
            }
            if gate(*self) { assert(gate_w(*self)); }
            if r is Ok && gate_w(*self) && qs::inv(view(*self)) && premises(*self, rs_op_view(cs@, *op)) {
                // the abort's contract (`abort_refines`, nothing left out of the restore) is the operation's step
                if *op is Abort {
                    assert(rs_refines(*self, cs, rs_op_view(cs@, *op), r.unwrap()@));
                }
                lemma_rs_refines(*self, cs, *op, r.unwrap()@);
                if gate(*self) { lemma_narrow(r.unwrap()@); }
            }
        }
        r
    }

    fn plan_start_resharding(
        &self,
        collection: String,
        key: &ReshardKey,
    ) -> (r: StorageResult<Actions>)
        requires self.collections@.contains_key(collection), // the `expect` below
        ensures
            // [QD12-3] the model's start, under premise R3 (`start_wf`)
            r is Ok && gate_w(*self) && qs::coll_resharding_ok(coll_view(self.collections@[collection]))
                && start_wf(coll_view(self.collections@[collection]), rkey_view(*key))
                ==> rs_refines(*self, collection, qm::Op::StartResharding { c: collection@, k: rkey_view(*key) }, r.unwrap()@),
            // [QD12-6]
            r is Ok <==> rs_coll_accepts(coll_view(self.collections@[collection]),
                qm::Op::StartResharding { c: collection@, k: rkey_view(*key) }),
            r is Ok ==> keeps_aliases_and_peers(r.unwrap()@),
            r is Ok ==> no_transfer_acts(r.unwrap()@), // [QD12-5]
            // [QD17] what the plan does at any state, and P1: every crash point is a state from which the replay is fine
            r is Ok ==> rs_does(*self, collection, qm::Op::StartResharding { c: collection@, k: rkey_view(*key) }, r.unwrap()@),
            r is Ok ==> rs_traj(view(*self), collection@, qm::Op::StartResharding { c: collection@, k: rkey_view(*key) },
                rs_eff(coll_view(self.collections@[collection]), qm::Op::StartResharding { c: collection@, k: rkey_view(*key) }), r.unwrap()@),
    {
        let ghost g0 = view(*self);
        let ghost cs = collection;
        let ghost st = self.collections@[collection];
        let ghost coll = coll_view(st);
        let ghost kv = rkey_view(*key);
        proof {
            lemma_view_coll(*self, cs);
            match key.shard_key {
                Some(sk) => { lemma_keys_view(st.shards_key_mapping.shard_key_to_shard_ids@, sk); },
                None => {},
            }
            if st.resharding is Some { lemma_rkey_view(spec_rkey(st.resharding.unwrap()), *key); }
            lemma_ring(st, key.shard_key); // [QD12-6]
        }
        let state = self.collection(&collection).expect("collection exists");

        // [port, QT16] `.unwrap_or_default()`: the default (`Auto`) written out
        let sharding_method = match state.config.params.sharding_method {
            Some(method) => method,
            None => ShardingMethod::Auto,
        };

        match (sharding_method, &key.shard_key) {
            (ShardingMethod::Auto, None) => (),
            (ShardingMethod::Custom, Some(_)) => (),

            (ShardingMethod::Auto, Some(shard_key)) => {
                return Err(err_shard_key_on_auto(shard_key)); // [port, QT17]
            }

            (ShardingMethod::Custom, None) => {
                return Err(StorageError::bad_request(
                    "must specify shard key on collection with custom sharding",
                ));
            }
        }

        // The shard key may have been dropped after Start was proposed
        if let Some(shard_key) = &key.shard_key { // [port, QT10] a let chain, nested
            if !state.shards_key_mapping.shard_key_to_shard_ids.contains_key(shard_key) { // [port, QT3]
                return Err(err_hashring_missing(shard_key)); // [port, QT17]
            }
        }

        if let Some(current) = &state.resharding { // [port, QT10] a let chain, nested
            if !current.matches(key) {
                return Err(err_another_resharding(current)); // [port, QT17]
            }
        }

        let is_new_resharding = state.resharding.is_none();

        if is_new_resharding && key.direction == ReshardingDirection::Down {
            let shard_ids = shard_ids_for_key(state, key.shard_key.as_ref());

            if shard_ids.len() <= 1 {
                return Err(err_last_shard(key.shard_id)); // [port, QT17]
            }

            if !state.shards.contains_key(&key.shard_id) {
                return Err(err_no_replica_set(key.shard_id)); // [port, QT17]
            }
        }

        let mut actions = Actions::new();
        let ghost mut cur = coll;
        let ghost p1op = qm::Op::StartResharding { c: cs@, k: kv }; // [QD17]
        let ghost goal = rs_eff(coll, p1op);
        proof { lemma_start2(g0, cs@, actions@); lemma_traj_start(g0, cs@, p1op, goal, actions@); }

        if key.direction == ReshardingDirection::Up && !state.shards.contains_key(&key.shard_id) {
            let ghost before = actions@;
            actions.push(Action::CreateAndRegisterShards {
                collection: collection.clone(),
                shard_key: clone_opt_shard_key(&key.shard_key), // [port, QT18] `key.shard_key.clone()`
                shards: vec![(key.shard_id, vec![key.peer_id], ReplicaState::Resharding)],
            });
            proof {
                lemma_uniform_one(key.peer_id, ReplicaState::Resharding);
                let a = actions@.last();
                let sv = a->shards@;
                assert(sv.len() == 1 && sv[0].0 == key.shard_id && sv[0].2 == ReplicaState::Resharding);
                assert(sv[0].1@ =~= seq![key.peer_id]);
                assert(act_view_w(a) == Some(qa::Act::PutShard {
                    c: cs@,
                    shard: key.shard_id,
                    r: Map::<PeerId, qt::RState>::empty().insert(key.peer_id, qt::RState::Resharding),
                    key: opt_key_view(key.shard_key),
                }));
                lemma_step2(g0, cs@, cur, before, actions@, a);
                cur = coll_apply(cur, act_view_w(a).unwrap());
                assert(cur == qm::add_shard(coll, kv.shard, kv.peer, kv.key));
                lemma_traj_push(g0, cs@, p1op, goal, cur, before, actions@, a); // [QD17]
            }
        }

        if is_new_resharding {
            let resharding = ReshardState::new(
                key.uuid,
                key.direction,
                key.peer_id,
                key.shard_id,
                clone_opt_shard_key(&key.shard_key), // [port, QT18] `key.shard_key.clone()`
            );

            let ghost before = actions@;
            let ghost rs = resharding;
            let ghost c_before = cur;
            actions.push(Action::SetReshardingState {
                collection: collection.clone(),
                state: Some(resharding),
            });
            proof {
                assert(spec_rkey(rs) == *key);
                assert(reshard_view(rs) == qt::Reshard { k: kv, stage: qt::Stage::Migrating });
                lemma_step2(g0, cs@, cur, before, actions@, actions@.last());
                cur = coll_apply(cur, act_view_w(actions@.last()).unwrap());
                assert(cur == qt::Coll { resharding: Some(qt::Reshard { k: kv, stage: qt::Stage::Migrating }), ..c_before });
                lemma_traj_push(g0, cs@, p1op, goal, cur, before, actions@, actions@.last()); // [QD17]
            }
        }

        if key.direction == ReshardingDirection::Up && sharding_method == ShardingMethod::Auto {
            // [port, QT21] `.checked_add(1).and_then(NonZeroU32::new).expect(..)`
            let shard_number = shard_number_after(key.shard_id);

            if shard_number_differs(state.config.params.shard_number, shard_number) { // [port, QT21] `!=`
                let ghost before = actions@;
                actions.push(Action::SetShardNumber {
                    collection,
                    shard_number,
                });
                proof {
                    lemma_step2(g0, cs@, cur, before, actions@, actions@.last());
                    cur = coll_apply(cur, act_view_w(actions@.last()).unwrap());
                    lemma_traj_push(g0, cs@, p1op, goal, cur, before, actions@, actions@.last()); // [QD17]
                }
            }
        }

        proof {
            assert(cur == goal); // [QD17]
            if gate_w(*self) && qs::coll_resharding_ok(coll) && start_wf(coll, kv) {
                let op = qm::Op::StartResharding { c: cs@, k: kv };
                if st.resharding is None && key.direction is Up {
                    assert(cur == qt::Coll {
                        resharding: Some(qt::Reshard { k: kv, stage: qt::Stage::Migrating }),
                        ..qm::add_shard(coll, kv.shard, kv.peer, kv.key)
                    });
                }
                assert(qm::resharding_step(coll, op) == Some(cur));
            }
        }

        Ok(actions)
    }

    fn plan_commit_read_resharding(
        &self,
        collection: String,
        key: &ReshardKey,
    ) -> (r: StorageResult<Actions>)
        requires self.collections@.contains_key(collection), // the `expect` below
        ensures
            // [QD12-3] the model's read hash-ring commit
            r is Ok && gate_w(*self)
                ==> rs_refines(*self, collection, qm::Op::CommitRead { c: collection@, k: rkey_view(*key) }, r.unwrap()@),
            // [QD12-6]
            r is Ok <==> rs_coll_accepts(coll_view(self.collections@[collection]),
                qm::Op::CommitRead { c: collection@, k: rkey_view(*key) }),
            r is Ok ==> keeps_aliases_and_peers(r.unwrap()@),
            r is Ok ==> no_transfer_acts(r.unwrap()@), // [QD12-5]
            // [QD17] P1: every crash point of the plan is a state from which the replay is fine
            r is Ok ==> rs_does(*self, collection, qm::Op::CommitRead { c: collection@, k: rkey_view(*key) }, r.unwrap()@),
            r is Ok ==> rs_traj(view(*self), collection@, qm::Op::CommitRead { c: collection@, k: rkey_view(*key) },
                rs_eff(coll_view(self.collections@[collection]), qm::Op::CommitRead { c: collection@, k: rkey_view(*key) }), r.unwrap()@),
    {
        let ghost g0 = view(*self);
        let ghost cs = collection;
        let ghost st = self.collections@[collection];
        let ghost coll = coll_view(st);
        proof {
            lemma_view_coll(*self, cs);
            if st.resharding is Some {
                lemma_rkey_view(spec_rkey(st.resharding.unwrap()), *key);
                lemma_stage_rank(st.resharding.unwrap().stage);
            }
            lemma_start2(g0, cs@, Seq::<Action>::empty());
            // [QD17] the start state is a crash point (an accepted operation has its step)
            if rs_coll_accepts(coll, qm::Op::CommitRead { c: cs@, k: rkey_view(*key) }) {
                lemma_traj_start(g0, cs@, qm::Op::CommitRead { c: cs@, k: rkey_view(*key) }, qm::resharding_step(coll, qm::Op::CommitRead { c: cs@, k: rkey_view(*key) }).unwrap(), Seq::<Action>::empty());
            }
        }
        let state = self.collection(&collection).expect("collection exists");

        let Some(resharding) = &state.resharding else {
            return Ok(Actions::new());
        };

        // [port, QT20] `resharding.stage >= ReshardingStage::ReadHashRingCommitted`
        if resharding.matches(key) && stage_ge(resharding.stage, ReshardingStage::ReadHashRingCommitted) {
            return Ok(Actions::new());
        }

        check_resharding_state(resharding, key, ReshardingStage::MigratingPoints)?;

        let shard_ids = match key.direction {
            // [port, QT8] `.into_iter().filter(|&shard_id| shard_id != key.shard_id).collect()`
            ReshardingDirection::Up => other_shard_ids(shard_ids_for_key(state, key.shard_key.as_ref()), key.shard_id),

            ReshardingDirection::Down => vec![key.shard_id],
        };

        // [port, QT16] the returned vector bound to a name
        let actions = vec![
            Action::SetReshardingStage {
                collection: collection.clone(),
                stage: ReshardingStage::ReadHashRingCommitted,
            },
            Action::InvalidateCleanLocalShards {
                collection,
                shard_ids,
            },
        ];
        proof {
            let e = Seq::<Action>::empty();
            let a0 = e.push(actions@[0]);
            assert(actions@ =~= a0.push(actions@[1]));
            lemma_step2(g0, cs@, coll, e, a0, actions@[0]);
            let c1 = coll_apply(coll, act_view_w(actions@[0]).unwrap());
            lemma_step2(g0, cs@, c1, a0, actions@, actions@[1]);
            // [QD17] the two states after the actions are crash points
            let goal = qm::resharding_step(coll, qm::Op::CommitRead { c: cs@, k: rkey_view(*key) }).unwrap();
            lemma_traj_push(g0, cs@, qm::Op::CommitRead { c: cs@, k: rkey_view(*key) }, goal, c1, e, a0, actions@[0]);
            lemma_traj_push(g0, cs@, qm::Op::CommitRead { c: cs@, k: rkey_view(*key) }, goal, coll_apply(c1, act_view_w(actions@[1]).unwrap()), a0, actions@, actions@[1]);
        }
        Ok(actions)
    }

    fn plan_commit_write_resharding(
        &self,
        collection: String,
        key: &ReshardKey,
    ) -> (r: StorageResult<Actions>)
        requires self.collections@.contains_key(collection), // the `expect` below
        ensures
            // [QD12-3] the model's write hash-ring commit
            r is Ok && gate_w(*self)
                ==> rs_refines(*self, collection, qm::Op::CommitWrite { c: collection@, k: rkey_view(*key) }, r.unwrap()@),
            // [QD12-6]
            r is Ok <==> rs_coll_accepts(coll_view(self.collections@[collection]),
                qm::Op::CommitWrite { c: collection@, k: rkey_view(*key) }),
            r is Ok ==> keeps_aliases_and_peers(r.unwrap()@),
            r is Ok ==> no_transfer_acts(r.unwrap()@), // [QD12-5]
            // [QD17] P1: every crash point of the plan is a state from which the replay is fine
            r is Ok ==> rs_does(*self, collection, qm::Op::CommitWrite { c: collection@, k: rkey_view(*key) }, r.unwrap()@),
            r is Ok ==> rs_traj(view(*self), collection@, qm::Op::CommitWrite { c: collection@, k: rkey_view(*key) },
                rs_eff(coll_view(self.collections@[collection]), qm::Op::CommitWrite { c: collection@, k: rkey_view(*key) }), r.unwrap()@),
    {
        let ghost g0 = view(*self);
        let ghost cs = collection;
        let ghost st = self.collections@[collection];
        let ghost coll = coll_view(st);
        proof {
            lemma_view_coll(*self, cs);
            if st.resharding is Some {
                lemma_rkey_view(spec_rkey(st.resharding.unwrap()), *key);
                lemma_stage_rank(st.resharding.unwrap().stage);
            }
            lemma_start2(g0, cs@, Seq::<Action>::empty());
            // [QD17] the start state is a crash point (an accepted operation has its step)
            if rs_coll_accepts(coll, qm::Op::CommitWrite { c: cs@, k: rkey_view(*key) }) {
                lemma_traj_start(g0, cs@, qm::Op::CommitWrite { c: cs@, k: rkey_view(*key) }, qm::resharding_step(coll, qm::Op::CommitWrite { c: cs@, k: rkey_view(*key) }).unwrap(), Seq::<Action>::empty());
            }
        }
        let state = self.collection(&collection).expect("collection exists");

        let Some(resharding) = &state.resharding else {
            return Ok(Actions::new());
        };

        // [port, QT20] `resharding.stage >= ReshardingStage::WriteHashRingCommitted`
        if resharding.matches(key) && stage_ge(resharding.stage, ReshardingStage::WriteHashRingCommitted) {
            return Ok(Actions::new());
        }

        check_resharding_state(resharding, key, ReshardingStage::ReadHashRingCommitted)?;

        // [port, QT16] the returned vector bound to a name
        let actions = vec![Action::SetReshardingStage {
            collection,
            stage: ReshardingStage::WriteHashRingCommitted,
        }];
        proof {
            let e = Seq::<Action>::empty();
            assert(actions@ =~= e.push(actions@[0]));
            lemma_step2(g0, cs@, coll, e, actions@, actions@[0]);
            // [QD17] the state after the action is a crash point
            let goal = qm::resharding_step(coll, qm::Op::CommitWrite { c: cs@, k: rkey_view(*key) }).unwrap();
            lemma_traj_push(g0, cs@, qm::Op::CommitWrite { c: cs@, k: rkey_view(*key) }, goal, coll_apply(coll, act_view_w(actions@[0]).unwrap()), e, actions@, actions@[0]);
        }
        Ok(actions)
    }

    fn plan_finish_resharding(
        &self,
        collection: String,
        key: &ReshardKey,
    ) -> (r: StorageResult<Actions>)
        requires self.collections@.contains_key(collection), // the `expect` below
        ensures
            // [QD12-3] the model's finish, under premise R2 (`finish_wf`)
            r is Ok && gate_w(*self) && finish_wf(coll_view(self.collections@[collection]), rkey_view(*key))
                ==> rs_refines(*self, collection, qm::Op::FinishResharding { c: collection@, k: rkey_view(*key) }, r.unwrap()@),
            // [QD12-6]
            r is Ok <==> rs_coll_accepts(coll_view(self.collections@[collection]),
                qm::Op::FinishResharding { c: collection@, k: rkey_view(*key) }),
            r is Ok ==> keeps_aliases_and_peers(r.unwrap()@),
            r is Ok ==> no_transfer_acts(r.unwrap()@), // [QD12-5]
            // [QD17] what the plan does at any state, and P1: every crash point is a state from which the replay is fine
            r is Ok ==> rs_does(*self, collection, qm::Op::FinishResharding { c: collection@, k: rkey_view(*key) }, r.unwrap()@),
            r is Ok ==> rs_traj(view(*self), collection@, qm::Op::FinishResharding { c: collection@, k: rkey_view(*key) },
                rs_eff(coll_view(self.collections@[collection]), qm::Op::FinishResharding { c: collection@, k: rkey_view(*key) }), r.unwrap()@),
    {
        let ghost g0 = view(*self);
        let ghost cs = collection;
        let ghost st = self.collections@[collection];
        let ghost coll = coll_view(st);
        let ghost kv = rkey_view(*key);
        proof {
            lemma_view_coll(*self, cs);
            if st.resharding is Some { lemma_rkey_view(spec_rkey(st.resharding.unwrap()), *key); }
            lemma_start2(g0, cs@, Seq::<Action>::empty());
            if st.resharding is None { // [QD17] nothing to finish: the start state is the goal
                lemma_traj_start(g0, cs@, qm::Op::FinishResharding { c: cs@, k: kv }, rs_eff(coll, qm::Op::FinishResharding { c: cs@, k: kv }), Seq::<Action>::empty());
            }
        }
        let state = self.collection(&collection).expect("collection exists");

        let Some(resharding) = &state.resharding else {
            return Ok(Actions::new());
        };

        check_resharding_state(resharding, key, ReshardingStage::WriteHashRingCommitted)?;

        let mut actions = Actions::new();
        let ghost mut cur = coll;
        let ghost mut unlisted = false;
        let ghost mut dropped = false;
        let ghost p1op = qm::Op::FinishResharding { c: cs@, k: kv }; // [QD17]
        let ghost goal = rs_eff(coll, p1op);
        proof { lemma_traj_start(g0, cs@, p1op, goal, actions@); }

        if key.direction == ReshardingDirection::Down {
            if let Some(shard_key) = &key.shard_key { // [port, QT10] a let chain, nested
                if let Some(shard_ids) = state.shards_key_mapping.shard_key_to_shard_ids.get(shard_key) { // [port, QT3]
                    if shard_ids.contains(&key.shard_id) {
                        let ghost before = actions@;
                        actions.push(Action::RemoveShardFromKeyMapping {
                            collection: collection.clone(),
                            shard_id: key.shard_id,
                            shard_key: clone_shard_key(shard_key), // [port, QT18] `shard_key.clone()`
                        });
                        proof {
                            lemma_step2(g0, cs@, cur, before, actions@, actions@.last());
                            cur = coll_apply(cur, act_view_w(actions@.last()).unwrap());
                            unlisted = true;
                            lemma_drop_again(coll, kv.shard, kv.key, true, false); // [QD17]
                            lemma_traj_push(g0, cs@, p1op, goal, cur, before, actions@, actions@.last());
                        }
                    }
                }
            }

            // [port, QT16] `.unwrap_or_default()`: the default (`Auto`) written out
            let sharding_method = match state.config.params.sharding_method {
                Some(method) => method,
                None => ShardingMethod::Auto,
            };
            let is_auto_sharding = sharding_method == ShardingMethod::Auto;

            if is_auto_sharding {
                // TODO: When starting resharding, validate that auto-sharding scale-down targets
                // the last nonzero shard, so a malformed entry cannot panic here
                // [port, QT21] `NonZeroU32::new(key.shard_id).expect(..)`
                let shard_number = shard_number_of(key.shard_id, "cannot have zero shards after finishing resharding down");

                if shard_number_differs(state.config.params.shard_number, shard_number) { // [port, QT21] `!=`
                    let ghost before = actions@;
                    actions.push(Action::SetShardNumber {
                        collection: collection.clone(),
                        shard_number,
                    });
                    proof {
                        lemma_step2(g0, cs@, cur, before, actions@, actions@.last());
                        cur = coll_apply(cur, act_view_w(actions@.last()).unwrap());
                        lemma_drop_again(coll, kv.shard, kv.key, unlisted, false); // [QD17]
                        lemma_traj_push(g0, cs@, p1op, goal, cur, before, actions@, actions@.last());
                    }
                }
            }

            if state.shards.contains_key(&key.shard_id) {
                let ghost before = actions@;
                actions.push(Action::DropShard {
                    collection: collection.clone(),
                    shard_id: key.shard_id,
                });
                proof {
                    lemma_step2(g0, cs@, cur, before, actions@, actions@.last());
                    cur = coll_apply(cur, act_view_w(actions@.last()).unwrap());
                    dropped = true;
                    lemma_drop_again(coll, kv.shard, kv.key, unlisted, true); // [QD17]
                    lemma_traj_push(g0, cs@, p1op, goal, cur, before, actions@, actions@.last());
                }
            }
            proof { lemma_drop_shard_code(st, key.shard_id, key.shard_key, cur, unlisted, dropped); }
        }

        let ghost before = actions@;
        actions.push(Action::SetReshardingState {
            collection,
            state: None,
        });
        proof {
            lemma_step2(g0, cs@, cur, before, actions@, actions@.last());
            cur = coll_apply(cur, act_view_w(actions@.last()).unwrap());
            assert(cur == goal); // [QD17]
            lemma_traj_push(g0, cs@, p1op, goal, cur, before, actions@, actions@.last());
            if gate_w(*self) && finish_wf(coll, kv) {
                let op = qm::Op::FinishResharding { c: cs@, k: kv };
                assert(qm::resharding_step(coll, op) == Some(cur));
            }
        }

        Ok(actions)
    }

    fn plan_abort_resharding(
        &self,
        context: &NodeContext,
        collection: String,
        key: &ReshardKey,
        force: bool,
        scope: AbortReshardingScope,
    ) -> (r: StorageResult<Actions>)
        requires self.collections@.contains_key(collection), // the `expect` below
        ensures
            r is Ok ==> keeps_collections(r.unwrap()@),
            // [QD12-3] the model's abort, under premise R2 (`abort_wf`), from a state that satisfies P2; [QD12-4b]
            // for any replica the caller leaves out of the restore
            r is Ok && !force && gate_w(*self)
                && abort_wf(coll_view(self.collections@[collection]), rkey_view(*key))
                && qs::coll_resharding_ok(coll_view(self.collections@[collection]))
                ==> abort_refines(*self, collection, rkey_view(*key), scope.skip_replica, keep_view(scope.skip_transfer),
                    r.unwrap()@),
            // [QD12-5] with ordinary transfers only, the abort touches no transfer
            r is Ok && gate(*self) ==> no_transfer_acts(r.unwrap()@),
            // [QD12-6]
            !force ==> (r is Ok <==> rs_coll_accepts(coll_view(self.collections@[collection]),
                qm::Op::AbortResharding { c: collection@, k: rkey_view(*key) })),
            r is Ok ==> keeps_aliases_and_peers(r.unwrap()@),
            // [QD17-2] the abort with nothing left out, at any state of the scope where the resharding's key fits the
            // sharding method: what the plan does, and every crash point of it a state from which the replay is fine
            r is Ok && !force && gate_w(*self) && scope.skip_replica is None && scope.skip_transfer is None
                && rs_pre(coll_view(self.collections@[collection]), qm::Op::AbortResharding { c: collection@, k: rkey_view(*key) })
                ==> rs_does(*self, collection, qm::Op::AbortResharding { c: collection@, k: rkey_view(*key) }, r.unwrap()@)
                    && rs_traj(view(*self), collection@, qm::Op::AbortResharding { c: collection@, k: rkey_view(*key) },
                        rs_eff(coll_view(self.collections@[collection]), qm::Op::AbortResharding { c: collection@, k: rkey_view(*key) }), r.unwrap()@),
            // [QD17-3] the abort of the resharding in progress that leaves a move registered (or none): what it does,
            // and its crash points (a half-done abort with the move registered still, or the abort done)
            r is Ok && !force && gate_w(*self)
                && coll_view(self.collections@[collection]).resharding is Some
                && coll_view(self.collections@[collection]).resharding.unwrap().k == rkey_view(*key)
                && (rkey_view(*key).key is Some ==> !coll_view(self.collections@[collection]).auto)
                ==> in_slice_w(r.unwrap()@) && abort_live(coll_view(self.collections@[collection]), rkey_view(*key))
                    && qa::apply_all(view(*self), acts_view_w(r.unwrap()@)) == qa::on_coll(view(*self), collection@,
                        abort_keep_eff(coll_view(self.collections@[collection]), rkey_view(*key), scope.skip_replica, keep_view(scope.skip_transfer)))
                    && traj_by(view(*self), collection@, r.unwrap()@,
                        abort_pt(coll_view(self.collections@[collection]), rkey_view(*key), scope.skip_replica, keep_view(scope.skip_transfer))),
    {
        let ghost g0 = view(*self);
        let ghost cs = collection;
        let ghost st = self.collections@[collection];
        let ghost coll = coll_view(st);
        let ghost kv = rkey_view(*key);
        // what the refinement is proved under
        let ghost ok = !force && gate_w(*self) && abort_wf(coll, kv) && qs::coll_resharding_ok(coll);
        // [QD17-2] what the effect is tracked under: the scope and the key's fit (a clause of P2 where a resharding
        // runs, and one no action of the abort touches), so that it holds at the states a crash leaves; and the
        // trajectory, for the abort with nothing left out
        let ghost p1op = qm::Op::AbortResharding { c: cs@, k: kv };
        let ghost goal = rs_eff(coll, p1op);
        let ghost keep = keep_view(scope.skip_transfer);
        let ghost ok2 = !force && gate_w(*self) && (kv.key is Some ==> !coll.auto);
        // [QD17-3] the crash points are tracked for any move left registered (`q`); with none they are fine for the
        // replay of the abort (`ok3d`)
        let ghost ok3 = ok2; // [QD17-4b] for any replica left out of the restore too
        let ghost ok3d = ok3 && scope.skip_replica is None && scope.skip_transfer is None;
        let ghost q = abort_pt(coll, kv, scope.skip_replica, keep);
        proof {
            lemma_view_coll(*self, cs);
            if st.resharding is Some {
                lemma_rkey_view(spec_rkey(st.resharding.unwrap()), *key);
                lemma_stage_rank(st.resharding.unwrap().stage);
            }
            lemma_start2(g0, cs@, Seq::<Action>::empty());
            lemma_on_coll_same(g0, cs@);
            if ok3d && !(coll.resharding is Some && coll.resharding.unwrap().k == kv) { // [QD17-2] nothing to abort
                lemma_traj_start(g0, cs@, p1op, goal, Seq::<Action>::empty());
            }
        }
        let state = self.collection(&collection).expect("collection exists");

        if !force {
            let Some(resharding) = &state.resharding else {
                return Ok(Actions::new());
            };

            if !resharding.matches(key) {
                return Ok(Actions::new());
            }

            // [port, QT20] `resharding.stage >= ReshardingStage::ReadHashRingCommitted`
            if stage_ge(resharding.stage, ReshardingStage::ReadHashRingCommitted) {
                return Err(err_abort_committed(key)); // [port, QT17]
            }
        }

        proof { if ok { assert(ok2); } } // [QD17-2] P2 says the key fits
        let shard_ids = match key.direction {
            ReshardingDirection::Up => vec![key.shard_id],
            ReshardingDirection::Down => shard_ids_for_key(state, key.shard_key.as_ref()),
        };

        let mut actions = vec![Action::InvalidateCleanLocalShards {
            collection: collection.clone(),
            shard_ids,
        }];
        let ghost mut cur = coll;
        proof {
            let e = Seq::<Action>::empty();
            assert(actions@ =~= e.push(actions@[0]));
            lemma_step2(g0, cs@, cur, e, actions@, actions@[0]);
            if ok3 { // [QD17-2] the start state, and the state after the first action
                lemma_mid_self(coll, kv);
                lemma_by_start(g0, cs@, e, q);
                lemma_by_push(g0, cs@, q, cur, e, actions@, actions@[0]);
            }
        }

        if key.direction == ReshardingDirection::Down {
            let restore = self.plan_restore_resharding_replicas(&collection, key, scope);
            let ghost before = actions@;
            let ghost more = restore@;
            proof {
                assert forall|i: int| 0 <= i < more.len() implies !creates_or_drops(#[trigger] more[i]) by {
                    assert(gives_back(st, cs@, *key, scope.skip_replica, more[i]));
                    let (sh, p) = choose|sh: ShardId, p: PeerId| #[trigger] activates(more[i], cs@, sh, p)
                        && restorable(st, *key, scope.skip_replica, sh, p);
                }
                assert forall|i: int| 0 <= i < more.len() implies !(#[trigger] more[i] is UpdateAliases
                    || more[i] is AddPeer || more[i] is RemovePeer || more[i] is SetPeerMetadata) by { // [QD12-6]
                    assert(gives_back(st, cs@, *key, scope.skip_replica, more[i]));
                    let (sh, p) = choose|sh: ShardId, p: PeerId| #[trigger] activates(more[i], cs@, sh, p)
                        && restorable(st, *key, scope.skip_replica, sh, p);
                }
            }
            extend_vec(&mut actions, restore); // [port, QT16] `actions.extend(..)`
            proof {
                if ok2 {
                    lemma_restore_all(g0, cs@, st, *key, scope.skip_replica, more);
                    lemma_extended2(g0, before, more);
                    if ok3 { // [QD17-2] the crash points of the restore; the replicas given back, a half-done abort
                        lemma_restore_traj(g0, cs@, st, *key, scope.skip_replica, keep, more);
                        lemma_by_append(g0, cs@, q, cur, before, more);
                        lemma_restored_mid(coll, kv, scope.skip_replica);
                        assert(q(qm::restore(coll, kv, scope.skip_replica)));
                    }
                    cur = qm::restore(coll, kv, scope.skip_replica);
                }
            }

            let ghost before = actions@;
            actions.push(Action::DeleteMigratedPoints {
                collection: collection.clone(),
                key: clone_reshard_key(key), // [port, QT18] `key.clone()`
            });
            proof { if ok2 {
                lemma_step2(g0, cs@, cur, before, actions@, actions@.last());
                if ok3 { lemma_by_push(g0, cs@, q, cur, before, actions@, actions@.last()); } // [QD17-2]
            } }
        }

        let ghost before = actions@;
        actions.push(Action::RevertHashRing {
            collection: collection.clone(),
            key: clone_reshard_key(key), // [port, QT18] `key.clone()`
        });
        proof { if ok2 {
            lemma_step2(g0, cs@, cur, before, actions@, actions@.last());
            if ok3 { lemma_mid_self(coll, kv); lemma_by_push(g0, cs@, q, cur, before, actions@, actions@.last()); } // [QD17-2]
        } }

        if key.direction == ReshardingDirection::Up {
            let up = self.plan_abort_resharding_up(&collection, key);
            let ghost before = actions@;
            let ghost more = up@;
            extend_vec(&mut actions, up); // [port, QT16] `actions.extend(..)`
            proof {
                if ok2 {
                    // nothing changed so far; the resharding in progress is `key`'s, and P2 says it has a shard key
                    // exactly under custom sharding
                    assert(key.shard_key is Some ==> !auto(st));
                    lemma_extended2(g0, before, more);
                    if ok3 { // [QD17-2] the crash points of the drop; the shard dropped, a half-done abort
                        lemma_drop_traj_good(g0, cs@, coll, kv, scope.skip_replica, keep, more);
                        lemma_by_append(g0, cs@, q, cur, before, more);
                        lemma_drop_mid(coll, kv, true, true);
                    }
                    cur = qm::drop_shard(coll, kv.shard, kv.key);
                }
            }
        }

        proof { // the actions so far lead to `cur`, and none touches a transfer
            if ok2 {
                assert(in_slice_w(actions@) && qa::apply_all(g0, acts_view_w(actions@)) == qa::on_coll(g0, cs@, cur));
                assert(cur.moves == coll.moves);
            }
            assert(no_transfer_acts(actions@));
        }
        // [port, QT8] `state.transfers.iter().filter(..).collect()`, then `sort_by_key(..)`
        let transfers = related_transfers(&state.transfers, key, scope.skip_transfer);
        let ghost lst = transfers@.map_values(|t: &ShardTransfer| *t);
        let ghost base = cur;
        proof {
            // with ordinary transfers only, none is related to a resharding
            if gate(*self) && transfers@.len() > 0 {
                assert(st.transfers@.contains(lst[0]));
                assert(ordinary(lst[0]));
            }
            if ok2 {
                lemma_without_none(base, lst);
                assert(coll_gate_w(st));
            }
            if ok3 { // [QD17-2] the state before the loop is a half-done abort
                if kv.dir is Up { lemma_drop_mid(coll, kv, true, true); } else { lemma_restored_mid(coll, kv, scope.skip_replica); }
            }
        }

        // [port, QT16] `for transfer in transfers`: by index
        let mut i: usize = 0;
        while i < transfers.len()
            invariant
                0 <= i <= transfers.len(),
                keeps_collections(actions@),
                keeps_aliases_and_peers(actions@), // [QD12-6]
                gate(*self) ==> transfers@.len() == 0 && no_transfer_acts(actions@),
                // [QD12-5] the moves of the first `i` listed transfers are unregistered
                cs == collection,
                lst == transfers@.map_values(|t: &ShardTransfer| *t),
                related_listing(st.transfers@, *key, scope.skip_transfer, lst),
                ok2 ==> coll_gate_w(st),
                ok2 ==> in_slice_w(actions@)
                    && qa::apply_all(g0, acts_view_w(actions@)) == qa::on_coll(g0, cs@, without(base, done(lst, i as int))),
                // [QD17-2] the trajectory so far; the state before the loop, a half-done abort
                kv == rkey_view(*key), keep == keep_view(scope.skip_transfer), q == abort_pt(coll, kv, scope.skip_replica, keep), ok3 ==> ok2,
                ok3 ==> traj_by(g0, cs@, actions@, q) && abort_mid(coll, base, kv) && kept(coll, base, keep)
                    && unrestored(coll, base, scope.skip_replica),
            decreases transfers.len() - i,
        {
            let transfer = transfers[i];
            let transfer_key = transfer.key();
            let ghost c_i = without(base, done(lst, i as int));
            proof {
                assert(lst[i as int] == *transfer);
                assert(st.transfers@.contains(*transfer) && code_related(*transfer, *key));
                if ok3 { // [QD17-3] the listed transfers are moves
                    assert forall|j: int| 0 <= j < lst.len() implies rmove(#[trigger] lst[j]) by {
                        assert(st.transfers@.contains(lst[j]) && code_related(lst[j], *key));
                    }
                }
            }

            let ghost before = actions@;
            actions.push(Action::StopTransferDriver {
                collection: collection.clone(),
                key: transfer_key,
            });
            proof { if ok2 {
                lemma_step2(g0, cs@, c_i, before, actions@, actions@.last());
                if ok3 { // [QD17-2] the moves unregistered so far are the resharding's: a half-done abort
                    lemma_done_related(st.transfers@, *key, scope.skip_transfer, lst, i as int);
                    lemma_mid_without(coll, base, kv, done(lst, i as int));
                    lemma_done_keeps(st.transfers@, *key, scope.skip_transfer, lst, i as int, base, coll);
                    assert(q(c_i));
                    lemma_by_push(g0, cs@, q, c_i, before, actions@, actions@.last());
                }
            } }

            if context.peer_id == transfer.from {
                let ghost before = actions@;
                actions.push(Action::RevertProxyShard {
                    collection: collection.clone(),
                    shard_id: transfer.shard_id,
                });
                proof { if ok2 {
                    lemma_step2(g0, cs@, c_i, before, actions@, actions@.last());
                    if ok3 { lemma_by_push(g0, cs@, q, c_i, before, actions@, actions@.last()); } // [QD17-2]
                } }
            }

            let ghost before = actions@;
            actions.push(Action::UnregisterTransfer {
                collection: collection.clone(),
                key: transfer_key,
                outcome: TransferOutcome::Abort,
            });
            proof {
                if ok2 {
                    assert(rmove(*transfer));
                    assert(transfer_key == spec_key(*transfer));
                    assert(transfer_key.to_shard_id is Some);
                    assert(mkey_view(transfer_key) == move_view(*transfer));
                    let last = actions@.last();
                    assert(last is UnregisterTransfer);
                    assert(last->UnregisterTransfer_key == transfer_key);
                    assert(last->UnregisterTransfer_collection@ == cs@);
                    assert(act_view_w(last) == Some(qa::Act::UnregisterMove { c: cs@, mv: move_view(*transfer) }));
                    lemma_step2(g0, cs@, c_i, before, actions@, actions@.last());
                    lemma_without_next(base, lst, i as int);
                    if ok3 { // [QD17-2] one more of the resharding's moves unregistered
                        let c_n = without(base, done(lst, i as int + 1));
                        lemma_done_related(st.transfers@, *key, scope.skip_transfer, lst, i as int + 1);
                        lemma_mid_without(coll, base, kv, done(lst, i as int + 1));
                        lemma_done_keeps(st.transfers@, *key, scope.skip_transfer, lst, i as int + 1, base, coll);
                        assert(q(c_n));
                        lemma_by_push(g0, cs@, q, c_n, before, actions@, actions@.last());
                    }
                }
            }
            i += 1;
        }
        proof {
            if ok2 {
                cur = without(base, done(lst, lst.len() as int));
                lemma_related_all(st, *key, scope.skip_transfer, lst);
            }
        }

        let ghost before = actions@;
        actions.push(Action::SetReshardingState {
            collection,
            state: None,
        });
        proof {
            if ok2 {
                lemma_step2(g0, cs@, cur, before, actions@, actions@.last());
                cur = coll_apply(cur, act_view_w(actions@.last()).unwrap());
                let c0 = qm::unrelated(coll, kv, keep);
                // the moves are unregistered last here, first in the model: the two orders give the same collection
                assert(cur.moves == c0.moves);
                assert(qt::belongs(c0, kv.shard, kv.key) == qt::belongs(coll, kv.shard, kv.key));
                match kv.dir {
                    qt::Dir::Up => {
                        assert(cur == qt::Coll { resharding: None, ..qm::drop_shard(c0, kv.shard, kv.key) });
                    },
                    qt::Dir::Down => {
                        assert(qm::restore(c0, kv, scope.skip_replica).shards =~= qm::restore(coll, kv, scope.skip_replica).shards) by {
                            assert forall|sh: ShardId| qt::belongs(c0, sh, kv.key) == qt::belongs(coll, sh, kv.key) by {}
                        }
                        assert(cur == qt::Coll { resharding: None, ..qm::restore(c0, kv, scope.skip_replica) });
                    },
                }
            }
            if ok { assert(qm::abort_resharding_keep(coll, scope.skip_replica, keep) == Some(cur)); }
            if ok3 { // [QD17-2] the abort done, the last crash point
                assert(cur == abort_keep_eff(coll, kv, scope.skip_replica, keep));
                lemma_by_push(g0, cs@, q, cur, before, actions@, actions@.last());
                if ok3d { // with no move left: fine for the replay of the abort
                    assert(cur == goal);
                    lemma_pt_traj_good(g0, cs@, coll, kv, actions@);
                }
            }
        }

        #[cfg(feature = "staging")]
        if let Some(resharding) = &state.resharding { // [port, QT10] a let chain, nested
            if resharding.stage < ReshardingStage::ReadHashRingCommitted {
                if resharding.direction == ReshardingDirection::Down {
                    actions.push(Action::TestCrashAfterScaleDownStateClear);
                }

                actions.push(Action::TestPauseReshardingAbort);
            }
        }

        Ok(actions)
    }

    // [QD12-3, QD18] the two loops over the hash maps, verified; the contract says what they list: one activation
    // for every replica to give back, and nothing else (`restore_listing`)
    fn plan_restore_resharding_replicas(
        &self,
        collection: &str,
        key: &ReshardKey,
        scope: AbortReshardingScope,
    ) -> (r: Actions)
        requires self.collections@.contains_key(str_key(collection@)),
        ensures restore_listing(self.collections@[str_key(collection@)], collection@, *key, scope.skip_replica, r@),
    {
    let state = self.collection(collection).expect("collection exists");

        let ghost st = *state;
        let ghost c = collection@;
        let ghost skip = scope.skip_replica;
        let mut actions = Actions::new();
        let iter = state.shards.iter();
        let ghost all = iter.remaining();
        let ghost mut n = 0int;
        proof { lemma_map_items(all, state.shards@); }
        for (shard_id, shard) in it: iter
            invariant
                it.seq() == all, n == it.index(), map_items(all, state.shards@),
                st == *state, c == collection@, skip == scope.skip_replica,
                forall|i: int| 0 <= i < actions@.len() ==> gives_back(st, c, *key, skip, #[trigger] actions@[i]),
                forall|j: int, p: PeerId| 0 <= j < n && #[trigger] restorable(st, *key, skip, *all[j].0, p)
                    ==> activation_listed(actions@, c, *all[j].0, p),
        {
            let shard_id = *shard_id;
            proof { n = n + 1; }
            if !shard_belongs_to_key(state, shard_id, key.shard_key.as_ref()) {
                continue;
            }

            if shard_id == key.shard_id {
                continue;
            }

            let iter2 = shard.replicas.iter();
            let ghost reps = iter2.remaining();
            let ghost mut m = 0int;
            proof { lemma_map_items(reps, shard.replicas@); }
            for (peer_id, replica_state) in it2: iter2
                invariant
                    it2.seq() == reps, m == it2.index(), map_items(reps, shard.replicas@),
                    st == *state, c == collection@, skip == scope.skip_replica,
                    0 < n <= all.len(), shard_id == *all[n - 1].0, *shard == *all[n - 1].1, map_items(all, state.shards@),
                    code_belongs(st, shard_id, key.shard_key), shard_id != key.shard_id,
                    forall|i: int| 0 <= i < actions@.len() ==> gives_back(st, c, *key, skip, #[trigger] actions@[i]),
                    forall|j: int, p: PeerId| 0 <= j < n - 1 && #[trigger] restorable(st, *key, skip, *all[j].0, p)
                        ==> activation_listed(actions@, c, *all[j].0, p),
                    forall|q: int| 0 <= q < m && #[trigger] restorable(st, *key, skip, shard_id, *reps[q].0)
                        ==> activation_listed(actions@, c, shard_id, *reps[q].0),
            {
                let peer_id = *peer_id;
                let replica_state = *replica_state;
                proof { m = m + 1; }
                if !replica_state.is_resharding() {
                    continue;
                }

                if scope.skip_replica == Some((shard_id, peer_id)) {
                    continue;
                }

                let ghost a0 = actions@;
                actions.push(Action::SetReplicaState {
                    collection: collection.to_string(), // [port, QT16] `collection.into()`
                    shard_id,
                    peer_id,
                    state: ReplicaState::Active,
                });
                proof {
                    lemma_restore_step(c, a0, actions@);
                    assert(activates(actions@[a0.len() as int], c, shard_id, peer_id));
                    assert(restorable(st, *key, skip, shard_id, peer_id));
                    assert forall|i: int| 0 <= i < actions@.len() implies gives_back(st, c, *key, skip, #[trigger] actions@[i]) by {
                        if i < a0.len() { assert(actions@[i] == a0[i]); }
                    }
                }
            }
            proof {
                assert forall|p: PeerId| #[trigger] restorable(st, *key, skip, shard_id, p)
                    implies activation_listed(actions@, c, shard_id, p) by {
                    let q = choose|q: int| 0 <= q < reps.len() && *(#[trigger] reps[q]).0 == p;
                }
            }
        }
        proof {
            assert forall|sh: ShardId, p: PeerId| #[trigger] restorable(st, *key, skip, sh, p)
                implies activation_listed(actions@, c, sh, p) by {
                let j = choose|j: int| 0 <= j < all.len() && *(#[trigger] all[j]).0 == sh;
            }
        }
        actions
    }

    fn plan_abort_resharding_up(&self, collection: &str, key: &ReshardKey) -> (r: Actions)
        requires self.collections@.contains_key(str_key(collection@)), // the `expect` below
        ensures
            keeps_collections(r@),
            keeps_aliases_and_peers(r@), // [QD12-6]
            no_transfer_acts(r@), // [QD12-5]
            // [QD12-3] the new shard off its key's list and dropped; under custom sharding when it has a key (R4)
            (key.shard_key is Some ==> !auto(self.collections@[str_key(collection@)])) ==> in_slice_w(r@)
                && qa::apply_all(view(*self), acts_view_w(r@)) == qa::on_coll(view(*self), collection@,
                    qm::drop_shard(coll_view(self.collections@[str_key(collection@)]), key.shard_id, opt_key_view(key.shard_key))),
            // [QD17-2] every crash point of the drop: the shard half dropped
            in_slice_w(r@),
            traj_by(view(*self), collection@, r@,
                drop_part(coll_view(self.collections@[str_key(collection@)]), key.shard_id, opt_key_view(key.shard_key))),
    {
        let ghost g0 = view(*self);
        let ghost cs = str_key(collection@);
        let ghost st = self.collections@[cs];
        let ghost coll = coll_view(st);
        proof { lemma_view_coll(*self, cs); }
        let state = self.collection(collection).expect("collection exists");

        let mut actions = Actions::new();
        let ghost mut cur = coll;
        let ghost mut unlisted = false;
        let ghost mut dropped = false;
        let ghost dp = drop_part(coll, key.shard_id, opt_key_view(key.shard_key)); // [QD17-2]
        proof {
            lemma_start2(g0, cs@, actions@);
            assert(coll == part_drop(coll, key.shard_id, opt_key_view(key.shard_key), false, false));
            lemma_by_start(g0, cs@, actions@, dp);
        }

        // [port, QT16] `.unwrap_or_default()`: the default (`Auto`) written out
        let sharding_method = match state.config.params.sharding_method {
            Some(method) => method,
            None => ShardingMethod::Auto,
        };
        let is_auto_sharding = sharding_method == ShardingMethod::Auto;

        if is_auto_sharding {
            // TODO: When starting resharding, validate that auto-sharding scale-up targets
            //       the next shard ID, so a malformed entry targeting shard 0 cannot panic here
            // [port, QT21] `NonZeroU32::new(key.shard_id).expect(..)`
            let shard_number = shard_number_of(key.shard_id, "cannot have zero shards after aborting resharding up");

            if shard_number_differs(state.config.params.shard_number, shard_number) { // [port, QT21] `!=`
                let ghost before = actions@;
                actions.push(Action::SetShardNumber {
                    collection: collection.to_string(), // [port, QT16] `collection.into()`
                    shard_number,
                });
                proof {
                    lemma_step2(g0, cs@, cur, before, actions@, actions@.last());
                    cur = coll_apply(cur, act_view_w(actions@.last()).unwrap());
                    assert(cur == part_drop(coll, key.shard_id, opt_key_view(key.shard_key), false, false)); // [QD17-2]
                    lemma_by_push(g0, cs@, dp, cur, before, actions@, actions@.last());
                }
            }
        } else if let Some(shard_key) = &key.shard_key { // [port, QT10] a let chain, nested
            if let Some(shard_ids) = state.shards_key_mapping.shard_key_to_shard_ids.get(shard_key) { // [port, QT3]
                if shard_ids.contains(&key.shard_id) {
                    let ghost before = actions@;
                    actions.push(Action::RemoveShardFromKeyMapping {
                        collection: collection.to_string(), // [port, QT16] `collection.into()`
                        shard_id: key.shard_id,
                        shard_key: clone_shard_key(shard_key), // [port, QT18] `shard_key.clone()`
                    });
                    proof {
                        lemma_step2(g0, cs@, cur, before, actions@, actions@.last());
                        cur = coll_apply(cur, act_view_w(actions@.last()).unwrap());
                        unlisted = true;
                        assert(cur == part_drop(coll, key.shard_id, opt_key_view(key.shard_key), true, false)); // [QD17-2]
                        lemma_by_push(g0, cs@, dp, cur, before, actions@, actions@.last());
                    }
                }
            }
        }

        if state.shards.contains_key(&key.shard_id) {
            let ghost before = actions@;
            actions.push(Action::DropShard {
                collection: collection.to_string(), // [port, QT16] `collection.into()`
                shard_id: key.shard_id,
            });
            proof {
                lemma_step2(g0, cs@, cur, before, actions@, actions@.last());
                cur = coll_apply(cur, act_view_w(actions@.last()).unwrap());
                dropped = true;
                assert(cur == part_drop(coll, key.shard_id, opt_key_view(key.shard_key), unlisted, true)); // [QD17-2]
                lemma_by_push(g0, cs@, dp, cur, before, actions@, actions@.last());
            }
        }
        proof {
            if key.shard_key is Some ==> !auto(st) {
                lemma_drop_shard_code(st, key.shard_id, key.shard_key, cur, unlisted, dropped);
            }
        }

        actions
    }

    pub fn plan_transfer(
        &self,
        context: &NodeContext,
        collection_name: &str,
        op: &ShardTransferOperations,
    ) -> (r: StorageResult<Actions>)
        ensures
            // [QD3-3] the transfer operations of the first slice refine the model's, under the premises
            r is Ok && gate_w(*self) && qs::inv(view(*self)) && transfer_op_view(*self, collection_name@, *op) is Some
                && op_premises(view(*self), transfer_op_view(*self, collection_name@, *op).unwrap())
                ==> refines(*self, transfer_op_view(*self, collection_name@, *op).unwrap(), r.unwrap()@),
            // [QD12-5] the operations on a move refine the model's, with moves registered, under the premises
            r is Ok && gate_w(*self) && qs::inv(view(*self)) && move_op_view(*self, collection_name@, *op) is Some
                && op_premises(view(*self), move_op_view(*self, collection_name@, *op).unwrap())
                ==> refines_w(*self, move_op_view(*self, collection_name@, *op).unwrap(), r.unwrap()@),
            // [QD4-2] the transfer operations P1 covers, at any state of the slice: when one is accepted, and what
            // it does
            gate(*self) && context.is_distributed && transfer_in_scope(*op)
                && transfers_ok_for(view(*self), resolve(*self, collection_name@)@, *op) ==> {
                let c = resolve(*self, collection_name@)@;
                &&& r is Ok <==> transfer_accepts(view(*self), c, *op)
                &&& r is Ok ==> in_slice(r.unwrap()@) && strip(acts_view(r.unwrap()@)) == transfer_acts(view(*self), c, *op)
                    && keeps_aliases_and_peers(r.unwrap()@)
            },
            // [QD13-1] for P3: when an operation on a move is accepted, from a state that satisfies P2
            gate_w(*self) && qs::inv(view(*self)) && move_op_view(*self, collection_name@, *op) is Some ==>
                (r is Ok <==> mv_accepts(view(*self), context.is_distributed, move_op_view(*self, collection_name@, *op).unwrap())),
            r is Ok && (*op is Start || *op is Finish || *op is Abort) ==> keeps_aliases_and_peers(r.unwrap()@),
            // [QD13-3] for P3, with moves registered: when an operation on an ordinary transfer is accepted
            gate_w(*self) && transfer_in_scope(*op) ==>
                (r is Ok <==> context.is_distributed && transfer_accepts_w(view(*self), resolve(*self, collection_name@)@, *op)),
            // [QD17-3] P1 for the operations on a move, at any state of the scope (no invariant: a crash leaves none).
            // When one is accepted, on the view, where a shard is under one key; what its plan does, and every crash
            // point of the plan a state from which the replay is fine
            r is Ok ==> self.collections@.contains_key(resolve(*self, collection_name@)),
            gate_w(*self) && move_op_view(*self, collection_name@, *op) is Some
                && (self.collections@.contains_key(resolve(*self, collection_name@))
                    ==> keys_single(coll_view(self.collections@[resolve(*self, collection_name@)]))) ==>
                (r is Ok <==> mv_accepts(view(*self), context.is_distributed, move_op_view(*self, collection_name@, *op).unwrap())),
            r is Ok && gate_w(*self) && move_op_view(*self, collection_name@, *op) is Some
                && mv_p1_op(move_op_view(*self, collection_name@, *op).unwrap())
                && mv_pre(coll_view(self.collections@[resolve(*self, collection_name@)]), move_op_view(*self, collection_name@, *op).unwrap()) ==> ({
                let c = resolve(*self, collection_name@);
                let o = move_op_view(*self, collection_name@, *op).unwrap();
                &&& mv_does(*self, c, o, r.unwrap()@)
                &&& mv_traj(view(*self), c@, self.peer_address_by_id@.dom(), o, mv_eff(coll_view(self.collections@[c]), o), r.unwrap()@)
            }),
    {
        // TODO: Validate transfer keys and operations.
        //
        // `StreamRecords` may specify `to_shard_id`, with or without `filter`;
        // `filter` always requires `to_shard_id`.
        // `Snapshot` and `WalDelta` must specify neither `to_shard_id` nor `filter`.
        // `ReshardingStreamRecords` must specify `to_shard_id` and must not specify `filter`.
        //
        // `Restart` can only restart a non-resharding transfer with neither
        // `to_shard_id` nor `filter`.
        //
        // Current validation accepts some invalid combinations and rejects some valid ones.

        proof { lemma_collections_view(self.collections@, resolve(*self, collection_name@)); } // [QD4-2]
        let collection = self.resolve_collection(collection_name)?;

        if !context.is_distributed {
            return Err(StorageError::service_error(
                "Can't handle transfer, this is a single node deployment",
            ));
        }
        let ghost cs = collection;
        proof { if gate(*self) { lemma_gate_narrow(*self); } } // [QD12-5d]
        proof { // [QD4-2]; [QD12-5] P2 of the cluster is P2 of this collection
            lemma_view_coll(*self, collection);
            if qs::inv(view(*self)) {
                assert(qs::coll_resharding_ok(view(*self).collections[collection@]));
            }
        }

        // [port, QT16] the result bound to a name
        let r = match op {
            ShardTransferOperations::Start(transfer) => {
                self.plan_start_transfer(context, collection, transfer)
            }

            ShardTransferOperations::Restart(restart) => {
                self.plan_restart_transfer(context, collection, restart)
            }

            ShardTransferOperations::Finish(transfer) => {
                self.plan_finish_transfer(context, collection, transfer)
            }

            &ShardTransferOperations::SnapshotRecovered(key)
            | &ShardTransferOperations::RecoveryToPartial(key) => {
                self.plan_recovery_to_partial(collection, key)
            }

            &ShardTransferOperations::Abort {
                transfer,
                reason: _,
            } => {
                proof { // [QD3-3], [QD4-2]
                    if gate_w(*self) && transfer.to_shard_id is None {
                        lemma_registered_key(self.collections@[collection], transfer);
                    }
                    if gate_w(*self) && qs::inv(view(*self)) && transfer.to_shard_id is None
                        && op_premises(view(*self), qm::Op::AbortTransfer { c: collection@, k: key_view(transfer) }) {
                        lemma_abort_refines(*self, collection, transfer);
                    }
                }
                self.plan_abort_transfer(context, collection, transfer)
            }
        };
        proof { // [QD13-3] an ordinary transfer's acceptance, on the view, with moves registered
            if gate_w(*self) && transfer_in_scope(*op) {
                let st = self.collections@[cs];
                if *op is Start {
                    lemma_validate_view_w(st, self.peer_address_by_id@, op->Start_0, view(*self), cs@);
                } else if *op is Finish {
                    lemma_registered_key(st, spec_key(op->Finish_0));
                } else {
                    lemma_registered_key(st, op->Abort_transfer);
                }
            }
        }
        proof { // [QD13-1] a move's acceptance, on the view
            if gate_w(*self) && qs::inv(view(*self)) && move_op_view(*self, collection_name@, *op) is Some {
                let st = self.collections@[cs];
                crate::protocol::Qdrant::p2::lemma_inv_colls(view(*self));
                lemma_keys_unique(st);
                if *op is Start {
                    lemma_validate_mv_view(st, self.peer_address_by_id@, op->Start_0);
                } else if *op is Finish {
                    let t = op->Finish_0;
                    lemma_move_registered(st, spec_key(t));
                    assert(mkey_view(spec_key(t)) == move_view(t));
                } else if *op is Abort {
                    lemma_move_registered(st, op->Abort_transfer);
                }
            }
        }
        proof { // [QD17-3] a move's acceptance, on the view, from the keys alone
            if gate_w(*self) && move_op_view(*self, collection_name@, *op) is Some && keys_single(coll_view(self.collections@[cs])) {
                let st = self.collections@[cs];
                lemma_keys_unique2(st);
                if *op is Start {
                    lemma_validate_mv_view(st, self.peer_address_by_id@, op->Start_0);
                } else if *op is Finish {
                    let t = op->Finish_0;
                    lemma_move_registered(st, spec_key(t));
                    assert(mkey_view(spec_key(t)) == move_view(t));
                } else if *op is Abort {
                    lemma_move_registered(st, op->Abort_transfer);
                }
            }
        }
        proof { // [QD12-5] a move's step on its collection is the model's step
            if r is Ok && gate_w(*self) && qs::inv(view(*self)) && move_op_view(*self, collection_name@, *op) is Some
                && op_premises(view(*self), move_op_view(*self, collection_name@, *op).unwrap()) {
                lemma_mv_refines(*self, cs, move_op_view(*self, collection_name@, *op).unwrap(), r.unwrap()@);
            }
        }
        r
    }

    fn plan_start_transfer(
        &self,
        context: &NodeContext,
        collection: String,
        transfer: &ShardTransfer,
    ) -> (r: StorageResult<Actions>)
        requires self.collections@.contains_key(collection), // [QD2-c] the `expect` below
        ensures
            // [QD3-3] in the first slice, under the premises: the model's start
            r is Ok && gate_w(*self) && ordinary(*transfer)
                && op_premises(view(*self), qm::Op::StartTransfer { c: collection@, t: transfer_view(*transfer) })
                ==> refines(*self, qm::Op::StartTransfer { c: collection@, t: transfer_view(*transfer) }, r.unwrap()@),
            // [QD12-5] a move's start, with moves registered, under its premise
            r is Ok && gate_w(*self) && rmove(*transfer)
                && rs_free(view(*self), qm::Op::StartMove { c: collection@, mv: move_view(*transfer) })
                ==> mv_refines(*self, collection, qm::Op::StartMove { c: collection@, mv: move_view(*transfer) }, r.unwrap()@),
            // [QD4-2] for P1, at any state of the slice: when the start is accepted, and what it does
            gate(*self) && ordinary(*transfer) ==>
                (r is Ok <==> start_accepts(view(*self), collection@, transfer_view(*transfer))),
            r is Ok && gate(*self) && ordinary(*transfer) ==> in_slice(r.unwrap()@)
                && strip(acts_view(r.unwrap()@)) == start_acts(collection@, transfer_view(*transfer))
                && keeps_aliases_and_peers(r.unwrap()@),
            // [QD13-3] for P3, with moves registered: an ordinary start is accepted exactly when its validation passes
            ordinary(*transfer) ==> (r is Ok <==> validate_ok(*transfer, self.peer_address_by_id@, self.collections@[collection])),
            // [QD13-1] for P3: a move's start is accepted exactly when its validation passes and a resharding is in
            // progress
            rmove(*transfer) && keys_unique(self.collections@[collection]) ==>
                (r is Ok <==> validate_mv_ok(*transfer, self.peer_address_by_id@, self.collections@[collection])
                    && self.collections@[collection].resharding is Some),
            r is Ok ==> keeps_aliases_and_peers(r.unwrap()@),
            // [QD17-3] a move's start at any state of the scope, under P1's premise: what the plan does, and every
            // crash point of it a state from which the replay is fine
            r is Ok && gate_w(*self) && rmove(*transfer) && mv_pre(coll_view(self.collections@[collection]), qm::Op::StartMove { c: collection@, mv: move_view(*transfer) }) ==> {
                &&& mv_does(*self, collection, qm::Op::StartMove { c: collection@, mv: move_view(*transfer) }, r.unwrap()@)
                &&& mv_traj(view(*self), collection@, self.peer_address_by_id@.dom(), qm::Op::StartMove { c: collection@, mv: move_view(*transfer) },
                        mv_eff(coll_view(self.collections@[collection]), qm::Op::StartMove { c: collection@, mv: move_view(*transfer) }), r.unwrap()@)
            },
    {
        let ghost g0 = view(*self);
        let ghost cs = collection;
        let ghost t0 = *transfer;
        let ghost slice = ordinary(*transfer);
        let ghost mut g = g0;
        // [QD12-5] the move's case
        let ghost mw = gate_w(*self) && rmove(*transfer);
        let ghost collw = coll_view(self.collections@[collection]);
        let ghost mut cur = collw;
        // [QD17-3] the actions and the collection after each push, for the trajectory
        let ghost mut a_reg: Seq<Action> = Seq::empty();
        let ghost mut a_init: Seq<Action> = Seq::empty();
        let ghost mut a_set: Seq<Action> = Seq::empty();
        let ghost mut c_reg = collw;
        let ghost mut c_set = collw;
        let ghost mut init_pushed = false;
        let ghost mut spawn_pushed = false;
        proof {
            lemma_view_coll(*self, cs);
            reveal(rs_free);
            if gate(*self) && slice {
                lemma_validate_view(self.collections@[cs], self.peer_address_by_id@, t0, g0, cs@);
            }
        }
        let state = self.collection(&collection).expect("collection exists");
        validate_transfer(transfer, &self.peer_address_by_id, state)?;

        let method = self.resolve_transfer_method(context, state, transfer)?;

        let mut transfer = transfer.clone();
        transfer.method = Some(method);
        proof { if slice || mw { assert(transfer == t0); } }

        let mut actions = Actions::new();
        proof {
            lemma_acts_empty(g0, actions@);
            assert(acts_view(actions@).len() == 0);
            lemma_start2(g0, cs@, actions@); // [QD12-5]
        }

        #[cfg(feature = "staging")]
        if context.peer_id == transfer.from {
            actions.push(Action::TestPauseShardTransferStart);
        }

        let ghost before = actions@;
        actions.push(Action::RegisterTransfer {
            collection: collection.clone(),
            transfer: transfer.clone(),
        });
        proof {
            if slice {
                lemma_pushed(g0, before, actions@, actions@.last());
                g = qa::apply(g, act_view(actions@.last()).unwrap());
                lemma_pushed_strip(before, actions@, actions@.last());
                lemma_keeps_push(before, actions@, actions@.last());
            }
            if mw { // [QD12-5] the move registered
                lemma_step2(g0, cs@, cur, before, actions@, actions@.last());
                cur = coll_apply(cur, act_view_w(actions@.last()).unwrap());
            }
            a_reg = actions@; a_init = actions@; c_reg = cur; // [QD17-3]
        }

        let destination_shard = transfer.to_shard_id.unwrap_or(transfer.shard_id);

        if context.peer_id == transfer.to {
            let ghost before = actions@;
            actions.push(Action::InitLocalShard {
                collection: collection.clone(),
                shard_id: destination_shard,
                mode: LocalShardInitMode::EnsureExists,
            });
            proof {
                lemma_pushed(g0, before, actions@, actions@.last());
                lemma_pushed_strip(before, actions@, actions@.last());
                lemma_keeps_push(before, actions@, actions@.last());
                if mw { lemma_step2(g0, cs@, cur, before, actions@, actions@.last()); }
                a_init = actions@; init_pushed = true; // [QD17-3]
            }
        }

        let initial_state = initial_replica_state_for_transfer(state, method)?;

        let ghost before = actions@;
        actions.push(Action::SetReplicaState {
            collection: collection.clone(),
            shard_id: destination_shard,
            peer_id: transfer.to,
            state: initial_state,
        });
        proof {
            lemma_pushed(g0, before, actions@, actions@.last());
            g = qa::apply(g, act_view(actions@.last()).unwrap());
            lemma_pushed_strip(before, actions@, actions@.last());
            lemma_keeps_push(before, actions@, actions@.last());
            if mw { // [QD12-5] the destination replica in the resharding's state
                lemma_step2(g0, cs@, cur, before, actions@, actions@.last());
                cur = coll_apply(cur, act_view_w(actions@.last()).unwrap());
            }
            a_set = actions@; c_set = cur; // [QD17-3]
        }

        if context.peer_id == transfer.from {
            let ghost before = actions@;
            actions.push(Action::SpawnTransferDriver {
                collection,
                transfer,
            });
            proof {
                lemma_pushed(g0, before, actions@, actions@.last());
                lemma_pushed_strip(before, actions@, actions@.last());
                lemma_keeps_push(before, actions@, actions@.last());
                if mw { lemma_step2(g0, cs@, cur, before, actions@, actions@.last()); }
                spawn_pushed = true; // [QD17-3]
            }
        }

        proof {
            let mop = qm::Op::StartMove { c: cs@, mv: move_view(t0) };
            if mw && mv_pre(collw, mop) { // [QD17-3] the accepted start on the view; its three states; the trajectory
                let st = self.collections@[cs];
                let mv = move_view(t0);
                let peers = self.peer_address_by_id@.dom();
                lemma_keys_unique2(st);
                lemma_validate_mv_view(st, self.peer_address_by_id@, t0);
                assert(mv_start_accepts(collw, peers, mv));
                lemma_start_move_points(collw, peers, mv, cs@);
                let q = mv_good(peers, mop, mv_eff(collw, mop));
                assert(rstate_view(initial_state) == qm::move_state(collw));
                assert(c_reg == registered(collw, mv));
                assert(c_set == mv_eff(collw, mop));
                let e = Seq::<Action>::empty();
                lemma_by_start(g0, cs@, e, q);
                lemma_by_push(g0, cs@, q, c_reg, e, a_reg, a_reg.last());
                if init_pushed { lemma_by_push(g0, cs@, q, c_reg, a_reg, a_init, a_init.last()); }
                lemma_by_push(g0, cs@, q, c_set, a_init, a_set, a_set.last());
                if spawn_pushed { lemma_by_push(g0, cs@, q, c_set, a_set, actions@, actions@.last()); }
            }
            if mw && rs_free(g0, mop) { // [QD12-5]
                assert(rstate_view(initial_state) == qm::move_state(collw));
                assert(cur == qm::start_move_after(collw, move_view(t0)));
                assert(qm::move_step(collw, mop) == Some(cur));
            }
            if gate(*self) && slice {
                let tv = transfer_view(t0);
                assert(rstate_view(initial_state) == tv.running_state());
                assert(strip(acts_view(actions@)) =~= start_acts(cs@, tv));
            }
            let op = qm::Op::StartTransfer { c: cs@, t: transfer_view(t0) };
            if gate_w(*self) && slice && op_premises(g0, op) {
                lemma_view_coll(*self, cs);
                let st = self.collections@[cs];
                let coll = coll_view(st);
                let tv = transfer_view(t0);
                lemma_not_involved(st, t0, t0.from);
                lemma_not_involved(st, t0, t0.to);
                assert(rstate_view(st.shards@[t0.shard_id].replicas@[t0.from]).active());
                assert(rstate_view(initial_state) == tv.running_state());
                let c1 = qm::set_replica(coll, tv.shard, tv.to, tv.running_state());
                let after = qt::Coll { transfers: c1.transfers.insert(tv), ..c1 };
                assert(qm::coll_step(g0, coll, op) == Some(after));
                lemma_on_coll_twice(g0, cs@, qt::Coll { transfers: coll.transfers.insert(tv), ..coll }, after);
                assert(g == qa::on_coll(g0, cs@, after));
                lemma_coll_refines(*self, cs, op, actions@);
            }
        }
        Ok(actions)
    }

    fn resolve_transfer_method(
        &self,
        context: &NodeContext,
        state: &State,
        transfer: &ShardTransfer,
    ) -> (r: StorageResult<ShardTransferMethod>)
        ensures transfer.method is Some ==> r is Ok && r.unwrap() == transfer.method.unwrap(), // [QD3-3]
    {
        if let Some(method) = transfer.method {
            return Ok(method);
        }

        if self.all_peers_at_version(&Version::new(1, 18, 0)) {
            return Err(err_transfer_without_method(transfer.shard_id, transfer.from, transfer.to)); // [port, QT17]
        }

        let optimizers = match &context.optimizers_overwrite {
            Some(overwrite) => state.config.optimizer_config.update(overwrite),
            None => state.config.optimizer_config.clone(),
        };

        let prevent_unoptimized = optimizers.prevent_unoptimized.unwrap_or(false);

        let method = if prevent_unoptimized {
            ShardTransferMethod::Snapshot
        } else {
            context
                .default_shard_transfer_method
                .unwrap_or(ShardTransferMethod::StreamRecords)
        };

        Ok(method)
    }

    fn plan_restart_transfer(
        &self,
        context: &NodeContext,
        collection: String,
        restart: &ShardTransferRestart,
    ) -> StorageResult<Actions>
        requires self.collections@.contains_key(collection), // [QD2-c] the `expect` below
    {
        let state = self.collection(&collection).expect("collection exists");

        let key = restart.key();
        let method = restart.method;

        let Some(mut transfer) = transfer_by_key(state, key).cloned() else {
            return Err(missing_transfer(key));
        };

        if transfer.method == Some(method) {
            return Ok(Actions::new());
        }

        let initial_state = initial_replica_state_for_transfer(state, method)?;

        if !state.shards.contains_key(&transfer.shard_id) {
            return Err(err_shard_doesnt_exist(transfer.shard_id)); // [port, QT17]
        }

        // Transfer restart should only be used for *ordinary* transfers.
        // Ordinary transfers must never specify `to_shard_id` and `filter`.

        let is_ordinary_transfer =
            // inhibit rustfmt
            transfer.method != Some(ShardTransferMethod::ReshardingStreamRecords)
            && transfer.to_shard_id.is_none()
            && transfer.filter.is_none();

        if !is_ordinary_transfer {
            log::error!(
                "Unsupported restart of transfer {key:?} (method: {:?}); \
                 only non-resharding transfers without `to_shard_id` or `filter` can be restarted",
                transfer.method,
            );

            // [port, QT7] `debug_assert_ne!` / `debug_assert_eq!`
            debug_check(transfer.method != Some(ShardTransferMethod::ReshardingStreamRecords), "resharding transfer restarted");

            debug_check(transfer.to_shard_id.is_none(), "restarted transfer has a target shard");
            debug_check(transfer.filter.is_none(), "restarted transfer has a filter");
        }

        if method == ShardTransferMethod::ReshardingStreamRecords {
            log::error!(
                "Unsupported restart method `ReshardingStreamRecords` requested \
                 for transfer {key:?}",
            );

            debug_check(method != ShardTransferMethod::ReshardingStreamRecords, "restart to resharding"); // [port, QT7]
        }

        transfer.method = Some(method);
        transfer.to_shard_id = None;
        transfer.filter = None;

        let mut actions = vec![Action::StopTransferDriver {
            collection: collection.clone(),
            key,
        }];

        if context.peer_id == transfer.from {
            actions.push(Action::RevertProxyShard {
                collection: collection.clone(),
                shard_id: transfer.shard_id,
            });
        }

        if context.peer_id == restart.to {
            actions.push(Action::InitLocalShard {
                collection: collection.clone(),
                shard_id: transfer.shard_id,
                mode: LocalShardInitMode::ResetToEmpty,
            });
        }

        // [port, QT16] `actions.extend([a, b])`: two pushes
        actions.push(Action::SetReplicaState {
            collection: collection.clone(),
            shard_id: transfer.shard_id,
            peer_id: transfer.to,
            state: initial_state,
        });
        actions.push(Action::SetTransferMethod {
            collection: collection.clone(),
            key,
            method,
        });

        if context.peer_id == restart.from {
            actions.push(Action::SpawnTransferDriver {
                collection,
                transfer,
            });
        }

        Ok(actions)
    }

    fn plan_finish_transfer(
        &self,
        context: &NodeContext,
        collection: String,
        transfer: &ShardTransfer,
    ) -> (r: StorageResult<Actions>)
        requires self.collections@.contains_key(collection), // [QD2-c] the `expect` below
        ensures
            // [QD3-3] in the first slice: the model's finish
            r is Ok && gate_w(*self) && ordinary(*transfer)
                ==> refines(*self, qm::Op::FinishTransfer { c: collection@, t: transfer_view(*transfer) }, r.unwrap()@),
            // [QD12-5] a move's finish, with moves registered, under its premise
            r is Ok && gate_w(*self) && rmove(*transfer)
                && rs_free(view(*self), qm::Op::FinishMove { c: collection@, mv: move_view(*transfer) })
                ==> mv_refines(*self, collection, qm::Op::FinishMove { c: collection@, mv: move_view(*transfer) }, r.unwrap()@),
            // [QD4-2] for P1, at any state of the slice: accepted exactly when the name is registered; its
            // state-changing actions
            gate(*self) && ordinary(*transfer) ==>
                (r is Ok <==> qt::has_key(coll_view(self.collections@[collection]), transfer_view(*transfer).key())),
            r is Ok && gate(*self) && ordinary(*transfer) ==> in_slice(r.unwrap()@)
                && strip(acts_view(r.unwrap()@)) == finish_acts(coll_view(self.collections@[collection]), collection@,
                    transfer_view(*transfer))
                && keeps_aliases_and_peers(r.unwrap()@),
            r is Ok ==> keeps_aliases_and_peers(r.unwrap()@),
            // [QD17-3] a move's finish at any state of the scope: what the plan does, and every crash point of it a
            // state from which the replay is fine
            r is Ok && gate_w(*self) && rmove(*transfer) && mv_pre(coll_view(self.collections@[collection]), qm::Op::FinishMove { c: collection@, mv: move_view(*transfer) }) ==> {
                &&& mv_does(*self, collection, qm::Op::FinishMove { c: collection@, mv: move_view(*transfer) }, r.unwrap()@)
                &&& mv_traj(view(*self), collection@, self.peer_address_by_id@.dom(), qm::Op::FinishMove { c: collection@, mv: move_view(*transfer) },
                        mv_eff(coll_view(self.collections@[collection]), qm::Op::FinishMove { c: collection@, mv: move_view(*transfer) }), r.unwrap()@)
            },
            // [QD13-1] for P3: accepted exactly when the name is registered
            r is Ok <==> (exists|e: ShardTransfer| #[trigger] self.collections@[collection].transfers@.contains(e) && spec_key(e) == spec_key(*transfer)),
    {
        let ghost g0 = view(*self);
        let ghost cs = collection;
        let ghost slice = ordinary(*transfer);
        let ghost mut g = g0;
        // [QD12-5] the move's case
        let ghost mw = gate_w(*self) && rmove(*transfer);
        let ghost collw = coll_view(self.collections@[collection]);
        let ghost mut cur = collw;
        // [QD17-3] the actions and the collection after each push, for the trajectory
        let ghost mut a_stop: Seq<Action> = Seq::empty();
        let ghost mut a_set: Seq<Action> = Seq::empty();
        let ghost mut a_unp: Seq<Action> = Seq::empty();
        let ghost mut c_set = collw;
        let ghost mut set_pushed = false;
        let ghost mut unp_pushed = false;
        proof {
            lemma_view_coll(*self, cs);
            reveal(rs_free);
            if gate(*self) { lemma_gate_narrow(*self); } // [QD12-5d]
            if gate_w(*self) && slice {
                lemma_registered_key(self.collections@[cs], spec_key(*transfer));
            }
        }
        let state = self.collection(&collection).expect("collection exists");

        let key = transfer.key();

        if transfer_by_key(state, key).is_none() {
            return Err(missing_transfer(key));
        }

        let mut actions = vec![Action::StopTransferDriver {
            collection: collection.clone(),
            key,
        }];
        proof {
            lemma_acts_empty(g0, Seq::<Action>::empty());
            assert(actions@ =~= Seq::<Action>::empty().push(actions@[0]));
            lemma_pushed(g0, Seq::<Action>::empty(), actions@, actions@[0]);
            if mw { // [QD12-5]
                lemma_start2(g0, cs@, Seq::<Action>::empty());
                lemma_step2(g0, cs@, cur, Seq::<Action>::empty(), actions@, actions@[0]);
            }
            a_stop = actions@; a_set = actions@; a_unp = actions@; // [QD17-3]
        }

        let is_resharding = transfer.is_resharding();
        let destination_shard = transfer.to_shard_id.unwrap_or(transfer.shard_id);

        let mut is_destination_active = false;

        if let Some(shard) = state.shards.get(&destination_shard) { // [port, QT10] a let chain, nested
            if shard.replicas.contains_key(&transfer.to) {
                let replica_state = if is_resharding {
                    // [port, QT16] `state.resharding.as_ref().map(|state| state.direction)`: matched directly
                    match &state.resharding {
                        Some(resharding) => match resharding.direction {
                            ReshardingDirection::Up => ReplicaState::Resharding,
                            ReshardingDirection::Down => ReplicaState::ReshardingScaleDown,
                        },
                        None => ReplicaState::Dead,
                    }
                } else {
                    ReplicaState::Active
                };

                let ghost before = actions@;
                actions.push(Action::SetReplicaState {
                    collection: collection.clone(),
                    shard_id: destination_shard,
                    peer_id: transfer.to,
                    state: replica_state,
                });
                proof {
                    lemma_pushed(g0, before, actions@, actions@.last());
                    g = qa::apply(g, act_view(actions@.last()).unwrap());
                    if mw { // [QD12-5] the destination replica in the resharding's state
                        assert(rstate_view(replica_state) == qm::move_state(collw));
                        lemma_step2(g0, cs@, cur, before, actions@, actions@.last());
                        cur = coll_apply(cur, act_view_w(actions@.last()).unwrap());
                    }
                    a_set = actions@; a_unp = actions@; c_set = cur; set_pushed = true; // [QD17-3]
                }

                is_destination_active = replica_state == ReplicaState::Active;
            }
        }

        let source_exists = state.shards.contains_key(&transfer.shard_id);
        let keep_source = transfer.sync || is_resharding;

        if source_exists && keep_source && context.peer_id == transfer.from {
            let ghost before = actions@;
            actions.push(Action::UnproxifyShard {
                collection: collection.clone(),
                shard_id: transfer.shard_id,
            });
            proof {
                lemma_pushed(g0, before, actions@, actions@.last());
                if mw { lemma_step2(g0, cs@, cur, before, actions@, actions@.last()); }
                a_unp = actions@; unp_pushed = true; // [QD17-3]
            }
        }

        if source_exists && !keep_source && is_destination_active {
            if context.peer_id == transfer.from {
                let ghost before = actions@;
                actions.push(Action::InvalidateCleanLocalShards {
                    collection: collection.clone(),
                    shard_ids: vec![transfer.shard_id],
                });
                proof { lemma_pushed(g0, before, actions@, actions@.last()); }
            }

            let ghost before = actions@;
            actions.push(Action::RemoveReplica {
                collection: collection.clone(),
                shard_id: transfer.shard_id,
                peer_id: transfer.from,
            });
            proof {
                lemma_pushed(g0, before, actions@, actions@.last());
                g = qa::apply(g, act_view(actions@.last()).unwrap());
            }
        }

        let ghost before = actions@;
        actions.push(Action::UnregisterTransfer {
            collection,
            key,
            outcome: TransferOutcome::Finish,
        });
        proof {
            let mop = qm::Op::FinishMove { c: cs@, mv: move_view(*transfer) };
            if mw { // [QD12-5] the registered move unregistered
                let st = self.collections@[cs];
                let e = choose|e: ShardTransfer| #[trigger] st.transfers@.contains(e) && spec_key(e) == key;
                assert(rmove(e));
                lemma_move_in_view(st, e);
                lemma_step2(g0, cs@, cur, before, actions@, actions@.last());
                cur = coll_apply(cur, act_view_w(actions@.last()).unwrap());
                assert(cur == qm::finish_move_after(collw, move_view(*transfer)));
            }
            if mw && rs_free(g0, mop) { assert(qm::move_step(collw, mop) == Some(cur)); }
            if mw && mv_pre(collw, mop) { // [QD17-3] the registered move on the view; its three states; the trajectory
                let st = self.collections@[cs];
                let mv = move_view(*transfer);
                let peers = self.peer_address_by_id@.dom();
                lemma_move_registered(st, key);
                assert(mkey_view(key) == mv);
                lemma_finish_move_points(collw, peers, mv, cs@);
                let q = mv_good(peers, mop, mv_eff(collw, mop));
                assert(c_set == landed(collw, mv));
                assert(cur == mv_eff(collw, mop));
                let e0 = Seq::<Action>::empty();
                lemma_by_start(g0, cs@, e0, q);
                lemma_by_push(g0, cs@, q, collw, e0, a_stop, a_stop[0]);
                if set_pushed { lemma_by_push(g0, cs@, q, c_set, a_stop, a_set, a_set.last()); }
                if unp_pushed { lemma_by_push(g0, cs@, q, c_set, a_set, a_unp, a_unp.last()); }
                lemma_by_push(g0, cs@, q, cur, a_unp, actions@, actions@.last());
            }
            let tv = transfer_view(*transfer);
            let op = qm::Op::FinishTransfer { c: cs@, t: tv };
            if gate_w(*self) && slice {
                lemma_view_coll(*self, cs);
                let st = self.collections@[cs];
                let coll = coll_view(st);
                let e = choose|e: ShardTransfer| #[trigger] st.transfers@.contains(e) && spec_key(e) == key;
                assert(ordinary(e)); // [QD12-5d] the name has no target shard
                lemma_transfer_in_view(st, e);
                assert(qt::has_key(coll, tv.key()));
                let dest = coll.shards.contains_key(tv.shard) && coll.shards[tv.shard].contains_key(tv.to);
                let c1 = if dest { qm::set_replica(coll, tv.shard, tv.to, qt::RState::Active) } else { coll };
                let c2 = if !tv.sync && dest { qm::drop_replica(c1, tv.shard, tv.from) } else { c1 };
                if dest {
                    if !tv.sync {
                        lemma_on_coll_twice(g0, cs@, c1, c2);
                    }
                } else {
                    lemma_on_coll_same(g0, cs@);
                }
                assert(g == qa::on_coll(g0, cs@, c2));
                lemma_pushed(g0, before, actions@, actions@.last());
                lemma_unregister_end(g0, cs@, c2, g, key_view(key), tv.key());
                lemma_coll_refines(*self, cs, op, actions@);
                assert(strip(acts_view(actions@)) =~= finish_acts(coll, cs@, tv)); // [QD4-2]
            }
        }

        Ok(actions)
    }

    fn plan_recovery_to_partial(
        &self,
        collection: String,
        key: ShardTransferKey,
    ) -> StorageResult<Actions>
        requires self.collections@.contains_key(collection), // [QD2-c] the `expect` below
    {
        let state = self.collection(&collection).expect("collection exists");

        let Some(transfer) = transfer_by_key(state, key) else {
            return Err(missing_transfer(key));
        };

        // `RecoveryToPartial` should only be used for `Snapshot` and `WalDelta` transfers.
        // These transfer methods must never specify `to_shard_id` or `filter`.

        let is_snapshot_or_wal_delta = matches!(
            transfer.method,
            Some(ShardTransferMethod::Snapshot | ShardTransferMethod::WalDelta),
        );

        let has_optional_fields = transfer.to_shard_id.is_some() || transfer.filter.is_some();

        if !is_snapshot_or_wal_delta || has_optional_fields {
            log::error!(
                "Unsupported `RecoveryToPartial` for transfer {key:?} (method: {:?}); \
                 expected a `Snapshot` or `WalDelta` transfer without `to_shard_id` or `filter`",
                transfer.method,
            );

            // [port, QT7] `debug_assert!` / `debug_assert_eq!`
            debug_check(is_snapshot_or_wal_delta, "RecoveryToPartial of another method");
            debug_check(transfer.to_shard_id.is_none(), "RecoveryToPartial with a target shard");
            debug_check(transfer.filter.is_none(), "RecoveryToPartial with a filter");
        }

        // [port, QT16] `.get(..).and_then(|shard| shard.replicas.get(..)).copied().ok_or_else(|| ..)?`: matched
        let current = match state.shards.get(&key.shard_id) {
            Some(shard) => match shard.replicas.get(&key.to) {
                Some(current) => *current,
                None => return Err(err_replica_of_missing(key.to, &collection, key.shard_id)), // [port, QT17]
            },
            None => return Err(err_replica_of_missing(key.to, &collection, key.shard_id)), // [port, QT17]
        };

        let is_partial_snapshot_or_recovery = matches!(
            current,
            ReplicaState::PartialSnapshot | ReplicaState::Recovery
        );

        if !is_partial_snapshot_or_recovery {
            return Err(err_replica_unexpected_state(key.to, &collection, key.shard_id, current)); // [port, QT17]
        }

        Ok(vec![Action::SetReplicaState {
            collection,
            shard_id: key.shard_id,
            peer_id: key.to,
            state: ReplicaState::Partial,
        }])
    }

    fn plan_abort_transfer(
        &self,
        context: &NodeContext,
        collection: String,
        key: ShardTransferKey,
    ) -> (r: StorageResult<Actions>)
        requires self.collections@.contains_key(collection), // [QD2-c] the `expect` below
        ensures
            r is Ok ==> keeps_collections(r.unwrap()@),
            // [QD3-3] the transfer is registered, and in the first slice this is the model's abort
            r is Ok ==> exists|t: ShardTransfer| #[trigger] self.collections@[collection].transfers@.contains(t)
                && spec_key(t) == key,
            r is Ok && gate_w(*self) && key.to_shard_id is None && qs::coll_transfers_ok(coll_view(self.collections@[collection])) ==>
                in_slice(r.unwrap()@) && qa::apply_all(view(*self), acts_view(r.unwrap()@))
                    == qa::on_coll(view(*self), collection@, qm::abort(coll_view(self.collections@[collection]), key_view(key), None)),
            // [QD4-2] accepted exactly when the name is registered; its state-changing actions
            gate_w(*self) && key.to_shard_id is None ==> (r is Ok <==> exists|t: ShardTransfer| #[trigger] self.collections@[collection].transfers@.contains(t)
                && spec_key(t) == key),
            r is Ok && gate_w(*self) && key.to_shard_id is None && qs::coll_transfers_ok(coll_view(self.collections@[collection])) ==>
                strip(acts_view(r.unwrap()@)) == abort_acts(coll_view(self.collections@[collection]), collection@,
                    qm::transfer_of(coll_view(self.collections@[collection]), key_view(key)), None)
                && keeps_aliases_and_peers(r.unwrap()@),
            // [QD12-5] a move's abort, with moves registered, under its premise, from a state that satisfies P2: the
            // resharding in progress is aborted with it
            r is Ok && gate_w(*self) && key.to_shard_id is Some
                && qs::coll_resharding_ok(coll_view(self.collections@[collection]))
                && rs_free(view(*self), qm::Op::AbortMove { c: collection@, mv: mkey_view(key) })
                ==> mv_refines(*self, collection, qm::Op::AbortMove { c: collection@, mv: mkey_view(key) }, r.unwrap()@),
            r is Ok ==> keeps_aliases_and_peers(r.unwrap()@),
            // [QD13-1] for P3: a move's abort is accepted exactly when its name is registered and the resharding in
            // progress, if any, can still be aborted
            gate_w(*self) && key.to_shard_id is Some ==> (r is Ok <==> (exists|e: ShardTransfer| #[trigger] self.collections@[collection].transfers@.contains(e) && spec_key(e) == key)
                && (self.collections@[collection].resharding is Some ==> rs_coll_accepts(coll_view(self.collections@[collection]),
                    qm::Op::AbortResharding { c: collection@, k: rkey_view(spec_rkey(self.collections@[collection].resharding.unwrap())) }))),
            // [QD17-3] a move's abort at any state of the scope, under P1's premise: what the plan does (the resharding
            // in progress aborted, the move unregistered), and every crash point of it a state from which the replay
            // is fine
            r is Ok && gate_w(*self) && key.to_shard_id is Some
                && mv_pre(coll_view(self.collections@[collection]), qm::Op::AbortMove { c: collection@, mv: mkey_view(key) }) ==> {
                &&& mv_does(*self, collection, qm::Op::AbortMove { c: collection@, mv: mkey_view(key) }, r.unwrap()@)
                &&& mv_traj(view(*self), collection@, self.peer_address_by_id@.dom(), qm::Op::AbortMove { c: collection@, mv: mkey_view(key) },
                        mv_eff(coll_view(self.collections@[collection]), qm::Op::AbortMove { c: collection@, mv: mkey_view(key) }), r.unwrap()@)
            },
            // [QD17-4c] the same abort, its crash points as they are (for a deactivation that aborts the move), where
            // the key of the resharding in progress fits
            r is Ok && gate_w(*self) && key.to_shard_id is Some && fit(coll_view(self.collections@[collection])) ==> {
                let coll = coll_view(self.collections@[collection]);
                &&& coll.moves.contains(mkey_view(key))
                &&& coll.resharding is Some ==> abort_live(coll, coll.resharding.unwrap().k)
                &&& in_slice_w(r.unwrap()@)
                &&& qa::apply_all(view(*self), acts_view_w(r.unwrap()@)) == qa::on_coll(view(*self), collection@, mv_abort_eff(coll, mkey_view(key)))
                &&& traj_by(view(*self), collection@, r.unwrap()@, mv_abort_pt(coll, mkey_view(key)))
            },
    {
        // [port, QT16] `AbortTransferScope::default()`: its one field written out
        self.plan_abort_transfer_scoped(context, collection, key, AbortTransferScope { skip_replica: None })
    }

    fn plan_abort_transfer_scoped(
        &self,
        context: &NodeContext,
        collection: String,
        key: ShardTransferKey,
        scope: AbortTransferScope,
    ) -> (r: StorageResult<Actions>)
        requires self.collections@.contains_key(collection), // [QD2-c] the `expect` below
        ensures
            r is Ok ==> keeps_collections(r.unwrap()@),
            // [QD3-3] the transfer is registered, and in the first slice this is the model's abort
            r is Ok ==> exists|t: ShardTransfer| #[trigger] self.collections@[collection].transfers@.contains(t)
                && spec_key(t) == key,
            r is Ok && gate_w(*self) && key.to_shard_id is None && qs::coll_transfers_ok(coll_view(self.collections@[collection])) ==>
                in_slice(r.unwrap()@) && qa::apply_all(view(*self), acts_view(r.unwrap()@))
                    == qa::on_coll(view(*self), collection@,
                        qm::abort(coll_view(self.collections@[collection]), key_view(key), scope.skip_replica)),
            // [QD4-2] accepted exactly when the name is registered; its state-changing actions
            gate_w(*self) && key.to_shard_id is None ==> (r is Ok <==> exists|t: ShardTransfer| #[trigger] self.collections@[collection].transfers@.contains(t)
                && spec_key(t) == key),
            r is Ok && gate_w(*self) && key.to_shard_id is None && qs::coll_transfers_ok(coll_view(self.collections@[collection])) ==>
                strip(acts_view(r.unwrap()@)) == abort_acts(coll_view(self.collections@[collection]), collection@,
                    qm::transfer_of(coll_view(self.collections@[collection]), key_view(key)), scope.skip_replica)
                && keeps_aliases_and_peers(r.unwrap()@),
            // [QD12-5] a move's abort, with moves registered, under its premise, from a state that satisfies P2: the
            // resharding in progress is aborted with it
            r is Ok && gate_w(*self) && key.to_shard_id is Some
                && qs::coll_resharding_ok(coll_view(self.collections@[collection]))
                && rs_free(view(*self), qm::Op::AbortMove { c: collection@, mv: mkey_view(key) })
                ==> mv_refines(*self, collection, qm::Op::AbortMove { c: collection@, mv: mkey_view(key) }, r.unwrap()@),
            r is Ok ==> keeps_aliases_and_peers(r.unwrap()@),
            // [QD13-1] for P3: a move's abort is accepted exactly when its name is registered and the resharding in
            // progress, if any, can still be aborted
            gate_w(*self) && key.to_shard_id is Some ==> (r is Ok <==> (exists|e: ShardTransfer| #[trigger] self.collections@[collection].transfers@.contains(e) && spec_key(e) == key)
                && (self.collections@[collection].resharding is Some ==> rs_coll_accepts(coll_view(self.collections@[collection]),
                    qm::Op::AbortResharding { c: collection@, k: rkey_view(spec_rkey(self.collections@[collection].resharding.unwrap())) }))),
            // [QD17-3] a move's abort at any state of the scope, under P1's premise: what the plan does (the resharding
            // in progress aborted, the move unregistered), and every crash point of it a state from which the replay
            // is fine
            r is Ok && gate_w(*self) && key.to_shard_id is Some
                && mv_pre(coll_view(self.collections@[collection]), qm::Op::AbortMove { c: collection@, mv: mkey_view(key) }) ==> {
                &&& mv_does(*self, collection, qm::Op::AbortMove { c: collection@, mv: mkey_view(key) }, r.unwrap()@)
                &&& mv_traj(view(*self), collection@, self.peer_address_by_id@.dom(), qm::Op::AbortMove { c: collection@, mv: mkey_view(key) },
                        mv_eff(coll_view(self.collections@[collection]), qm::Op::AbortMove { c: collection@, mv: mkey_view(key) }), r.unwrap()@)
            },
            // [QD17-4c] the same abort, its crash points as they are (for a deactivation that aborts the move), where
            // the key of the resharding in progress fits
            r is Ok && gate_w(*self) && key.to_shard_id is Some && fit(coll_view(self.collections@[collection])) ==> {
                let coll = coll_view(self.collections@[collection]);
                &&& coll.moves.contains(mkey_view(key))
                &&& coll.resharding is Some ==> abort_live(coll, coll.resharding.unwrap().k)
                &&& in_slice_w(r.unwrap()@)
                &&& qa::apply_all(view(*self), acts_view_w(r.unwrap()@)) == qa::on_coll(view(*self), collection@, mv_abort_eff(coll, mkey_view(key)))
                &&& traj_by(view(*self), collection@, r.unwrap()@, mv_abort_pt(coll, mkey_view(key)))
            },
    {
        let ghost cs = collection;
        let ghost g0 = view(*self);
        let ghost st = self.collections@[collection];
        let ghost collw = coll_view(st);
        let ghost mv = mkey_view(key);
        let ghost mop = qm::Op::AbortMove { c: collection@, mv: mkey_view(key) };
        // [QD12-5] the move's case
        let ghost mw = gate_w(*self) && key.to_shard_id is Some && qs::coll_resharding_ok(collw) && rs_free(view(*self), mop);
        let ghost mut cur = collw;
        // [QD17-3] P1's case: any state of the scope, under the premise; `cur2` is the collection before the record
        let ghost mp = gate_w(*self) && key.to_shard_id is Some && mv_pre(collw, mop);
        let ghost peers = self.peer_address_by_id@.dom();
        let ghost q2 = mv_good(peers, mop, mv_eff(collw, mop));
        let ghost mut cur2 = collw;
        // [QD17-4c] the same with the crash points as they are
        let ghost mpr = gate_w(*self) && key.to_shard_id is Some && fit(collw);
        let ghost pr = mv_abort_pt(collw, mv);
        proof {
            lemma_view_coll(*self, cs);
            reveal(rs_free);
            lemma_start2(g0, cs@, Seq::<Action>::empty());
        }
        let state = self.collection(&collection).expect("collection exists");

        let Some(transfer) = transfer_by_key(state, key).cloned() else {
            return Err(missing_transfer(key));
        };
        proof {
            assert(self.collections@[cs].transfers@.contains(transfer) && spec_key(transfer) == key);
            if mw || mp || mpr { // [QD12-5] the registered transfer of that name is a move
                assert(rmove(transfer));
                lemma_move_in_view(st, transfer);
            }
            if mp && collw.resharding is None { // [QD17-3] no resharding in progress: the start state
                lemma_abort_move_plain(collw, peers, mv, cs@);
                lemma_by_start(g0, cs@, Seq::<Action>::empty(), q2);
            }
            if mpr && collw.resharding is None { lemma_by_start(g0, cs@, Seq::<Action>::empty(), pr); } // [QD17-4c]
        }

        let mut actions = Actions::new();

        if transfer.is_resharding() { // [port, QT10] a let chain, nested
            if let Some(resharding) = &state.resharding {
                proof { // [QD12-5] the resharding in progress, whatever it is
                    if mw || mp || mpr { lemma_rkey_view(spec_rkey(*resharding), spec_rkey(*resharding)); }
                }
                let abort = self.plan_abort_resharding(
                    context,
                    collection.clone(),
                    &resharding.key(),
                    false,
                    // [port, QT16] `..Default::default()`: the other field written out
                    AbortReshardingScope {
                        skip_replica: None,
                        skip_transfer: Some(key),
                    },
                )?;

                let ghost ab = abort@;
                extend_vec(&mut actions, abort); // [port, QT16] `actions.extend(abort)`
                proof { // [QD12-5] the resharding aborted, this move left registered
                    if mw {
                        assert(actions@ =~= ab);
                        assert(keep_view(Some(key)) == Some(mv));
                        cur = qm::abort_resharding_keep(collw, None, Some(mv)).unwrap();
                        lemma_keep_remove(collw, None, mv);
                    }
                    if mp { // [QD17-3] the crash points of the resharding's abort, the move registered still
                        assert(actions@ =~= ab);
                        assert(keep_view(Some(key)) == Some(mv));
                        let k = collw.resharding.unwrap().k;
                        assert(k == rkey_view(spec_rkey(*resharding)));
                        lemma_abort_move_traj(g0, cs@, collw, peers, mv, ab);
                        cur2 = abort_keep_eff(collw, k, None, Some(mv));
                    }
                    if mpr { // [QD17-4c]
                        assert(actions@ =~= ab);
                        assert(keep_view(Some(key)) == Some(mv));
                        let k = collw.resharding.unwrap().k;
                        assert(k == rkey_view(spec_rkey(*resharding)));
                        lemma_mv_abort_raw(g0, cs@, collw, mv, ab);
                        cur2 = abort_keep_eff(collw, k, None, Some(mv));
                    }
                }
            }
        }

        let ghost before = actions@;
        let rec = self.plan_abort_transfer_record(context, collection, &transfer, scope); // [port, QT16] bound to a name
        let ghost recs = rec@;
        extend_vec(&mut actions, rec); // [port, QT16]
        proof {
            if mw { // [QD12-5] then the move's record: the move unregistered
                lemma_unreg_shape(g0, cs@, cur, before, recs, mv);
                assert(actions@ =~= before + recs);
                assert(qm::move_step(collw, mop) == Some(qt::Coll { moves: cur.moves.remove(mv), ..cur }));
            }
            if mp { // [QD17-3] then the record: its node-local actions change nothing, its last one unregisters the move
                lemma_unreg_traj(g0, cs@, cur2, before, recs, mv, q2);
                lemma_unreg_shape(g0, cs@, cur2, before, recs, mv);
                assert(actions@ =~= before + recs);
                assert(mv_eff(collw, mop) == qt::Coll { moves: cur2.moves.remove(mv), ..cur2 });
            }
            if mpr { // [QD17-4c] the record, from what the resharding's abort left
                lemma_mv_abort_eff(collw, mv);
                lemma_unreg_traj(g0, cs@, cur2, before, recs, mv, pr);
                lemma_unreg_shape(g0, cs@, cur2, before, recs, mv);
                assert(actions@ =~= before + recs);
            }
            if gate_w(*self) && key.to_shard_id is None && qs::coll_transfers_ok(coll_view(self.collections@[cs])) {
                assert(ordinary(transfer));
                assert(before.len() == 0);
                assert(actions@.subrange(0, actions@.len() as int) =~= actions@);
                lemma_transfer_in_view(self.collections@[cs], transfer);
                lemma_abort_with(coll_view(self.collections@[cs]), transfer_view(transfer), scope.skip_replica);
                assert(key_view(key) == transfer_view(transfer).key()); // [QD4-2]
            }
        }
        Ok(actions)
    }

    fn plan_abort_transfer_record(
        &self,
        context: &NodeContext,
        collection: String,
        transfer: &ShardTransfer,
        scope: AbortTransferScope,
    ) -> (r: Actions)
        requires self.collections@.contains_key(collection), // [QD2-c] the `expect` below
        ensures
            keeps_collections(r@),
            // [QD3-3] in the first slice: the transfer's destination copy discarded, its record removed
            gate_w(*self) && ordinary(*transfer) && self.collections@[collection].transfers@.contains(*transfer) ==> in_slice(r@)
                && qa::apply_all(view(*self), acts_view(r@)) == qa::on_coll(view(*self), collection@,
                    abort_with(coll_view(self.collections@[collection]), transfer_view(*transfer), scope.skip_replica)),
            // [QD4-2] its state-changing actions
            gate_w(*self) && ordinary(*transfer) && self.collections@[collection].transfers@.contains(*transfer) ==>
                strip(acts_view(r@)) == abort_acts(coll_view(self.collections@[collection]), collection@,
                    transfer_view(*transfer), scope.skip_replica)
                && keeps_aliases_and_peers(r@),
            // [QD12-5] a move's record: node-local actions, then its unregistration
            rmove(*transfer) ==> unreg_shape(r@, collection@, move_view(*transfer)),
            keeps_aliases_and_peers(r@), // [QD13-1]
    {
        let ghost g0 = view(*self);
        let ghost cs = collection;
        let ghost slice = gate_w(*self) && ordinary(*transfer) && self.collections@[collection].transfers@.contains(*transfer);
        let ghost mut g = g0;
        let state = self.collection(&collection).expect("collection exists");

        let key = transfer.key();

        let mut actions = vec![Action::StopTransferDriver {
            collection: collection.clone(),
            key,
        }];
        proof {
            lemma_acts_empty(g0, Seq::<Action>::empty());
            assert(actions@ =~= Seq::<Action>::empty().push(actions@[0]));
            lemma_pushed(g0, Seq::<Action>::empty(), actions@, actions@[0]);
            assert(stop_or_revert(actions@)); // [QD12-5]
        }

        let destination_shard = key.to_shard_id.unwrap_or(key.shard_id);

        // Mark an existing destination replica `Dead` for a sync transfer,
        // or remove it for a move, unless the caller removes it.
        //
        // Resharding transfers skip this step because `plan_abort_resharding`
        // restores replica states or drops the new shard.
        if !transfer.is_resharding() { // [port, QT10] a let chain, nested
            if scope.skip_replica != Some((destination_shard, transfer.to)) {
                if let Some(shard) = state.shards.get(&destination_shard) {
                    if shard.replicas.contains_key(&transfer.to) {
                        if transfer.sync {
                            let ghost before = actions@;
                            actions.push(Action::SetReplicaState {
                                collection: collection.clone(),
                                shard_id: destination_shard,
                                peer_id: transfer.to,
                                state: ReplicaState::Dead,
                            });
                            proof {
                                lemma_pushed(g0, before, actions@, actions@.last());
                                g = qa::apply(g, act_view(actions@.last()).unwrap());
                            }
                        } else {
                            // [port, QT16] `actions.extend([a, b])`: two pushes
                            let ghost before = actions@;
                            actions.push(Action::InvalidateCleanLocalShards {
                                collection: collection.clone(),
                                shard_ids: vec![destination_shard],
                            });
                            proof { lemma_pushed(g0, before, actions@, actions@.last()); }
                            let ghost before = actions@;
                            actions.push(Action::RemoveReplica {
                                collection: collection.clone(),
                                shard_id: destination_shard,
                                peer_id: transfer.to,
                            });
                            proof {
                                lemma_pushed(g0, before, actions@, actions@.last());
                                g = qa::apply(g, act_view(actions@.last()).unwrap());
                            }
                        }
                    }
                }
            }
        }

        proof { assert(rmove(*transfer) ==> stop_or_revert(actions@)); } // [QD12-5] a move discards nothing
        if context.peer_id == transfer.from {
            let ghost before = actions@;
            actions.push(Action::RevertProxyShard {
                collection: collection.clone(),
                shard_id: transfer.shard_id,
            });
            proof {
                lemma_pushed(g0, before, actions@, actions@.last());
                assert(rmove(*transfer) ==> stop_or_revert(actions@));
            }
        }

        let ghost before = actions@;
        actions.push(Action::UnregisterTransfer {
            collection,
            key,
            outcome: TransferOutcome::Abort,
        });
        proof {
            if rmove(*transfer) { // [QD12-5] node-local actions, then the move's unregistration
                assert forall|i: int| 0 <= i < actions@.len() - 1 implies #[trigger] act_view_w(actions@[i]) == Some(qa::Act::Local) by {
                    assert(actions@[i] == before[i]);
                    assert(before[i] is StopTransferDriver || before[i] is RevertProxyShard);
                }
                assert(key == spec_key(*transfer));
                assert(act_view_w(actions@.last()) == Some(qa::Act::UnregisterMove { c: cs@, mv: move_view(*transfer) }));
            }
            if slice {
                lemma_view_coll(*self, cs);
                let tv = transfer_view(*transfer);
                let coll = coll_view(self.collections@[cs]);
                assert(ordinary(*transfer));
                if coll.shards.contains_key(tv.shard) && coll.shards[tv.shard].contains_key(tv.to)
                    && scope.skip_replica != Some((tv.shard, tv.to)) {
                    assert(g == qa::on_coll(g0, cs@, qm::discard_dest(coll, tv, scope.skip_replica)));
                } else {
                    lemma_on_coll_same(g0, cs@);
                    assert(g == qa::on_coll(g0, cs@, qm::discard_dest(coll, tv, scope.skip_replica)));
                }
                lemma_pushed(g0, before, actions@, actions@.last());
                lemma_unregister_end(g0, cs@, qm::discard_dest(coll, tv, scope.skip_replica), g, key_view(key), tv.key());
                assert(strip(acts_view(actions@)) =~= abort_acts(coll, cs@, tv, scope.skip_replica)); // [QD4-2]
            }
        }

        actions
    }

    // [QD12-5d] three cases share the loop's invariant; [QD17-4] a fourth. [QD18] The default resource limit is
    // enough: the invariant is one opaque fact (`set_loop_inv`), and the plan's end is proved from it in lemmas
    // (`lemma_set_dead`, `lemma_set_live`), which state the postcondition as one opaque fact (`set_post_ok`).
    pub fn plan_set_shard_replica_state(
        &self,
        context: &NodeContext,
        op: &SetShardReplicaState,
    ) -> (r: StorageResult<Actions>)
        ensures
            // [QD3-3] in the first slice, under the premises: the model's replica-state change
            r is Ok && gate_w(*self) && qs::inv(view(*self)) && op_premises(view(*self), set_op_view(*self, *op))
                && (touched_dead(view(*self), set_op_view(*self, *op)) ==> cancellation_fixed(*self))
                ==> refines_w(*self, set_op_view(*self, *op), r.unwrap()@),
            // [QD4-2] for P1, at any state of the slice: when it is accepted, and what it does
            gate(*self) && coll_ok(view(*self), resolve(*self, op.collection_name@)@)
                && quiet_for(view(*self), resolve(*self, op.collection_name@)@, rstate_view(op.state)) ==> {
                let c = resolve(*self, op.collection_name@)@;
                let st = rstate_view(op.state);
                &&& r is Ok <==> set_accepts(view(*self), c, op.shard_id, op.peer_id, st, opt_rstate_view(op.from_state))
                &&& r is Ok ==> in_slice(r.unwrap()@)
                    && strip(acts_view(r.unwrap()@)) == set_acts(view(*self), c, op.shard_id, op.peer_id, st)
                    && keeps_aliases_and_peers(r.unwrap()@)
            },
            // [QD13-3] for P3, with moves registered: when a change is accepted; [QD13-3b] a deactivation, from a
            // state that satisfies P2, under the premises, of a replica in no move or only in moves of the resharding
            // its deactivation aborts first
            gate_w(*self) && (rstate_view(op.state) is Dead ==> qs::inv(view(*self))
                    && op_premises(view(*self), set_op_view(*self, *op))
                    && dead_plain(view(*self), resolve(*self, op.collection_name@)@, op.shard_id, op.peer_id)) ==>
                (r is Ok <==> set_accepts_w(view(*self), resolve(*self, op.collection_name@)@, op.shard_id, op.peer_id,
                    rstate_view(op.state), opt_rstate_view(op.from_state))),
            r is Ok ==> keeps_aliases_and_peers(r.unwrap()@),
            r is Ok ==> self.collections@.contains_key(resolve(*self, op.collection_name@)), // [QD17-4]
            // [QD17-4] P1 with moves registered, under its premise (no ordinary transfer; a deactivation aborts nothing,
            // the resharding in progress, or [QD17-4c] the one move of the replica, with the cancellation fix where a
            // move names the replica): when it is accepted, what the plan does, and every crash point a state from
            // which the replay is fine
            gate_w(*self) && self.collections@.contains_key(resolve(*self, op.collection_name@))
                && set_pre(coll_view(self.collections@[resolve(*self, op.collection_name@)]), op.shard_id, op.peer_id, rstate_view(op.state))
                && (set_needs_fix(coll_view(self.collections@[resolve(*self, op.collection_name@)]), op.shard_id, op.peer_id, rstate_view(op.state))
                    ==> cancellation_fixed(*self)) ==> ({
                let c = resolve(*self, op.collection_name@)@;
                let st = rstate_view(op.state);
                let goal = set_eff(coll_view(self.collections@[resolve(*self, op.collection_name@)]), op.shard_id, op.peer_id, st);
                &&& r is Ok <==> set_sure(view(*self), c, op.shard_id, op.peer_id, st, opt_rstate_view(op.from_state))
                &&& r is Ok ==> in_slice_w(r.unwrap()@)
                    && qa::apply_all(view(*self), acts_view_w(r.unwrap()@)) == qa::on_coll(view(*self), c, goal)
                    && traj_by(view(*self), c, r.unwrap()@,
                        set_good(view(*self), c, op.shard_id, op.peer_id, st, opt_rstate_view(op.from_state), cancellation_fixed(*self), goal))
            }),
    {
        let ghost g0 = view(*self);
        // [QD17-4] P1's wide case: no ordinary transfer; `c4` is the collection the loop starts from (what the abort of
        // the resharding left, if there was one), `acts4` the actions up to there
        let ghost mut c4 = coll_view(self.collections@[resolve(*self, op.collection_name@)]);
        let ghost mut acts4 = Seq::<Action>::empty();
        let ghost p4 = gate_w(*self) && self.collections@.contains_key(resolve(*self, op.collection_name@))
            && set_pre(coll_view(self.collections@[resolve(*self, op.collection_name@)]), op.shard_id, op.peer_id, rstate_view(op.state))
            && (set_needs_fix(coll_view(self.collections@[resolve(*self, op.collection_name@)]), op.shard_id, op.peer_id, rstate_view(op.state))
                ==> cancellation_fixed(*self));
        // [QD17-4c] the deactivated replica takes part in one move (`set_one`), which is aborted; `acts5` is that abort
        let ghost mut one4 = false;
        let ghost mut acts5 = Seq::<Action>::empty();
        // [QD12-4] P1's scope: no resharding is in progress when the replica is deactivated (`quiet_for`)
        let ghost quiet = quiet_for(view(*self), resolve(*self, op.collection_name@)@, rstate_view(op.state));
        // [QD12-4b] the refinement's two cases: the deactivation aborts a resharding first (`rs`, from the collection
        // `a` the abort leaves, stored as `bst`), or it does not (`sr`)
        let ghost mut took = false;
        let ghost mut rs = false;
        // [QD12-5e] the third case: the deactivated replica takes part in one move, which is aborted (`touch_ok`);
        // `mvv` is the move, `c2m` what its abort leaves
        let ghost mut tm = false;
        let ghost mut mvv = qt::Move { shard: 0, to_shard: 0, from: 0, to: 0 };
        let ghost mut c2m = coll_view(self.collections@[resolve(*self, op.collection_name@)]);
        // [QD12-5d] the scope: moves may be registered; a deactivated replica takes part in none (`touch_free`)
        let ghost slice0 = gate_dead(*self, resolve(*self, op.collection_name@), op.shard_id, op.peer_id, rstate_view(op.state) is Dead) && qs::inv(view(*self));
        proof {
            if gate(*self) { lemma_gate_at(*self, resolve(*self, op.collection_name@), op.shard_id, op.peer_id); }
            if self.collections@.contains_key(resolve(*self, op.collection_name@)) {
                lemma_view_coll(*self, resolve(*self, op.collection_name@));
            }
        }
        proof { reveal(set_keeps); reveal(rs_free); reveal(touch_free); }
        proof { lemma_collections_view(self.collections@, resolve(*self, op.collection_name@)); } // [QD4-2]
        let &SetShardReplicaState {
            ref collection_name,
            shard_id,
            peer_id,
            state: new_state,
            from_state,
        } = op;

        let collection = self.resolve_collection(collection_name)?;
        let ghost cs = collection;
        let ghost coll0 = coll_view(self.collections@[collection]);
        proof {
            lemma_view_coll(*self, collection);
            if gate_w(*self) && qs::inv(g0) { // [QD12-5g] in the wide scope
                // [QD12-4b] P2: the resharding in progress names an existing shard
                crate::protocol::Qdrant::p2::lemma_inv_colls(g0);
                assert(crate::protocol::Qdrant::p2::coll_inv(g0.collections[cs@]));
                assert(qs::coll_transfers_ok(coll0));
            }
        }
        // [QD4-2] what the abort loop needs: the gate and well-formed transfers in this collection
        let ghost slice = gate_dead(*self, resolve(*self, op.collection_name@), op.shard_id, op.peer_id, rstate_view(op.state) is Dead) && qs::coll_transfers_ok(coll0) && quiet;
        // [QD12-4b] the collection the loop starts from, and its view
        let ghost mut bst = self.collections@[collection];
        let ghost mut a = coll0;
        proof {
            if slice {
                assert(coll_gate_w(self.collections@[collection]));
                assert(new_state is Dead ==> self.collections@[collection].resharding is None); // [QD12-4]
            }
            lemma_on_coll_same(g0, cs@);
            lemma_last_source_view(self.collections@[collection].shards@[op.shard_id].replicas@, op.peer_id);
        }
        let state = self.collection(&collection).expect("collection exists");

        let Some(shard) = state.shards.get(&shard_id) else {
            if new_state == ReplicaState::Dead { // [port, QT10] a let chain, nested
                if let Some(resharding) = &state.resharding {
                    if resharding.shard_id == shard_id {
                        proof { // [QD13-3b] P2: the resharding in progress names an existing shard, so not this one
                            if gate_w(*self) && qs::inv(g0) {
                                assert(coll0.shards.contains_key(coll0.resharding.unwrap().k.shard));
                                assert(false);
                            }
                        }
                        let abort = self.plan_abort_resharding(
                            context,
                            collection,
                            &resharding.key(),
                            false,
                            // [port, QT16] `AbortReshardingScope::default()`: its fields written out
                            AbortReshardingScope { skip_replica: None, skip_transfer: None },
                        )?;
                        proof { // [QD17-4b] the resharding's abort is the whole plan: its crash points
                            if p4 {
                                assert(coll0.resharding.unwrap().k == rkey_view(spec_rkey(state.resharding.unwrap())));
                                assert(set_missing(coll0, shard_id, rstate_view(new_state)));
                                assert(keep_view(None) == None::<qt::Move>);
                                lemma_set_missing_traj(g0, cs@, coll0, shard_id, peer_id, rstate_view(new_state),
                                    opt_rstate_view(op.from_state), cancellation_fixed(*self), abort@);
                            }
                        }

                        return Ok(abort);
                    }
                }
            }

            return Err(err_shard_missing(shard_id)); // [port, QT17]
        };

        let peer_exists = self.peer_address_by_id.contains_key(&peer_id);
        let current_state = shard.replicas.get(&peer_id).copied();

        if !peer_exists && current_state.is_none() {
            return Err(err_replica_unknown(peer_id, shard_id, new_state)); // [port, QT17]
        }

        if from_state.is_some() && current_state != from_state {
            return Err(err_replica_from_state(peer_id, shard_id, current_state, from_state)); // [port, QT17]
        }

        if is_last_source_of_truth(&shard.replicas, peer_id) && !new_state.is_active() {
            return Err(err_last_active(peer_id, shard_id)); // [port, QT17]
        }

        let mut planned = self.clone();
        let mut actions = Actions::new();
        proof { lemma_acts_empty(g0, actions@); }

        if new_state == ReplicaState::Dead { // [port, QT10] a let chain, nested
            if let Some(current_state) = current_state {
                if current_state.is_resharding() {
                    if let Some(resharding) = &state.resharding {
                        proof { // [QD13-3b] the abort is rejected exactly where the resharding cannot be aborted any more
                            assert(coll0.resharding.unwrap().k == rkey_view(spec_rkey(state.resharding.unwrap())));
                            assert(qm::deactivates_resharding(coll0, shard_id, peer_id, qt::RState::Dead));
                        }
                        let abort = self.plan_abort_resharding(
                            context,
                            collection.clone(),
                            &resharding.key(),
                            false,
                            // [port, QT16] `..Default::default()`: the other field written out
                            AbortReshardingScope {
                                skip_replica: Some((shard_id, peer_id)),
                                skip_transfer: None,
                            },
                        )?;

                        let ghost ab = abort@;
                        apply_actions(&mut planned, &abort);
                        extend_vec(&mut actions, abort); // [port, QT16] `actions.extend(abort)`
                        proof { assert(actions@ =~= ab); } // [QD13-3] the abort touches neither the aliases nor the peers
                        proof { // [QD17-4b] the crash points of the abort; what it leaves has no move of the replica
                            if p4 {
                                assert(keep_view(None) == None::<qt::Move>);
                                assert(set_sure(g0, cs@, shard_id, peer_id, rstate_view(new_state), opt_rstate_view(op.from_state)));
                                lemma_set_abort_traj(g0, cs@, coll0, shard_id, peer_id, rstate_view(new_state),
                                    opt_rstate_view(op.from_state), cancellation_fixed(*self), ab);
                                c4 = abort_keep_eff(coll0, coll0.resharding.unwrap().k, Some((shard_id, peer_id)), None);
                                lemma_view_coll(planned, cs);
                                assert(coll_view(planned.collections@[cs]) == c4);
                            }
                        }
                        proof { // [QD12-4b] the resharding is aborted: the deactivation goes on from what the abort left
                            took = true;
                            assert(!quiet) by { assert(g0.collections[cs@].resharding is Some); }
                            let opv = set_op_view(*self, *op);
                            rs = gate_w(*self) && qs::inv(g0) && op_premises(g0, opv); // [QD12-5g] not `slice0`
                            if rs {
                                let skip = Some((shard_id, peer_id));
                                assert(qm::deactivates_resharding(coll0, shard_id, peer_id, qt::RState::Dead));
                                assert(coll0.resharding.unwrap().k == rkey_view(spec_rkey(state.resharding.unwrap())));
                                assert(actions@ =~= ab);
                                a = qm::abort_resharding(coll0, skip).unwrap();
                                bst = planned.collections@[cs];
                                lemma_view_coll(planned, cs);
                                crate::protocol::Qdrant::p2::lemma_abort_resharding(coll0, skip);
                                assert(a == coll_view(bst));
                                // [QD12-5d] the abort registers no move: the replica still takes part in none
                                // [QD12-5g] or only in moves of the aborted resharding, which the abort unregistered
                                reveal(touch_free);
                                assert(mv_untouched(coll0, shard_id, peer_id) || touch_related(coll0, shard_id, peer_id));
                                assert forall|mv: qt::Move| #![trigger a.moves.contains(mv)] a.moves.contains(mv) implies
                                    !((mv.from == peer_id && mv.shard == shard_id) || (mv.to == peer_id && mv.to_shard == shard_id)
                                        || (mv.shard == shard_id && mv.to == peer_id)) by {
                                    assert(coll0.moves.contains(mv));
                                    assert(qm::unrelated(coll0, coll0.resharding.unwrap().k, None).moves.contains(mv));
                                }
                            }
                        }

                        let shard_exists = planned
                            .collection(&collection)
                            .expect("collection exists")
                            .shards
                            .contains_key(&shard_id);

                        if !shard_exists {
                            proof { // [QD12-4b] the abort dropped the replica's shard: nothing left to deactivate
                                if rs {
                                    let opv = set_op_view(*self, *op);
                                    assert(!qm::touched(a, shard_id, peer_id)); // [QD12-5e]
                                    assert(qm::set_outcome(coll0, shard_id, peer_id, qt::RState::Dead) == Some(a));
                                    assert(qm::coll_step(g0, coll0, opv) == Some(a));
                                    lemma_coll_refines_w(*self, cs, opv, actions@);
                                }
                            }
                            return Ok(actions);
                        }
                    }
                }
            }
        }

        if new_state == ReplicaState::Dead {
            let planned_collection = planned.collection(&collection).expect("collection exists");

            let fixed_cancellation =
                planned.all_peers_at_version(&abort_transfers_on_shard_drop_fix_from_version()); // [port, QT13]

            // [port, QT8] `.transfers.iter().filter(..).map(ShardTransfer::key).collect()`
            let mut transfers: Vec<_> = transfers_of_replica(&planned_collection.transfers, peer_id, shard_id, fixed_cancellation);
            let ghost unsorted = transfers@;
            proof { // [QD17-4] no ordinary transfer: nothing is listed where the replica is in no move; [QD17-4c] one name
                // where it is in one
                if p4 {
                    acts4 = actions@;
                    if !took { lemma_start2(g0, cs@, actions@); }
                    let st0 = planned.collections@[cs];
                    lemma_view_coll(planned, cs);
                    assert(coll_view(st0) == c4 && coll_gate_w(st0));
                    one4 = !took && qm::touched(coll0, shard_id, peer_id);
                    if one4 {
                        let mv = qm::touching(coll0, shard_id, peer_id);
                        assert(coll0.moves.contains(mv) && qm::touches(mv, shard_id, peer_id));
                        assert(set_needs_fix(coll0, shard_id, peer_id, qt::RState::Dead));
                        assert(cancellation_fixed(*self) && fixed_cancellation);
                        assert(set_one(coll0, shard_id, peer_id));
                        lemma_names_once(st0, shard_id, peer_id, fixed_cancellation);
                        lemma_one_listed(st0, shard_id, peer_id, unsorted);
                        c4 = mv_abort_eff(coll0, mv);
                    } else {
                        lemma_none_listed(st0, shard_id, peer_id, fixed_cancellation, unsorted);
                    }
                }
            }
            proof { // [QD12-5e] the case of one move
                let opv = set_op_view(*self, *op);
                tm = gate_w(*self) && qs::inv(g0) && op_premises(g0, opv) && !took && touch_ok(coll0, shard_id, peer_id)
                    && cancellation_fixed(*self);
                if tm { // [QD12-5g] any number of moves; [QD12-5h] and an ordinary transfer
                    assert(fixed_cancellation);
                    c2m = coll0;
                    lemma_on_coll_same(g0, cs@);
                    crate::protocol::Qdrant::p2::lemma_inv_colls(g0);
                    reveal(touch_free);
                }
            }
            // [QD12-4b] the deactivation without an abort of a resharding before it
            let ghost sr = gate_dead(*self, resolve(*self, op.collection_name@), op.shard_id, op.peer_id, rstate_view(op.state) is Dead) && qs::coll_transfers_ok(coll0) && !took;
            // [QD13-3b] P3's scope for a deactivation: one of the two cases without a move left to abort
            let ghost w3d = (gate_w(*self) && qs::inv(g0) && op_premises(g0, set_op_view(*self, *op))
                    && dead_plain(g0, cs@, shard_id, peer_id));
            proof {
                if w3d {
                    assert(took == qm::deactivates_resharding(coll0, shard_id, peer_id, qt::RState::Dead));
                    assert(sr || rs);
                    assert(set_accepts_w(g0, cs@, shard_id, peer_id, rstate_view(new_state), opt_rstate_view(op.from_state)));
                }
            }
            proof { // [QD4-2] at most one transfer: names are unique
                if sr || rs {
                    lemma_at(bst, shard_id, peer_id); // [QD12-5d]
                    lemma_code_keys_unique(bst);
                    lemma_list_short(bst, shard_id, peer_id, unsorted, fixed_cancellation);
                }
            }

            sort_transfer_keys(&mut transfers); // [port, QT8] `transfers.sort_by_key(|&key| transfer_sort_key(key))`
            proof { // [QD3-3] the list names exactly the transfers the replica takes part in
                if sr || rs {
                    lemma_involving_listed(bst, shard_id, peer_id, fixed_cancellation, unsorted, transfers@); // [QD18]
                }
            }

            proof { // [QD17-4c] sorting keeps the one name
                if p4 && one4 {
                    assert(unsorted.contains(unsorted[0]));
                    assert(transfers@.contains(unsorted[0]));
                    let j = choose|j: int| 0 <= j < transfers@.len() && transfers@[j] == unsorted[0];
                    assert(transfers@[0] == unsorted[0]);
                }
            }
            proof { // [QD12-5e] sorting keeps the names: the list names the replica's moves and its ordinary transfer
                if tm {
                    lemma_touch_listed(self.collections@[cs], shard_id, peer_id, unsorted, transfers@); // [QD18]
                }
            }
            // [QD18] the loop's invariant, and what the plan's end needs from before the loop, each as one fact
            let ghost x0 = SetGhost { g0, cs, coll0, p4, one4, acts4, c4, quiet, slice, sr, w3d, took, rs, tm, bst, a };
            proof {
                if (sr || rs) && transfers.len() == 0 {
                    lemma_none_involved(bst, shard_id, peer_id, transfers@);
                }
                assert(set_exit_facts(*self, *op, transfers@, x0)) by { reveal(set_exit_facts); }
                assert(set_loop_inv(*self, *op, planned, actions@, transfers@, 0, x0, acts5, c2m)) by { reveal(set_loop_inv); }
            }
            // [port, QT16] `for key in transfers`: by index
            let mut i: usize = 0;
            while i < transfers.len()
                invariant
                    0 <= i <= transfers.len(),
                    planned.collections@.contains_key(collection),
                    cs == collection, shard_id == op.shard_id, peer_id == op.peer_id, new_state == op.state,
                    x0 == (SetGhost { g0, cs, coll0, p4, one4, acts4, c4, quiet, slice, sr, w3d, took, rs, tm, bst, a }),
                    set_loop_inv(*self, *op, planned, actions@, transfers@, i as int, x0, acts5, c2m),
                decreases transfers.len() - i,
            {
                proof { reveal(set_loop_inv); } // [QD18]
                let key = transfers[i];
                proof { // [QD4-2] the key names a registered transfer, so the abort is accepted
                    if sr || rs {
                        lemma_at(bst, shard_id, peer_id); // [QD12-5d]
                        assert(involving_key(bst, transfers@[i as int], shard_id, peer_id));
                        let t = choose|t: ShardTransfer| #[trigger] bst.transfers@.contains(t)
                            && spec_key(t) == transfers@[i as int] && transfer_view(t).involves(shard_id, peer_id);
                        assert(planned.collections@[cs].transfers@.contains(t) && spec_key(t) == key);
                        assert(ordinary(t) && key.to_shard_id is None); // [QD12-5d]
                        lemma_view_coll(planned, cs);
                    }
                    if p4 && one4 { // [QD17-4c] the move's abort is rejected exactly where the resharding cannot be aborted
                        lemma_view_coll(planned, cs);
                        let mv = qm::touching(coll0, shard_id, peer_id);
                        assert(coll0.moves.contains(mv) && qm::touches(mv, shard_id, peer_id));
                        assert(fit(coll0) && key == transfers@[0]);
                        if coll0.resharding is Some {
                            assert(coll0.resharding.unwrap().k == rkey_view(spec_rkey(self.collections@[cs].resharding.unwrap())));
                        }
                    }
                }
                let abort = planned.plan_abort_transfer(context, collection.clone(), key)?;
                proof {
                    if tm { // [QD12-5e], [QD12-5g], [QD12-5h] the name is still registered (the abort was accepted)
                        let keys = transfers@;
                        let tk = ord_key(coll0, shard_id, peer_id);
                        assert(key == keys[i as int]);
                        lemma_view_coll(planned, cs);
                        assert(coll_view(planned.collections@[cs]) == c2m);
                        lemma_mixed_wf(coll0, shard_id, peer_id, keys, i as int, None);
                        let t = choose|t: ShardTransfer| #[trigger] planned.collections@[cs].transfers@.contains(t)
                            && spec_key(t) == key;
                        if ord_done(keys, i as int) {
                            let j = choose|j: int| 0 <= j < i && (#[trigger] keys[j]).to_shard_id is None;
                            assert(qm::involved(coll0, shard_id, peer_id));
                        }
                        if key.to_shard_id is Some { // a move: its abort, as `AbortMove`
                            assert(rmove(t));
                            lemma_move_in_view(planned.collections@[cs], t);
                            lemma_abort_move_free(view(planned), cs@, mkey_view(key));
                            let mop = qm::Op::AbortMove { c: cs@, mv: mkey_view(key) };
                            assert(mv_refines(planned, cs, mop, abort@));
                            assert(qm::move_step(c2m, mop) is Some);
                            lemma_touch_step(coll0, cs@, shard_id, peer_id, keys, i as int, None);
                        } else { // the ordinary transfer: aborted once
                            assert(ordinary(t));
                            lemma_transfer_in_view(planned.collections@[cs], t);
                            assert(key_view(key) == tk);
                            if ord_done(keys, i as int) {
                                lemma_ord_gone(coll0, keys, i as int, tk, None);
                                assert(false);
                            }
                            lemma_ord_step(coll0, keys, i as int, tk, None);
                            lemma_slice_w(abort@);
                        }
                    }
                    if sr || rs {
                        lemma_at(bst, shard_id, peer_id); // [QD12-5d]
                        if i > 0 {
                            lemma_no_second(planned.collections@[cs], bst, shard_id, peer_id, key);
                        } else {
                            lemma_first_abort(bst, shard_id, peer_id, key, None);
                        }
                    }
                }
                let ghost before = actions@;
                let ghost vp = view(planned);
                let ghost abt = abort@;
                apply_actions(&mut planned, &abort);
                extend_vec(&mut actions, abort); // [port, QT16] `actions.extend(abort)`
                proof { lemma_keeps_extend(before, abt); assert(actions@ =~= before + abt); } // [QD13-3]
                proof { // [QD17-4c] the move's abort: its crash points as they are
                    if p4 && one4 {
                        assert(actions@ =~= abt);
                        acts5 = actions@;
                        assert(crate::ports::qdrant::replay::stage_ok(coll0));
                    }
                }
                proof {
                    if sr || rs {
                        lemma_at(bst, shard_id, peer_id); // [QD12-5d]
                        // [QD12-4b] the abort of the transfer, applied to what the actions so far left
                        lemma_slice_w(abt);
                        lemma_extended2(g0, before, abt);
                        assert(actions@ =~= before + abt);
                        if sr { lemma_extended(g0, before, actions@); }
                        lemma_on_coll_twice(g0, cs@, a, qm::abort(a, key_view(key), None));
                        lemma_view_coll(planned, cs);
                        crate::protocol::Qdrant::p2::lemma_abort_involving_frame(a, shard_id, peer_id, None); // [QD12-5d] the moves stay
                    }
                    if slice {
                        assert(actions@.subrange(0, actions@.len() as int) =~= actions@);
                    }
                    if tm { // [QD12-5e] the abort, from what the aborts before it left
                        lemma_extended2(g0, before, abt);
                        assert(actions@ =~= before + abt);
                        let nxt = mixed_n(coll0, transfers@, i as int + 1, ord_key(coll0, shard_id, peer_id), None);
                        lemma_on_coll_twice(g0, cs@, c2m, nxt);
                        c2m = nxt;
                        lemma_view_coll(planned, cs);
                    }
                }
                i += 1;
            }
            proof { // [QD18] the plan's end, from the invariant: proved for the list with the last action
                lemma_set_dead(*self, *op, planned, actions@, transfers@, i as int, x0, acts5, c2m);
            }
        }

        proof { // [QD18] a change that is no deactivation: the one action
            if !(new_state is Dead) {
                lemma_set_live(*self, *op, actions@);
            }
        }
        let ghost before = actions@;
        actions.push(Action::SetReplicaState {
            collection,
            shard_id,
            peer_id,
            state: new_state,
        });
        proof { // [QD18] proved before the push, for this list
            assert(actions@ == before.push(Action::SetReplicaState { collection: cs, shard_id: op.shard_id, peer_id: op.peer_id, state: op.state }));
            reveal(set_post_ok);
        }

        Ok(actions)
    }

    pub fn plan_update_peer_metadata(&self, peer_id: PeerId, metadata: &PeerMetadata) -> (r: Actions)
        ensures
            all_local(r@), // [QD5a-3]
            // [QD5c-3] nothing when the peer already has this metadata, else the one action that sets it
            (r@.len() == 0 && self.peer_metadata_by_id@.contains_key(peer_id) && self.peer_metadata_by_id@[peer_id] == *metadata)
                || r@ == seq![Action::SetPeerMetadata { peer_id, metadata: *metadata }],
    {
        // Check if operation is already applied
        if self.peer_metadata_by_id.get(&peer_id) == Some(metadata) {
            return Actions::new();
        }

        vec![Action::SetPeerMetadata {
            peer_id,
            metadata: metadata.clone(),
        }]
    }

    pub fn plan_update_cluster_metadata(&self, key: &str, value: &JsonValue) -> (r: Actions)
        ensures all_local(r@), keeps_aliases_and_peers(r@), // [QD5a-3, QD5c-3]
    {
        let current = self.cluster_metadata.get(key);

        // Check if operation is already applied
        let applied = match json_is_null(value) { // [port, QT6] `value.is_null()`
            true => current.is_none(),
            false => current == Some(value),
        };

        if applied {
            return Actions::new();
        }

        vec![Action::SetClusterMetadataKey {
            key: key.to_owned(), // [port, QT14] `key.into()`
            value: value.clone(),
        }]
    }

    pub fn plan_set_quota_config(&self, config: &QuotaConfig) -> (r: Actions)
        ensures all_local(r@), keeps_aliases_and_peers(r@), // [QD5a-3, QD5c-3]
    { // [port, QT14] `&config: &QuotaConfig` (a pattern parameter)
        let config = *config; // [port, QT14]
        // `QuotaManager::set_config` additionally clears exceeded-quota flags,
        // so we always emit the action, even if the config is the same
        vec![Action::SetQuotaConfig { config }]
    }

    pub fn plan_add_peer(&self, peer_id: PeerId, uri: &str) -> (r: StorageResult<Actions>)
        ensures
            // [QD19] the model's `AddPeer`: nothing for a peer already known at this address, else the one action
            r is Ok ==> refines_p(*self, qm::Op::AddPeer { peer: peer_id }, r.unwrap()@),
            r is Ok ==> r.unwrap()@.len() == 0 || (r.unwrap()@.len() == 1 && r.unwrap()@[0] is AddPeer),
            r is Err ==> r.unwrap_err() is ServiceError,
    {
        // [port, QT17] `uri.parse().map_err(|err| StorageError::service_error(format!(..)))?`
        let uri = parse_peer_uri(uri)?;

        if self.peer_address_by_id.get(&peer_id) == Some(&uri) {
            proof { // [QD19] a known peer: the model's step changes nothing
                let e = Seq::<Action>::empty();
                assert(acts_view_p(e) =~= Seq::<qa::Act>::empty());
                assert(view(*self).peers.insert(peer_id) =~= view(*self).peers);
            }
            return Ok(Actions::new());
        }

        let r = vec![Action::AddPeer { peer_id, uri }]; // [port, QT16] the result bound to a name
        proof { // [QD19]
            let a = acts_view_p(r@);
            assert(a.len() == 1 && a[0] == qa::Act::AddPeer { peer: peer_id });
            assert(a.drop_last() =~= Seq::<qa::Act>::empty());
            assert(qa::apply_all(view(*self), a) == qa::apply(qa::apply_all(view(*self), a.drop_last()), a.last()));
        }
        Ok(r)
    }

    pub fn plan_remove_peer(
        &self,
        context: &NodeContext,
        peer_id: PeerId,
    ) -> (r: StorageResult<Actions>)
        ensures
            // [QD19] the model's `RemovePeer`, under the premises (`keys.rs`)
            r is Ok && gate_w(*self) && remove_peer_pre(*self, peer_id)
                ==> refines_p(*self, qm::Op::RemovePeer { peer: peer_id }, r.unwrap()@),
            r is Ok ==> r.unwrap()@.len() > 0 && r.unwrap()@.last() == (Action::RemovePeer { peer_id }),
    {
        let ghost g0 = view(*self);
        let ghost ok = gate_w(*self) && remove_peer_pre(*self, peer_id);
        let mut planned = self.clone();
        let mut actions = Actions::new();
        // [port, QT23] `self.collections.keys().cloned().collect()`, then `collections.sort()`
        let collections: Vec<_> = sorted_collection_names(&self.collections);
        proof {
            if ok {
                assert(acts_view_w(actions@) =~= Seq::<qa::Act>::empty());
                assert(peer_dropped(g0, collections@.take(0).map_values(|c: String| c@).to_set(), peer_id).collections =~= g0.collections);
            }
        }

        // [port, QT16] `for collection in collections`: by index
        let mut i: usize = 0;
        while i < collections.len()
            invariant
                0 <= i <= collections.len(),
                g0 == view(*self),
                ok == (gate_w(*self) && remove_peer_pre(*self, peer_id)),
                collections@.no_duplicates(),
                forall|k: String| #[trigger] collections@.contains(k) <==> self.collections@.contains_key(k),
                planned.collections@.dom() == self.collections@.dom(),
                ok ==> gate_w(planned) && in_slice_w(actions@)
                    && view(planned) == qa::apply_all(g0, acts_view_w(actions@))
                    && view(planned) == peer_dropped(g0, collections@.take(i as int).map_values(|c: String| c@).to_set(), peer_id),
            decreases collections.len() - i,
        {
            let collection = &collections[i];
            let ghost cs = *collection;
            let ghost before = actions@;
            let ghost p0 = planned;
            let ghost done = collections@.take(i as int).map_values(|c: String| c@).to_set();
            proof {
                broadcast use crate::ports::qdrant::support_specs::group_string_keys;
                assert(collections@.contains(collections@[i as int]));
                assert(str_key(collection@) == cs);
                if ok { // this collection is not done yet, and the premises hold of it
                    lemma_view_coll(*self, cs);
                    lemma_view_coll(planned, cs);
                    if done.contains(cs@) {
                        let names = collections@.take(i as int).map_values(|c: String| c@);
                        let j = choose|j: int| 0 <= j < names.len() && names[j] == cs@;
                        assert(collections@[j]@ == collections@[i as int]@);
                        assert(str_key(collections@[j]@) == collections@[j]);
                    }
                    assert(g0.collections.contains_key(cs@));
                    assert(view(planned).collections[cs@] == g0.collections[cs@]);
                    assert(peer_idle(g0.collections[cs@], peer_id));
                }
            }
            let collection_actions =
                planned.plan_remove_peer_from_collection(context, collection.as_str() /* [port, QT16] `&collection` */, peer_id)?;
            apply_actions(&mut planned, &collection_actions);
            let ghost ca = collection_actions@;
            extend_vec(&mut actions, collection_actions); // [port, QT16] `actions.extend(collection_actions)`
            proof {
                if ok {
                    assert forall|j: int| 0 <= j < actions@.len() implies #[trigger] act_view_w(actions@[j]) is Some by {
                        if j < before.len() { assert(actions@[j] == before[j]); } else { assert(actions@[j] == ca[j - before.len()]); }
                    }
                    assert(acts_view_w(actions@) =~= acts_view_w(before) + acts_view_w(ca));
                    lemma_apply_all_append(g0, acts_view_w(before), acts_view_w(ca));
                    lemma_peer_dropped_step(g0, done, cs@, peer_id);
                    let names = collections@.take(i as int + 1).map_values(|c: String| c@);
                    assert(names =~= collections@.take(i as int).map_values(|c: String| c@).push(cs@));
                    assert(names.to_set() =~= done.insert(cs@)) by {
                        let prev = collections@.take(i as int).map_values(|c: String| c@);
                        assert forall|x: Seq<char>| #![trigger names.to_set().contains(x)] names.to_set().contains(x) <==> done.insert(cs@).contains(x) by {
                            if names.contains(x) {
                                let j = choose|j: int| 0 <= j < names.len() && names[j] == x;
                                if j < prev.len() { assert(prev[j] == x); assert(prev.contains(x)); }
                            }
                            if prev.contains(x) {
                                let j = choose|j: int| 0 <= j < prev.len() && prev[j] == x;
                                assert(names[j] == x);
                            }
                            if x == cs@ { assert(names[i as int] == x); }
                        }
                    }
                }
            }
            i += 1;
        }

        // Channel-service cleanup is applier-internal, so the action is still needed when
        // modeled peer state is already absent.
        let ghost before = actions@;
        actions.push(Action::RemovePeer { peer_id });

        proof {
            if ok {
                let names = collections@.map_values(|c: String| c@);
                assert(collections@.take(collections@.len() as int) =~= collections@);
                assert(names.to_set() =~= g0.collections.dom()) by {
                    broadcast use crate::ports::qdrant::support_specs::group_string_keys;
                    assert forall|x: Seq<char>| #![trigger names.to_set().contains(x)] names.to_set().contains(x) <==> g0.collections.dom().contains(x) by {
                        if names.contains(x) {
                            let j = choose|j: int| 0 <= j < names.len() && names[j] == x;
                            assert(collections@.contains(collections@[j]));
                            assert(self.collections@.dom().map(|s: String| s@).contains(x));
                        }
                        if g0.collections.dom().contains(x) {
                            let k = choose|k: String| self.collections@.dom().contains(k) && k@ == x;
                            assert(collections@.contains(k));
                            let j = choose|j: int| 0 <= j < collections@.len() && collections@[j] == k;
                            assert(names[j] == x);
                        }
                    }
                }
                lemma_remove_peer_refines(*self, peer_id, before, actions@);
            }
        }
        Ok(actions)
    }

    fn plan_remove_peer_from_collection(
        &self,
        context: &NodeContext,
        collection: &str,
        peer_id: PeerId,
    ) -> (r: StorageResult<Actions>)
        requires self.collections@.contains_key(str_key(collection@)), // the `expect` below
        ensures
            r is Ok ==> keeps_collections(r.unwrap()@),
            // [QD19] with the peer idle in the collection: its replicas removed, as the model's `without_peer`
            r is Ok && gate_w(*self) && peer_idle(coll_view(self.collections@[str_key(collection@)]), peer_id)
                ==> in_slice_w(r.unwrap()@) && qa::apply_all(view(*self), acts_view_w(r.unwrap()@))
                    == qa::on_coll(view(*self), collection@, qm::without_peer(coll_view(self.collections@[str_key(collection@)]), peer_id)),
    {
        broadcast use crate::ports::qdrant::support_specs::group_string_keys;
        let ghost g0 = view(*self);
        let ghost cs = str_key(collection@);
        let ghost st = self.collections@[cs];
        let ghost coll = coll_view(st);
        let ghost ok = gate_w(*self) && peer_idle(coll, peer_id);
        proof { lemma_view_coll(*self, cs); }
        let state = self.collection(collection).expect("collection exists");
        let mut planned = self.clone();
        let mut actions = Actions::new();

        // [port, QT23] `state.resharding.as_ref().filter(|resharding| resharding.peer_id == peer_id)`
        let resharding_of_peer = match state.resharding.as_ref() {
            Some(resharding) => if resharding.peer_id == peer_id { Some(resharding) } else { None },
            None => None,
        };
        if let Some(resharding) = resharding_of_peer
        {
            proof { assert(!ok) by { if ok { assert(coll.resharding.unwrap().k.peer == peer_id); } } }
            let abort = self.plan_abort_resharding(
                context,
                collection.to_string(), // [port, QT16] `collection.into()`
                &resharding.key(),
                true,
                // [port, QT16] `AbortReshardingScope::default()`: the fields written out
                AbortReshardingScope { skip_replica: None, skip_transfer: None },
            )?;
            apply_actions(&mut planned, &abort);
            extend_vec(&mut actions, abort); // [port, QT16] `actions.extend(abort)`
        }

        // [port, QT23] `.transfers.iter().filter(|transfer| transfer.from == peer_id || transfer.to == peer_id)
        // .map(ShardTransfer::key).collect()`
        let mut transfers: Vec<_> = transfers_of_peer(
            &planned
            .collection(collection)
            .expect("collection exists")
            .transfers, peer_id);
        proof {
            if ok { // the peer is idle: no registered transfer or move of it
                assert(planned.collections@[cs] == st);
                assert forall|t: ShardTransfer| #[trigger] st.transfers@.contains(t) implies t.from != peer_id && t.to != peer_id by {
                    if ordinary(t) {
                        lemma_transfer_in_view(st, t);
                        assert(coll.transfers.contains(transfer_view(t)));
                    } else {
                        assert(rmove(t));
                        lemma_move_in_view(st, t);
                        assert(coll.moves.contains(move_view(t)));
                    }
                }
            }
        }
        let ghost unsorted = transfers@;
        sort_transfer_keys(&mut transfers); // [port, QT8] `transfers.sort_by_key(|&key| transfer_sort_key(key))`

        // [port, QT16] `for key in transfers`: by index
        let mut i: usize = 0;
        while i < transfers.len()
            invariant
                0 <= i <= transfers.len(),
                cs == str_key(collection@),
                planned.collections@.dom() == self.collections@.dom(),
                self.collections@.contains_key(cs),
                keeps_collections(actions@),
                ok ==> transfers@.len() == 0 && actions@.len() == 0 && planned == *self,
            decreases transfers.len() - i,
        {
            let key = transfers[i];
            i += 1;
            // An earlier resharding abort can unregister other related transfers
            let transfer = transfer_by_key(
                planned.collection(collection).expect("collection exists"),
                key,
            );

            if transfer.is_none() {
                continue;
            }

            let abort = planned.plan_abort_transfer(context, collection.to_string() /* [port, QT16] `collection.into()` */, key)?;
            apply_actions(&mut planned, &abort);
            let ghost before = actions@;
            let ghost ab = abort@;
            extend_vec(&mut actions, abort); // [port, QT16] `actions.extend(abort)`
            proof {
                assert forall|j: int| 0 <= j < actions@.len() implies !creates_or_drops(#[trigger] actions@[j]) by {
                    if j < before.len() { assert(actions@[j] == before[j]); } else { assert(actions@[j] == ab[j - before.len()]); }
                }
            }
        }

        // [port, QT23] `.shards.iter().filter_map(|(&shard_id, shard)| shard.replicas.contains_key(&peer_id)
        // .then_some(shard_id)).collect()`, then `shards.sort_unstable()`
        let shards: Vec<_> = shards_of_peer(
            &planned
            .collection(collection)
            .expect("collection exists")
            .shards, peer_id);
        let ghost ids = shards@;
        proof {
            if ok {
                assert(actions@.len() == 0);
                assert(planned.collections@[cs] == st);
                lemma_start2(g0, cs@, actions@);
                assert(replicas_dropped(coll, ids.take(0).to_set(), peer_id).shards =~= coll.shards);
            }
        }

        // [port, QT23] `actions.extend(shards.into_iter().map(|shard_id| Action::RemoveReplica { .. }))`: one push each
        let mut j: usize = 0;
        while j < shards.len()
            invariant
                0 <= j <= shards.len(),
                ids == shards@, cs == str_key(collection@), g0 == view(*self), st == self.collections@[cs], coll == coll_view(st),
                self.collections@.contains_key(cs),
                keeps_collections(actions@),
                ok ==> (forall|x: ShardId| #[trigger] ids.contains(x) <==> st.shards@.contains_key(x) && st.shards@[x].replicas@.contains_key(peer_id)),
                ok ==> in_slice_w(actions@) && qa::apply_all(g0, acts_view_w(actions@))
                    == qa::on_coll(g0, cs@, replicas_dropped(coll, ids.take(j as int).to_set(), peer_id)),
            decreases shards.len() - j,
        {
            let shard_id = shards[j];
            let ghost before = actions@;
            actions.push(Action::RemoveReplica {
                collection: collection.to_string(), // [port, QT16] `collection.into()`
                shard_id,
                peer_id,
            });
            proof {
                assert forall|q: int| 0 <= q < actions@.len() implies !creates_or_drops(#[trigger] actions@[q]) by {
                    if q < before.len() { assert(actions@[q] == before[q]); }
                }
                if ok {
                    let a = actions@.last();
                    assert(ids.contains(ids[j as int]));
                    assert(coll.shards.contains_key(shard_id));
                    lemma_step2(g0, cs@, replicas_dropped(coll, ids.take(j as int).to_set(), peer_id), before, actions@, a);
                    lemma_dropped_step(coll, ids, j as int, peer_id);
                    assert(coll_apply(replicas_dropped(coll, ids.take(j as int).to_set(), peer_id), act_view_w(a).unwrap())
                        == coll_apply(replicas_dropped(coll, ids.take(j as int).to_set(), peer_id),
                            qa::Act::RemoveReplica { c: Seq::empty(), shard: shard_id, peer: peer_id }));
                }
            }
            j += 1;
        }

        proof {
            if ok {
                assert(ids.take(ids.len() as int) =~= ids);
                assert forall|sh: ShardId| #![trigger ids.to_set().contains(sh)] coll.shards.contains_key(sh) && coll.shards[sh].contains_key(peer_id)
                    implies ids.to_set().contains(sh) by {
                    assert(st.shards@.contains_key(sh) && st.shards@[sh].replicas@.contains_key(peer_id));
                    assert(ids.contains(sh));
                }
                lemma_dropped_all(coll, ids.to_set(), peer_id);
                lemma_idle_outcome(coll, peer_id);
            }
        }
        Ok(actions)
    }
}

/// [QD18] Some listed action activates the replica.
pub open spec fn activation_listed(list: Seq<Action>, c: Seq<char>, sh: ShardId, p: PeerId) -> bool {
    exists|i: int| 0 <= i < list.len() && #[trigger] activates(list[i], c, sh, p)
}

/// One more action listed: the activations listed before stay listed.
proof fn lemma_restore_step(c: Seq<char>, a0: Seq<Action>, a1: Seq<Action>)
    requires a1.len() == a0.len() + 1, forall|i: int| 0 <= i < a0.len() ==> a1[i] == a0[i],
    ensures
        forall|sh: ShardId, p: PeerId| #[trigger] activation_listed(a0, c, sh, p) ==> activation_listed(a1, c, sh, p),
{
    assert forall|sh: ShardId, p: PeerId| #[trigger] activation_listed(a0, c, sh, p) implies activation_listed(a1, c, sh, p) by {
        let i = choose|i: int| 0 <= i < a0.len() && #[trigger] activates(a0[i], c, sh, p);
        assert(activates(a1[i], c, sh, p));
    }
}

/// [QD18] `plan_set_shard_replica_state`: its postcondition for an accepted change that plans `acts` (the clauses of
/// the plan's `ensures`, with `r` an `Ok` of `acts`). Opaque: the plan's body carries it as one fact.
#[verifier::opaque]
spec fn set_post_ok(s: ClusterState, op: SetShardReplicaState, acts: Seq<Action>) -> bool {
    // [QD3-3]
    &&& (gate_w(s) && qs::inv(view(s)) && op_premises(view(s), set_op_view(s, op))
            && (touched_dead(view(s), set_op_view(s, op)) ==> cancellation_fixed(s))
            ==> refines_w(s, set_op_view(s, op), acts))
    // [QD4-2]
    &&& (gate(s) && coll_ok(view(s), resolve(s, op.collection_name@)@)
            && quiet_for(view(s), resolve(s, op.collection_name@)@, rstate_view(op.state)) ==> {
            let c = resolve(s, op.collection_name@)@;
            let st = rstate_view(op.state);
            &&& set_accepts(view(s), c, op.shard_id, op.peer_id, st, opt_rstate_view(op.from_state))
            &&& in_slice(acts)
                && strip(acts_view(acts)) == set_acts(view(s), c, op.shard_id, op.peer_id, st)
                && keeps_aliases_and_peers(acts)
        })
    // [QD13-3], [QD13-3b]
    &&& (gate_w(s) && (rstate_view(op.state) is Dead ==> qs::inv(view(s))
                && op_premises(view(s), set_op_view(s, op))
                && dead_plain(view(s), resolve(s, op.collection_name@)@, op.shard_id, op.peer_id)) ==>
            set_accepts_w(view(s), resolve(s, op.collection_name@)@, op.shard_id, op.peer_id,
                rstate_view(op.state), opt_rstate_view(op.from_state)))
    &&& keeps_aliases_and_peers(acts)
    &&& s.collections@.contains_key(resolve(s, op.collection_name@)) // [QD17-4]
    // [QD17-4]
    &&& (gate_w(s) && s.collections@.contains_key(resolve(s, op.collection_name@))
            && set_pre(coll_view(s.collections@[resolve(s, op.collection_name@)]), op.shard_id, op.peer_id, rstate_view(op.state))
            && (set_needs_fix(coll_view(s.collections@[resolve(s, op.collection_name@)]), op.shard_id, op.peer_id, rstate_view(op.state))
                ==> cancellation_fixed(s)) ==> ({
            let c = resolve(s, op.collection_name@)@;
            let st = rstate_view(op.state);
            let goal = set_eff(coll_view(s.collections@[resolve(s, op.collection_name@)]), op.shard_id, op.peer_id, st);
            &&& set_sure(view(s), c, op.shard_id, op.peer_id, st, opt_rstate_view(op.from_state))
            &&& in_slice_w(acts)
                && qa::apply_all(view(s), acts_view_w(acts)) == qa::on_coll(view(s), c, goal)
                && traj_by(view(s), c, acts,
                    set_good(view(s), c, op.shard_id, op.peer_id, st, opt_rstate_view(op.from_state), cancellation_fixed(s), goal))
        }))
}

/// [QD18] `plan_set_shard_replica_state`: the invariant of the loop that aborts the deactivated replica's transfers
/// (`actions` so far, after `i` of the names in `transfers`; `planned` is the state they leave; `acts5` and `c2m`
/// are the proof's ghost values the loop changes). Opaque: the loop's body looks inside, and `lemma_set_dead`.
#[verifier::opaque]
spec fn set_loop_inv(s: ClusterState, op: SetShardReplicaState, planned: ClusterState, actions: Seq<Action>,
    transfers: Seq<ShardTransferKey>, i: int, x: SetGhost, acts5: Seq<Action>, c2m: qt::Coll) -> bool {
    let shard_id = op.shard_id;
    let peer_id = op.peer_id;
    let new_state = op.state;
    let g0 = x.g0;
    let cs = x.cs;
    let coll0 = x.coll0;
    let p4 = x.p4;
    let one4 = x.one4;
    let acts4 = x.acts4;
    let c4 = x.c4;
    let quiet = x.quiet;
    let slice = x.slice;
    let sr = x.sr;
    let w3d = x.w3d;
    let took = x.took;
    let rs = x.rs;
    let tm = x.tm;
    let bst = x.bst;
    let a = x.a;
    &&& (keeps_aliases_and_peers(actions)) // [QD13-3]
    &&& (new_state is Dead)
    // [QD17-4] nothing listed in P1's wide case
    &&& (p4 == (gate_w(s) && s.collections@.contains_key(resolve(s, op.collection_name@))
            && set_pre(coll_view(s.collections@[resolve(s, op.collection_name@)]), op.shard_id, op.peer_id, rstate_view(op.state))
            && (set_needs_fix(coll_view(s.collections@[resolve(s, op.collection_name@)]), op.shard_id, op.peer_id, rstate_view(op.state))
                ==> cancellation_fixed(s))))
    &&& (p4 && !one4 ==> transfers.len() == 0 && actions == acts4)
    // [QD17-4c] the replica in one move: its name is the one listed; after its abort, the crash points
    &&& (p4 && one4 ==> !took && transfers.len() == 1 && transfers[0].to_shard_id is Some
            && mkey_view(transfers[0]) == qm::touching(coll0, shard_id, peer_id)
            && (exists|t: ShardTransfer| #[trigger] s.collections@[cs].transfers@.contains(t) && spec_key(t) == transfers[0])
            && set_one(coll0, shard_id, peer_id) && coll0.shards.contains_key(shard_id)
            && !qm::deactivates_resharding(coll0, shard_id, peer_id, qt::RState::Dead)
            && set_accepts_w(g0, cs@, shard_id, peer_id, qt::RState::Dead, opt_rstate_view(op.from_state)))
    &&& (p4 && one4 && i == 0 ==> planned == s && actions.len() == 0)
    &&& (p4 && one4 && i == 1 ==> actions == acts5 && in_slice_w(acts5)
            && qa::apply_all(g0, acts_view_w(acts5)) == qa::on_coll(g0, cs@, mv_abort_eff(coll0, qm::touching(coll0, shard_id, peer_id)))
            && (coll0.resharding is Some ==> abort_live(coll0, coll0.resharding.unwrap().k))
            && crate::ports::qdrant::replay::stage_ok(coll0)
            && traj_by(g0, cs@, acts5, mv_abort_pt(coll0, qm::touching(coll0, shard_id, peer_id))))
    &&& (w3d == (gate_w(s) && qs::inv(g0) && op_premises(g0, set_op_view(s, op))
                && dead_plain(g0, cs@, shard_id, peer_id)))
    &&& (w3d ==> (sr || rs) && set_accepts_w(g0, cs@, shard_id, peer_id, rstate_view(new_state), opt_rstate_view(op.from_state))) // [QD13-3b]
    // [QD12-5e], [QD12-5g], [QD12-5h] the replica's moves and its ordinary transfer: the listed names are
    // theirs; `c2m` is what the aborts so far left
    &&& (tm ==> touch_listing(coll0, shard_id, peer_id, transfers) && crate::protocol::Qdrant::p2::coll_inv(coll0)
            && (coll0.resharding is Some ==> abort_wf(coll0, coll0.resharding.unwrap().k)))
    &&& (tm ==> gate_w(planned) && in_slice_w(actions) && view(planned) == qa::apply_all(g0, acts_view_w(actions)))
    &&& (tm ==> c2m == mixed_n(coll0, transfers, i, ord_key(coll0, shard_id, peer_id), None)
            && view(planned) == qa::on_coll(g0, cs@, c2m)
            && crate::protocol::Qdrant::p2::coll_inv(aborted_n(coll0, transfers, i)))
    &&& (tm && any_move(transfers, i) ==> aborted_n(coll0, transfers, i).resharding is None
            && (coll0.resharding is Some ==> qm::abort_resharding(coll0, None) is Some))
    // [QD3-3] at most one transfer is aborted: the one the replica takes part in
    &&& (g0 == view(s))
    &&& (coll0 == coll_view(s.collections@[cs]))
    &&& (cs == resolve(s, op.collection_name@))
    &&& (g0.collections.contains_key(cs@))
    &&& (g0.collections[cs@] == coll0)
    &&& (slice == (gate_dead(s, resolve(s, op.collection_name@), op.shard_id, op.peer_id, rstate_view(op.state) is Dead) && qs::coll_transfers_ok(coll0) && quiet))
    &&& (quiet == quiet_for(g0, cs@, rstate_view(op.state))) // [QD12-4]
    // [QD12-4b] the two cases of the refinement; P1's scope is the case without the abort
    &&& (sr == (gate_dead(s, resolve(s, op.collection_name@), op.shard_id, op.peer_id, rstate_view(op.state) is Dead) && qs::coll_transfers_ok(coll0) && !took))
    &&& (slice ==> sr)
    &&& (sr ==> bst == s.collections@[cs] && a == coll0)
    &&& (rs ==> took && gate_w(s) && qs::inv(g0) && op_premises(g0, set_op_view(s, op))
            && qm::deactivates_resharding(coll0, shard_id, peer_id, qt::RState::Dead)
            && qm::abort_resharding(coll0, Some((shard_id, peer_id))) == Some(a)
            && a.shards.contains_key(shard_id))
    &&& (sr || rs ==> coll_gate_at(bst, shard_id, peer_id) && qs::coll_transfers_ok(a) && a == coll_view(bst))
    &&& (sr || rs ==> forall|j: int| 0 <= j < transfers.len()
            ==> #[trigger] involving_key(bst, transfers[j], shard_id, peer_id))
    // [QD4-2] one transfer at most, and the actions so far are its abort
    &&& (sr || rs ==> transfers.len() <= 1)
    &&& (slice && i > 0 ==> strip(acts_view(actions))
            == abort_acts(coll0, cs@, qm::involving(coll0, shard_id, peer_id), None)
            && keeps_aliases_and_peers(actions))
    // [QD12-5d] the refinement's bookkeeping is in the wide scope (an aborted resharding unregisters
    // its moves); without that abort the actions are in the narrow one too
    &&& (sr || rs ==> gate_dead(planned, cs, shard_id, peer_id, true) && in_slice_w(actions)
            && view(planned) == qa::apply_all(g0, acts_view_w(actions)))
    &&& (sr ==> in_slice(actions))
    &&& (sr && i == 0 ==> planned == s && actions.len() == 0)
    &&& ((sr || rs) && i == 0 ==> planned.collections@[cs] == bst && view(planned) == qa::on_coll(g0, cs@, a))
    &&& ((sr || rs) && i > 0 ==> view(planned) == qa::on_coll(g0, cs@, qm::abort_involving(a, shard_id, peer_id, None))
            && !qm::involved(coll_view(planned.collections@[cs]), shard_id, peer_id))
}

/// [QD18] `plan_set_shard_replica_state`: what the plan's end needs from before the loop, about values the loop
/// leaves alone: the change passed Qdrant's checks; what the three flags stand for; nothing is listed for a replica
/// in no transfer; and, in P1's wide case, what the actions before the loop left and their crash points.
#[verifier::opaque]
spec fn set_exit_facts(s: ClusterState, op: SetShardReplicaState, transfers: Seq<ShardTransferKey>, x: SetGhost) -> bool {
    let shard_id = op.shard_id;
    let peer_id = op.peer_id;
    let st = rstate_view(op.state);
    let from = opt_rstate_view(op.from_state);
    let opv = set_op_view(s, op);
    let goal = set_eff(x.coll0, shard_id, peer_id, st);
    let q = set_good(x.g0, x.cs@, shard_id, peer_id, st, from, cancellation_fixed(s), goal);
    let av = qa::Act::SetReplicaState { c: x.cs@, shard: shard_id, peer: peer_id, st };
    &&& (gate_w(s) ==> set_accepts(x.g0, x.cs@, shard_id, peer_id, st, from))
    &&& (gate_w(s) ==> x.took == qm::deactivates_resharding(x.coll0, shard_id, peer_id, st))
    &&& x.tm == (gate_w(s) && qs::inv(x.g0) && op_premises(x.g0, opv) && !x.took && touch_ok(x.coll0, shard_id, peer_id)
            && cancellation_fixed(s))
    &&& x.rs == (x.took && gate_w(s) && qs::inv(x.g0) && op_premises(x.g0, opv))
    &&& ((x.sr || x.rs) && transfers.len() == 0 ==> !qm::involved(x.a, shard_id, peer_id))
    &&& (x.p4 ==> x.one4 == (!x.took && qm::touched(x.coll0, shard_id, peer_id)))
    &&& (x.p4 && x.one4 ==> x.c4 == mv_abort_eff(x.coll0, qm::touching(x.coll0, shard_id, peer_id)))
    &&& (x.p4 && !x.one4 ==> in_slice_w(x.acts4)
            && qa::apply_all(x.g0, acts_view_w(x.acts4)) == qa::on_coll(x.g0, x.cs@, x.c4))
    &&& (x.p4 && !x.one4 && !x.took ==> x.acts4.len() == 0 && x.c4 == x.coll0)
    &&& (x.p4 && x.took ==> set_sure(x.g0, x.cs@, shard_id, peer_id, st, from) && traj_by(x.g0, x.cs@, x.acts4, q)
            && q(goal) && coll_apply(x.c4, av) == goal)
}

/// [QD18] `plan_set_shard_replica_state`, a change that is no deactivation: the plan is the one action, and the
/// postcondition holds for it. (The plan's last proof block for this case, as a lemma.)
proof fn lemma_set_live(s: ClusterState, op: SetShardReplicaState, before: Seq<Action>)
    requires
        s.collections@.contains_key(resolve(s, op.collection_name@)),
        !(op.state is Dead),
        before.len() == 0,
        // the change passed Qdrant's checks
        gate_w(s) ==> set_accepts(view(s), resolve(s, op.collection_name@)@, op.shard_id, op.peer_id, rstate_view(op.state),
            opt_rstate_view(op.from_state)),
    ensures
        set_post_ok(s, op, before.push(Action::SetReplicaState {
            collection: resolve(s, op.collection_name@), shard_id: op.shard_id, peer_id: op.peer_id, state: op.state })),
{
    reveal(set_post_ok);
    reveal(set_keeps);
    reveal(rs_free);
    reveal(touch_free);
    let g0 = view(s);
    let cs = resolve(s, op.collection_name@);
    let shard_id = op.shard_id;
    let peer_id = op.peer_id;
    let new_state = op.state;
    let coll0 = coll_view(s.collections@[cs]);
    let last = Action::SetReplicaState { collection: cs, shard_id, peer_id, state: new_state };
    let after = before.push(last);
    let opv = set_op_view(s, op);
    let st = rstate_view(new_state);
    let from = opt_rstate_view(op.from_state);
    lemma_view_coll(s, cs);
    if gate(s) { lemma_gate_at(s, cs, shard_id, peer_id); }
    lemma_acts_empty(g0, before);
    lemma_on_coll_same(g0, cs@);
    assert(before =~= Seq::<Action>::empty());
    assert(keeps_aliases_and_peers(before));
    lemma_pushed(g0, before, after, last); // [QD4-2]
    lemma_keeps_push(before, after, last); // [QD13-3]
    if gate(s) && coll_ok(g0, cs@) && quiet_for(g0, cs@, st) {
        assert(strip(acts_view(before)) =~= Seq::<qa::Act>::empty());
        assert(strip(acts_view(after)) =~= set_acts(g0, cs@, shard_id, peer_id, st));
    }
    if gate_w(s) && qs::inv(g0) && op_premises(g0, opv) { // the model's step: the replica's state set
        lemma_slice_w(before);
        assert(g0 == qa::on_coll(g0, cs@, coll0));
        lemma_on_coll_twice(g0, cs@, coll0, qm::set_replica(coll0, shard_id, peer_id, st));
        assert(qm::set_after(coll0, shard_id, peer_id, st) == qm::set_replica(coll0, shard_id, peer_id, st));
        assert(!qm::deactivates_resharding(coll0, shard_id, peer_id, st));
        lemma_coll_refines(s, cs, opv, after);
        lemma_slice_w(after);
    }
    let p4 = gate_w(s) && set_pre(coll0, shard_id, peer_id, st)
        && (set_needs_fix(coll0, shard_id, peer_id, st) ==> cancellation_fixed(s));
    if p4 { // [QD17-4] nothing aborted: the start, then the one action
        let goal = set_eff(coll0, shard_id, peer_id, st);
        let q = set_good(g0, cs@, shard_id, peer_id, st, from, cancellation_fixed(s), goal);
        lemma_start2(g0, cs@, before);
        lemma_set_points(g0, cs@, coll0, shard_id, peer_id, st, from, cancellation_fixed(s));
        lemma_by_start(g0, cs@, before, q);
        lemma_step2(g0, cs@, coll0, before, after, last);
        assert(coll_apply(coll0, act_view_w(last).unwrap()) == goal);
        lemma_by_push(g0, cs@, q, goal, before, after, last);
    }
}

/// [QD18] `plan_set_shard_replica_state`, a deactivation, after the loop that aborts the replica's transfers: the
/// postcondition holds for the actions so far and the last one, which sets the replica's state. (The plan's last
/// two proof blocks, as a lemma: its cases are the refinement without an abort of a resharding, with one (`rs`),
/// with the replica's moves aborted (`tm`), and P1's wide case (`p4`).)
proof fn lemma_set_dead(s: ClusterState, op: SetShardReplicaState, planned: ClusterState, before: Seq<Action>,
    transfers: Seq<ShardTransferKey>, i: int, x: SetGhost, acts5: Seq<Action>, c2m: qt::Coll)
    requires
        s.collections@.contains_key(x.cs),
        i == transfers.len(),
        set_loop_inv(s, op, planned, before, transfers, i, x, acts5, c2m),
        set_exit_facts(s, op, transfers, x),
    ensures
        set_post_ok(s, op, before.push(Action::SetReplicaState {
            collection: x.cs, shard_id: op.shard_id, peer_id: op.peer_id, state: op.state })),
{
    reveal(set_loop_inv);
    reveal(set_exit_facts);
    reveal(set_post_ok);
    reveal(set_keeps);
    reveal(rs_free);
    reveal(touch_free);
    let shard_id = op.shard_id;
    let peer_id = op.peer_id;
    let new_state = op.state;
    let g0 = x.g0;
    let cs = x.cs;
    let coll0 = x.coll0;
    let p4 = x.p4;
    let one4 = x.one4;
    let acts4 = x.acts4;
    let c4 = x.c4;
    let quiet = x.quiet;
    let slice = x.slice;
    let sr = x.sr;
    let w3d = x.w3d;
    let took = x.took;
    let rs = x.rs;
    let tm = x.tm;
    let bst = x.bst;
    let a = x.a;
    let last = Action::SetReplicaState { collection: cs, shard_id, peer_id, state: new_state };
    let after = before.push(last);
    let gp = view(planned);
    let opv = set_op_view(s, op);
    let st = rstate_view(new_state);
    let from = opt_rstate_view(op.from_state);
    let slice0 = gate_dead(s, cs, shard_id, peer_id, true) && qs::inv(g0);
    let c2t = aborted_n(coll0, transfers, transfers.len() as int); // [QD12-5h] what the aborts of the moves alone leave
    lemma_view_coll(s, cs);
    lemma_on_coll_same(g0, cs@);
    if gate(s) { lemma_gate_at(s, cs, shard_id, peer_id); }
    if gate_w(s) && qs::inv(g0) { // [QD12-5g] P2: the collection's transfers are well formed
        crate::protocol::Qdrant::p2::lemma_inv_colls(g0);
        assert(crate::protocol::Qdrant::p2::coll_inv(g0.collections[cs@]));
        assert(qs::coll_transfers_ok(coll0));
    }
    if before.len() == 0 {
        lemma_acts_empty(g0, before);
        assert(strip(acts_view(before)) =~= Seq::<qa::Act>::empty());
    }
    if tm { // [QD12-5g] every move of the replica aborted: the model's `abort_touching`; [QD12-5h] and its
        // ordinary transfer
        lemma_touch_all(coll0, shard_id, peer_id, transfers, None);
    }
    if slice && transfers.len() > 0 { // [QD4-2]
        assert(involving_key(s.collections@[cs], transfers[0], shard_id, peer_id));
        let t = choose|t: ShardTransfer| #[trigger] s.collections@[cs].transfers@.contains(t)
            && spec_key(t) == transfers[0] && transfer_view(t).involves(shard_id, peer_id);
        lemma_at(bst, shard_id, peer_id); // [QD12-5d]
        lemma_transfer_in_view(s.collections@[cs], t);
        assert(coll0.transfers.contains(transfer_view(t)) && transfer_view(t).involves(shard_id, peer_id));
    }
    lemma_pushed(g0, before, after, last); // [QD4-2]
    lemma_keeps_push(before, after, last); // [QD13-3]
    if slice {
        assert(strip(acts_view(after)) =~= set_acts(g0, cs@, shard_id, peer_id, st));
    }
    if slice0 && !took && op_premises(g0, opv) {
        lemma_slice_w(before); // [QD12-5d] no resharding aborted: the actions are in the narrow scope too
        let c1 = qm::abort_involving(coll0, shard_id, peer_id, None);
        assert(gp == qa::on_coll(g0, cs@, c1));
        lemma_pushed(g0, before, after, last);
        lemma_on_coll_twice(g0, cs@, c1, qm::set_replica(c1, shard_id, peer_id, st));
        assert(qm::set_after(coll0, shard_id, peer_id, st) == qm::set_replica(c1, shard_id, peer_id, st));
        // no abort of a resharding: the replica is not in a resharding state, or none is in progress
        assert(!qm::deactivates_resharding(coll0, shard_id, peer_id, st));
        assert(!qm::touched(coll0, shard_id, peer_id)); // [QD12-5e] nor of a move
        lemma_coll_refines(s, cs, opv, after);
        lemma_slice_w(after);
    }
    if tm { // [QD12-5e] the move aborted (with the resharding in progress), then the deactivation
        assert(gp == qa::on_coll(g0, cs@, c2m));
        lemma_step2(g0, cs@, c2m, before, after, last);
        assert(qm::abort_touching(coll0, shard_id, peer_id) == Some(c2t) && c2t.transfers == coll0.transfers);
        assert(c2m == qm::abort_involving(c2t, shard_id, peer_id, None));
        let fin = if c2t.shards.contains_key(shard_id) { qm::set_after(c2t, shard_id, peer_id, st) } else { c2t };
        assert(coll_apply(c2m, act_view_w(last).unwrap()) == fin);
        assert(qm::set_outcome(coll0, shard_id, peer_id, st) == Some(fin));
        lemma_coll_refines_w(s, cs, opv, after);
    }
    if p4 { // [QD17-4] the one action after what was aborted, if anything
        let goal = set_eff(coll0, shard_id, peer_id, st);
        let q = set_good(g0, cs@, shard_id, peer_id, st, from, cancellation_fixed(s), goal);
        if one4 { // [QD17-4c] the replica's move aborted: the crash points of that abort
            let mv = qm::touching(coll0, shard_id, peer_id);
            assert(coll0.moves.contains(mv) && qm::touches(mv, shard_id, peer_id));
            assert(set_needs_fix(coll0, shard_id, peer_id, qt::RState::Dead));
            assert(cancellation_fixed(s));
            assert(before == acts5);
            assert(set_sure(g0, cs@, shard_id, peer_id, st, from));
            lemma_set_move_traj(g0, cs@, coll0, shard_id, peer_id, st, from, before);
        } else {
            assert(before == acts4);
            if !took { // nothing aborted: the start, then the one action
                assert(before.len() == 0 && c4 == coll0);
                lemma_start2(g0, cs@, before);
                lemma_set_points(g0, cs@, coll0, shard_id, peer_id, st, from, cancellation_fixed(s));
                lemma_by_start(g0, cs@, before, q);
            }
        }
        lemma_step2(g0, cs@, c4, before, after, last);
        assert(coll_apply(c4, act_view_w(last).unwrap()) == goal);
        lemma_by_push(g0, cs@, q, goal, before, after, last);
    }
    if rs { // [QD12-4b] the resharding aborted, then the deactivation from what the abort left
        let c1 = qm::abort_involving(a, shard_id, peer_id, None);
        assert(gp == qa::on_coll(g0, cs@, c1));
        lemma_step2(g0, cs@, c1, before, after, last);
        assert(coll_apply(c1, act_view_w(last).unwrap()) == qm::set_replica(c1, shard_id, peer_id, st));
        assert(qm::set_after(a, shard_id, peer_id, st) == qm::set_replica(c1, shard_id, peer_id, st));
        assert(!qm::touched(a, shard_id, peer_id)); // [QD12-5e] the replica is in no move after the abort
        assert(qm::set_outcome(coll0, shard_id, peer_id, st) == Some(qm::set_after(a, shard_id, peer_id, st)));
        lemma_coll_refines_w(s, cs, opv, after);
    }
}

/// [QD18] `plan_set_shard_replica_state`, a replica in transfers of the narrow scope: the sorted names are those of
/// the transfers the replica takes part in. (A proof block of the plan, as a lemma: the plan's body verifies at the
/// default resource limit.)
proof fn lemma_involving_listed(st: State, shard_id: ShardId, peer_id: PeerId, fixed_cancellation: bool,
    unsorted: Seq<ShardTransferKey>, sorted: Seq<ShardTransferKey>)
    requires
        coll_gate_at(st, shard_id, peer_id),
        // `transfers_of_replica`
        forall|i: int| #![trigger unsorted[i]] 0 <= i < unsorted.len()
            ==> replica_key(st.transfers@, unsorted[i], peer_id, shard_id, fixed_cancellation),
        forall|t: ShardTransfer| #[trigger] st.transfers@.contains(t) && replica_filter(t, peer_id, shard_id, fixed_cancellation)
            ==> unsorted.contains(spec_key(t)),
        // `sort_transfer_keys`
        forall|k: ShardTransferKey| #![trigger sorted.contains(k)] #![trigger unsorted.contains(k)]
            sorted.contains(k) <==> unsorted.contains(k),
    ensures
        forall|j: int| 0 <= j < sorted.len() ==> #[trigger] involving_key(st, sorted[j], shard_id, peer_id),
        forall|t: ShardTransfer| #[trigger] st.transfers@.contains(t) && transfer_view(t).involves(shard_id, peer_id)
            ==> sorted.contains(spec_key(t)),
{
    lemma_at(st, shard_id, peer_id); // [QD12-5d]
    assert forall|j: int| 0 <= j < sorted.len()
        implies #[trigger] involving_key(st, sorted[j], shard_id, peer_id) by {
        assert(sorted.contains(sorted[j]));
        let idx = choose|idx: int| 0 <= idx < unsorted.len() && unsorted[idx] == sorted[j];
        let t = choose|t: ShardTransfer| #[trigger] st.transfers@.contains(t) && spec_key(t) == unsorted[idx]
            && replica_filter(t, peer_id, shard_id, fixed_cancellation);
        lemma_filters(t, peer_id, shard_id, fixed_cancellation);
    }
    assert forall|t: ShardTransfer| #[trigger] st.transfers@.contains(t) && transfer_view(t).involves(shard_id, peer_id)
        implies sorted.contains(spec_key(t)) by {
        lemma_filters(t, peer_id, shard_id, fixed_cancellation);
        assert(unsorted.contains(spec_key(t)));
    }
}

/// [QD18] `plan_set_shard_replica_state`, a replica in moves, with the cancellation fix: the sorted names are the
/// replica's moves and its ordinary transfer (`touch_listing`). (Two proof blocks of the plan, as a lemma.)
proof fn lemma_touch_listed(st0: State, shard_id: ShardId, peer_id: PeerId,
    unsorted: Seq<ShardTransferKey>, sorted: Seq<ShardTransferKey>)
    requires
        coll_gate_w(st0), qs::coll_transfers_ok(coll_view(st0)),
        // `transfers_of_replica`, with the cancellation fix
        forall|i: int| #![trigger unsorted[i]] 0 <= i < unsorted.len()
            ==> replica_key(st0.transfers@, unsorted[i], peer_id, shard_id, true),
        forall|t: ShardTransfer| #[trigger] st0.transfers@.contains(t) && replica_filter(t, peer_id, shard_id, true)
            ==> unsorted.contains(spec_key(t)),
        // `sort_transfer_keys`
        forall|k: ShardTransferKey| #![trigger sorted.contains(k)] #![trigger unsorted.contains(k)]
            sorted.contains(k) <==> unsorted.contains(k),
    ensures touch_listing(coll_view(st0), shard_id, peer_id, sorted),
{
    let coll0 = coll_view(st0);
    let fixed_cancellation = true;
    // every listed name is a move's or the ordinary transfer's
    assert forall|j: int| 0 <= j < unsorted.len() implies listed_ok(coll0, shard_id, peer_id, #[trigger] unsorted[j]) by {
        let t = choose|t: ShardTransfer| #[trigger] st0.transfers@.contains(t)
            && spec_key(t) == unsorted[j] && replica_filter(t, peer_id, shard_id, fixed_cancellation);
        lemma_touch_key(st0, shard_id, peer_id, t);
    }
    // and each of the replica's moves is listed
    assert forall|mv: qt::Move| #![trigger coll0.moves.contains(mv)] coll0.moves.contains(mv) && qm::touches(mv, shard_id, peer_id)
        implies unsorted.contains(mkey_of(st0.transfers@, mv)) by {
        lemma_move_pre(st0.transfers@, mv);
        let t = move_pre(st0.transfers@, mv);
        lemma_move_in_view(st0, t);
        assert(replica_filter(t, peer_id, shard_id, fixed_cancellation));
        assert(unsorted.contains(spec_key(t)));
    }
    // and so is its ordinary transfer
    if qm::involved(coll0, shard_id, peer_id) {
        let x = qm::involving(coll0, shard_id, peer_id);
        lemma_view_pre(st0.transfers@, x);
        let e = view_pre(st0.transfers@, x);
        lemma_filters(e, peer_id, shard_id, fixed_cancellation);
        assert(unsorted.contains(spec_key(e)));
    }
    // sorting keeps the names
    assert forall|j: int| 0 <= j < sorted.len() implies listed_ok(coll0, shard_id, peer_id, #[trigger] sorted[j]) by {
        assert(sorted.contains(sorted[j]));
        let idx = choose|idx: int| 0 <= idx < unsorted.len() && unsorted[idx] == sorted[j];
        assert(listed_ok(coll0, shard_id, peer_id, unsorted[idx]));
    }
    assert forall|mv: qt::Move| #![trigger coll0.moves.contains(mv)] coll0.moves.contains(mv) && qm::touches(mv, shard_id, peer_id)
        implies named(sorted, sorted.len() as int, mv) by {
        let k = mkey_of(st0.transfers@, mv);
        assert(unsorted.contains(k));
        assert(sorted.contains(k));
        let j = choose|j: int| 0 <= j < sorted.len() && sorted[j] == k;
        lemma_move_pre(st0.transfers@, mv);
        lemma_move_in_view(st0, move_pre(st0.transfers@, mv));
        assert(sorted[j].to_shard_id is Some && mkey_view(sorted[j]) == mv);
    }
    if qm::involved(coll0, shard_id, peer_id) {
        let x = qm::involving(coll0, shard_id, peer_id);
        lemma_view_pre(st0.transfers@, x);
        let e = view_pre(st0.transfers@, x);
        assert(unsorted.contains(spec_key(e)));
        assert(sorted.contains(spec_key(e)));
        let j = choose|j: int| 0 <= j < sorted.len() && sorted[j] == spec_key(e);
        assert(sorted[j].to_shard_id is None);
    }
    lemma_listing(coll0, shard_id, peer_id, sorted);
}

fn check_resharding_state(
    state: &ReshardState,
    key: &ReshardKey,
    expected_stage: ReshardingStage,
) -> (r: StorageResult<()>)
    ensures r is Ok <==> spec_rkey(*state) == *key && state.stage == expected_stage, // [QD12-3], [QD12-6]
{
    if !state.matches(key) {
        return Err(err_another_resharding(state)); // [port, QT17]
    }

    if state.stage != expected_stage {
        return Err(err_resharding_stage(expected_stage, state.stage)); // [port, QT17]
    }

    Ok(())
}

/// [QD12-3, QD18] `plan_commit_read_resharding`: `.into_iter().filter(|&shard_id| shard_id != key.shard_id).collect()`,
/// as a loop.
fn other_shard_ids(shard_ids: Vec<ShardId>, shard_id: ShardId) -> Vec<ShardId> {
    let mut r: Vec<ShardId> = Vec::new();
    for id in shard_ids {
        if id != shard_id {
            r.push(id);
        }
    }
    r
}

/// [QD12-3, QT8] `plan_abort_resharding`: the registered transfers related to the resharding, but the skipped one,
/// sorted (`.iter().filter(..).collect()`, then `sort_by_key(|transfer| transfer_sort_key(transfer.key()))`). [QD18]
/// Verified: the filter and collect as a loop, the sort by vstd's specification of `sort_by_key`.
fn related_transfers<'a>(
    transfers: &'a HashSet<ShardTransfer>,
    key: &ReshardKey,
    skip_transfer: Option<ShardTransferKey>,
) -> (r: Vec<&'a ShardTransfer>)
    ensures
        forall|i: int| 0 <= i < r@.len() ==> transfers@.contains(*#[trigger] r@[i])
            && r@[i].method == Some(ShardTransferMethod::ReshardingStreamRecords),
        // [QD12-5] exactly the related transfers, but the skipped one
        related_listing(transfers@, *key, skip_transfer, r@.map_values(|t: &ShardTransfer| *t)),
{
    let mut list: Vec<&'a ShardTransfer> = Vec::new();
    let iter = transfers.iter();
    let ghost all = iter.remaining();
    let ghost mut n = 0int;
    proof { lemma_qdrant_keys(); lemma_set_items(all, transfers@); }
    for transfer in it: iter
        invariant
            it.seq() == all, n == it.index(), set_items(all, transfers@),
            forall|i: int| 0 <= i < list@.len() ==> transfers@.contains(*#[trigger] list@[i]) && code_related(*list@[i], *key)
                && Some(spec_key(*list@[i])) != skip_transfer,
            forall|j: int| 0 <= j < n && code_related(*#[trigger] all[j], *key) && Some(spec_key(*all[j])) != skip_transfer
                ==> list@.contains(all[j]),
    {
        let ghost l0 = list@;
        let is_related = transfer.is_related_to_resharding(key);
        let should_skip = skip_transfer == Some(transfer.key());
        if is_related && !should_skip {
            list.push(transfer);
            proof {
                assert forall|j: int| 0 <= j < n + 1 && code_related(*#[trigger] all[j], *key) && Some(spec_key(*all[j])) != skip_transfer
                    implies list@.contains(all[j]) by {
                    if j < n {
                        let i = choose|i: int| 0 <= i < l0.len() && l0[i] == all[j];
                        assert(list@[i] == l0[i]);
                    } else {
                        assert(list@[l0.len() as int] == all[j]);
                    }
                }
            }
        }
        proof { n = n + 1; }
    }
    let ghost unsorted = list@;
    proof { broadcast use vstd::laws_cmp::group_laws_cmp; }
    list.sort_by_key(|transfer: &&'a ShardTransfer| -> (k: (ShardId, Option<ShardId>, PeerId, PeerId))
        ensures k == (transfer.shard_id, transfer.to_shard_id, transfer.from, transfer.to)
        { transfer_sort_key(transfer.key()) });
    proof {
        broadcast use vstd::seq_lib::group_to_multiset_ensures;
        assert forall|t: &ShardTransfer| #![trigger list@.contains(t)] #![trigger unsorted.contains(t)]
            list@.contains(t) <==> unsorted.contains(t) by {
            assert(list@.to_multiset().count(t) == unsorted.to_multiset().count(t));
        }
        let lv = list@.map_values(|t: &ShardTransfer| *t);
        assert forall|i: int| 0 <= i < list@.len() implies transfers@.contains(*#[trigger] list@[i])
            && code_related(*list@[i], *key) && Some(spec_key(*list@[i])) != skip_transfer by {
            assert(list@.contains(list@[i]));
            let k = choose|k: int| 0 <= k < unsorted.len() && unsorted[k] == list@[i];
        }
        assert forall|t: ShardTransfer| #[trigger] transfers@.contains(t) && code_related(t, *key) && Some(spec_key(t)) != skip_transfer
            implies exists|i: int| 0 <= i < lv.len() && spec_key(#[trigger] lv[i]) == spec_key(t) by {
            let j = choose|j: int| 0 <= j < all.len() && *#[trigger] all[j] == t;
            assert(unsorted.contains(all[j]));
            assert(list@.contains(all[j]));
            let i = choose|i: int| 0 <= i < list@.len() && list@[i] == all[j];
            assert(lv[i] == t);
        }
        assert forall|i: int| 0 <= i < lv.len() implies transfers@.contains(#[trigger] lv[i]) && code_related(lv[i], *key)
            && Some(spec_key(lv[i])) != skip_transfer by {
            assert(lv[i] == *list@[i]);
        }
    }
    list
}

// [QD12-6, QD18] the iterator chains as loops, verified; the contract keeps the count: the ids are those of the
// ring's shards, each once
fn shard_ids_for_key(
    state: &State,
    shard_key: Option<&ShardKey>,
) -> (r: Vec<ShardId>)
    ensures r@.len() == code_ring(*state, match shard_key { Some(k) => Some(*k), None => None }).len(),
{
    proof { lemma_qdrant_keys(); }
    let mut shard_ids: Vec<ShardId> = match shard_key {
        Some(shard_key) => {
            let mut ids: Vec<ShardId> = Vec::new();
            match state.shards_key_mapping.shard_key_to_shard_ids.get(shard_key) {
                Some(listed) => {
                    let iter = listed.iter();
                    let ghost all = iter.remaining();
                    let ghost mut n = 0int;
                    for shard_id in it: iter
                        invariant it.seq() == all, n == it.index(), ids@.len() == n,
                    {
                        ids.push(*shard_id);
                        proof { n = n + 1; }
                    }
                },
                None => {},
            }
            ids
        },

        None => {
            let mut ids: Vec<ShardId> = Vec::new();
            let iter = state.shards.keys();
            let ghost all = iter.remaining();
            let ghost mut n = 0int;
            proof { lemma_set_items(all, state.shards@.dom()); }
            for shard_id in it: iter
                invariant
                    it.seq() == all, n == it.index(), set_items(all, state.shards@.dom()),
                    ids@.no_duplicates(),
                    forall|x: ShardId| #[trigger] ids@.contains(x) <==> (exists|j: int| 0 <= j < n && *#[trigger] all[j] == x
                        && code_belongs(*state, x, None)),
            {
                let ghost i0 = ids@;
                let shard_id = *shard_id;
                if shard_belongs_to_key(state, shard_id, None) {
                    ids.push(shard_id);
                    proof {
                        if i0.contains(shard_id) {
                            let j = choose|j: int| 0 <= j < n && *#[trigger] all[j] == shard_id;
                        }
                        assert(ids@ == i0.push(shard_id));
                        assert forall|x: ShardId| #[trigger] ids@.contains(x) <==> (exists|j: int| 0 <= j < n + 1 && *#[trigger] all[j] == x
                            && code_belongs(*state, x, None)) by {
                            if ids@.contains(x) {
                                if i0.contains(x) {
                                    let j = choose|j: int| 0 <= j < n && *#[trigger] all[j] == x && code_belongs(*state, x, None);
                                } else {
                                    assert(*all[n] == x);
                                }
                            }
                            if exists|j: int| 0 <= j < n + 1 && *#[trigger] all[j] == x && code_belongs(*state, x, None) {
                                let j = choose|j: int| 0 <= j < n + 1 && *#[trigger] all[j] == x && code_belongs(*state, x, None);
                                if j < n { assert(i0.contains(x)); let i = choose|i: int| 0 <= i < i0.len() && i0[i] == x; assert(ids@[i] == x); }
                                else { assert(ids@[i0.len() as int] == x); }
                            }
                        }
                    }
                }
                proof { n = n + 1; }
            }
            proof {
                let ring = state.shards@.dom().filter(|sh: ShardId| code_belongs(*state, sh, None));
                assert forall|x: ShardId| #![trigger ids@.to_set().contains(x)] #![trigger ring.contains(x)]
                    ids@.to_set().contains(x) <==> ring.contains(x) by {
                    if ring.contains(x) {
                        let j = choose|j: int| 0 <= j < all.len() && *#[trigger] all[j] == x;
                    }
                    if ids@.contains(x) {
                        let j = choose|j: int| 0 <= j < n && *#[trigger] all[j] == x && code_belongs(*state, x, None);
                    }
                }
                assert(ids@.to_set() =~= ring);
                ids@.unique_seq_to_set();
            }
            ids
        },
    };

    proof { broadcast use vstd::laws_cmp::group_laws_cmp; }
    shard_ids.sort_unstable();
    shard_ids
}

fn shard_belongs_to_key(
    state: &State,
    shard_id: ShardId,
    shard_key: Option<&ShardKey>,
) -> (r: bool)
    ensures r == code_belongs(*state, shard_id, match shard_key { Some(k) => Some(*k), None => None }), // [QD18]
{
    proof { lemma_qdrant_keys(); }
    match shard_key {
        Some(shard_key) => match state.shards_key_mapping.shard_key_to_shard_ids.get(shard_key) {
            Some(shard_ids) => shard_ids.contains(&shard_id),
            None => false,
        },

        None => {
            let iter = state.shards_key_mapping.shard_key_to_shard_ids.values();
            let ghost all = iter.remaining();
            let ghost mut n = 0int;
            let ghost km = state.shards_key_mapping.shard_key_to_shard_ids@;
            for shard_ids in it: iter
                invariant
                    it.seq() == all, n == it.index(), shard_key is None,
                    km == state.shards_key_mapping.shard_key_to_shard_ids@,
                    all.unref().to_set() == km.values(),
                    forall|j: int| 0 <= j < n ==> !(*#[trigger] all[j])@.contains(shard_id),
            {
                if shard_ids.contains(&shard_id) {
                    proof {
                        assert(all.unref()[n] == *all[n]);
                        assert(all.unref().contains(*all[n]));
                        assert(km.values().contains(*all[n]));
                        lemma_values(km, *all[n]);
                    }
                    return false;
                }
                proof { n = n + 1; }
            }
            proof {
                assert forall|k: ShardKey| #![trigger km[k]] km.contains_key(k) implies !km[k]@.contains(shard_id) by {
                    assert(km.values().contains(km[k]));
                    assert(all.unref().contains(km[k]));
                    let j = choose|j: int| 0 <= j < all.unref().len() && all.unref()[j] == km[k];
                    assert(*all[j] == km[k]);
                }
            }
            true
        },
    }
}

fn transfer_by_key(
    state: &State,
    key: ShardTransferKey,
) -> (r: Option<&ShardTransfer>)
    ensures // [QD3-3]
        r is Some ==> state.transfers@.contains(*r.unwrap()) && spec_key(*r.unwrap()) == key,
        r is None ==> forall|t: ShardTransfer| #[trigger] state.transfers@.contains(t) ==> spec_key(t) != key,
{
    transfer_set_find(&state.transfers, key) // [port, QT8] `.iter().find(|transfer| transfer.key() == key)`
}

fn transfer_sort_key(key: ShardTransferKey) -> (r: (ShardId, Option<ShardId>, PeerId, PeerId))
    ensures r == (key.shard_id, key.to_shard_id, key.from, key.to), // [QD18]
{
    (key.shard_id, key.to_shard_id, key.from, key.to)
}

#[verifier::deprecated_postcondition_mut_ref_style(false)]
fn apply_actions(state: &mut ClusterState, actions: &[Action])
    ensures
        keeps_collections(actions@) ==> final(state).collections@.dom() == old(state).collections@.dom(),
        // [QD3-3] the planned state follows the model's actions
        gate(*old(state)) && in_slice(actions@) ==> gate(*final(state))
            && view(*final(state)) == qa::apply_all(view(*old(state)), acts_view(actions@)),
        // [QD12-5d] the same with moves registered
        gate_w(*old(state)) && in_slice(actions@) ==> gate_w(*final(state))
            && view(*final(state)) == qa::apply_all(view(*old(state)), acts_view(actions@)),
        gate_w(*old(state)) && in_slice_w(actions@) ==> gate_w(*final(state))
            && view(*final(state)) == qa::apply_all(view(*old(state)), acts_view_w(actions@)),
{
    // [port, QT16] `for action in actions`: by index
    let mut i: usize = 0;
    while i < actions.len()
        invariant
            0 <= i <= actions.len(),
            keeps_collections(actions@) ==> state.collections@.dom() == old(state).collections@.dom(),
            gate(*old(state)) && in_slice(actions@) ==> gate(*state)
                && view(*state) == qa::apply_all(view(*old(state)), acts_view(actions@.take(i as int))),
            gate_w(*old(state)) && in_slice(actions@) ==> gate_w(*state)
                && view(*state) == qa::apply_all(view(*old(state)), acts_view(actions@.take(i as int))),
            gate_w(*old(state)) && in_slice_w(actions@) ==> gate_w(*state)
                && view(*state) == qa::apply_all(view(*old(state)), acts_view_w(actions@.take(i as int))),
        decreases actions.len() - i,
    {
        proof {
            if in_slice_w(actions@) {
                assert(act_view_w(actions@[i as int]) is Some);
                lemma_acts_take_w(view(*old(state)), actions@, i as int);
            }
            if in_slice(actions@) {
                assert(act_view(actions@[i as int]) is Some);
                assert(act_view_w(actions@[i as int]) == act_view(actions@[i as int]));
                lemma_acts_take(view(*old(state)), actions@, i as int);
            }
        }
        state.apply_action(&actions[i]);
        i += 1;
    }
    proof { assert(actions@.take(actions@.len() as int) =~= actions@); }
}

fn is_last_source_of_truth(
    replicas: &std::collections::HashMap<PeerId, ReplicaState>,
    peer_id: PeerId,
) -> (r: bool)
    ensures r == last_source_code(replicas@, peer_id), // [QD4-2]
{
    let active_peers: Vec<_> = active_replica_peers(replicas); // [port, QT8] `.iter().filter_map(..).collect()`

    if active_peers.is_empty() { // [port, QT10] a let chain, nested
        if let Some(state) = replicas.get(&peer_id) {
            if matches!(state, ReplicaState::Initializing | ReplicaState::Listener) {
                proof { // [QD4-2]
                    assert forall|q: PeerId| !#[trigger] code_active(replicas@, q) by {
                        if code_active(replicas@, q) { assert(active_peers@.contains(q)); }
                    }
                }
                return true;
            }
        }
    }
    proof { // [QD4-2]
        if active_peers@.len() == 0 {
            assert forall|q: PeerId| !#[trigger] code_active(replicas@, q) by {
                if code_active(replicas@, q) { assert(active_peers@.contains(q)); }
            }
        } else {
            assert(active_peers@.contains(active_peers@[0]));
            assert(code_active(replicas@, active_peers@[0]));
            if code_active(replicas@, peer_id) && (forall|q: PeerId| #[trigger] code_active(replicas@, q) ==> q == peer_id) {
                assert(active_peers@.contains(peer_id));
                if active_peers@.len() >= 2 {
                    assert(active_peers@.contains(active_peers@[1]));
                    assert(code_active(replicas@, active_peers@[1]));
                    assert(active_peers@[0] == active_peers@[1]);
                }
            }
            if active_peers@.len() == 1 && active_peers@.contains(peer_id) {
                assert forall|q: PeerId| #[trigger] code_active(replicas@, q) implies q == peer_id by {
                    assert(active_peers@.contains(q));
                }
            }
        }
    }

    active_peers.len() == 1 && active_peers.contains(&peer_id)
}

#[verifier::external_body] // [port, QT17] builds its message with `format!`; the variant is the contract
fn missing_transfer(key: ShardTransferKey) -> (r: StorageError)
    ensures r is BadRequest,
{
    StorageError::bad_request(format!(
        "There is no transfer for shard {} from {} to {}",
        key.shard_id, key.from, key.to,
    ))
}

fn initial_replica_state_for_transfer(
    state: &State,
    method: ShardTransferMethod,
) -> (r: StorageResult<ReplicaState>)
    ensures // [QD3-3] an ordinary method's running state
        method is StreamRecords ==> r is Ok && r.unwrap() == ReplicaState::Partial,
        method is Snapshot || method is WalDelta ==> r is Ok && r.unwrap() == ReplicaState::Recovery,
        // [QD12-5] a move takes the state of the resharding in progress
        method is ReshardingStreamRecords ==> (r is Ok <==> state.resharding is Some),
        method is ReshardingStreamRecords && r is Ok ==> r.unwrap() == match state.resharding.unwrap().direction {
            ReshardingDirection::Up => ReplicaState::Resharding,
            ReshardingDirection::Down => ReplicaState::ReshardingScaleDown,
        },
{
    match method {
        ShardTransferMethod::StreamRecords => Ok(ReplicaState::Partial),
        ShardTransferMethod::Snapshot | ShardTransferMethod::WalDelta => Ok(ReplicaState::Recovery),
        ShardTransferMethod::ReshardingStreamRecords => {
            // [port, QT16] `.as_ref().map(|resharding| resharding.direction).ok_or_else(|| ..)?`: a match
            let direction = match &state.resharding {
                Some(resharding) => resharding.direction,
                None => {
                    return Err(StorageError::bad_input(
                        "can't start resharding transfer, because resharding is not in progress",
                    ));
                }
            };

            match direction {
                ReshardingDirection::Up => Ok(ReplicaState::Resharding),
                ReshardingDirection::Down => Ok(ReplicaState::ReshardingScaleDown),
            }
        }
    }
}

fn validate_transfer(
    transfer: &ShardTransfer,
    peer_addresses: &PeerAddressById,
    state: &State,
) -> (r: StorageResult<()>)
    ensures // [QD3-3] what an accepted start knows
        r is Ok ==> {
            &&& state.shards@.contains_key(transfer.shard_id)
            &&& peer_addresses@.contains_key(transfer.from)
            &&& peer_addresses@.contains_key(transfer.to)
            &&& state.shards@[transfer.shard_id].replicas@.contains_key(transfer.from)
            &&& state.shards@[transfer.shard_id].replicas@[transfer.from] is Active
                || state.shards@[transfer.shard_id].replicas@[transfer.from] is ReshardingScaleDown
            &&& forall|e: ShardTransfer| #[trigger] state.transfers@.contains(e) ==> !conflicts(e, *transfer)
        },
        // [QD4-2] for an ordinary transfer, exactly when
        ordinary(*transfer) ==> (r is Ok <==> validate_ok(*transfer, peer_addresses@, *state)),
        // [QD12-5] a move's destination shard exists
        r is Ok && rmove(*transfer) ==> state.shards@.contains_key(transfer.to_shard_id.unwrap()),
        // [QD13-1] for a move, exactly when (a shard is listed under one key at most)
        rmove(*transfer) && keys_unique(*state) ==> (r is Ok <==> validate_mv_ok(*transfer, peer_addresses@, *state)),
{
    // [port, QT16] `.get(..).map(|shard| &shard.replicas)`: matched
    let source_replicas = match state.shards.get(&transfer.shard_id) {
        Some(shard) => Some(&shard.replicas),
        None => None,
    };

    let Some(source_replicas) = source_replicas else {
        return Err(err_shard_missing_bad_request(transfer.shard_id)); // [port, QT17]
    };

    if !peer_addresses.contains_key(&transfer.from) {
        return Err(err_peer_missing(transfer.from)); // [port, QT17]
    }
    if !peer_addresses.contains_key(&transfer.to) {
        return Err(err_peer_missing(transfer.to)); // [port, QT17]
    }

    let is_active_or_resharding_scale_down = matches!(
        source_replicas.get(&transfer.from),
        Some(ReplicaState::Active | ReplicaState::ReshardingScaleDown),
    );

    if !is_active_or_resharding_scale_down {
        return Err(err_not_active_on_peer(transfer.shard_id, transfer.from)); // [port, QT17]
    }

    // [port, QT16] `.to_shard_id.and_then(|shard_id| state.shards.get(&shard_id)).map(|shard| &shard.replicas)`
    let destination_replicas = match transfer.to_shard_id {
        Some(shard_id) => match state.shards.get(&shard_id) {
            Some(shard) => Some(&shard.replicas),
            None => None,
        },
        None => None,
    };

    if transfer_by_key(state, transfer.key()).is_some() {
        let destination_replicas = destination_replicas.unwrap_or(source_replicas);

        if let Some(replica_state) = destination_replicas.get(&transfer.to) { // [port, QT10] a let chain, nested
            if replica_state.is_partial_or_recovery() {
                return Err(err_already_involved(transfer.shard_id, transfer.from, transfer.to)); // [port, QT17]
            }
        }
    }

    let conflicting_transfer = conflicting_transfer(&state.transfers, transfer); // [port, QT8] `.iter().filter(..).find(..)`

    if let Some(existing) = conflicting_transfer {
        return Err(err_already_involved(transfer.shard_id, existing.from, existing.to)); // [port, QT17]
    }

    let is_resharding = transfer.method == Some(ShardTransferMethod::ReshardingStreamRecords);

    let (transfer_kind, transfer_name) = if is_resharding {
        ("resharding", "Resharding")
    } else if transfer.filter.is_some() {
        ("filtered points", "Filtered")
    } else {
        if let Some(to_shard_id) = transfer.to_shard_id {
            return Err(err_target_shard_not_allowed(to_shard_id)); // [port, QT17]
        }

        return Ok(());
    };

    let Some(to_shard_id) = transfer.to_shard_id else {
        return Err(err_target_shard_unset(transfer_kind)); // [port, QT17]
    };

    let Some(destination_replicas) = destination_replicas else {
        return Err(err_destination_missing(to_shard_id)); // [port, QT17]
    };

    if transfer.shard_id == to_shard_id {
        return Err(err_same_shard(transfer_kind, to_shard_id)); // [port, QT17]
    }

    if destination_replicas.get(&transfer.to) == Some(&ReplicaState::Dead) {
        return Err(err_destination_dead(transfer_name, transfer.to, to_shard_id)); // [port, QT17]
    }

    if !is_resharding {
        return Ok(());
    }

    let source_key = shard_key_of(&state.shards_key_mapping, transfer.shard_id); // [port, QT8] `.iter().find(..).map(..)`

    let target_key = shard_key_of(&state.shards_key_mapping, to_shard_id); // [port, QT8]

    let differ = opt_key_ne(source_key, target_key); // [port, QT22] `source_key != target_key`, bound to a name
    proof { // [QD13-1] the two keys are the same exactly when the shards are listed alike
        if keys_unique(*state) {
            let km = state.shards_key_mapping.shard_key_to_shard_ids@;
            if !differ {
                assert forall|k: ShardKey| #![trigger km[k]] km.contains_key(k)
                    implies (km[k]@.contains(transfer.shard_id) <==> km[k]@.contains(to_shard_id)) by {
                    if source_key is Some {
                        let x = *source_key.unwrap();
                        if km[k]@.contains(transfer.shard_id) { assert(km[x]@.contains(transfer.shard_id)); assert(k == x); }
                        if km[k]@.contains(to_shard_id) { assert(km[x]@.contains(to_shard_id)); assert(k == x); }
                    }
                }
                assert(same_key(*state, transfer.shard_id, to_shard_id));
            } else {
                if source_key is Some {
                    let x = *source_key.unwrap();
                    assert(km.contains_key(x) && km[x]@.contains(transfer.shard_id));
                    if km[x]@.contains(to_shard_id) {
                        let y = *target_key.unwrap();
                        assert(km[y]@.contains(to_shard_id));
                        assert(x == y);
                    }
                    assert(!km[x]@.contains(to_shard_id));
                } else {
                    let y = *target_key.unwrap();
                    assert(km.contains_key(y) && km[y]@.contains(to_shard_id) && !km[y]@.contains(transfer.shard_id));
                }
                assert(!same_key(*state, transfer.shard_id, to_shard_id));
            }
        }
    }
    if differ {
        return Err(err_shard_key_mismatch(source_key, target_key)); // [port, QT17]
    }

    Ok(())
}

} // verus!
