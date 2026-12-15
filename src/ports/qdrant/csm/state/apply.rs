//! [QD1-4] lib/storage/src/content_manager/consensus_state_machine/state/apply.rs at the pin. Port changes are marked
//! `[port, QTn]` (port-audit.md §4).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::ports::qdrant::deps::*;
use crate::ports::qdrant::csm::action::Action;
use crate::ports::qdrant::csm::state::ClusterState;
use crate::ports::qdrant::support_specs::*;
use crate::ports::qdrant::couple::*;
use crate::protocol::Qdrant::actions as qa;
use crate::protocol::Qdrant::model as qm;
use crate::protocol::Qdrant::types as qt;

verus! {


broadcast use crate::ports::hash_wf::group_tables_wf; // [trusted, Verus 0.2026.12] see ports/hash_wf.rs
impl ClusterState {
    /// Apply one action. Cannot fail.
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub fn apply_action(&mut self, action: &Action)
        ensures
            // [QD2-c] the frame plans rely on: only creating and dropping a collection change which collections exist
            final(self).collections@.dom() == match *action {
                Action::CreateCollection { collection, .. } => old(self).collections@.dom().insert(collection),
                Action::DropCollection { collection } => old(self).collections@.dom().remove(collection),
                _ => old(self).collections@.dom(),
            },
            // [QD3-2] the refinement of the model's storage actions, for every action in the scope ([QD12-2] the five
            // actions resharding adds among them)
            gate(*old(self)) && act_view(*action) is Some ==>
                view(*final(self)) == qa::apply(view(*old(self)), act_view(*action).unwrap()),
            // [QD3-2] and stays inside the slice
            gate(*old(self)) && act_view(*action) is Some ==> gate(*final(self)),
            // [QD12-5] the same with moves registered, and for registering and unregistering a move
            gate_w(*old(self)) && act_view_w(*action) is Some ==>
                view(*final(self)) == qa::apply(view(*old(self)), act_view_w(*action).unwrap()),
            gate_w(*old(self)) && act_view_w(*action) is Some ==> gate_w(*final(self)),
            // [QD19] and for the peers' two actions
            gate_w(*old(self)) && act_view_p(*action) is Some ==> gate_w(*final(self))
                && view(*final(self)) == qa::apply(view(*old(self)), act_view_p(*action).unwrap()),
            // [QD4-2] the frame replays rely on: only the alias action changes the aliases, only peer actions the peers
            !(*action is UpdateAliases) ==> final(self).aliases == old(self).aliases,
            !(*action is AddPeer || *action is RemovePeer || *action is SetPeerMetadata) ==>
                final(self).peer_address_by_id == old(self).peer_address_by_id
                && final(self).peer_metadata_by_id == old(self).peer_metadata_by_id,
            // [QD5a] and what the two change: the cache and storage, given the same action, agree after it
            final(self).aliases.0@ == alias_step(old(self).aliases.0@, *action),
            *action is SetPeerMetadata ==> final(self).peer_address_by_id == old(self).peer_address_by_id
                && final(self).peer_metadata_by_id@ == metadata_step(old(self).peer_metadata_by_id@, *action),
    {
        broadcast use crate::ports::qdrant::support_specs::group_string_keys,
            crate::ports::qdrant::support_specs::axiom_qdrant_keys, vstd::std_specs::hash::group_hash_axioms,
            crate::ports::raftrs::shims::group_get_mut, crate::ports::hash_wf::group_hash_wf;
        match action {
            Action::AddPeer { peer_id, uri } => {
                self.peer_address_by_id.insert(*peer_id, uri.clone());
                proof { assert(view(*self).peers =~= view(*old(self)).peers.insert(*peer_id)); } // [QD19]
            }

            Action::RemovePeer { peer_id } => {
                self.peer_address_by_id.remove(peer_id);
                self.peer_metadata_by_id.remove(peer_id);
                proof { assert(view(*self).peers =~= view(*old(self)).peers.remove(*peer_id)); } // [QD19]
            }

            Action::CreateCollection { collection, state } => {
                self.collections
                    .insert(collection.clone(), (**state).clone());
                proof { lemma_collections_view_insert(old(self).collections@, *collection, **state); } // [QD3-2]
            }

            // Missing collection is legal here: the applier also deletes the directory
            // a collection that failed to load leaves behind
            Action::DropCollection { collection } => {
                self.collections.remove(collection);
                proof { lemma_collections_view_remove(old(self).collections@, *collection); } // [QD3-2]
            }

            Action::UpdateCollectionConfig { collection, diff } => {
                let Some(state) = self.collection_mut(collection) else {
                    return;
                };

                // Planning validates using the same function, so it should never fail here
                if let Err(err) = diff.apply(&mut state.config) {
                    debug_unreachable("rejected config diff reached the state"); // [port, QT7] `debug_assert!(false, ..)`
                    log_error("Failed to update config"); // [port, QT7] `log::error!`
                }
                proof { lemma_collections_view_same(old(self).collections@, str_key(collection@), *state); } // [QD3-2] the view keeps no configuration
            }

            Action::AddNamedVector {
                collection,
                vector_name,
                config,
            } => {
                let Some(state) = self.collection_mut(collection) else {
                    return;
                };

                // Planning validates using the same function, so it should never fail here
                let res = add_vector_to_config( // [port, QT6] `vector_name_schema::add_vector_to_config`, trusted
                    &mut state.config.params,
                    vector_name,
                    config,
                );
                if let Err(err) = res {
                    debug_unreachable("rejected named vector reached the state"); // [port, QT7]
                    log_error("Failed to add named vector"); // [port, QT7]
                }
                proof { lemma_collections_view_same(old(self).collections@, str_key(collection@), *state); } // [QD3-2] the view keeps no configuration
            }

            Action::DropNamedVector {
                collection,
                vector_name,
            } => {
                let Some(state) = self.collection_mut(collection) else {
                    return;
                };

                remove_vector_from_config( // [port, QT6] `vector_name_schema::remove_vector_from_config`, trusted
                    &mut state.config.params,
                    vector_name,
                );
                proof { lemma_collections_view_same(old(self).collections@, str_key(collection@), *state); } // [QD3-2] the view keeps no configuration
            }

            Action::SetPayloadIndex {
                collection,
                field_name,
                field_schema,
            } => {
                let Some(state) = self.collection_mut(collection) else {
                    return;
                };

                state
                    .payload_index_schema
                    .schema
                    .insert(field_name.clone(), field_schema.clone());
                proof { lemma_collections_view_same(old(self).collections@, str_key(collection@), *state); } // [QD3-2] the view keeps no configuration
            }

            Action::DropPayloadIndex {
                collection,
                field_name,
            } => {
                let Some(state) = self.collection_mut(collection) else {
                    return;
                };

                state.payload_index_schema.schema.remove(field_name);
                proof { lemma_collections_view_same(old(self).collections@, str_key(collection@), *state); } // [QD3-2] the view keeps no configuration
            }

            Action::CreateAndRegisterShards {
                collection,
                shard_key,
                shards,
            } => {
                proof { lemma_collections_view(old(self).collections@, str_key(collection@)); } // [QD12-2]
                let Some(state) = self.collection_mut(collection) else {
                    return;
                };
                let ghost st0 = *state;

                // [port, QT8] `for &(shard_id, ref peers, init_state) in shards`: by index
                let mut i: usize = 0;
                while i < shards.len()
                    invariant
                        0 <= i <= shards.len(),
                        // [QD12-2] one shard: put with its replicas, nothing else touched
                        i == 0 ==> *state == st0,
                        state.transfers == st0.transfers, state.resharding == st0.resharding,
                        state.shards_key_mapping == st0.shards_key_mapping,
                        state.config == st0.config,
                        // [QD19] any number of shards: put one after the other
                        shards_view(state.shards@) == ins_all(shards_view(st0.shards@), shards_seq_view(shards@).take(i as int)),
                        shards@.len() == 1 && i == 1 ==> state.shards@.contains_key(shards@[0].0)
                            && state.shards@ == st0.shards@.insert(shards@[0].0, state.shards@[shards@[0].0])
                            && replicas_view(state.shards@[shards@[0].0].replicas@) == uniform(shards@[0].1@, shards@[0].2),
                    decreases shards.len() - i,
                {
                    let shard_id = shards[i].0;
                    let peers = &shards[i].1;
                    let init_state = shards[i].2;
                    // [port, QT8] `peers.iter().map(|&peer_id| (peer_id, init_state)).collect()`: a loop
                    let replicas = replicas_with_state(peers, init_state);
                    proof { assert(replicas_view(replicas@) =~= uniform(peers@, init_state)); } // [QD12-2]
                    let ghost sh_before = state.shards@;
                    state.shards.insert(shard_id, ShardInfo { replicas });
                    proof { // [QD19]
                        let sv = shards_seq_view(shards@);
                        lemma_shards_view_insert(sh_before, shard_id, state.shards@[shard_id]);
                        assert(state.shards@ == sh_before.insert(shard_id, state.shards@[shard_id]));
                        assert(sv.take(i as int + 1).drop_last() =~= sv.take(i as int));
                        assert(sv.take(i as int + 1).last() == (shard_id, uniform(peers@, init_state)));
                    }
                    i += 1;
                }

                if let Some(shard_key) = shard_key {
                    // [port, QT8] `.entry(shard_key.clone()).or_default().extend(shards.iter().map(..))`: a loop
                    extend_key_mapping(&mut state.shards_key_mapping, shard_key, shards);
                }
                proof { // [QD12-2] the view: one shard put, and listed under its key
                    if gate_w(*old(self)) && shards@.len() == 1 {
                        let k = str_key(collection@);
                        let id = shards@[0].0;
                        let km0 = st0.shards_key_mapping.shard_key_to_shard_ids@;
                        let km = state.shards_key_mapping.shard_key_to_shard_ids@;
                        lemma_shards_view_insert(st0.shards@, id, state.shards@[id]);
                        match *shard_key {
                            Some(sk) => {
                                lemma_keys_view_insert(km0, km, sk);
                                lemma_keys_view(km0, sk);
                                let idseq = shards@.map_values(|x: (ShardId, Vec<PeerId>, ReplicaState)| x.0);
                                assert(idseq.to_set() =~= Set::<ShardId>::empty().insert(id)) by {
                                    assert(idseq.len() == 1 && idseq[0] == id);
                                    assert(idseq.to_set().contains(id)) by { assert(idseq.contains(idseq[0])); }
                                    assert forall|x: ShardId| idseq.to_set().contains(x) implies x == id by {
                                        let j = choose|j: int| 0 <= j < idseq.len() && idseq[j] == x;
                                    }
                                }
                                assert(km[sk]@ =~= listed_under(km0, sk).insert(id));
                            },
                            None => {},
                        }
                        assert(coll_view(*state) == qm::put_shard(coll_view(st0), id, uniform(shards@[0].1@, shards@[0].2),
                            opt_key_view(*shard_key)));
                        lemma_collections_view_insert(old(self).collections@, k, *state);
                    }                    if gate_w(*old(self)) && shards@.len() != 1 { // [QD19] the shards put, the key's list grown by their ids
                        let k = str_key(collection@);
                        let sv = shards_seq_view(shards@);
                        let km0 = st0.shards_key_mapping.shard_key_to_shard_ids@;
                        let km = state.shards_key_mapping.shard_key_to_shard_ids@;
                        let key = opt_key_view(*shard_key);
                        assert(sv.take(shards@.len() as int) =~= sv);
                        lemma_put_shards(coll_view(st0), sv, key);
                        let idseq = shards@.map_values(|x: (ShardId, Vec<PeerId>, ReplicaState)| x.0);
                        assert(sv.map_values(|x: (ShardId, qt::Replicas)| x.0) =~= idseq);
                        match *shard_key {
                            Some(sk) => {
                                lemma_keys_view_insert(km0, km, sk);
                                lemma_keys_view(km0, sk);
                                assert(key_listed(coll_view(st0), skey_id(sk)) == listed_under(km0, sk));
                            },
                            None => {},
                        }
                        assert(coll_view(*state) == qa::put_shards(coll_view(st0), sv, key));
                        lemma_collections_view_insert(old(self).collections@, k, *state);
                    }
                }
            }

            // Stops node-local tasks and does not change consensus state
            Action::InvalidateCleanLocalShards { .. } => {}

            Action::RemoveShardKey {
                collection,
                shard_key,
            } => {
                proof { lemma_collections_view(old(self).collections@, str_key(collection@)); } // [QD19]
                let Some(state) = self.collection_mut(collection) else {
                    return;
                };
                let ghost st0 = *state;
                proof { lemma_keys_view(st0.shards_key_mapping.shard_key_to_shard_ids@, *shard_key); } // [QD19]

                let Some(shard_ids) = state.shards_key_mapping.shard_key_to_shard_ids.remove(shard_key) else { // [port, QT3]
                    proof { // [QD19] an unknown key: nothing to remove
                        assert(state.shards_key_mapping.shard_key_to_shard_ids@ =~= st0.shards_key_mapping.shard_key_to_shard_ids@);
                        lemma_collections_view_same(old(self).collections@, str_key(collection@), *state);
                        lemma_on_coll_same(view(*old(self)), collection@);
                    }
                    return;
                };

                // The mapping is removed before the shard directories are deleted. If the node
                // crashes between those steps, Qdrant ignores the leftover directories during
                // startup because their shards are no longer in the mapping.
                //
                // Remove the shards from modeled state here to match the state after restart.
                // Replaying the operation then has nothing left to do.
                remove_shards(&mut state.shards, &shard_ids); // [port, QT8] `for shard_id in shard_ids { .. }`
                proof { // [QD19] the view: the key and its shards gone
                    let km0 = st0.shards_key_mapping.shard_key_to_shard_ids@;
                    lemma_keys_view_remove(km0, *shard_key);
                    assert(shards_view(state.shards@) =~= shards_view(st0.shards@).remove_keys(shard_ids@));
                    assert(coll_view(*state) == qm::remove_key(coll_view(st0), skey_id(*shard_key)));
                    lemma_collections_view_insert(old(self).collections@, str_key(collection@), *state);
                }
            }

            Action::DropShard {
                collection,
                shard_id,
            } => {
                proof { lemma_collections_view(old(self).collections@, str_key(collection@)); } // [QD12-2]
                let Some(state) = self.collection_mut(collection) else {
                    return;
                };
                let ghost st0 = *state;

                state.shards.remove(shard_id);
                proof { // [QD12-2] the view: one shard dropped
                    lemma_shards_view_remove(st0.shards@, *shard_id);
                    assert(coll_view(*state) == qt::Coll { shards: coll_view(st0).shards.remove(*shard_id), ..coll_view(st0) });
                    lemma_collections_view_insert(old(self).collections@, str_key(collection@), *state);
                }
            }

            Action::SetShardNumber {
                collection,
                shard_number,
            } => {
                let Some(state) = self.collection_mut(collection) else {
                    return;
                };

                state.config.params.shard_number = *shard_number;
                proof { lemma_collections_view_same(old(self).collections@, str_key(collection@), *state); } // [QD3-2] the view keeps no configuration
            }

            Action::RemoveShardFromKeyMapping {
                collection,
                shard_id,
                shard_key,
            } => {
                proof { lemma_collections_view(old(self).collections@, str_key(collection@)); } // [QD12-2]
                let Some(state) = self.collection_mut(collection) else {
                    return;
                };
                let ghost st0 = *state;
                proof { lemma_keys_view(st0.shards_key_mapping.shard_key_to_shard_ids@, *shard_key); } // [QD12-2]

                let Some(shard_ids) = state.shards_key_mapping.shard_key_to_shard_ids.get_mut(shard_key) else { // [port, QT3]
                    proof { // [QD12-2] an unknown key: nothing to take off
                        lemma_collections_view_same(old(self).collections@, str_key(collection@), *state);
                        lemma_on_coll_same(view(*old(self)), collection@);
                    }
                    return;
                };

                shard_ids.remove(shard_id);
                proof { // [QD12-2] the view: the shard off the key's list
                    let km0 = st0.shards_key_mapping.shard_key_to_shard_ids@;
                    let km = state.shards_key_mapping.shard_key_to_shard_ids@;
                    lemma_keys_view_insert(km0, km, *shard_key);
                    assert(coll_view(*state) == qm::unlist(coll_view(st0), *shard_id, skey_id(*shard_key)));
                    lemma_collections_view_insert(old(self).collections@, str_key(collection@), *state);
                }
            }

            Action::SetReplicaState {
                collection,
                shard_id,
                peer_id,
                state: replica_state,
            } => {
                let Some(state) = self.collection_mut(collection) else {
                    return;
                };

                let Some(shard) = state.shards.get_mut(shard_id) else {
                    proof { lemma_collections_view_same(old(self).collections@, str_key(collection@), *state); } // [QD3-2]
                    return;
                };

                shard.replicas.insert(*peer_id, *replica_state);
                proof { // [QD3-2] the view: one replica set, in one shard, in one collection
                    let k = str_key(collection@);
                    let st0 = old(self).collections@[k];
                    lemma_replicas_view_insert(st0.shards@[*shard_id].replicas@, *peer_id, *replica_state);
                    lemma_shards_view_insert(st0.shards@, *shard_id, state.shards@[*shard_id]);
                    lemma_collections_view_insert(old(self).collections@, k, *state);
                    lemma_collections_view(old(self).collections@, k);
                }
            }

            Action::RemoveReplica {
                collection,
                shard_id,
                peer_id,
            } => {
                let Some(state) = self.collection_mut(collection) else {
                    return;
                };

                let Some(shard) = state.shards.get_mut(shard_id) else {
                    proof { lemma_collections_view_same(old(self).collections@, str_key(collection@), *state); } // [QD3-2]
                    return;
                };

                shard.replicas.remove(peer_id);
                proof { // [QD3-2] the view: one replica removed, in one shard, in one collection
                    let k = str_key(collection@);
                    let st0 = old(self).collections@[k];
                    lemma_replicas_view_remove(st0.shards@[*shard_id].replicas@, *peer_id);
                    lemma_shards_view_insert(st0.shards@, *shard_id, state.shards@[*shard_id]);
                    lemma_collections_view_insert(old(self).collections@, k, *state);
                    lemma_collections_view(old(self).collections@, k);
                }
            }

            // Builds or resets a node-local shard without changing consensus state
            Action::InitLocalShard { .. } => {}

            Action::RegisterTransfer {
                collection,
                transfer,
            } => {
                let Some(state) = self.collection_mut(collection) else {
                    return;
                };

                state.transfers.insert(transfer.clone());
                proof { // [QD3-2] the view: one transfer registered, in one collection
                    let k = str_key(collection@);
                    if ordinary(*transfer) {
                        lemma_transfers_view_insert(old(self).collections@[k].transfers@, *transfer);
                    }
                    if rmove(*transfer) { // [QD12-5]
                        let st0 = old(self).collections@[k];
                        lemma_moves_view_insert(st0.transfers@, *transfer);
                        assert(coll_view(*state) == qt::Coll {
                            moves: coll_view(st0).moves.insert(move_view(*transfer)),
                            ..coll_view(st0)
                        });
                    }
                    lemma_collections_view_insert(old(self).collections@, k, *state);
                    lemma_collections_view(old(self).collections@, k);
                }
            }

            Action::SetTransferMethod {
                collection,
                key,
                method,
            } => {
                let Some(state) = self.collection_mut(collection) else {
                    return;
                };

                // [port, QT8] `.iter().find(|transfer| key.check(transfer)).cloned()`: a loop
                let transfer = find_transfer(&state.transfers, *key);

                let Some(mut transfer) = transfer else {
                    return;
                };

                state.transfers.remove(&transfer);

                // Transfer restart should only be used for *ordinary* transfers.
                // Ordinary transfers must never specify `to_shard_id` and `filter`.
                transfer.method = Some(*method);
                transfer.to_shard_id = None;
                transfer.filter = None;

                state.transfers.insert(transfer);
            }

            // These actions only affect data or node-local runtime state
            Action::DeleteMigratedPoints { .. }
            | Action::RevertHashRing { .. }
            | Action::StopTransferDriver { .. }
            | Action::RevertProxyShard { .. }
            | Action::UnproxifyShard { .. }
            | Action::SpawnTransferDriver { .. } => {}

            Action::SetReshardingState {
                collection,
                state: resharding,
            } => {
                proof { lemma_collections_view(old(self).collections@, str_key(collection@)); } // [QD12-2]
                let Some(state) = self.collection_mut(collection) else {
                    return;
                };
                let ghost st0 = *state;

                state.resharding = clone_resharding(resharding); // [port, QT18] `resharding.clone()`
                proof { // [QD12-2] the view: the resharding's record set
                    assert(coll_view(*state) == qt::Coll { resharding: opt_reshard_view(*resharding), ..coll_view(st0) });
                    lemma_collections_view_insert(old(self).collections@, str_key(collection@), *state);
                }
            }

            Action::SetReshardingStage { collection, stage } => {
                proof { lemma_collections_view(old(self).collections@, str_key(collection@)); } // [QD12-2]
                let Some(state) = self.collection_mut(collection) else {
                    return;
                };
                let ghost st0 = *state;

                let Some(resharding) = &mut state.resharding else {
                    proof { // [QD12-2] no resharding in progress: no stage to set
                        lemma_collections_view_same(old(self).collections@, str_key(collection@), *state);
                    }
                    return;
                };

                resharding.stage = *stage;
                proof { // [QD12-2] the view: the resharding's stage set
                    assert(coll_view(*state) == qt::Coll {
                        resharding: Some(qt::Reshard { stage: stage_view(*stage), ..coll_view(st0).resharding.unwrap() }),
                        ..coll_view(st0)
                    });
                    lemma_collections_view_insert(old(self).collections@, str_key(collection@), *state);
                }
            }

            Action::UnregisterTransfer {
                collection,
                key,
                outcome: _,
            } => {
                let Some(state) = self.collection_mut(collection) else {
                    return;
                };

                retain_other_transfers(&mut state.transfers, *key); // [port, QT8] `.retain(|transfer| !key.check(transfer))`
                proof { // [QD3-2] the view: the transfers named `key` unregistered, in one collection
                    let k = str_key(collection@);
                    if key.to_shard_id is None {
                        lemma_transfers_view_filter(old(self).collections@[k].transfers@, *key);
                    } else if old(self).collections@.contains_key(k) { // [QD12-5]
                        let st0 = old(self).collections@[k];
                        lemma_moves_view_filter(st0.transfers@, *key);
                        assert(coll_view(*state) == qt::Coll {
                            moves: coll_view(st0).moves.remove(mkey_view(*key)),
                            ..coll_view(st0)
                        });
                    }
                    lemma_collections_view_insert(old(self).collections@, k, *state);
                    lemma_collections_view(old(self).collections@, k);
                }
            }

            Action::UpdateAliases { set, remove } => {
                // [port, QT8] `for alias in remove { .. }` and `for (alias, collection) in set { .. }`: loops
                update_aliases(&mut self.aliases, remove, set);
            }

            Action::SetPeerMetadata { peer_id, metadata } => {
                self.peer_metadata_by_id.insert(*peer_id, metadata.clone());
            }

            Action::SetClusterMetadataKey { key, value } => {
                if json_is_null(value) { // [port, QT6] `value.is_null()`
                    self.cluster_metadata.remove(key);
                } else {
                    self.cluster_metadata.insert(key.clone(), value.clone());
                }
            }

            Action::SetQuotaConfig { config } => {
                self.quota_config = *config;
            }
        }
    }

    /// State of the collection an action changes.
    ///
    /// An action that changes a collection is never planned against a state without it,
    /// so debug builds assert.
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    fn collection_mut(&mut self, collection: &str) -> (r: Option<&mut State>)
        ensures
            match r {
                Some(st) => old(self).collections@.contains_key(str_key(collection@))
                    && *st == old(self).collections@[str_key(collection@)]
                    && final(self).collections@ == old(self).collections@.insert(str_key(collection@), *final(st)),
                None => !old(self).collections@.contains_key(str_key(collection@))
                    && final(self).collections@ == old(self).collections@,
            },
            final(self).aliases == old(self).aliases,
            final(self).peer_address_by_id == old(self).peer_address_by_id,
            final(self).peer_metadata_by_id == old(self).peer_metadata_by_id,
            final(self).cluster_metadata == old(self).cluster_metadata,
            final(self).quota_config == old(self).quota_config,
    {
        broadcast use crate::ports::qdrant::support_specs::group_string_keys,
            crate::ports::qdrant::support_specs::axiom_qdrant_keys, vstd::std_specs::hash::group_hash_axioms;
        let state = self.collections.get_mut(collection);

        debug_check(state.is_some(), "action targets a collection which is not in the state"); // [port, QT7] `debug_assert!`

        state
    }
}

} // verus!
