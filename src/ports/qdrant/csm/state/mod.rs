//! [QD1-4] lib/storage/src/content_manager/consensus_state_machine/state/mod.rs at the pin. Not in the first cut:
//! `resolve_collection` (it builds an error message with `format!`) and `all_peers_at_version` (semver order), both
//! with `plan` in QD2.
#![allow(unused_imports)]
use std::collections::HashMap;
use vstd::prelude::*;

use crate::ports::qdrant::deps::*;
use crate::ports::qdrant::csm::action::Action;
use crate::ports::qdrant::support_specs::{str_key, err_collection_missing};

pub mod apply;
pub mod plan;

verus! {


broadcast use crate::ports::hash_wf::group_tables_wf; // [trusted, Verus 0.2026.12] see ports/hash_wf.rs
/// Cluster state modeled by consensus state machine. Mirrors [`SnapshotData`].
///
/// [`SnapshotData`]: crate::content_manager::consensus_manager::SnapshotData
#[derive(Debug, Default, PartialEq)] // [port, QT18] `Clone` below
pub struct ClusterState {
    pub collections: HashMap<CollectionId, State>,
    pub aliases: AliasMapping,
    pub peer_address_by_id: PeerAddressById,
    pub peer_metadata_by_id: PeerMetadataById,
    pub cluster_metadata: HashMap<String, JsonValue>,
    pub quota_config: QuotaConfig,
}

// [port, QT18] the derived `Clone`, written out: the same field-wise clone, trusted to return an equal value
impl Clone for ClusterState {
    #[verifier::external_body]
    fn clone(&self) -> (r: Self)
        ensures r == *self,
    {
        ClusterState {
            collections: self.collections.clone(),
            aliases: self.aliases.clone(),
            peer_address_by_id: self.peer_address_by_id.clone(),
            peer_metadata_by_id: self.peer_metadata_by_id.clone(),
            cluster_metadata: self.cluster_metadata.clone(),
            quota_config: self.quota_config.clone(),
        }
    }
}

/// [QD3-3] `all_peers_at_version`, left opaque (semver order over the peers' reported versions).
pub uninterp spec fn spec_all_peers_at_version(
    peers: Map<PeerId, Uri>,
    metadata: Map<PeerId, PeerMetadata>,
    version: Version,
) -> bool;

impl ClusterState {
    pub fn collection(&self, collection: &str) -> (r: Option<&State>)
        ensures
            r is Some <==> self.collections@.contains_key(str_key(collection@)),
            r is Some ==> *r.unwrap() == self.collections@[str_key(collection@)],
    {
        broadcast use crate::ports::qdrant::support_specs::group_string_keys, crate::ports::qdrant::support_specs::axiom_qdrant_keys, vstd::std_specs::hash::group_hash_axioms;
        self.collections.get(collection)
    }

    pub fn has_collection(&self, collection: &str) -> (r: bool)
        ensures r == self.collections@.contains_key(str_key(collection@)),
    {
        broadcast use crate::ports::qdrant::support_specs::group_string_keys, crate::ports::qdrant::support_specs::axiom_qdrant_keys, vstd::std_specs::hash::group_hash_axioms;
        self.collections.contains_key(collection)
    }

    /// Resolve a name that may be an alias, and check that the collection exists
    pub fn resolve_collection(&self, collection: &str) -> (r: Result<String, StorageError>)
        ensures
            r is Ok ==> self.collections@.contains_key(r.unwrap()),
            r is Ok ==> r.unwrap() == crate::ports::qdrant::couple::resolve(*self, collection@), // [QD3-3]
            r is Err ==> r.unwrap_err() is NotFound,
            r is Err ==> !self.collections@.contains_key(crate::ports::qdrant::couple::resolve(*self, collection@)), // [QD4-2]
    {
        broadcast use crate::ports::qdrant::support_specs::group_string_keys, crate::ports::qdrant::support_specs::axiom_qdrant_keys, vstd::std_specs::hash::group_hash_axioms;
        let resolved = match self.aliases.get(collection) {
            Some(collection) => collection.clone(),
            None => collection.to_string(),
        };

        if !self.has_collection(&resolved) {
            return Err(err_collection_missing(&resolved)); // [port, QT17]
        }

        Ok(resolved)
    }

    /// Whether every known peer runs at least `version`.
    /// Implementation intentionally matches `ChannelService::all_peers_at_version`.
    #[verifier::external_body] // [QD2-c] not yet verified; [QD3-3] a function of the state
    pub fn all_peers_at_version(&self, version: &Version) -> (r: bool)
        ensures r == spec_all_peers_at_version(self.peer_address_by_id@, self.peer_metadata_by_id@, *version), // [QD4-2] it reads the peers only
    {
        // TODO:
        // Check that peer address map and peer metadata map contain the same peers
        // and each peer matches required version

        // More peer addresses than metadata means at least one version is unknown
        if self.peer_address_by_id.len() > self.peer_metadata_by_id.len() {
            return false;
        }

        self.peer_metadata_by_id
            .values()
            .all(|metadata| metadata.version() >= version)
    }
}

} // verus!
