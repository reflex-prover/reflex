//! [QD1-4] The types the CSM reads from Qdrant's other crates (collection, segment, shard, storage) and from external
//! crates (tonic, serde_json, semver, uuid, chrono, ecow, ahash), as the port sees them (docs/ghost-log/qdrant/
//! port-audit.md §2, §4). The types whose fields the core reads are copied from their sources at the pin, with their
//! fields; the rest are opaque (`support_specs.rs` gives them `Clone` and equality). Port-owned: the fork uses the real
//! crates (as quinn's did, Q6).
#![allow(unused_imports)]
use std::collections::{BTreeMap, HashMap, HashSet};
use std::num::NonZeroU32;
use vstd::prelude::*;

// ---------------------------------------------------------------------------------------------
// Opaque types: values the core stores, copies and compares, never looks into (QS2)
// ---------------------------------------------------------------------------------------------

macro_rules! opaque {
    ($($(#[$doc:meta])* $name:ident),* $(,)?) => { $(
        $(#[$doc])*
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, vstd::prelude::Structural)]
        pub struct $name(pub(crate) u64);
    )* };
}

opaque! {
    /// tonic's `Uri` (a peer's address).
    Uri,
    /// serde_json's `Value` (cluster metadata). `is_null` is specified in `support_specs.rs`.
    JsonValue,
    /// semver's `Version` (a peer's version).
    Version,
    /// uuid's `Uuid`.
    Uuid,
    /// chrono's `DateTime<Utc>`.
    DateTimeUtc,
    /// segment's `JsonPath` (`PayloadKeyType`, a payload field).
    JsonPath,
    /// segment's `PayloadFieldSchema`.
    PayloadFieldSchema,
    /// segment's `ShardKey` (a keyword or a number).
    ShardKey,
    /// shard's `QuotaConfig`.
    QuotaConfig,
    /// collection's `Filter` (a transfer's point filter).
    Filter,
    /// shard's `VectorNameConfig` (a named vector's configuration).
    VectorNameConfig,
    /// collection's `VectorsConfig`.
    VectorsConfig,
    /// collection's `CollectionConfigDefaults` (this node's defaults for new collections).
    CollectionConfigDefaults,
    /// collection's `PayloadStorageParams`.
    PayloadStorageParams,
    /// collection's `IdTrackerParams`.
    IdTrackerParams,
    /// collection's `SparseVectorParams`.
    SparseVectorParams,
    /// segment's `HnswConfig`.
    HnswConfig,
    /// collection's `WalConfig`.
    WalConfig,
    /// segment's `QuantizationConfig`.
    QuantizationConfig,
    /// segment's `StrictModeConfig`.
    StrictModeConfig,
    /// segment's `Payload` (collection metadata).
    Payload,
    /// collection's `OptimizersConfigDiff`.
    OptimizersConfigDiff,
    /// The fields of collection's `OptimizersConfig` plans do not read.
    OptimizersConfigRest,
    /// collection's `CollectionParamsDiff`.
    CollectionParamsDiff,
    /// collection's `HnswConfigDiff`.
    HnswConfigDiff,
    /// collection's `VectorsConfigDiff`.
    VectorsConfigDiff,
    /// collection's `QuantizationConfigDiff`.
    QuantizationConfigDiff,
    /// collection's `SparseVectorsConfig`.
    SparseVectorsConfig,
    /// collection's `WalConfigDiff`.
    WalConfigDiff,
    /// raft's `SnapshotStatus`.
    SnapshotStatus,
}

// [QS1] ahash's `AHashMap`: std's `HashMap` (the same map with another hasher).
pub type AHashMap<K, V> = HashMap<K, V>;

verus! {


broadcast use crate::ports::hash_wf::group_tables_wf; // [trusted, Verus 0.2026.12] see ports/hash_wf.rs
// ---------------------------------------------------------------------------------------------
// Identifiers (lib/collection/src/shards/{shard.rs, mod.rs}; lib/segment/src/types.rs)
// ---------------------------------------------------------------------------------------------

pub type PeerId = u64;

pub type ShardId = u32;

pub type CollectionId = String;

pub type PayloadKeyType = JsonPath;

pub type VectorNameBuf = String;

// ---------------------------------------------------------------------------------------------
// lib/collection/src/shards/replica_set/replica_set_state.rs
// ---------------------------------------------------------------------------------------------

/// State of the single shard within a replica set.
#[derive(Debug, Default, PartialEq, Eq, Hash, Clone, Copy, Structural)] // [QT1] serde, schemars, Anonymize dropped; [QT2] `Structural`
pub enum ReplicaState {
    // Active and sound
    #[default]
    Active,
    // Failed for some reason
    Dead,
    // The shard is partially loaded and is currently receiving data from other shards
    Partial,
    // Collection is being created
    Initializing,
    // A shard which receives data, but is not used for search
    // Useful for backup shards
    Listener,
    // Deprecated since Qdrant 1.9.0, used in Qdrant 1.7.0 and 1.8.0
    //
    // Snapshot shard transfer is in progress, updates aren't sent to the shard
    // Normally rejects updates. Since 1.8 it allows updates if force is true.
    PartialSnapshot,
    // Shard is undergoing recovery by an external node
    // Normally rejects updates, accepts updates if force is true
    Recovery,
    // Points are being migrated to this shard as part of resharding up
    Resharding,
    // Points are being migrated to this shard as part of resharding down
    ReshardingScaleDown,
    // Active for readers, Partial for writers
    ActiveRead,
    // State for manually creation/recovery of a shard.
    // Usually when snapshot is uploaded.
    // This state is equivalent to `Partial`, except:
    // - it can't receive updates
    // - it is not treated as broken on startup
    ManualRecovery,
}

impl ReplicaState {
    /// Check if replica state is active
    /// Used to define if this replica can be used as a source of truth.
    pub fn is_active(self) -> (r: bool)
        ensures r == (self is Active || self is ReshardingScaleDown), // [QD3-3]
    {
        match self {
            ReplicaState::Active => true,
            ReplicaState::ReshardingScaleDown => true,

            ReplicaState::Dead
            | ReplicaState::Partial
            | ReplicaState::ManualRecovery
            | ReplicaState::Initializing
            | ReplicaState::Listener
            | ReplicaState::PartialSnapshot
            | ReplicaState::Recovery
            | ReplicaState::Resharding
            | ReplicaState::ActiveRead => false,
        }
    }

    /// Check whether the replica state is partial or partial-like.
    ///
    /// In other words: is the state related to shard transfers?
    //
    // TODO(resharding): What's the best way to handle `ReshardingScaleDown` properly!?
    pub fn is_partial_or_recovery(self) -> (r: bool)
        ensures r == !(self is Active || self is Dead || self is Initializing || self is Listener), // [QD3-3]
    {
        match self {
            ReplicaState::Partial
            | ReplicaState::ManualRecovery
            | ReplicaState::PartialSnapshot
            | ReplicaState::Recovery
            | ReplicaState::Resharding
            | ReplicaState::ReshardingScaleDown
            | ReplicaState::ActiveRead => true,

            ReplicaState::Active
            | ReplicaState::Dead
            | ReplicaState::Initializing
            | ReplicaState::Listener => false,
        }
    }

    /// Returns `true` if the replica state is resharding, either up or down.
    pub fn is_resharding(&self) -> (r: bool)
        ensures r == (*self is Resharding || *self is ReshardingScaleDown), // [QD12-4b]
    {
        match self {
            ReplicaState::Resharding | ReplicaState::ReshardingScaleDown => true,

            ReplicaState::Partial
            | ReplicaState::ManualRecovery
            | ReplicaState::PartialSnapshot
            | ReplicaState::Recovery
            | ReplicaState::Active
            | ReplicaState::Dead
            | ReplicaState::Initializing
            | ReplicaState::Listener
            | ReplicaState::ActiveRead => false,
        }
    }
}

// ---------------------------------------------------------------------------------------------
// lib/collection/src/shards/transfer/mod.rs
// ---------------------------------------------------------------------------------------------

#[derive(Debug, PartialEq, Eq, Hash, Structural)] // [QT1], [QT2]; [port, QT18] `Clone` below
pub struct ShardTransfer {
    pub shard_id: ShardId,
    /// Target shard ID if different than source shard ID
    ///
    /// Used exclusively with `ReshardingStreamRecords` transfer method.
    pub to_shard_id: Option<ShardId>,
    pub from: PeerId,
    pub to: PeerId,
    /// If this flag is true, this is a replication related transfer of shard from 1 peer to another
    /// Shard on original peer will not be deleted in this case
    pub sync: bool,
    /// Method to transfer shard with. `None` to choose automatically.
    pub method: Option<ShardTransferMethod>,
    // Optional filter to apply when transferring points
    pub filter: Option<Filter>,
}

// [port, QT18] the derived `Clone`, written out: the same field-wise clone, trusted to return an equal value
impl Clone for ShardTransfer {
    #[verifier::external_body]
    fn clone(&self) -> (r: Self)
        ensures r == *self,
    {
        ShardTransfer {
            shard_id: self.shard_id,
            to_shard_id: self.to_shard_id,
            from: self.from,
            to: self.to,
            sync: self.sync,
            method: self.method,
            filter: self.filter,
        }
    }
}

/// [QD3-2] `ShardTransfer::key` as a spec function.
pub open spec fn spec_key(t: ShardTransfer) -> ShardTransferKey {
    ShardTransferKey { shard_id: t.shard_id, to_shard_id: t.to_shard_id, from: t.from, to: t.to }
}

impl ShardTransfer {
    pub fn key(&self) -> (r: ShardTransferKey)
        ensures r == spec_key(*self),
    {
        let ShardTransfer {
            shard_id,
            to_shard_id,
            from,
            to,
            sync: _,
            method: _,
            filter: _,
        } = self;

        ShardTransferKey {
            shard_id: *shard_id,
            to_shard_id: *to_shard_id,
            from: *from,
            to: *to,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Structural)] // [QT1], [QT2]
pub struct ShardTransferKey {
    pub shard_id: ShardId,
    pub to_shard_id: Option<ShardId>,
    pub from: PeerId,
    pub to: PeerId,
}

impl ShardTransferKey {
    pub fn check(self, transfer: &ShardTransfer) -> (r: bool)
        ensures r == (self == spec_key(*transfer)), // [QD18]
    {
        self == transfer.key()
    }
}

impl ShardTransfer {
    pub fn is_resharding(&self) -> (r: bool)
        ensures r == (self.method is Some && self.method.unwrap() is ReshardingStreamRecords), // [QD3-3]
    {
        // [port, QT16] `self.method.is_some_and(|method| method.is_resharding())`: a match
        match self.method {
            Some(method) => method.is_resharding(),
            None => false,
        }
    }
}

impl ShardTransferMethod {
    pub fn is_resharding(&self) -> (r: bool)
        ensures r == (*self is ReshardingStreamRecords), // [QD3-3]
    {
        match self {
            Self::ReshardingStreamRecords => true,
            Self::StreamRecords | Self::Snapshot | Self::WalDelta => false,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Structural)] // [QT1], [QT2]
pub enum ShardTransferMethod {
    // Stream all shard records in batches until the whole shard is transferred.
    StreamRecords,
    // Snapshot the shard, transfer and restore it on the receiver.
    Snapshot,
    // Attempt to transfer shard difference by WAL delta.
    WalDelta,
    // Shard transfer for resharding: stream all records in batches until all points are
    // transferred.
    ReshardingStreamRecords,
}

// ---------------------------------------------------------------------------------------------
// lib/collection/src/shards/resharding.rs, lib/collection/src/operations/cluster_ops.rs
// ---------------------------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq, Hash)] // [QT1]
pub struct ReshardState {
    pub uuid: Uuid,
    pub peer_id: PeerId,
    pub shard_id: ShardId,
    pub shard_key: Option<ShardKey>,
    pub direction: ReshardingDirection,
    pub stage: ReshardingStage,
}

/// [QD12-3] `ReshardState::key`.
pub open spec fn spec_rkey(r: ReshardState) -> ReshardKey {
    ReshardKey { uuid: r.uuid, direction: r.direction, peer_id: r.peer_id, shard_id: r.shard_id, shard_key: r.shard_key }
}

impl ReshardState {
    // [QD12-3, QT18] the fields copied (`shard_key.clone()` is the derived `Clone`, trusted to return an equal value)
    #[verifier::external_body]
    pub fn key(&self) -> (r: ReshardKey)
        ensures r == spec_rkey(*self),
    {
        let ReshardState {
            uuid,
            peer_id,
            shard_id,
            shard_key,
            direction,
            stage: _,
        } = self;

        ReshardKey {
            uuid: *uuid,
            direction: *direction,
            peer_id: *peer_id,
            shard_id: *shard_id,
            shard_key: shard_key.clone(),
        }
    }
}

// This enum is ordered!
// Cluster Manager depends on these serialized values and their meanings.
// Avoid breaking changes.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Structural)] // [QT1], [QT2]
pub enum ReshardingStage {
    #[default]
    MigratingPoints,
    ReadHashRingCommitted,
    WriteHashRingCommitted,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)] // [QT1]
pub struct ReshardKey {
    pub uuid: Uuid,
    pub direction: ReshardingDirection,
    pub peer_id: PeerId,
    pub shard_id: ShardId,
    pub shard_key: Option<ShardKey>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Structural)] // [QT1], [QT2]
pub enum ReshardingDirection {
    // Scale up, add a new shard
    Up,
    // Scale down, remove a shard
    Down,
}

// ---------------------------------------------------------------------------------------------
// lib/collection/src/collection_state.rs, shard_holder/shard_mapping.rs, lib/shard/src/payload_index_schema.rs
// ---------------------------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)] // [QT1]
pub struct ShardInfo {
    pub replicas: HashMap<PeerId, ReplicaState>,
}

#[derive(Debug, PartialEq)] // [QT1]; [port, QT18] `Clone` below
pub struct State {
    pub config: CollectionConfigInternal,
    pub shards: AHashMap<ShardId, ShardInfo>,
    pub resharding: Option<ReshardState>,
    pub transfers: HashSet<ShardTransfer>,
    pub shards_key_mapping: ShardKeyMapping,
    pub payload_index_schema: PayloadIndexSchema,
}

// [port, QT18] the derived `Clone`, written out: the same field-wise clone, trusted to return an equal value
impl Clone for State {
    #[verifier::external_body]
    fn clone(&self) -> (r: Self)
        ensures r == *self,
    {
        State {
            config: self.config.clone(),
            shards: self.shards.clone(),
            resharding: self.resharding.clone(),
            transfers: self.transfers.clone(),
            shards_key_mapping: self.shards_key_mapping.clone(),
            payload_index_schema: self.payload_index_schema.clone(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Default)] // [QT1]
pub struct ShardKeyMapping {
    pub shard_key_to_shard_ids: HashMap<ShardKey, HashSet<ShardId>>, // [QT3] the field is reached directly (Deref)
}

#[derive(Debug, Clone, PartialEq, Default)] // [QT1]
pub struct PayloadIndexSchema {
    pub schema: HashMap<PayloadKeyType, PayloadFieldSchema>,
}

// ---------------------------------------------------------------------------------------------
// lib/collection/src/config.rs (the fields the core reads are typed; their contents are opaque)
// ---------------------------------------------------------------------------------------------

#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, Hash, Structural)] // [QT1], [QT2]
pub enum ShardingMethod {
    #[default]
    Auto,
    Custom,
}

#[derive(Debug, Clone, PartialEq)] // [QT1]
pub struct CollectionParams {
    pub vectors: VectorsConfig,
    pub shard_number: NonZeroU32,
    pub sharding_method: Option<ShardingMethod>,
    pub replication_factor: NonZeroU32,
    pub write_consistency_factor: NonZeroU32,
    pub read_fan_out_factor: Option<u32>,
    pub read_fan_out_delay_ms: Option<u64>,
    pub on_disk_payload: Option<bool>,
    pub payload: Option<PayloadStorageParams>,
    pub id_tracker: Option<IdTrackerParams>,
    pub sparse_vectors: Option<BTreeMap<VectorNameBuf, SparseVectorParams>>,
}

/// collection's `OptimizersConfig`: the one field plans read (`resolve_transfer_method`), the rest opaque (QS2).
#[derive(Debug, Clone, PartialEq, Default)] // [QT1]
pub struct OptimizersConfig {
    pub prevent_unoptimized: Option<bool>,
    pub rest: OptimizersConfigRest,
}

#[derive(Debug, Clone, PartialEq)] // [QT1]
pub struct CollectionConfigInternal {
    pub params: CollectionParams,
    pub hnsw_config: HnswConfig,
    pub optimizer_config: OptimizersConfig,
    pub wal_config: WalConfig,
    pub quantization_config: Option<QuantizationConfig>,
    pub strict_mode_config: Option<StrictModeConfig>,
    pub uuid: Option<Uuid>,
    pub metadata: Option<Payload>,
    pub created_at: Option<DateTimeUtc>,
}

// ---------------------------------------------------------------------------------------------
// lib/collection/src/operations/types.rs, lib/storage/src/{types.rs, content_manager/alias_mapping.rs}
// ---------------------------------------------------------------------------------------------

#[derive(Debug, PartialEq, Eq, Structural)] // [QT1]; [port, QT18] `Clone` below; [port, QT2] `Structural` (QD5c-3)
pub struct PeerMetadata {
    /// Peer Qdrant version
    pub version: Version,
}

// [port, QT18] the derived `Clone`, written out (verified: `Version` is `Copy`)
impl Clone for PeerMetadata {
    fn clone(&self) -> (r: Self)
        ensures r == *self,
    {
        PeerMetadata { version: self.version }
    }
}

pub type PeerAddressById = HashMap<PeerId, Uri>;

pub type PeerMetadataById = HashMap<PeerId, PeerMetadata>;

pub type Alias = String;

#[derive(Debug, Clone, PartialEq, Eq, Default)] // [QT1]
pub struct AliasMapping(pub HashMap<Alias, CollectionId>);

impl AliasMapping {
    pub fn get(&self, alias: &str) -> (r: Option<&CollectionId>)
        ensures // [QD3-3]
            r is Some <==> self.0@.contains_key(crate::ports::qdrant::support_specs::str_key(alias@)),
            r is Some ==> *r.unwrap() == self.0@[crate::ports::qdrant::support_specs::str_key(alias@)],
    {
        broadcast use vstd::std_specs::hash::group_hash_axioms, crate::ports::qdrant::support_specs::axiom_qdrant_keys,
            crate::ports::qdrant::support_specs::group_string_keys;
        self.0.get(alias)
    }

    /// Point `alias` at `collection_name`, replacing collection it pointed at before.
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub fn insert(&mut self, alias: Alias, collection_name: CollectionId)
        ensures final(self).0@ == old(self).0@.insert(alias, collection_name), // [QD18]
    {
        broadcast use vstd::std_specs::hash::group_hash_axioms, crate::ports::qdrant::support_specs::axiom_qdrant_keys;
        proof { crate::ports::qdrant::support_specs::lemma_qdrant_keys(); }
        self.0.insert(alias, collection_name);
    }

    /// Drop `alias`, if it exists.
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub fn remove(&mut self, alias: &str)
        ensures final(self).0@ == old(self).0@.remove(crate::ports::qdrant::support_specs::str_key(alias@)), // [QD18]
    {
        broadcast use vstd::std_specs::hash::group_hash_axioms, crate::ports::qdrant::support_specs::axiom_qdrant_keys,
            crate::ports::qdrant::support_specs::group_string_keys;
        proof { crate::ports::qdrant::support_specs::lemma_qdrant_keys(); }
        self.0.remove(alias);
    }
}

// ---------------------------------------------------------------------------------------------
// lib/storage/src/content_manager/errors.rs (the variants; `Duration` as milliseconds)
// ---------------------------------------------------------------------------------------------

pub type StorageResult<T> = Result<T, StorageError>;

#[derive(Debug)] // [QT1] thiserror's derive dropped; [port, QT18] `Clone` below
pub enum StorageError {
    BadInput { description: String },
    AlreadyExists { description: String },
    NotFound { description: String },
    ServiceError {
        description: String,
        backtrace: Option<String>,
    },
    BadRequest { description: String },
    // operation requires distributed mode, but node runs standalone
    StandaloneMode { description: String },
    Locked { description: String },
    Timeout { description: String },
    ChecksumMismatch { expected: String, actual: String },
    Forbidden { description: String },
    PreconditionFailed { description: String }, // system is not in the state to perform the operation
    InferenceError { description: String },
    RateLimitExceeded {
        description: String,
        retry_after: Option<u64>, // [QS3] `Duration`
    },
    ShardUnavailable { description: String },
    EmptyPartialSnapshot { shard_id: ShardId },
    InsufficientStorage { description: String },
}

// [port, QT18] the derived `Clone`, written out: the same variant-wise clone, trusted to return an equal value
impl Clone for StorageError {
    #[verifier::external_body]
    fn clone(&self) -> (r: Self)
        ensures r == *self,
    {
        match self {
            StorageError::BadInput { description } => StorageError::BadInput { description: description.clone() },
            StorageError::AlreadyExists { description } => StorageError::AlreadyExists { description: description.clone() },
            StorageError::NotFound { description } => StorageError::NotFound { description: description.clone() },
            StorageError::ServiceError { description, backtrace } => StorageError::ServiceError { description: description.clone(), backtrace: backtrace.clone() },
            StorageError::BadRequest { description } => StorageError::BadRequest { description: description.clone() },
            StorageError::StandaloneMode { description } => StorageError::StandaloneMode { description: description.clone() },
            StorageError::Locked { description } => StorageError::Locked { description: description.clone() },
            StorageError::Timeout { description } => StorageError::Timeout { description: description.clone() },
            StorageError::ChecksumMismatch { expected, actual } => StorageError::ChecksumMismatch { expected: expected.clone(), actual: actual.clone() },
            StorageError::Forbidden { description } => StorageError::Forbidden { description: description.clone() },
            StorageError::PreconditionFailed { description } => StorageError::PreconditionFailed { description: description.clone() },
            StorageError::InferenceError { description } => StorageError::InferenceError { description: description.clone() },
            StorageError::RateLimitExceeded { description, retry_after } => StorageError::RateLimitExceeded { description: description.clone(), retry_after: retry_after.clone() },
            StorageError::ShardUnavailable { description } => StorageError::ShardUnavailable { description: description.clone() },
            StorageError::EmptyPartialSnapshot { shard_id } => StorageError::EmptyPartialSnapshot { shard_id: shard_id.clone() },
            StorageError::InsufficientStorage { description } => StorageError::InsufficientStorage { description: description.clone() },
        }
    }
}

// The constructors of lib/storage/src/content_manager/errors.rs: trusted, with the variant as their contract (the
// host tells user errors from service errors by it, consensus_manager.rs:438-451).
impl StorageError {
    #[verifier::external_body]
    pub fn bad_request(description: impl Into<String>) -> (r: StorageError)
        ensures r is BadRequest,
    {
        StorageError::BadRequest { description: description.into() }
    }

    #[verifier::external_body]
    pub fn bad_input(description: impl Into<String>) -> (r: StorageError)
        ensures r is BadInput,
    {
        StorageError::BadInput { description: description.into() }
    }

    #[verifier::external_body]
    pub fn not_found(description: impl Into<String>) -> (r: StorageError)
        ensures r is NotFound,
    {
        StorageError::NotFound { description: description.into() }
    }

    #[verifier::external_body]
    pub fn already_exists(description: impl Into<String>) -> (r: StorageError)
        ensures r is AlreadyExists,
    {
        StorageError::AlreadyExists { description: description.into() }
    }

    #[verifier::external_body]
    pub fn service_error(description: impl Into<String>) -> (r: StorageError)
        ensures r is ServiceError,
    {
        StorageError::ServiceError { description: description.into(), backtrace: None }
    }
}

} // verus!


impl PeerMetadata {
    pub fn version(&self) -> &Version {
        &self.version
    }
}


verus! {

// [QD18] verified: the bodies verbatim, with what they compute stated
impl ShardTransfer {
    pub fn is_source_or_target(&self, peer_id: PeerId, shard_id: ShardId) -> (r: bool)
        ensures r == crate::ports::qdrant::support_specs::spec_source_or_target(*self, peer_id, shard_id),
    {
        self.is_source(peer_id, shard_id) || self.is_target(peer_id, shard_id)
    }

    pub fn is_source(&self, peer_id: PeerId, shard_id: ShardId) -> (r: bool)
        ensures r == (self.from == peer_id && self.shard_id == shard_id),
    {
        self.from == peer_id && self.shard_id == shard_id
    }

    pub fn is_target(&self, peer_id: PeerId, shard_id: ShardId) -> (r: bool)
        ensures r == (self.to == peer_id && (match self.to_shard_id { Some(s) => s, None => self.shard_id }) == shard_id),
    {
        self.to == peer_id && self.to_shard_id.unwrap_or(self.shard_id) == shard_id
    }
}

} // verus!

impl AliasMapping {
    pub fn collection_aliases<'a>(&'a self, collection_name: &'a str) -> impl Iterator<Item = Alias> + 'a {
        self.0
            .iter()
            .filter(move |&(_, target)| target == collection_name)
            .map(|(alias, _)| alias.clone())
    }
}

// ---- the rest of the copied types' methods, verbatim (outside `verus!` until the plan functions that call them are
// verified)

verus! {

// [QD12-3] `new` and `matches`, verbatim; their bodies stay trusted (the derived `PartialEq` of `Uuid` and
// `ShardKey` is structural equality), their contracts say what they compute
impl ReshardState {
    #[verifier::external_body]
    pub fn new(
        uuid: Uuid,
        direction: ReshardingDirection,
        peer_id: PeerId,
        shard_id: ShardId,
        shard_key: Option<ShardKey>,
    ) -> (r: Self)
        ensures r == (ReshardState { uuid, peer_id, shard_id, shard_key, direction, stage: ReshardingStage::MigratingPoints }),
    {
        Self {
            uuid,
            direction,
            peer_id,
            shard_id,
            shard_key,
            stage: ReshardingStage::MigratingPoints,
        }
    }

    #[verifier::external_body]
    pub fn matches(&self, key: &ReshardKey) -> (r: bool)
        ensures r == (spec_rkey(*self) == *key),
    {
        let ReshardKey {
            uuid,
            direction,
            peer_id,
            shard_id,
            shard_key,
        } = key;

        self.uuid == *uuid
            && self.direction == *direction
            && self.peer_id == *peer_id
            && self.shard_id == *shard_id
            && self.shard_key == *shard_key
    }

}

} // verus!

impl std::fmt::Display for ReshardKey {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}/{}/{:?}", self.peer_id, self.shard_id, self.shard_key)
    }
}

impl std::fmt::Display for ShardKey {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.0) // [QS2] a stand-in for the keyword or number
    }
}

impl std::str::FromStr for Uri {
    type Err = std::num::ParseIntError;
    fn from_str(s: &str) -> Result<Uri, Self::Err> {
        Ok(Uri(s.len() as u64)) // [QS2] a stand-in for tonic's parser
    }
}

impl Version {
    /// [QS2, QD7] A stand-in for semver's parser: the fork calls the real one. Pre-release versions (`-dev`) sort just
    /// below their release, as semver orders them.
    pub fn parse(text: &str) -> Result<Version, ()> {
        let core = text.split('-').next().unwrap_or(text);
        let mut parts = core.split('.').map(|p| p.parse::<u64>().map_err(|_| ()));
        let (major, minor, patch) = (parts.next().ok_or(())??, parts.next().ok_or(())??, parts.next().ok_or(())??);
        let release = Version::new(major, minor, patch).0 * 2;
        Ok(Version(if core.len() < text.len() { release - 1 } else { release }))
    }

    pub const fn new(major: u64, minor: u64, patch: u64) -> Version {
        Version(major * 1_000_000 + minor * 1_000 + patch) // [QS2] a stand-in for semver's order on release versions
    }
}

impl JsonValue {
    pub fn is_null(&self) -> bool {
        self.0 == 0 // [QS2] a stand-in
    }
}

impl OptimizersConfig {
    pub fn update(&self, diff: &OptimizersConfigDiff) -> OptimizersConfig {
        self.clone() // [QS2] a stand-in: configuration merging is opaque
    }
}

impl std::ops::Deref for ShardKeyMapping {
    type Target = HashMap<ShardKey, HashSet<ShardId>>;

    fn deref(&self) -> &Self::Target {
        &self.shard_key_to_shard_ids
    }
}

impl std::ops::DerefMut for ShardKeyMapping {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.shard_key_to_shard_ids
    }
}

impl ShardKeyMapping {
    pub fn iter_shard_ids(&self) -> impl Iterator<Item = ShardId> + '_ { // [port, QT10] `+ '_` (Rust 2021 captures)
        self.shard_key_to_shard_ids
            .values()
            .flat_map(|shard_ids| shard_ids.iter().copied())
    }
}

impl AliasMapping {
    pub fn iter(&self) -> impl Iterator<Item = (&Alias, &CollectionId)> {
        self.0.iter()
    }

    pub fn rename(&mut self, old_alias: &str, new_alias: Alias) -> bool {
        let Some(collection_name) = self.0.remove(old_alias) else {
            return false;
        };

        self.0.insert(new_alias, collection_name);

        true
    }
}

verus! {

impl ShardTransfer {
    /// Check if this transfer is related to a specific resharding operation
    pub fn is_related_to_resharding(&self, key: &ReshardKey) -> (r: bool)
        ensures r == crate::ports::qdrant::reshard::code_related(*self, *key), // [QD18]
    {
        // Must be a resharding transfer
        // [port, QT16] `self.method.is_some_and(|method| method.is_resharding())`: a match
        if !(match self.method {
            Some(method) => method.is_resharding(),
            None => false,
        }) {
            return false;
        }

        match key.direction {
            // Resharding up: all related transfers target the resharding shard ID
            // [port, QT16] `self.to_shard_id.is_some_and(|to_shard_id| key.shard_id == to_shard_id)`: a match
            ReshardingDirection::Up => match self.to_shard_id {
                Some(to_shard_id) => key.shard_id == to_shard_id,
                None => false,
            },
            // Resharding down: all related transfers are sourced from the resharding shard ID
            ReshardingDirection::Down => self.shard_id == key.shard_id,
        }
    }
}

} // verus!

