//! [QD1-4] Trusted support for the CSM port (port-audit.md §4): std and library behaviour vstd does not specify, and
//! the configuration helpers of Qdrant's other crates. Each wrapper's body is the original expression, verbatim, so
//! the code that runs is Qdrant's; Verus trusts it (category 1a for std, 1b for Qdrant's own helpers). Contracts come
//! with the coupling (QD3).
#![allow(unused_imports, unused_variables)]
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use vstd::prelude::*;
use vstd::std_specs::cmp::PartialEqSpec; // `eq_spec` in the borrowed-key specifications (Verus 0.2026.12)

use crate::ports::qdrant::deps::*;
use crate::ports::qdrant::csm::action::CollectionConfigDiff;
pub use crate::ports::qdrant::iter_chains::*; // [QD18] the iterator chains, verified: callers keep their paths

verus! {

// ---- [QT7] the logging and debug-assertion macros (release builds: no effect)

#[verifier::external_body]
pub fn debug_unreachable(msg: &str) {}

#[verifier::external_body]
pub fn debug_check(cond: bool, msg: &str) {}

#[verifier::external_body]
pub fn log_error(msg: &str) {}

// ---- [QD18] std: `String`'s order

/// [trusted, QD18] `String`'s `Ord` obeys the comparison laws (std's lexicographic order on the bytes; `Equal` exactly
/// on equal strings). vstd states the laws for the integer types, tuples and `Option`, not for `String`; the two
/// alias helpers (`iter_chains.rs`) iterate and build a `BTreeSet<String>` / `BTreeMap<String, _>` (category 1a).
pub broadcast proof fn axiom_string_ord()
    ensures #[trigger] vstd::std_specs::btree::key_obeys_cmp_spec::<String>(),
{
    admit();
}

// ---- [QT8, QD18] Qdrant's iterator chains are verified loops in `iter_chains.rs`; the vocabulary of their contracts
// is here and below

/// [QD5a] What `update_aliases` leaves; [QD5c-3] stated: the aliases removed, then the new ones set.
pub open spec fn spec_update_aliases(aliases: Map<String, CollectionId>, remove: BTreeSet<String>,
    set: BTreeMap<String, CollectionId>) -> Map<String, CollectionId> {
    aliases.remove_keys(remove@).union_prefer_right(set@)
}

/// [QD5c-3] The aliases of a collection (`AliasMapping::collection_aliases`).
pub open spec fn spec_aliases_of(aliases: Map<String, CollectionId>, collection: Seq<char>) -> Set<String> {
    aliases.dom().filter(|a: String| aliases[a]@ == collection)
}

// ---- [QT6] library code the core calls, trusted (its inputs are opaque in deps.rs)

/// serde_json's `Value::is_null`.
#[verifier::external_body]
pub fn json_is_null(value: &JsonValue) -> bool {
    value.0 == 0
}

/// collection's `vector_name_schema::add_vector_to_config` (a stand-in: the fork calls the real one).
#[verifier::external_body]
#[verifier::deprecated_postcondition_mut_ref_style(false)]
pub fn add_vector_to_config(params: &mut CollectionParams, vector_name: &VectorNameBuf, config: &VectorNameConfig) -> Result<(), StorageError>
    ensures final(params).sharding_method == old(params).sharding_method, // [QD12-4] it touches the vectors only
{
    Ok(())
}

/// collection's `vector_name_schema::remove_vector_from_config` (a stand-in).
#[verifier::external_body]
#[verifier::deprecated_postcondition_mut_ref_style(false)]
pub fn remove_vector_from_config(params: &mut CollectionParams, vector_name: &VectorNameBuf)
    ensures final(params).sharding_method == old(params).sharding_method, // [QD12-4] it touches the vectors only
{}

/// The body of `CollectionConfigDiff::apply` (a stand-in: it merges configuration diffs field by field).
#[verifier::external_body]
pub fn config_diff_apply(diff: &CollectionConfigDiff, config: &mut CollectionConfigInternal) -> Result<(), StorageError> {
    Ok(())
}

// ---- std: `Box::as_ref` (the machine's `plan` reads the boxed operation through it)

pub assume_specification<T: ?Sized, A: core::alloc::Allocator>[ <Box<T, A> as core::convert::AsRef<T>>::as_ref ](b: &Box<T, A>) -> (r: &T)
    ensures r == &**b,
;

// ---- methods of the opaque shims the plans call (deps.rs), unspecified

/// [QD3-3] A version is a function of its three numbers (semver's constructor; the order stays opaque).
pub uninterp spec fn spec_version(major: u64, minor: u64, patch: u64) -> Version;

pub assume_specification[ Version::new ](major: u64, minor: u64, patch: u64) -> (r: Version)
    ensures r == spec_version(major, minor, patch);

pub assume_specification[ OptimizersConfig::update ](config: &OptimizersConfig, diff: &OptimizersConfigDiff) -> OptimizersConfig;

// ---- [QS2] the opaque types (deps.rs): opaque to Verus; `Clone` returns an equal value

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExUri(Uri);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExJsonValue(JsonValue);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExVersion(Version);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExUuid(Uuid);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExDateTimeUtc(DateTimeUtc);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExJsonPath(JsonPath);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExPayloadFieldSchema(PayloadFieldSchema);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExShardKey(ShardKey);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExQuotaConfig(QuotaConfig);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExFilter(Filter);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExVectorNameConfig(VectorNameConfig);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExVectorsConfig(VectorsConfig);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExCollectionConfigDefaults(CollectionConfigDefaults);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExPayloadStorageParams(PayloadStorageParams);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExIdTrackerParams(IdTrackerParams);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExSparseVectorParams(SparseVectorParams);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExHnswConfig(HnswConfig);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExOptimizersConfigRest(OptimizersConfigRest);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExWalConfig(WalConfig);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExQuantizationConfig(QuantizationConfig);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExStrictModeConfig(StrictModeConfig);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExPayload(Payload);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExOptimizersConfigDiff(OptimizersConfigDiff);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExCollectionParamsDiff(CollectionParamsDiff);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExHnswConfigDiff(HnswConfigDiff);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExVectorsConfigDiff(VectorsConfigDiff);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExQuantizationConfigDiff(QuantizationConfigDiff);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExSparseVectorsConfig(SparseVectorsConfig);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExWalConfigDiff(WalConfigDiff);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExSnapshotStatus(SnapshotStatus);


/// [QD5b, QS9] std's `Result::clone` for the one type the driver clones (it hands the notifier a clone of the result):
/// an equal value. Stated on this type only: a crate-wide specification of `Result::clone` pushed an unrelated proof
/// (smoltcp's `process_payload`) past its rlimit in the gate.
#[verifier::external_body]
pub fn clone_result(r: &StorageResult<bool>) -> (o: StorageResult<bool>)
    ensures o == *r,
{
    r.clone()
}

pub assume_specification[ <Uri as Clone>::clone ](x: &Uri) -> (r: Uri) ensures r == *x;
pub assume_specification[ <JsonValue as Clone>::clone ](x: &JsonValue) -> (r: JsonValue) ensures r == *x;
pub assume_specification[ <JsonPath as Clone>::clone ](x: &JsonPath) -> (r: JsonPath) ensures r == *x;
pub assume_specification[ <PayloadFieldSchema as Clone>::clone ](x: &PayloadFieldSchema) -> (r: PayloadFieldSchema) ensures r == *x;
pub assume_specification[ <ShardKey as Clone>::clone ](x: &ShardKey) -> (r: ShardKey) ensures r == *x;
pub assume_specification[ <QuotaConfig as Clone>::clone ](x: &QuotaConfig) -> (r: QuotaConfig) ensures r == *x;

// ---- [QT4'] `HashMap<String, V>` looked up by `&str` (Qdrant's signatures): the key is the `String` whose characters
// the `str` has. vstd models both by their characters (`String::view`, `str::view`), and `String`'s equality is equality
// of characters; it specifies borrowed lookups only for the key type itself. These axioms are the std behaviour for
// `String: Borrow<str>` (category 1a).

/// The `String` with the characters `chars`.
pub uninterp spec fn str_key(chars: Seq<char>) -> String;

pub broadcast proof fn axiom_str_key_of_string(s: String)
    ensures #[trigger] str_key(s@) == s,
{
    admit();
}

pub broadcast proof fn axiom_str_key_view(chars: Seq<char>)
    ensures #[trigger] str_key(chars)@ == chars,
{
    admit();
}

// Verus 0.2026.12 specifies borrowed lookups itself (`String: Borrow<str>` included): a `&str` finds the stored `String`
// it is `eq_spec` to, under the map's well-formedness (`hash_map_inv`). The lemmas below turn those postconditions into
// the `str_key` form the proofs use; they are proved from the two axioms above, replacing the three axioms that stated
// the form for vstd's earlier borrowed-key functions.

/// The facts vstd states about `String` and `str` keys, in one place for the proofs below.
proof fn string_str_key_facts()
    ensures
        vstd::std_specs::hash::obeys_key_model::<String>(),
        vstd::std_specs::hash::obeys_key_model::<str>(),
        <String as vstd::std_specs::borrow::BorrowSpec<str>>::obeys_borrow_spec(),
        forall|key: String| #[trigger] <String as vstd::std_specs::borrow::BorrowSpec<str>>::borrow_spec(&key)@ == key@,
{
    broadcast use vstd::std_specs::hash::group_hash_axioms, vstd::std_specs::borrow::group_borrow_axioms;
}

/// `m.get(k)` with `k: &str` on a `HashMap<String, V>`: the value under the `String` with `k`'s characters.
pub broadcast proof fn lemma_string_get_str<V, S: core::hash::BuildHasher, A: core::alloc::Allocator>(
    m: &HashMap<String, V, S, A>, k: &str, r: Option<&V>,
)
    requires
        vstd::std_specs::hash::builds_valid_hashers::<S>(),
        vstd::std_specs::hash::hash_map_inv(m),
        #[trigger] vstd::std_specs::hash::hash_map_get_ensures::<String, V, S, A, str>(m, k, r),
    ensures
        match r {
            Some(v) => m@.contains_key(str_key(k@)) && m@[str_key(k@)] == *v,
            None => !m@.contains_key(str_key(k@)),
        },
{
    string_str_key_facts();
    broadcast use axiom_str_key_of_string, axiom_str_key_view;
    if r is None && m@.contains_key(str_key(k@)) {
        assert(k.eq_spec(<String as vstd::std_specs::borrow::BorrowSpec<str>>::borrow_spec(&str_key(k@))));
    }
}

/// `m.contains_key(k)` with `k: &str` on a `HashMap<String, V>`: whether the `String` with `k`'s characters is stored.
pub broadcast proof fn lemma_string_contains_str<V, S: core::hash::BuildHasher, A: core::alloc::Allocator>(
    m: &HashMap<String, V, S, A>, k: &str, r: bool,
)
    requires
        vstd::std_specs::hash::builds_valid_hashers::<S>(),
        vstd::std_specs::hash::hash_map_inv(m),
        #[trigger] vstd::std_specs::hash::hash_map_contains_key_ensures::<String, V, S, A, str>(m, k, r),
    ensures
        r == m@.contains_key(str_key(k@)),
{
    string_str_key_facts();
    broadcast use axiom_str_key_of_string, axiom_str_key_view;
    if m@.contains_key(str_key(k@)) {
        assert(k.eq_spec(<String as vstd::std_specs::borrow::BorrowSpec<str>>::borrow_spec(&str_key(k@))));
    }
}

/// `m.remove(k)` with `k: &str` on a `HashMap<String, V>`: the `String` with `k`'s characters removed.
pub broadcast proof fn lemma_string_remove_str<V, S: core::hash::BuildHasher, A: core::alloc::Allocator>(
    old_m: &HashMap<String, V, S, A>, final_m: &HashMap<String, V, S, A>, k: &str, r: Option<V>,
)
    requires
        vstd::std_specs::hash::builds_valid_hashers::<S>(),
        vstd::std_specs::hash::hash_map_inv(old_m),
        #[trigger] vstd::std_specs::hash::hash_map_remove_ensures::<String, V, S, A, str>(old_m, final_m, k, r),
    ensures
        vstd::std_specs::hash::hash_map_inv(final_m),
        final_m@ == old_m@.remove(str_key(k@)),
        match r {
            Some(v) => old_m@.contains_key(str_key(k@)) && old_m@[str_key(k@)] == v,
            None => !old_m@.contains_key(str_key(k@)),
        },
{
    string_str_key_facts();
    broadcast use axiom_str_key_of_string, axiom_str_key_view;
    if r is None && old_m@.contains_key(str_key(k@)) {
        assert(k.eq_spec(<String as vstd::std_specs::borrow::BorrowSpec<str>>::borrow_spec(&str_key(k@))));
    }
    if r is None {
        assert(final_m@ == old_m@.remove(str_key(k@)));
    }
}

/// The raft-rs port's `HashMap::get_mut` specification (`raftrs::shims::get_mut_found`), for `String` keys and a `&str`:
/// found under the `String` with `k`'s characters.
pub broadcast proof fn lemma_string_get_mut_found_str<V>(old_m: Map<String, V>, k: &str, v0: V, v1: V, new_m: Map<String, V>)
    requires
        #[trigger] crate::ports::raftrs::shims::get_mut_found::<String, V, str>(old_m, k, v0, v1, new_m),
    ensures
        old_m.contains_key(str_key(k@)) && old_m[str_key(k@)] == v0 && new_m == old_m.insert(str_key(k@), v1),
{
    string_str_key_facts();
    broadcast use axiom_str_key_of_string, axiom_str_key_view;
}

/// `raftrs::shims::get_mut_absent` for `String` keys and a `&str`: the `String` with `k`'s characters is not stored.
pub broadcast proof fn lemma_string_get_mut_absent_str<V>(old_m: Map<String, V>, k: &str)
    requires
        #[trigger] crate::ports::raftrs::shims::get_mut_absent::<String, V, str>(old_m, k),
    ensures
        !old_m.contains_key(str_key(k@)),
{
    string_str_key_facts();
    broadcast use axiom_str_key_of_string, axiom_str_key_view;
    if old_m.contains_key(str_key(k@)) {
        assert(k.eq_spec(<String as vstd::std_specs::borrow::BorrowSpec<str>>::borrow_spec(&str_key(k@))));
    }
}

pub broadcast group group_string_keys {
    axiom_str_key_of_string,
    axiom_str_key_view,
    lemma_string_get_str,
    lemma_string_contains_str,
    lemma_string_remove_str,
    lemma_string_get_mut_found_str,
    lemma_string_get_mut_absent_str,
}

// ---- [QT13] collection's `LazyLock<Version>` statics, as functions returning the version

/// [QD3-3] `ABORT_TRANSFERS_ON_SHARD_DROP_FIX_FROM_VERSION`: a fixed version (its value stays opaque to the proofs).
pub uninterp spec fn spec_abort_fix_version() -> Version;

/// `ABORT_TRANSFERS_ON_SHARD_DROP_FIX_FROM_VERSION` (collection_ops.rs), verbatim. [QD7] It was written as
/// `Version::new(1, 16, 0)` from memory; Qdrant's own tests on the fork showed the other constant wrong (port-audit.md).
#[verifier::external_body]
pub fn abort_transfers_on_shard_drop_fix_from_version() -> (r: Version)
    ensures r == spec_abort_fix_version(),
{
    Version::parse("1.16.3-dev").expect("valid version string")
}

/// [QD19] `CREATE_CUSTOM_SHARDS_IN_INITIALIZING_STATE`: a fixed version (its value stays opaque to the proofs).
pub uninterp spec fn spec_custom_init_version() -> Version;

/// `CREATE_CUSTOM_SHARDS_IN_INITIALIZING_STATE` (collection_meta_ops.rs), verbatim. [QD7] It was written as
/// `Version::new(1, 15, 0)`; Qdrant's `create_shard_key_default_initial_state` fails on the fork with that value.
#[verifier::external_body]
pub fn create_custom_shards_in_initializing_state() -> (r: Version)
    ensures r == spec_custom_init_version(), // [QD19]
{
    Version::parse("1.14.2-dev").unwrap()
}

// ---- [QT8] plan.rs, `plan_set_shard_replica_state`: the transfers a deactivated replica takes part in (the
// contracts' vocabulary; the functions are in `iter_chains.rs`)

/// [QD3-3] A shard distribution as a map from shard to peers; a later entry for a shard replaces an earlier one, as
/// `collect` into a map does.
pub open spec fn dist_view(d: Seq<(ShardId, Vec<PeerId>)>) -> Map<ShardId, Set<PeerId>>
    decreases d.len(),
{
    if d.len() == 0 { Map::empty() } else { dist_view(d.drop_last()).insert(d.last().0, d.last().1@.to_set()) }
}

/// [QD3-3] `ShardTransfer::is_source_or_target` (deps.rs) as a spec function.
pub open spec fn spec_source_or_target(t: ShardTransfer, peer_id: PeerId, shard_id: ShardId) -> bool {
    (t.from == peer_id && t.shard_id == shard_id)
        || (t.to == peer_id && (match t.to_shard_id { Some(s) => s, None => t.shard_id }) == shard_id)
}

/// [QD3-3] The filter of `transfers_of_replica`.
pub open spec fn replica_filter(t: ShardTransfer, peer_id: PeerId, shard_id: ShardId, fixed_cancellation: bool) -> bool {
    if fixed_cancellation {
        spec_source_or_target(t, peer_id, shard_id)
    } else {
        t.shard_id == shard_id && (t.from == peer_id || t.to == peer_id)
    }
}

/// [QD3-3] The filter of `transfers_of_removed_replica`.
pub open spec fn removed_replica_filter(t: ShardTransfer, peer_id: PeerId, shard_id: ShardId, fixed_cancellation: bool) -> bool {
    if fixed_cancellation { spec_source_or_target(t, peer_id, shard_id) } else { t.from == peer_id || t.to == peer_id }
}

/// [QD3-3] `k` is the key of a registered transfer `transfers_of_replica` matches.
pub open spec fn replica_key(ts: Set<ShardTransfer>, k: ShardTransferKey, peer_id: PeerId, shard_id: ShardId, fixed_cancellation: bool) -> bool {
    exists|t: ShardTransfer| #[trigger] ts.contains(t) && spec_key(t) == k && replica_filter(t, peer_id, shard_id, fixed_cancellation)
}

/// [QD3-3] `k` is the key of a registered transfer `transfers_of_removed_replica` matches.
pub open spec fn removed_replica_key(ts: Set<ShardTransfer>, k: ShardTransferKey, peer_id: PeerId, shard_id: ShardId, fixed_cancellation: bool) -> bool {
    exists|t: ShardTransfer| #[trigger] ts.contains(t) && spec_key(t) == k
        && removed_replica_filter(t, peer_id, shard_id, fixed_cancellation)
}

/// [QD3-3] `existing` conflicts with `transfer`: another transfer (by key) of the shard that shares a peer with it.
pub open spec fn conflicts(existing: ShardTransfer, transfer: ShardTransfer) -> bool {
    spec_key(existing) != spec_key(transfer) && existing.shard_id == transfer.shard_id
        && (existing.from == transfer.from || existing.to == transfer.from || existing.from == transfer.to
            || existing.to == transfer.to)
}

/// plan.rs, `validate_transfer`: `source_key != target_key` on `Option<&ShardKey>` (the derived `PartialEq` of
/// `ShardKey` is structural equality), verbatim.
#[verifier::external_body]
pub fn opt_key_ne(a: Option<&ShardKey>, b: Option<&ShardKey>) -> (r: bool)
    ensures // [QD13-1]
        r == !((a is None && b is None) || (a is Some && b is Some && *a.unwrap() == *b.unwrap())),
{
    a != b
}

/// plan.rs, `plan_drop_shard_key` [QD19]: `resharding_shard_key == shard_key` on `&ShardKey` (as `opt_key_ne`), verbatim.
#[verifier::external_body]
pub fn shard_key_eq(a: &ShardKey, b: &ShardKey) -> (r: bool)
    ensures r == (*a == *b),
{
    a == b
}

// ---- [QT17] error messages built with `format!`, verbatim; the variant is the contract

/// state/mod.rs, `resolve_collection`.
#[verifier::external_body]
pub fn err_collection_missing(resolved: &String) -> (r: StorageError)
    ensures r is NotFound,
{
    StorageError::not_found(format!("Collection `{resolved}` doesn't exist!"))
}

/// plan.rs, `plan_create_shard_key` [QD19].
#[verifier::external_body]
pub fn err_key_on_auto(shard_key: &ShardKey) -> (r: StorageError)
    ensures r is BadRequest,
{
    StorageError::bad_request(format!(
        "Shard Key {shard_key} cannot be created with Auto sharding method"
    ))
}

#[verifier::external_body]
pub fn err_key_exists(shard_key: &ShardKey) -> (r: StorageError)
    ensures r is BadRequest,
{
    StorageError::bad_request(format!(
        "Shard key {shard_key} already exists"
    ))
}

#[verifier::external_body]
pub fn err_key_placement_empty(shard_key: &ShardKey) -> (r: StorageError)
    ensures r is BadRequest,
{
    StorageError::bad_request(format!(
        "Shard key {shard_key} placement cannot be empty"
    ))
}

#[verifier::external_body]
pub fn err_key_unknown_peers(shard_key: &ShardKey, unknown_peers: &Vec<&PeerId>) -> (r: StorageError)
    ensures r is BadRequest,
{
    StorageError::bad_request(format!(
        "Shard Key {shard_key} placement contains unknown peers: {unknown_peers:?}"
    ))
}

/// plan.rs, `plan_drop_shard_key` [QD19].
#[verifier::external_body]
pub fn err_key_drop_on_auto(shard_key: &ShardKey) -> (r: StorageError)
    ensures r is BadRequest,
{
    StorageError::bad_request(format!(
        "shard key {shard_key} cannot be removed with Auto sharding method"
    ))
}

/// plan.rs, `plan_add_peer` [QD19]: the address parsed, a failure as a service error.
#[verifier::external_body]
pub fn parse_peer_uri(uri: &str) -> (r: Result<Uri, StorageError>)
    ensures r is Err ==> r.unwrap_err() is ServiceError,
{
    uri.parse().map_err(|err| {
        StorageError::service_error(format!("failed to parse peer URI: {err}"))
    })
}

/// plan.rs, `plan_set_shard_replica_state`: the shard is missing.
#[verifier::external_body]
pub fn err_shard_missing(shard_id: ShardId) -> (r: StorageError)
    ensures r is NotFound,
{
    StorageError::not_found(format!("shard {shard_id}"))
}

/// plan.rs, `plan_set_shard_replica_state`: neither the replica nor the peer exists.
#[verifier::external_body]
pub fn err_replica_unknown(peer_id: PeerId, shard_id: ShardId, new_state: ReplicaState) -> (r: StorageError)
    ensures r is BadInput,
{
    StorageError::bad_input(format!(
        "Can't set replica {peer_id}:{shard_id} state to {new_state:?}, \
         because replica {peer_id}:{shard_id} does not exist \
         and peer {peer_id} is not part of the cluster",
    ))
}

/// plan.rs, `plan_set_shard_replica_state`: the replica is not in the expected state.
#[verifier::external_body]
pub fn err_replica_from_state(peer_id: PeerId, shard_id: ShardId, current_state: Option<ReplicaState>, from_state: Option<ReplicaState>) -> (r: StorageError)
    ensures r is BadInput,
{
    StorageError::bad_input(format!(
        "Replica {peer_id} of shard {shard_id} has state {current_state:?}, \
         but expected {from_state:?}"
    ))
}

/// plan.rs, `plan_set_shard_replica_state`: the last active replica.
#[verifier::external_body]
pub fn err_last_active(peer_id: PeerId, shard_id: ShardId) -> (r: StorageError)
    ensures r is BadInput,
{
    StorageError::bad_input(format!(
        "Cannot deactivate the last active replica {peer_id} of shard {shard_id}"
    ))
}

/// plan.rs, `plan_replica_changes`: the shard is missing.
#[verifier::external_body]
pub fn err_shard_of_collection_missing(shard_id: ShardId, collection: &str) -> (r: StorageError)
    ensures r is BadRequest,
{
    StorageError::bad_request(format!("Shard {shard_id} of {collection} not found"))
}

/// plan.rs, `plan_replica_changes`: the peer has no replica of the shard.
#[verifier::external_body]
pub fn err_no_replica(peer_id: PeerId, shard_id: ShardId) -> (r: StorageError)
    ensures r is BadRequest,
{
    StorageError::bad_request(format!("Peer {peer_id} has no replica of shard {shard_id}"))
}

/// plan.rs, `plan_replica_changes`: the removal would leave no active replica.
#[verifier::external_body]
pub fn err_must_keep_active(shard_id: ShardId, peer_id: PeerId) -> (r: StorageError)
    ensures r is BadRequest,
{
    StorageError::bad_request(format!(
        "Shard {shard_id} must have at least one active replica after removing \
         {peer_id}",
    ))
}

/// plan.rs, `plan_create_collection`: the collection exists.
#[verifier::external_body]
pub fn err_collection_exists(collection: &String) -> (r: StorageError)
    ensures r is AlreadyExists,
{
    StorageError::already_exists(format!("Collection `{collection}` already exists!"))
}

/// plan.rs, `plan_create_collection`: the node's collection limit.
#[verifier::external_body]
pub fn err_max_collections(collection: &String, max_collections: usize) -> (r: StorageError)
    ensures r is BadRequest,
{
    StorageError::bad_request(format!(
        "Can't create collection with name {collection}. \
         Max collections limit reached: {max_collections}",
    ))
}

/// plan.rs, `plan_create_collection`: an alias has the name.
#[verifier::external_body]
pub fn err_alias_exists(collection: &String) -> (r: StorageError)
    ensures r is BadInput,
{
    StorageError::bad_input(format!(
        "Can't create collection with name {collection}. \
         Alias with the same name already exists",
    ))
}

/// plan.rs, the transfer plans.
#[verifier::external_body]
pub fn err_shard_missing_bad_request(shard_id: ShardId) -> (r: StorageError)
    ensures r is BadRequest,
{
    StorageError::bad_request(format!(
        "Shard {} does not exist",
        shard_id,
    ))
}

/// plan.rs, the transfer plans.
#[verifier::external_body]
pub fn err_peer_missing(peer_id: PeerId) -> (r: StorageError)
    ensures r is BadRequest,
{
    StorageError::bad_request(format!(
        "Peer {} does not exist",
        peer_id,
    ))
}

/// plan.rs, the transfer plans.
#[verifier::external_body]
pub fn err_not_active_on_peer(shard_id: ShardId, peer_id: PeerId) -> (r: StorageError)
    ensures r is BadRequest,
{
    StorageError::bad_request(format!(
        "Shard {} is not active on peer {}",
        shard_id, peer_id,
    ))
}

/// plan.rs, the transfer plans.
#[verifier::external_body]
pub fn err_already_involved(shard_id: ShardId, from: PeerId, to: PeerId) -> (r: StorageError)
    ensures r is BadRequest,
{
    StorageError::bad_request(format!(
        "Shard {} is already involved in transfer {} -> {}",
        shard_id, from, to,
    ))
}

/// plan.rs, the transfer plans.
#[verifier::external_body]
pub fn err_target_shard_not_allowed(to_shard_id: ShardId) -> (r: StorageError)
    ensures r is BadRequest,
{
    StorageError::bad_request(format!(
        "Target shard {to_shard_id} can only be set for {:?} \
         or filtered streaming records transfers",
        ShardTransferMethod::ReshardingStreamRecords,
    ))
}

/// plan.rs, the transfer plans.
#[verifier::external_body]
pub fn err_target_shard_unset(transfer_kind: &str) -> (r: StorageError)
    ensures r is BadRequest,
{
    StorageError::bad_request(format!(
        "Target shard is not set for {transfer_kind} transfer",
    ))
}

/// plan.rs, the transfer plans.
#[verifier::external_body]
pub fn err_destination_missing(to_shard_id: ShardId) -> (r: StorageError)
    ensures r is BadRequest,
{
    StorageError::bad_request(format!(
        "Destination shard {to_shard_id} does not exist",
    ))
}

/// plan.rs, the transfer plans.
#[verifier::external_body]
pub fn err_same_shard(transfer_kind: &str, to_shard_id: ShardId) -> (r: StorageError)
    ensures r is BadRequest,
{
    StorageError::bad_request(format!(
        "Source and target shard must be different for {transfer_kind} transfer, both are \
         {to_shard_id}",
    ))
}

/// plan.rs, the transfer plans.
#[verifier::external_body]
pub fn err_destination_dead(transfer_name: &str, to: PeerId, to_shard_id: ShardId) -> (r: StorageError)
    ensures r is BadRequest,
{
    StorageError::bad_request(format!(
        "{transfer_name} shard transfer can't be started, because destination shard {}/{to_shard_id} is dead",
        to,
    ))
}

/// plan.rs, the transfer plans.
#[verifier::external_body]
pub fn err_shard_key_mismatch(source_key: Option<&ShardKey>, target_key: Option<&ShardKey>) -> (r: StorageError)
    ensures r is BadRequest,
{
    StorageError::bad_request(format!(
        "Source and target shard must have the same shard key, but they have \
         {source_key:?} and {target_key:?}",
    ))
}

/// plan.rs, the transfer plans.
#[verifier::external_body]
pub fn err_transfer_without_method(shard_id: ShardId, from: PeerId, to: PeerId) -> (r: StorageError)
    ensures r is ServiceError,
{
    StorageError::service_error(format!(
        "Shard transfer {}:{} -> {} has no method set; the coordinating peer must pick a \
         transfer method before submitting to consensus",
        shard_id, from, to,
    ))
}

/// plan.rs, the transfer plans.
#[verifier::external_body]
pub fn err_shard_doesnt_exist(shard_id: ShardId) -> (r: StorageError)
    ensures r is BadRequest,
{
    StorageError::bad_request(format!(
        "Shard {} doesn't exist",
        shard_id,
    ))
}

/// plan.rs, the transfer plans.
#[verifier::external_body]
pub fn err_replica_of_missing(to: PeerId, collection: &String, shard_id: ShardId) -> (r: StorageError)
    ensures r is BadInput,
{
    StorageError::bad_input(format!(
        "Replica {} of {collection}:{} does not exist",
        to, shard_id,
    ))
}

/// plan.rs, the transfer plans.
#[verifier::external_body]
pub fn err_replica_unexpected_state(to: PeerId, collection: &String, shard_id: ShardId, current: ReplicaState) -> (r: StorageError)
    ensures r is BadInput,
{
    StorageError::bad_input(format!(
        "Replica {} of {collection}:{} has unexpected {current:?} (expected {:?} or {:?})",
        to,
        shard_id,
        ReplicaState::PartialSnapshot,
        ReplicaState::Recovery,
    ))
}

/// `ConsensusStateMachine::plan`: the consensus-thread signals (`RequestSnapshot`, `ReportSnapshot`) are never
/// committed operations. Qdrant formats the operation into the message (`{operation:?}`); the stand-in leaves it out
/// (QS2: the operations carry opaque fields).
#[verifier::external_body]
pub fn err_internal_signal() -> (r: StorageError)
    ensures r is ServiceError,
{
    StorageError::service_error("Internal consensus signal cannot be applied as a committed operation")
}

// ---- [QT16] `Vec::extend` with a `Vec` (vstd specifies `append`): verified

#[verifier::deprecated_postcondition_mut_ref_style(false)]
pub fn extend_vec<T>(v: &mut Vec<T>, more: Vec<T>)
    ensures
        final(v)@ == old(v)@ + more@,
        final(v)@.subrange(old(v)@.len() as int, final(v)@.len() as int) == more@, // [QD3-3] the appended part
{
    let ghost m = more@;
    let mut more = more;
    v.append(&mut more);
    proof { assert(v@.subrange(old(v)@.len() as int, v@.len() as int) =~= m); }
}

// ---- [QD12-2, R5] opaque identifiers as the model's integers. `ShardKey` (a keyword or a number) and `Uuid` are
// opaque here; the model only compares them. Each has an injection into the integers (both types are countable),
// given by a function and its inverse (category 1a).

pub uninterp spec fn skey_id(k: ShardKey) -> int;

pub uninterp spec fn skey_of(i: int) -> ShardKey;

pub broadcast proof fn axiom_skey(k: ShardKey)
    ensures skey_of(#[trigger] skey_id(k)) == k,
{
    admit();
}

pub uninterp spec fn uuid_id(u: Uuid) -> int;

pub uninterp spec fn uuid_of(i: int) -> Uuid;

pub broadcast proof fn axiom_uuid(u: Uuid)
    ensures uuid_of(#[trigger] uuid_id(u)) == u,
{
    admit();
}

/// The shards listed under a key (none when the key is unknown).
pub open spec fn listed_under(m: Map<ShardKey, HashSet<ShardId>>, k: ShardKey) -> Set<ShardId> {
    if m.contains_key(k) { m[k]@ } else { Set::empty() }
}

/// [QT18] `Option<ReshardState>::clone` (the derived `Clone`), trusted to return an equal value.
#[verifier::external_body]
pub fn clone_resharding(r: &Option<ReshardState>) -> (c: Option<ReshardState>)
    ensures c == *r,
{
    r.clone()
}

// ---- [QD12-3, QT17] the resharding plans' errors that build their message with `format!`: the variant is the
// contract

#[verifier::external_body]
pub fn err_shard_key_on_auto(shard_key: &ShardKey) -> (r: StorageError)
    ensures r is BadRequest,
{
    StorageError::bad_request(format!(
        "cannot specify shard key {shard_key} on collection with auto sharding",
    ))
}

#[verifier::external_body]
pub fn err_hashring_missing(shard_key: &ShardKey) -> (r: StorageError)
    ensures r is BadRequest,
{
    StorageError::bad_request(format!(
        "{shard_key} hashring does not exist"
    ))
}

#[verifier::external_body]
pub fn err_another_resharding(current: &ReshardState) -> (r: StorageError)
    ensures r is BadRequest,
{
    StorageError::bad_request(format!(
        "another resharding is in progress:\n{current:#?}"
    ))
}

#[verifier::external_body]
pub fn err_last_shard(shard_id: ShardId) -> (r: StorageError)
    ensures r is BadRequest,
{
    StorageError::bad_request(format!(
        "cannot remove shard {} by resharding down, it is the last shard",
        shard_id,
    ))
}

#[verifier::external_body]
pub fn err_no_replica_set(shard_id: ShardId) -> (r: StorageError)
    ensures r is BadRequest,
{
    StorageError::bad_request(format!(
        "shard holder does not contain shard {} replica set",
        shard_id,
    ))
}

#[verifier::external_body]
pub fn err_resharding_stage(expected_stage: ReshardingStage, got: ReshardingStage) -> (r: StorageError)
    ensures r is BadRequest,
{
    StorageError::bad_request(format!(
        "expected resharding stage {expected_stage:?}, got {:?}",
        got,
    ))
}

#[verifier::external_body]
pub fn err_abort_committed(key: &ReshardKey) -> (r: StorageError)
    ensures r is BadRequest,
{
    StorageError::bad_request(format!(
        "can't abort resharding {key}, because read hash ring has been committed \
         already, resharding must be completed",
    ))
}

// ---- [QD12-3, QT20] `ReshardingStage`'s derived order (declaration order; Qdrant: "This enum is ordered!")

pub open spec fn stage_rank(s: ReshardingStage) -> int {
    match s {
        ReshardingStage::MigratingPoints => 0,
        ReshardingStage::ReadHashRingCommitted => 1,
        ReshardingStage::WriteHashRingCommitted => 2,
    }
}

/// `a >= b`.
#[verifier::external_body]
pub fn stage_ge(a: ReshardingStage, b: ReshardingStage) -> (r: bool)
    ensures r == (stage_rank(a) >= stage_rank(b)),
{
    a >= b
}

// ---- [QD12-3, QT21] the shard number a resharding leaves (`NonZeroU32`, opaque here). The first two panic on a
// shard id the proposer must not send (`u32::MAX` for a scale-up, 0 for a scale-down or an aborted scale-up): the
// panics are Qdrant's (its own TODOs), logged in findings.md.

/// `shard_id.checked_add(1).and_then(NonZeroU32::new).expect("cannot have more than u32::MAX shards after resharding")`.
#[verifier::external_body]
pub fn shard_number_after(shard_id: ShardId) -> std::num::NonZeroU32 {
    shard_id
        .checked_add(1)
        .and_then(std::num::NonZeroU32::new)
        .expect("cannot have more than u32::MAX shards after resharding")
}

/// [QD19] plan.rs, `plan_create_shard_key`: `a + b` on shard ids (`max_id + 1`, `base_id + idx as ShardId`),
/// verbatim. Qdrant's sum is unchecked: past `u32::MAX` it panics in a debug build and wraps in a release build. The
/// contract speaks of the sums that fit; the refinement leaves the others out (`keys.rs`, `create_key_view`).
#[verifier::external_body]
pub fn shard_id_add(a: ShardId, b: ShardId) -> (r: ShardId)
    ensures a + b <= u32::MAX ==> r == a + b,
{
    a + b
}

/// `NonZeroU32::new(shard_id).expect(msg)`.
#[verifier::external_body]
pub fn shard_number_of(shard_id: ShardId, msg: &str) -> std::num::NonZeroU32 {
    std::num::NonZeroU32::new(shard_id).expect(msg)
}

/// `a != b`.
#[verifier::external_body]
pub fn shard_number_differs(a: std::num::NonZeroU32, b: std::num::NonZeroU32) -> bool {
    a != b
}

// ---- [QD12-3, QT18] derived `Clone`s of opaque or part-opaque values, trusted to return an equal value

#[verifier::external_body]
pub fn clone_opt_shard_key(k: &Option<ShardKey>) -> (c: Option<ShardKey>)
    ensures c == *k,
{
    k.clone()
}

#[verifier::external_body]
pub fn clone_shard_key(k: &ShardKey) -> (c: ShardKey)
    ensures c == *k,
{
    k.clone()
}

#[verifier::external_body]
pub fn clone_reshard_key(k: &ReshardKey) -> (c: ReshardKey)
    ensures c == *k,
{
    k.clone()
}

// ---- the key model: the derived `Hash` and `Eq` of the map keys agree with structural equality

pub broadcast proof fn axiom_qdrant_keys()
    ensures
        #[trigger] vstd::std_specs::hash::obeys_key_model::<String>(),
        #[trigger] vstd::std_specs::hash::obeys_key_model::<ShardTransfer>(),
        #[trigger] vstd::std_specs::hash::obeys_key_model::<ShardKey>(),
        #[trigger] vstd::std_specs::hash::obeys_key_model::<JsonPath>(),
{
    admit();
}

} // verus!

// ---- [QD2] stand-ins for the machine (outside `verus!`: plain Rust the trusted bodies call)


/// `CollectionConfigDefaults::get_shard_number(1, 1)` (a stand-in).
pub fn defaults_shard_number(defaults: &CollectionConfigDefaults) -> u32 {
    1
}

/// `NodeContext::collection_config`'s body: defaults merged into a new collection's configuration (a stand-in).
pub fn node_collection_config(
    ctx: &crate::ports::qdrant::csm::NodeContext,
    op: &crate::ports::qdrant::ops::CreateCollection,
    shards: usize,
) -> Result<CollectionConfigInternal, StorageError> {
    let shard_number = std::num::NonZeroU32::new(op.shard_number.unwrap_or(shards as u32))
        .ok_or_else(|| StorageError::bad_input("`shard_number` cannot be 0"))?;
    Ok(CollectionConfigInternal {
        params: CollectionParams {
            vectors: op.vectors.clone(),
            shard_number,
            sharding_method: op.sharding_method,
            replication_factor: std::num::NonZeroU32::MIN,
            write_consistency_factor: std::num::NonZeroU32::MIN,
            read_fan_out_factor: None,
            read_fan_out_delay_ms: None,
            on_disk_payload: op.on_disk_payload,
            payload: op.payload.clone(),
            id_tracker: op.id_tracker.clone(),
            sparse_vectors: op.sparse_vectors.clone(),
        },
        hnsw_config: ctx.hnsw_index.clone(),
        optimizer_config: ctx.optimizers.clone(),
        wal_config: ctx.wal.clone(),
        quantization_config: op.quantization_config.clone(),
        strict_mode_config: op.strict_mode_config.clone(),
        uuid: op.uuid.clone(),
        metadata: op.metadata.clone(),
        created_at: op.created_at.clone(),
    })
}


