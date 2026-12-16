# Qdrant CSM: port boundary and audit

The port boundary (QD1-2, 2026-11-08), read at the pin `0dc965af`. The T ledger (transformations the port makes,
as in the earlier cases) starts in §4 with QD1-4.

## 1. The core: `lib/storage/src/content_manager/consensus_state_machine/`

| File | Lines | What | Port |
|---|---|---|---|
| `mod.rs` | 420 | `ConsensusStateMachine { state, context }`: `new`, `state`, `context`, `resync_collection`, `apply_actions`, `plan`, `plan_collection_meta`; `NodeContext` (node-local config, `shard_distribution`, `collection_config`); `Plan { actions, result }` | core |
| `action.rs` | 422 | `Action` (33 variants, plus 5 behind `staging`), `CollectionConfigDiff`, `apply_collection_config_diffs`, `LocalShardInitMode`, `TransferOutcome` | core |
| `state/mod.rs` | 70 | `ClusterState { collections, aliases, peer_address_by_id, peer_metadata_by_id, cluster_metadata, quota_config }` and its lookups (`collection`, `has_collection`, `resolve_collection`) | core |
| `state/apply.rs` | 362 | `ClusterState::apply_action`: total, map updates only | core, first (QD1-4) |
| `state/plan.rs` | 2,085 | 18 `plan_*` entry functions and their helpers (abort transfer, abort resharding, replica changes, remove peer) | core |
| `tests/` | 5,577 | proptests (`replay.rs`, `prop.rs`) and per-operation tests | not ported; run against the original, and their properties restated as theorems |

**The operations** (`ConsensusOperations`, `content_manager/mod.rs`): `CollectionMeta` (16 kinds:
`CreateCollection`, `UpdateCollection`, `DeleteCollection`, `ChangeAliases`, `Resharding`, `TransferShard`,
`SetShardReplicaState`, `CreateShardKey`, `DropShardKey`, `CreateNamedVector`, `DeleteNamedVector`,
`CreatePayloadIndex`, `DropPayloadIndex`, `Nop`, and two `staging` tests), `AddPeer`, `RemovePeer`,
`UpdatePeerMetadata`, `UpdateClusterMetadata`, `SetQuotaConfig`. `RequestSnapshot` and `ReportSnapshot` are
consensus-thread signals: `plan` refuses them.

## 2. Types the core reads from other crates

| Type | Crate | Shape | Treatment (R2, R4) |
|---|---|---|---|
| `collection_state::State` | collection | `config`, `shards: AHashMap<ShardId, ShardInfo { replicas: HashMap<PeerId, ReplicaState> }>`, `resharding: Option<ReshardState>`, `transfers: HashSet<ShardTransfer>`, `shards_key_mapping`, `payload_index_schema` | ported as a data type, maps specified |
| `ReplicaState` | collection | 11 variants | ported |
| `ShardTransfer`, `ShardTransferKey`, `ShardTransferMethod`, `ShardTransferRestart` | collection | ids, peers, `sync`, `method`, `filter` | ported; `filter` opaque |
| `ReshardState`, `ReshardKey`, `ReshardingStage`, `ReshardingDirection` | collection | small | ported |
| `CollectionConfigInternal` and its diffs | collection | large nested parameter structs | abstracted: the fields plans read (shard number, replication factor, sharding method, named vectors), the rest opaque; diffs as trusted functions with a contract (`DiffConfig`) |
| `ShardKey`, `PayloadFieldSchema`, `PayloadKeyType` | segment | keys and schemas | opaque, with equality |
| `PeerMetadata` (peer versions) | collection | `semver::Version` | opaque, with the version order `all_peers_at_version` reads |
| `AliasMapping`, `PeerAddressById`, `PeerMetadataById`, `QuotaConfig` | storage | maps | ported |
| `serde_json::Value` (cluster metadata) | serde_json | values | opaque, with `is_null` |
| `Uri` | tonic | addresses | opaque |

## 3. The host and its contracts

| Entry point | File | Role | Contract |
|---|---|---|---|
| `apply_entries` / `apply_entries_impl` | `consensus_manager.rs:378-490` | the committed-entry loop: reads the next unapplied index from `persistent`, the entry from the WAL, applies it, then `entry_applied()` | L3: in log order; a crash between the apply and `entry_applied` re-applies the entry (P1) |
| `apply_normal_entry` | `:603-618` | decode, refuse peer changes outside configuration entries, `apply_with_state_machine`, `notify_operation` | P4 |
| `apply_with_state_machine` and the cache | `consensus_manager/state_machine.rs` | `prepare_state_machine` (resync dirty collections), plan, execute each action (`apply_action` → `TableOfContent::apply_action_sync`), `finish_state_machine`; on an action error: invalidate and return the error | C1 (the executor matches `ClusterState::apply_action`); the cache coupling (roadmap §4) |
| service errors | `:438-442` | an action's service error stops consensus; the entry stays unapplied and is retried after a restart | C1 |
| user errors | `:444-451` | a rejected plan counts as applied | P1 |
| `apply_conf_change_entry` | `:494-` | peer add and remove through configuration entries, with the CSM's `AddPeer` / `RemovePeer` plans | R1 |
| `Storage` for `ConsensusManager` | `consensus_manager.rs` | raft-rs's `initial_state`, `entries`, `term`, `first_index`, `last_index`, `snapshot` | C2; lead L1 at `snapshot` |
| the Ready loop | `src/consensus.rs` (`on_ready`: `:1016`) | persist, send, apply, advance | C2 (B45: send after persist) |
| WAL, persistent state | `consensus/consensus_wal.rs`, `consensus/persistent.rs` | files | C3 (category 1b: Qdrant's own WAL and state-file code, unverified; 1a until 2026-11-10) |

## 4. T ledger

The first cut (QD1-4, 2026-11-08): `src/ports/qdrant/{deps, support_specs}.rs`, `csm/{action, state/mod, state/apply}.rs`.
`verus-1018`: 33 verified, 0 errors, 0 trigger notes. Of `apply.rs`'s 278 code lines, 227 are kept verbatim (81.7%).
The loops that moved into wrappers keep their original expressions verbatim (QT8); since QD18 (the end of this
section) those wrappers are verified loops (QT23) and no longer trusted.

| Id | Transformation | Where | Why |
|---|---|---|---|
| QT1 | serde, schemars, `Anonymize` and thiserror derives dropped | every copied type | the crate has no external dependencies |
| QT2 | `Structural` added to the derives of the enums and keys the core compares | `ReplicaState`, `ShardTransfer`, `ShardTransferKey`, `ShardTransferMethod`, resharding enums, `TransferOutcome`, `LocalShardInitMode` | `==` as structural equality for Verus (quinn's NT6) |
| QT3 | `ShardKeyMapping`'s `Deref`/`DerefMut` to its map made explicit: `.shard_key_to_shard_ids` | apply.rs `RemoveShardKey`, `RemoveShardFromKeyMapping`; the field is public in the copy | Verus does not apply user `Deref` |
| QT4 | (withdrawn in QD2: the `&str` signatures are back, as Qdrant has them; the `String`-by-`str` lookups get a key-model axiom when their callers are verified) | — | — |
| QT5 | the five `staging` actions (`#[cfg(feature = "staging")]`) left out | `Action`, `apply_action` | not in the default build |
| QT6 | library code the core calls, as trusted stand-ins | `CollectionConfigDiff::apply` (configuration merging), `vector_name_schema::{add,remove}_vector_to/from_config`, `Value::is_null` | their inputs are opaque (QS2); the fork calls the real code |
| QT7 | `debug_assert!` and `log::error!` as trusted no-op calls | apply.rs (two config-failure arms), `collection_mut` | formatting macros; release semantics |
| QT8 | iterator chains, closures and `for` over std collections moved into trusted one-line wrappers whose bodies are the original expressions; the `for` over a `Vec` loops by index in place | `CreateAndRegisterShards` (`replicas_with_state`, `extend_key_mapping`), `RemoveShardKey` (`remove_shards`), `SetTransferMethod` (`find_transfer`), `UnregisterTransfer` (`retain_other_transfers`), `UpdateAliases` (`update_aliases`) | vstd has no specs for `retain`, `find`, `extend`, `or_default`, or `for` over `HashSet`/`BTreeMap` |
| QT9 | (withdrawn in QD2: the opaque shims are `Copy`, so the original copies stay) | — | — |
| QS1 | ahash's `AHashMap` as std's `HashMap` | `deps.rs` | the same map with another hasher |
| QS2 | 28 types the core stores but never looks into, opaque (`deps.rs` `opaque!`, `support_specs.rs` `Ex*`), with `Clone` returning an equal value | configuration parts, `Uri`, `serde_json::Value`, `Version`, `ShardKey`, payload schema types, `Filter` | the model does not read them; their crates are not ours |
| QS3 | `StorageError::RateLimitExceeded`'s `Duration` as milliseconds | `deps.rs` | no `std::time` in the crate |

**Trusted base so far** (`support_specs.rs`). The key model for `String`, `ShardTransfer`, `ShardKey` and `JsonPath`
(their derived `Hash` and `Eq` agree with equality) is one admitted axiom. There are six QT8 wrappers, four QT6
stand-ins, and three QT7 macros. The wrappers carry no contracts yet; QD3 gives them their view-level contracts.

**Not in the first cut (done in QD2):** `ConsensusStateMachine`, `NodeContext`, `Plan` (mod.rs), `plan.rs`,
`apply_collection_config_diffs` and `Action::collection` (action.rs), and `resolve_collection` and
`all_peers_at_version` (state/mod.rs). All of them are QD2.

**QD2 (2026-11-08): the whole CSM compiles.** This adds `ops.rs` (the operations), `csm/mod.rs` (`ConsensusStateMachine`,
`NodeContext`, `Plan`), `csm/aliases.rs` (`apply_alias_actions`), and `plan.rs` and `apply_collection_config_diffs`
verbatim. Every function of `plan.rs`, the machine's `plan`, `apply_actions` and `resync_collection`, and
`shard_distribution` start as `external_body`: compiled, trusted, and verified one at a time (QD2-c). `verus-1018` on
all port modules: 48 verified, 0 errors, 0 trigger notes.

| Id | Transformation | Where | Why |
|---|---|---|---|
| QT10 | let chains as nested `if let`s; one with an `else` as a `match` | 14 sites in `plan.rs` (scripted, no `else` after any), `ConsensusStateMachine::plan` | Rust 2021 (quinn's T3) |
| QT11 | host-side constructors and validation left with the host | `NodeContext::from_storage_config`, `CreateCollectionOperation::new`, `UpdateCollectionOperation::new`, the `From` conversions of `collection_meta_ops.rs` | they read the node's `StorageConfig` or validate API input |
| QT12 | `CreateCollectionOperation::distribution` public (read through `distribution()` as before) | `ops.rs` | the struct is constructed in tests and by the host |
| QT13 | collection's `LazyLock<Version>` statics as plain statics | `ABORT_TRANSFERS_ON_SHARD_DROP_FIX_FROM_VERSION`, `CREATE_CUSTOM_SHARDS_IN_INITIALIZING_STATE` | no `LazyLock` of an opaque `Version` |
| QT14 | the pattern parameter `&config: &QuotaConfig` as `config` plus `let config = *config;` | `plan_set_quota_config` | Verus requires identifier parameters |
| QT15 | module paths to the port's copies (`collection::…`, `crate::types::…`, `serde_json::Value`, `vector_name_schema::…`) | `plan.rs` | the copies live in `deps.rs` and `support_specs.rs` |

**QS2, refined.** The opaque shims derive `Copy` and an order (`Version`'s order stands in for semver's on release
versions), so the original copies and comparisons compile unchanged. `OptimizersConfig` keeps the one field plans
read (`prevent_unoptimized`, in `resolve_transfer_method`), and the rest of it is opaque. `ShardingMethod` is a real
enum, because plans match on it. The methods of the copied types (`ReshardState::{new, matches, key}`,
`ShardKeyMapping`'s `Deref`, `AliasMapping::{iter, rename}`, `ShardTransfer::{is_source_or_target,
is_related_to_resharding}`, `ReplicaState::{is_partial_or_recovery, is_resharding}`) are verbatim, outside `verus!`
until their callers are verified. The `log` macros are no-ops (`ports::qdrant::log`), so `log::debug!` and the rest
keep their call sites.

**QD2-c, batch 1 (2026-11-08): verified, no longer trusted.** `transfer_by_key`, `transfer_sort_key`, `apply_actions`,
`is_last_source_of_truth` and `initial_replica_state_for_transfer`. The error constructors (`StorageError::bad_request`
and the rest) moved into `verus!`, trusted, with the variant as their contract. `verus-1018` on deps, support_specs and
plan: 33 verified, 0 errors.

| Id | Transformation | Where | Why |
|---|---|---|---|
| QT16 | a `for` over a slice by index; an `Option` closure chain (`as_ref().map(..).ok_or_else(..)?`) as a `match` | `apply_actions`, `initial_replica_state_for_transfer` | no closures or slice `for` in verified code |
| QT17 | a function that builds an error message with `format!` stays trusted, its variant its contract | `missing_transfer`; the inline `Err(StorageError::x(format!(..)))` sites move into such functions as their callers are verified | `format!` is not supported in verified code |

QT8 gained `transfer_set_find` (`transfer_by_key`) and `active_replica_peers` (`is_last_source_of_truth`).

**QD2-c, batch 2 (2026-11-08).**
- **Verified, no longer trusted:** `plan_abort_transfer`, `plan_abort_transfer_scoped` and `plan_abort_transfer_record`
  (the transfer abort K1 runs through), and `resolve_collection`. `ClusterState::{collection, has_collection}` gained
  their contracts. `ShardTransfer::is_resharding`, `ShardTransferMethod::is_resharding`, `ReshardState::key` and
  `AliasMapping::get` moved into `verus!`.
- **Each `expect("collection exists")`** in the three abort functions is now a precondition
  (`self.collections@.contains_key(collection)`), and `resolve_collection` ensures it for its callers.
- **Status.** `verus-1018` on all port modules: 68 verified, 0 errors, 0 trigger notes. 43 functions are still trusted:
  36 in `plan.rs`, 5 in the machine, 1 in `aliases.rs`, 1 in `action.rs`.

| Id | Transformation | Where | Why |
|---|---|---|---|
| QT4′ | `HashMap<String, V>` looked up by `&str`: key-model axioms that the key is the `String` with the `str`'s characters (`str_key`; `support_specs.rs`, `group_string_keys`) | every `collection(..)`, `has_collection(..)`, `aliases.get(..)` | vstd specifies borrowed lookups only for the key type itself. This replaces QT4 with Qdrant's own signatures. Trusted, category 1a |
| QT16 (more) | `Default::default()` and `..Default::default()` of the plan's scope structs written out; `actions.extend(vec)` as `extend_vec` (verified, through `Vec::append`); `actions.extend([a, b])` as two pushes | the abort functions | no spec for derived `Default` or `Vec::extend` |
| QT17 (more) | `resolve_collection`'s missing-collection error | `err_collection_missing` | `format!` |

**QD2-c, batch 3 (2026-11-08).**
- **Verified, no longer trusted:** `plan_set_shard_replica_state` (K1's variant (b) runs through it).
- **`apply_action`** now ensures the frame plans rely on: only `CreateCollection` and `DropCollection` change which
  collections exist. `collection_mut` carries the map update and leaves the other fields alone.
- **`apply_actions`** keeps the collections when its actions satisfy `keeps_collections`. The abort plans ensure that
  of what they return. So each `expect("collection exists")` after an `apply_actions` on the planned copy is
  discharged.
- **Status.** `verus-1018` on all port modules: 71 verified, 0 errors, 0 trigger notes. 35 functions of `plan.rs` are
  still trusted.

**A port error found and fixed.** `ReplicaState::is_partial_or_recovery` had been written into `deps.rs` from memory
during QD2-a, not copied. The paraphrase lacked three of the seven states Qdrant counts: `Resharding`,
`ReshardingScaleDown` and `ActiveRead`. `ShardTransferMethod::is_resharding` was also paraphrased (`matches!` for the
original `match`, the same result). Both are now verbatim. A scripted comparison of every method
`deps.rs` copies against the pinned sources finds the rest verbatim, except the two recorded changes:
`ShardTransfer::is_resharding` (QT16) and `iter_shard_ids`'s `+ '_` (QT10, Rust 2021). Only trusted code
(`validate_transfer`, still `external_body`) had called the wrong predicate.

| Id | Transformation | Where | Why |
|---|---|---|---|
| QT13 (revised) | the two `LazyLock<Version>` statics as trusted functions returning the version | `abort_transfers_on_shard_drop_fix_from_version()`, `create_custom_shards_in_initializing_state()` | a static of an opaque type cannot be built in `verus!` |
| QT18 | the derived `Clone` of `ClusterState` and `State`, written out with the same field-wise body, trusted to return an equal value | `csm/state/mod.rs`, `deps.rs` | Verus knows nothing of a derived `Clone`'s result (probed); plans clone the state to plan on a copy |
| QT19 | a trusted function may carry the `ensures` its verified callers need, checked when its body is verified | `plan_abort_resharding` (`keeps_collections`) | resharding is not in the first slice; its callers are |
| QT8 (more) | `transfers_of_replica`, `sort_transfer_keys` | `plan_set_shard_replica_state` | iterator chain with a closure; `sort_by_key` |
| QT17 (more) | `err_shard_missing`, `err_replica_unknown`, `err_replica_from_state`, `err_last_active` | `plan_set_shard_replica_state` | `format!` |

**QD2-c, batch 4 (2026-11-08).**
- **Verified, no longer trusted:** `plan_update_collection` and `plan_replica_changes` (K1's main path),
  `plan_create_collection` and `plan_delete_collection`.
- **Status.** `verus-1018` on all port modules: 81 verified, 0 errors, 0 trigger notes. 31 functions of `plan.rs` are
  still trusted.
- **Remaining for the first slice:** the transfer group, that is `plan_transfer`, `plan_start_transfer`,
  `plan_finish_transfer`, `plan_restart_transfer`, `plan_recovery_to_partial`, `validate_transfer` and
  `resolve_transfer_method`.

| Id | Transformation | Where | Why |
|---|---|---|---|
| QT8 (more) | `transfers_of_removed_replica` (its pre-fix branch matches the peer in any shard, unlike `transfers_of_replica`), `initializing_shards`, `aliases_of` | `plan_replica_changes`, `plan_create_collection`, `plan_delete_collection` | iterator chains with closures |
| QT14 (more) | `let &Change::Remove(..) = change` as `let Change::Remove(..) = changes[c]`; `collection.into()` (a `&str` into a `String`) as `collection.to_owned()` | `plan_replica_changes` | a reference pattern; no spec for `Into<String> for &str` |
| QT16 (more) | `position(..).unwrap_or(len)`, the `config_action` closure and its two `map(..).collect()`s as loops | `plan_update_collection` | closures |
| QT17 (more) | `err_shard_of_collection_missing`, `err_no_replica`, `err_must_keep_active`, `err_collection_exists`, `err_max_collections`, `err_alias_exists` | the four plans | `format!` |

**QD2-c, batch 5 (2026-11-08): the first slice is verified.**
- **Verified, no longer trusted:**
  - the transfer group: `plan_transfer`, `plan_start_transfer`, `plan_finish_transfer`, `plan_restart_transfer`,
    `plan_recovery_to_partial`, `validate_transfer`, `resolve_transfer_method`;
  - the machine: `ConsensusStateMachine::{plan, plan_collection_meta, apply_actions, resync_collection}`.
- **Status.** `verus-1018` on all port modules: 93 verified, 0 errors, 0 trigger notes.
- **Still trusted (27 functions), all outside the first slice:**
  - resharding (`plan_resharding` and its nine helpers);
  - shard keys (`plan_create_shard_key`, `plan_drop_shard_key`, `shard_ids_for_key`, `shard_belongs_to_key`);
  - named vectors and payload indexes (four plans);
  - aliases (`plan_change_aliases`, `apply_alias_actions`);
  - peers (`plan_add_peer`, `plan_remove_peer`, `plan_remove_peer_from_collection`);
  - metadata and quota (three plans);
  - `apply_collection_config_diffs` and `shard_distribution`.

| Id | Transformation | Where | Why |
|---|---|---|---|
| QT7 (more) | `debug_assert!`, `debug_assert_eq!` and `debug_assert_ne!` as `debug_check(cond, msg)` | `plan_restart_transfer`, `plan_recovery_to_partial` | formatting macros |
| QT8 (more) | `conflicting_transfer`, `shard_key_of` | `validate_transfer` | iterator chains with closures |
| QT16 (more) | `Option` closure chains (`map`, `and_then`, `copied`, `ok_or_else`) as `match`es | `validate_transfer`, `plan_finish_transfer`, `plan_recovery_to_partial` | closures |
| QT17 (more) | 14 error functions for the transfer group, plus `err_internal_signal`. Its message leaves out the formatted operation, because the operations carry opaque fields | the transfer group, the machine's `plan` | `format!` |
| QS4 | std's `Box::as_ref` specified | `support_specs.rs` | the machine reads the boxed operation through it |

**QD3-2 (2026-11-09): `apply_action` refines the model.** For every action of the first slice (`act_view` is
`Some`), and from any state inside the slice (`gate`), `view(after) == actions::apply(view(before), act_view(action))`
and the state stays inside the slice. The lemmas are in `couple.rs`: the view commutes with updating or removing a
replica, a shard or a collection, with registering a transfer, and with unregistering one by name.

| Id | Transformation | Where | Why |
|---|---|---|---|
| QT18 (more) | `ShardTransfer`'s derived `Clone` written out the same way | `deps.rs` | `RegisterTransfer` stores a clone |
| QT8 (more) | `retain_other_transfers` states std `retain`'s effect (a filter by `spec_key`) | `support_specs.rs` | `UnregisterTransfer`'s refinement needs it |

**QD3-3 (2026-11-09): the plans refine the model.** No ported line changed. The plans gained contracts and proof
blocks (ghost code, erased when compiled), and the trusted wrappers gained the `ensures` their bodies have:
- **Verified contracts.** `ClusterState::apply_actions` (the planner's) and `ConsensusStateMachine::apply_actions`: a
  sequence of slice actions refines the model's `apply_all` and keeps the `gate`. The plans of the slice's seven
  operations state their model step (`roadmap.md` QD3), and so do `plan_collection_meta` and `plan`.
  `validate_transfer`, `resolve_transfer_method`, `initial_replica_state_for_transfer`, `transfer_by_key`,
  `resolve_collection` (the alias resolution, `couple.rs` `resolve`), `AliasMapping::get` and the `ReplicaState` and
  `ShardTransfer` predicates (`is_active`, `is_partial_or_recovery`, `is_resharding`) state their result.
  `extend_vec` also states the appended part.
- **Proof blocks inside the code's control flow.** In `plan_transfer`, the `Abort` arm's expression is wrapped in a
  block that starts with a proof block. In `plan_replica_changes`, the `transfer.is_none()` branch holds one. Both
  are erased when compiled.

| Id | Transformation | Where | Why |
|---|---|---|---|
| QT8 (more) | `ensures` stating the iterator chains' results: `transfer_set_find` (std `find`), `transfers_of_replica` and `transfers_of_removed_replica` (the keys of exactly the matching transfers), `sort_transfer_keys` (a permutation: same length, same keys), `conflicting_transfer` (`None`: no conflicting transfer), `initializing_shards` (the distribution as a map, a later entry for a shard replacing an earlier one) | `support_specs.rs` | the refinement reads what these return |
| QT13 (revised) | `abort_transfers_on_shard_drop_fix_from_version()` verified (it returns `Version::new(1, 16, 0)`) | `support_specs.rs` | the premise on the fix names the version |
| QT19 (more) | `NodeContext::shard_distribution` (trusted) states that it returns the operation's distribution when there is one | `csm/mod.rs` | `CreateCollection`'s refinement |
| QS5 | `Version::new` returns `spec_version(major, minor, patch)`, an uninterpreted function; `all_peers_at_version` (trusted) returns `spec_all_peers_at_version(state, version)`, also uninterpreted | `support_specs.rs`, `csm/state/mod.rs` | both are functions of their arguments; the semver order stays opaque |

**QD4-2a (2026-11-09): P1 for a start.** No ported line changed.
- **Verified contracts.** `apply_action` states its frame for replays: only `UpdateAliases` changes the aliases, only
  the peer actions change the peers. `resolve_collection` states its rejection (the resolved name is missing).
  `validate_transfer` states exactly when it accepts an ordinary transfer (`replay.rs`, `validate_ok`).
  `plan_start_transfer` and `plan_transfer` state, at any state of the slice, when a start is accepted
  (`start_accepts`) and what it does (`start_acts`, after dropping the `Local` actions).
- **Port-owned code.** `src/ports/qdrant/replay.rs` holds the authors' test `replay_after_crash_converges`
  (`consensus_state_machine/tests/replay.rs`) as a verified function, `replay_start` (QD4-2b: `replay_transfer`,
  for start, finish and abort), and `apply_prefix`, the
  loop the test writes inline. Nothing calls them; they exist to be verified.

| Id | Transformation | Where | Why |
|---|---|---|---|
| QT8 (more) | `conflicting_transfer` also states its `Some` result (a registered transfer that conflicts) | `support_specs.rs` | `validate_transfer`'s acceptance, both directions |

**QD4-2b (2026-11-09): P1 for a finish and an abort.** No ported line changed. `plan_finish_transfer`,
`plan_abort_transfer` and `plan_abort_transfer_scoped` state exactly when they accept (the name is registered) and
their state-changing actions (`replay.rs`, `finish_acts`, `abort_acts`); `plan_abort_transfer_record` states its
actions. `couple.rs`'s `lemma_pushed`, called after every push in the plans, now also tracks the state-changing
actions and that no action touches the aliases or the peers.

**QD4-2c (2026-11-09): P1 for create and delete.** No ported line changed. `plan_create_collection` states exactly
when it accepts (`replay.rs`, `create_accepts`, a function of the state, the context and the operation) and its one
action; `plan_delete_collection` states its one state-changing action. The test functions `replay_create` and
`replay_delete` join `replay_transfer`.

| Id | Transformation | Where | Why |
|---|---|---|---|
| QS6 | `NodeContext::collection_config` (trusted) returns `spec_collection_config(context, op, shards)`, an uninterpreted function | `csm/mod.rs` | a replay plans the creation again; its acceptance must not change between two calls |

**QD4-2d (2026-11-09): P1 for the replica-state change and the removal.** No ported line changed.
`is_last_source_of_truth` states its result (`replay.rs`, `last_source_code`). `plan_set_shard_replica_state`,
`plan_replica_changes` and `plan_update_collection` state, at any state of the slice, exactly when they accept
(`set_accepts`, `remove_accepts`) and their state-changing actions (`set_acts`, `remove_acts`). The abort loops abort
at most one transfer: names are unique in a state that satisfies P2 (`couple.rs`, `lemma_code_keys_unique`,
`lemma_list_short`). The test functions `replay_set_state` and `replay_update` join the others.

| Id | Transformation | Where | Why |
|---|---|---|---|
| QT8 (more) | `active_replica_peers` states its result (each active replica's peer, once); `transfers_of_replica` states that no key repeats when no two registered transfers share a name | `support_specs.rs` | the last-source check, and the abort loop's length |
| QT19 (more) | `apply_collection_config_diffs` (trusted) states that an update naming no configuration field yields no diff and leaves the configuration as it was | `csm/action.rs` | P1 for a removal without a configuration change |
| QS5 (revised) | `spec_all_peers_at_version` takes the two peer maps it reads, not the whole state | `csm/state/mod.rs` | a crash leaves the peers as they were, so the cancellation fix still holds on replay |

**QD7 (2026-11-09): a port error found by Qdrant's own tests on the fork.** The two `LazyLock<Version>` statics
(QT13) had been written from memory as `Version::new(1, 15, 0)` and `Version::new(1, 16, 0)`. Qdrant's values are
`1.14.2-dev` (`CREATE_CUSTOM_SHARDS_IN_INITIALIZING_STATE`) and `1.16.3-dev`
(`ABORT_TRANSFERS_ON_SHARD_DROP_FIX_FROM_VERSION`). On the fork, `create_shard_key_default_initial_state` failed for a
peer at 1.14.2. Both functions are now `external_body` with Qdrant's text, `Version::parse(..)`. The fix version is
an uninterpreted constant to the proofs (`spec_abort_fix_version`), and the premise `cancellation_fixed` names it.
The port's opaque `Version` gained a `parse` stand-in (QS2). The fork uses semver's. This is the second constant or
predicate written from memory (after `is_partial_or_recovery`, batch 3). The scripted comparison of copied methods
did not cover constants; it now has to.

| Id | Transformation | Where | Why |
|---|---|---|---|
| QT13 (corrected) | the two statics as trusted functions with Qdrant's text, `Version::parse("1.14.2-dev")` and `Version::parse("1.16.3-dev")` | `support_specs.rs` | a static of an opaque type cannot be built in `verus!`; the values were wrong |
| QS2 (more) | `Version::parse` on the opaque shim: release versions as before, a pre-release just below its release | `deps.rs` | the verbatim text of the statics |

**QD5a-1 (2026-11-09): the host's driver of the CSM.** `src/ports/qdrant/host/`. `state_machine.rs` is
`lib/storage/src/content_manager/consensus_manager/state_machine.rs` at the pin: `apply_with_state_machine`,
`plan_operation`, `prepare_state_machine`, `finish_state_machine`, `invalidate_state_machine`,
`should_check_state_machine`, `CachedStateMachine`, `read_cluster_state` and `resync_collections`. Of these functions'
130 non-blank lines, 91 are kept verbatim (70.0%). The other 39 are the lock guards written as the fields they guard
(QT-H1, 17 lines), signatures (`&self`, `pub(super)`, named results), the three `for` loops (QT16), `rand` (QT-H6), and
`read_cluster_state`'s body (trusted, QT-H3). `action_applier.rs` holds the executor's contract C1, `validation.rs` the
debug-build check, and `mod.rs` the manager's fields that the driver reads, the `CollectionContainer` methods it
calls, and the theorem (`applied_one`). Not ported: the configuration-change path (`plan_operations`,
`apply_conf_change_*`, `apply_raft_conf_change`; R1), `notify_operation` (P4), and the tests module.

The CSM gained ensures that the driver needs; no ported line of the CSM changed. `ClusterState::apply_action`
states what `UpdateAliases` and `SetPeerMetadata` leave (`couple.rs`, `alias_step`, `metadata_step`).
`ConsensusStateMachine::apply_actions` states the compared part (`hview`) after the actions. `ConsensusStateMachine::new`
states its fields.

| Id | Transformation | Where | Why |
|---|---|---|---|
| QT-H1 | the locks as the consensus thread's exclusive access: `RwLock<Persistent>`, `Mutex<CachedStateMachine>` and `Arc<C>` as plain fields; the driver's `&self` methods take `&mut self`; the guards `persistent` and `cached` written as the fields they guard; `prepare_state_machine` returns `&CachedStateMachine` (a `MutexGuard`) | `host/` | Verus has no model of these locks. The cache's only other user is discovery, which only sets `needs_reload`, and the invariant allows a reload at any point (host.md §2) |
| QT-H2 | the manager keeps the three fields the driver reads; `CollectionContainer` declares the three methods the driver calls | `host/mod.rs` | the rest belongs to the host |
| QT-H3 | `Persistent` opaque; the bodies of `read_cluster_state` and `apply_action` (`apply_action_impl`) stay with the host, trusted, under contract C1 | `host/` | they read and write the ToC and the persistent files |
| QT-H4 | `take_dirty_collections` returns a `Vec` (upstream a `BTreeSet`), and `resync_collections` iterates it by index | `host/` | verified code cannot iterate a `BTreeSet` |
| QT-H5 | visibility: the `pub(super)` items, and the private fields of the manager and the cache, public | `host/` | the theorem in `host/mod.rs` names them |
| QT-H6 | `validation::compare` trusted, its result unconstrained; `should_check_state_machine` trusted, without `\|\| rand::random_ratio(1, 100)` | `host/` | the crate has no `rand`; on a report the driver only marks the cache for reloading |
| QT16 (more) | the driver's three `for` loops by index | `state_machine.rs` | no slice or iterator `for` in verified code |
| QT17 (more) | the debug-build `panic!` as `diverged_panic`; its message gives the operations by count | `state_machine.rs` | `format!`; the port's operation types derive no `Debug` |
| QT18 (more) | the derived `Clone` of `Action` (33 variants, trusted) and of `PeerMetadata` (verified) written out | `csm/action.rs`, `deps.rs` | the executor gets `action.clone()`; `SetPeerMetadata` stores a clone |
| QS7 | `update_aliases` (trusted) returns `spec_update_aliases(aliases, remove, set)`, an uninterpreted function | `support_specs.rs` | the cache and storage apply the same alias action to the same aliases |
| QS8 | std's `slice::from_ref`, already specified in the Timely shims, is used here | `src/ports/timely/shims.rs` | `finish_state_machine` takes one-element slices |

Contracts the driver takes (gate-condition taxonomy):

| Contract | Category | Where |
|---|---|---|
| C1: storage executes an action of the first slice as `ClusterState::apply_action` executes it; a failed action took effect whole or not at all; `read_cluster_state` returns storage | 1b (the collection and persistent-state code) | `action_applier.rs`, `read_cluster_state` |
| the node's context does not change, and `node_context` returns it | 1b | `CollectionContainer::node_context` |
| D1: no collection is dirty (only a partial snapshot recovery marks one) | 3a | `CollectionContainer::take_dirty_collections` |

**QD5a-2 (2026-11-09): the retry.** No ported line changed. The replay lemmas (`replay.rs`) also state the replay's
shape; `ConsensusStateMachine::plan` and `plan_collection_meta` state P1's accepted-iff condition and state-changing
actions for the seven operations; `plan_create_collection` states that its plan touches neither the aliases nor the
peers; `plan_operation` and `apply_with_state_machine` carry the contract to storage (`retried_one`). New port-owned
code: `host/retry.rs`, the verified retry loop. No new trusted code and no new contract.

**QD5a-3 (2026-11-09): the operations the model does not see.** Seven plan functions that were trusted are now
verified: `plan_set_quota_config`, `plan_update_peer_metadata`, `plan_update_cluster_metadata`,
`plan_create_payload_index`, `plan_drop_payload_index`, `plan_create_named_vector`, `plan_delete_named_vector`. Each
states that its plan is local (`couple.rs`, `all_local`). `plan_update_collection` states the same for an update with
no replica change, and `ConsensusStateMachine::plan` states it for every `local_op`.

| Id | Transformation | Where | Why |
|---|---|---|---|
| QT6 (more) | `value.is_null()` as `json_is_null(value)` | `plan_update_cluster_metadata` | the opaque `JsonValue`'s method is outside `verus!` |
| QT14 (more) | `key.into()` (a `&str` into a `String`) as `key.to_owned()` | `plan_update_cluster_metadata` | no spec for `Into<String> for &str` |
| QT19 (more) | `plan_change_aliases` (trusted) states that its plan is local, none or one `UpdateAliases` | `plan.rs` | its iterator chains collect into a `BTreeMap` and a `BTreeSet`, which verified code cannot build |

**QD5b (2026-11-09): the responses.** `host/entry.rs` holds `apply_normal_entry` from `consensus_manager.rs`. Every
line is kept except `entry.try_into()?` (QT-H8). `notify_operation` (`state_machine.rs`) is trusted (QT-H9).

| Id | Transformation | Where | Why |
|---|---|---|---|
| QT-H1 (more) | `apply_normal_entry` and `notify_operation` take `&mut self` | `host/` | as the rest of the driver |
| QT-H7 | `ConsensusManager::responses`, a port-owned ghost field: the results handed to the notifier | `host/mod.rs` | IOMatch's output record (P4) |
| QT-H8 | `entry.try_into()?` (`TryFrom<&RaftEntry>`, `serde_cbor::from_slice`, its error converted into a service error) as the trusted `operation_of_entry(entry)?`; `RaftEntry` is the raft-rs port's `Entry` | `host/entry.rs` | no spec for the blanket `TryInto` or for serde_cbor |
| QT-H9 | `notify_operation` trusted: the notifier (`on_consensus_op_apply`, broadcast senders behind a lock) stays with the host; its contract records the result in `responses` | `host/state_machine.rs` | the channels and the lock are external |
| QT18 (more) | `StorageError`'s derived `Clone` written out (16 variants, trusted) | `deps.rs` | the driver hands the notifier a clone of the result |
| QS9 | `result.clone()` as the trusted `clone_result(&result)` (std's `Result::clone` for `StorageResult<bool>`: an equal value) | `host/entry.rs`, `support_specs.rs` | the driver hands the notifier a clone of the result. A crate-wide specification of `Result::clone` (the first form, at 00e2f47b) pushed smoltcp's `process_payload` past its rlimit in the gate |

C1 gains one clause: the applier reports every failure as a service error (`action_applier.rs` wraps the others).
`make_portcheck.sh` leaves out `host/entry.rs`, which names the raft-rs port's `Entry`; the host is not mounted in the
fork.

**QD5c-1 (2026-11-09/10): the node's history and the apply loop.** `ConsensusManager` gains the history
(`log`, port-owned ghost: one segment per applied committed operation, and the starting view) and the WAL.
`apply_normal_entry` appends the segments. `host/entry.rs` ports `apply_entries` and `apply_entries_impl`: 61 of 87
non-blank lines are kept verbatim (70.1%). `host/entry_queue.rs` ports `EntryApplyProgressQueue` (`new`, `current`,
`applied`).

| Id | Transformation | Where | Why |
|---|---|---|---|
| QT-H1 (more) | `Mutex<ConsensusOpWal>` as a plain field; `persistent.read()` / `.write()` as the field | `host/` | as before |
| QT-H2 (more) | the diagnostics dropped: `Instant::now()`, `applied_log.record(..)` | `apply_entries_impl` | they change nothing the theorem reads |
| QT-H3 (more) | `Persistent` exposes `apply_progress_queue` (the rest stays opaque); `save` and `save_if_dirty` trusted (C3); `ConsensusOpWal` opaque, `entry` trusted (C3); the applied cluster state reads the persistent state's other fields | `host/mod.rs` | file I/O |
| QT-H7 (more) | `ConsensusManager::log`, a port-owned ghost field: the history and its starting view | `host/mod.rs` | the framework's log |
| QT-H10 | `anyhow::Result<bool>` as `StorageResult<bool>`: `.context(..)` dropped, `anyhow!(..)` as a service error (`err_unexpected_entry_type`, QT17) | `apply_entries`, `apply_entries_impl` | no anyhow in verified code; every such error stops consensus, as a service error does |
| QT-H11 | the queue's serde derives dropped | `host/entry_queue.rs` | not in the crate |
| QT-H12 | `if let Some((current_index, _)) = &mut self.0 { *current_index += 1; }` as a match that rebuilds the pair | `EntryApplyProgressQueue::applied` | no mutable borrow into a tuple |
| QT-H13 | `apply_conf_change_entry` trusted, its contract keeps the node's context, the WAL, the history and the queue | `host/entry.rs` | configuration changes are not in QD5 (R1) |

`make_portcheck.sh` now leaves the whole host out (it names the raft-rs port's `Entry`, `EntryType`, `RawNode` and
`Storage`); the host is not mounted in the fork, and Verus's run type-checks it.

**QD5c-3 (2026-11-10): P3's determinism.** No ported line changed except the derive below. New port-owned files:
`agree.rs`, `host/p3.rs`.

| Id | Transformation | Where | Why |
|---|---|---|---|
| QT2 (more) | `PeerMetadata` derives `Structural` | `deps.rs` | the metadata plan's `==` must mean equality |
| QT8 (more) | `aliases_of` (trusted) states its result: the aliases naming the collection | `support_specs.rs` | a deletion's alias effect |
| QT19 (more) | `plan_change_aliases` (trusted) returns `spec_plan_change_aliases(aliases, collection names, op)`, an uninterpreted function, and only `UpdateAliases` actions | `plan.rs`, `couple.rs` | P3: two peers compute the same alias change |
| QS6 (revised) | `NodeContext::collection_config` (trusted) returns `spec_collection_config(ctx_shared(context), op, shards)`: not a function of `peer_id` | `csm/mod.rs` | L5: it reads the defaults, the WAL, optimizer, HNSW and payload settings |
| QS7 (revised) | `update_aliases` (trusted) is stated: the aliases in `remove` removed, then those in `set` set (`spec_update_aliases`, now open) | `support_specs.rs` | a deletion's alias effect |

Contracts P3 adds (gate-condition taxonomy):

| Contract | Category | Where |
|---|---|---|
| R-Agree: two peers' WALs hold the same entry at every index both queued for application (raft-rs's state machine safety, through Qdrant's `on_ready` order) | 2: a correct Raft and Ready loop meet it; the raft-rs port's output contract on a Ready's committed entries, which would discharge it, is open (3a until 2026-11-10) | `host/p3.rs`, `theorem_p3` |
| [QD9] The committed log (R-Agree as a node): consensus gives every peer the operation of one committed sequence at each index (`committed_ok`: its log certified as the apply layer's committed log, the per-call guarantees) | 2, as R-Agree | `host/dist_bridge.rs` |
| L5: every peer has the same `NodeContext` except `peer_id` | 2 (the operator's configuration) | `theorem_exec_qdrant`: a peer's agreement log is bound to `ctx_shared` of its context, the configuration's one constant (`theorem_p3` until QD9) |
| B45, B30: the host persists before it sends, batching off | 3b (D2): they mask raft-rs's findings, counted in raft-rs's row; Qdrant's host sends first and batches (3a until 2026-11-10) | host.md §3 |
| a fixed peer set, no configuration change in range (R1) | 3a | `no_conf_changes` |
| no restart, no snapshot install | 3a | host.md §3 |

**QD5d (2026-11-10): the partial snapshot recovery, grouped (paper §4).** No ported line changed. New port-owned file:
`host/events.rs`. [QD10, 2026-11-17] The file now holds the model-level protocol `MP` and the log's reading as a
ticket history of the library; the case's own grouping is removed (roadmap §11). No ported line changed.

| Id | Transformation | Where | Why |
|---|---|---|---|
| QT-H7 (more) | `ConsensusManager::events`, a port-owned ghost field: the node's event log (writes, the environment's writes, closes) and its starting compared part | `host/mod.rs` | the paper's log, at write granularity |
| QT-H2 (more) | `CollectionContainer::collection_state` and `spec_collections`: the ToC's collections are part of the applied state (`applied` now open, `applied_rest` uninterpreted) | `host/mod.rs` | the resynchronization of dirty collections |
| QT-H7 (more) | [QD9, 2026-11-17] `ConsensusManager::agree`, a port-owned ghost field (`host/agreement.rs`, `AgreeLog`): the peer's agreement log behind the library's handle (`GLog`), its receive record (`GHist`) and the flag `live` (a guarded resource that only falls) | `host/mod.rs` | the node of the apply layer's distributed spec (roadmap §10); ghost and tracked fields only |
| QT-H9 (more) | [QD9] `notify_operation` also requires `reply_recorded`: while the agreement log is live, the answer is its last segment's send | `host/state_machine.rs` | the send interface of the agreement log (obligation 3); the notifier's body stays with the host |
| QD9 lines | `apply_normal_entry`: one ghost block before the notification (the `Apply` segment through `al_apply`, or the flag's fall) and one proof block after it; `apply_entries` / `apply_entries_impl`: three contract clauses and three loop invariants; every other `&mut self` function of the driver: one frame clause (`agree` unchanged) | `host/entry.rs`, `host/state_machine.rs`, `host/action_applier.rs` | no executable statement changed |
| QT-H7 (QD11, 2026-11-17) | one ghost log: `ConsensusManager::log` and `ConsensusManager::agree` removed; `events` gains the peer's index; `Seg` gains the result (`r`); the close is recorded for every application, before the notification | `host/mod.rs`, `host/entry.rs` | roadmap §12; ghost only |
| QT-H9 (QD11) | `notify_operation` requires the log's last record to be this application's close with this operation and result (one condition in place of SB-1's on the history and QD9's `reply_recorded`) | `host/state_machine.rs` | the send interface on the one log |
| QT-H13 (QD11) | `apply_conf_change_entry`'s trusted contract keeps the node's log (`events`) whole; before, the history, the agreement log and the event log's start | `host/entry.rs` | the same content on the one log; the log's growth across `apply_entries` becomes unconditional |
| QT-H9 (QD14) | `notify_operation` is verified: its body, the stand-in `unimplemented!`, becomes a call of the new trusted `host_notify(operation, result)` (the notifier, a forwarding call with no contract) and the send record's crossing; the equation on `responses` (now an `IoRec`) is proved, no longer assumed | `host/state_machine.rs` | the send wrapper (contract-framework §8.5); what stays trusted is the forwarding call |
| QT-H8 (QD14) | `apply_normal_entry`'s `operation_of_entry(entry)?` spelled out as a `match` whose `Err` arm returns `Err(e)` (the same `StorageError`, so `?`'s conversion is the identity), so that the receive record crosses before that return | `host/entry.rs` | T3 |
| QT-H13 (QD14) | `apply_conf_change_entry`'s trusted contract also keeps the receive record (`recvd`): a configuration change is the consensus layer's, no message of the apply layer. It does not say the responses stay: upstream's configuration change answers an `AddPeer`'s submitter itself (outside the port's record, R1) | `host/entry.rs` | ghost frame on a trusted function |

Contracts:

| Contract | Category | Where |
|---|---|---|
| C4: the partial snapshot recoveries that ran while the consensus thread was in an executor call (`env_ops`), observed at that call's lock boundary; each writes only what the compared part does not keep (C1's contract already allows those writes) | 2 (the environment; checked against the upstream code, host.md §4) | `host/mod.rs`, the driver |
| C1 (more): `collection_state` returns the collection's applied state | 1b | `CollectionContainer` |
| D1 (removed): dirty collections are now in scope | — | `take_dirty_collections` has no contract |

A Verus note: `axiom_str_key_of_string` did not fire through its broadcast group in `resync_collections` and is
instantiated by hand there.

**QD12 (2026-11-18): resharding.** The five resharding plans, `plan_resharding`, `check_resharding_state` and
`plan_abort_resharding_up` are verified; they were trusted since QD2-c. New port-owned file: `reshard.rs`. The
executable changes are the transformations below; no branch, check or action changed.

| Id | Transformation | Where | Why |
|---|---|---|---|
| QT3 (more) | `state.shards_key_mapping.contains_key(..)` and `.get(..)` reach the field `shard_key_to_shard_ids` directly | the start, the finish, `plan_abort_resharding_up` | no `Deref` on the mapping in verified code |
| QT8 (more) | the filter of the other shards' ids (`other_shard_ids`) and the filter, collect and sort of the related transfers (`related_transfers`) are trusted helpers with the chains verbatim | `plan.rs` | iterator chains with closures |
| QT8 (more) | `plan_restore_resharding_replicas` keeps its two loops over hash maps, trusted, behind a contract that says what they list (`restore_listing`: one activation for every replica to give back, nothing else, in some order) | `plan.rs`, `reshard.rs` | no verified iteration over a hash map; the proof shows the listed activations are the model's restore |
| QT10 (more) | let chains nested | the start, the finish, the abort, `plan_abort_resharding_up` | as before |
| QT16 (more) | `.unwrap_or_default()` on the sharding method as a match (the default is `Auto`); `AbortReshardingScope::default()` with its fields written out; `actions.extend(..)` as `extend_vec`; `for transfer in transfers` by index; `collection.into()` as `collection.to_string()`; a returned `vec![..]` or `match` bound to a name (and, QD12-5f, the removals' plan in `plan_update_collection` before it is appended); the new collection's `shards_key_mapping: Default::default()` as the empty mapping written out | `plan.rs` | Verus-rejected syntax, or a value the proof must name |
| QT17 (more) | seven errors built with `format!` as trusted constructors (`err_shard_key_on_auto`, `err_hashring_missing`, `err_another_resharding`, `err_last_shard`, `err_no_replica_set`, `err_resharding_stage`, `err_abort_committed`), same messages | `support_specs.rs` | `format!`; the variant is the contract |
| QT18 (more) | the derived `Clone` of `Option<ShardKey>`, `ShardKey`, `ReshardKey` and `Option<ReshardState>` as trusted functions that return an equal value; `ReshardState::key` trusted with its result stated | `support_specs.rs`, `deps.rs`, `apply.rs` | opaque fields |
| QT19 (removed) | `plan_abort_resharding`'s `keeps_collections` clause is proved | `plan.rs` | the function is verified |
| QT20 | `stage >= ReadHashRingCommitted` (the derived order of `ReshardingStage`) as the trusted `stage_ge`, stated by the declaration order | `support_specs.rs` | no derived `PartialOrd` in verified code; Qdrant: "This enum is ordered!" |
| QT21 | the shard number computations as trusted helpers with the expressions verbatim: `shard_number_after` (`checked_add(1).and_then(NonZeroU32::new).expect(..)`), `shard_number_of` (`NonZeroU32::new(..).expect(..)`), `shard_number_differs` (`!=`) | `support_specs.rs` | `NonZeroU32` is opaque here. The two `expect`s can panic (shard id `u32::MAX` on a scale-up; 0 on a scale-down's finish or a scale-up's abort, auto sharding): the panics are Qdrant's, with its own TODOs, and are logged, not proved absent |
| QT22 | `source_key != target_key` on `Option<&ShardKey>` as the trusted helper `opt_key_ne` (the expression verbatim), its result bound to a name (`differ`); `shard_key_of` gains a contract (std `find`) | `validate_transfer`, `support_specs.rs` | `ShardKey` is opaque here: its derived `PartialEq` is structural equality (QD13-1) |
| QS10 | `ShardKey` and `Uuid` are opaque; their views into the model's integers are uninterpreted injections (`skey_id`/`skey_of`, `uuid_id`/`uuid_of`, one axiom each) | `support_specs.rs` | the model only compares them (decision R5) |

Contracts QD12 adds (gate-condition taxonomy):

| Contract | Category | Where |
|---|---|---|
| `replicas_with_state` returns every listed peer in the given state; `extend_key_mapping` adds the shards' ids to the key's list and leaves the other keys alone | 1b | `support_specs.rs` (`CreateAndRegisterShards` in `apply_action`) |
| `ReshardState::new` builds the record at stage `MigratingPoints`; `matches` is equality of the key's five fields | 1b | `deps.rs` |
| `plan_restore_resharding_replicas` lists exactly the activations of the replicas to give back | 1b | `plan.rs` (`restore_listing`) |
| `related_transfers` returns registered transfers with the resharding method | 1b | `plan.rs` |
| R3: a new scale-up names a shard that does not exist; a new scale-down names a shard on the ring it shrinks | 2 (the proposer) | `couple.rs` (`start_wf`) |
| R2: a finished scale-up leaves the new shard a source of truth; a dropped shard is named by no transfer | premise, lead (`findings.md`) | `couple.rs` (`finish_wf`, `abort_wf`) |
| the sharding method (R4): `CollectionConfigDiff::apply`, `add_vector_to_config` and `remove_vector_from_config` keep it; `NodeContext::collection_config` gives a new collection the operation's (QS6, more) | 1b | `csm/action.rs`, `support_specs.rs`, `csm/mod.rs` |
| P1's scope for a replica-state change: no resharding is in progress when a replica is deactivated (the refinement has no such premise since QD12-4b) | 3a | `couple.rs` (`quiet_for`), `replay.rs` (`meta_p1_scope`) |
| `ReplicaState::is_resharding` states its result (verified) | — | `deps.rs` |
| C1 (the executor's contract, `host/action_applier.rs`) is restated in the wide scope: an action in `act_view_w` applies as `hstep` says, moves included (QD12-5) | 1b | `host/action_applier.rs` |
| `related_transfers` (trusted) lists exactly the registered transfers related to the resharding, but the skipped one (`related_listing`) | 1b | `plan.rs` |
| a removed or deactivated replica takes part in no move, or in moves (with or without an ordinary transfer, QD12-5h), on a cluster with the cancellation fix; or it is deactivated in a resharding state and its moves all belong to the resharding in progress (QD12-5g; QD12-5e/5f: exactly one move; QD12-5d: in none; before: no move registered at all) | 3a | `couple.rs` (`touch_free`, `touch_ok`, `touch_related`, `touched_dead`) |
| P1's scope: no move is registered | 3a | `replay.rs` (`meta_p1_scope`, `calm`) |
| `transfers_of_replica` (trusted): its no-repeat clause is stated of the matching transfers (two moves may share a name) | 1b | `support_specs.rs` |
| `plan_set_shard_replica_state` verifies at the default resource limit (QD18; `rlimit(80)` from QD17-4a, a fourth case in the loop's invariant, then `rlimit(40)`): its loop's invariant, what its end needs from before the loop, and its postcondition for an accepted change are opaque (`set_loop_inv`, `set_exit_facts`, `set_post_ok`); only the loop's body and the two lemmas of the plan's end reveal them | — | `plan.rs` |
| `set_keeps`, `rs_free` (premises) and `rs_next` (agreement) are opaque: only the plans' proofs reveal them, so the host's proofs do not unfold the resharding steps | — | `couple.rs`, `agree.rs` |

**QD17 (2026-12-02/03): P1 for resharding and moves.** No ported line changed. The plans gained contracts and proof
blocks only: the five resharding plans, `plan_transfer` and the abort plans, `plan_set_shard_replica_state`,
`plan_replica_changes`, `plan_update_collection`; `ConsensusStateMachine::plan` and `plan_collection_meta` state the
four kinds in one form; `plan_operation` and `apply_with_state_machine` carry it to storage (`retried_w`). New
port-owned files: `replay_rs.rs` (the replay tests by trajectory), `wide.rs` (the one form, the retry lemma); new
port-owned function: `host/retry.rs`, `apply_until_done_w`. No new trusted code and no new trusted contract.

| scope or premise added | category | where |
|---|---|---|
| `rmove`: a resharding transfer has `sync: true`, as Qdrant builds it (`src/common/collections.rs`); then a move's name determines its transfer (QD17-4a) | 3a | `couple.rs` (`rmove`, `lemma_move_name`) |
| P1 with moves registered, a resharding's abort and a move's abort: the resharding's key fits the sharding method (a clause of P2 no action of an abort touches) | premise | `reshard.rs` (`rs_pre`, `mv_pre`, `fit`) |
| the same, an operation on a move: a shard is under one key; a start's destination, if in a transfer state, is in this resharding's (L9 for a move) | premise | `reshard.rs` (`mv_pre`) |
| the same, a deactivation or a removal: no ordinary transfer in the collection (the first premise); the replica in at most one move, which is aborted, and then not on the shard a scale-up fills (the second premise; L13, L14); the cancellation fix on every peer where a move names the replica (always, for a removal) | premise, 3a | `reshard.rs` (`set_pre`, `set_one`, `set_needs_fix`, `rm_pre`) |
| the same, a removal that aborts a move: the abort does not make the removed replica its shard's last source of truth (fails only at a state P2 excludes) | premise | `reshard.rs` (`rm_stable`) |


**QD18 (2026-12-14/15): the iterator chains verified.** The twenty helpers that kept Qdrant's `filter`/`find`/`retain`/
`map`/`collect` expressions and its `for` loops over hash tables in trusted bodies (QT8) are verified against their
contracts. Verus rejects a closure in an iterator adaptor, so each chain is written as a loop with the same result
(QT23); the loops over hash tables run over std's own iterators (`iter`, `keys`, `values`), whose items vstd specifies,
so the order is the table's, as before. Where the result is a `Vec`, its order is the iteration order, as `collect`
gives it. The two sorts are std's, called as upstream calls them, by vstd's specification of `sort_by_key` and
`sort_unstable`. No contract was weakened; four were added or strengthened (below). The fifteen helpers that were in
`support_specs.rs` moved, with the lemmas about the iterators' items, into the new port-owned file `iter_chains.rs`
(`support_specs.rs` re-exports it, so no caller changed); the five of `plan.rs` stay there.

`apply_entries_impl` verifies at Verus's default resource limit (its `rlimit(60)` is gone; no other change).
So does `plan_set_shard_replica_state` (its `rlimit(80)` is gone), in two steps; no executable line and no clause
of its contract changed. First, two of its listing proofs moved into lemmas (`lemma_involving_listed`,
`lemma_touch_listed`): from about 60 million resource units to about 36 million, of which the body's one query took
about 34 (the default allows 30 a query). Second, the proof of the plan's end left the body. The body's query had
the facts of every path before the loop, the loop's invariant and the four cases of the last proof block (`slice`,
`tm`, `p4`, `rs`) in one context. Now:

- the loop's invariant is one opaque predicate, `set_loop_inv`, over the state, the actions so far and the proof's
  ghost values (`SetGhost`, in `couple.rs`, holds those the loop leaves alone); the loop's body reveals it, the code after the loop
  does not;
- what the plan's end uses from before the loop (the change passed Qdrant's checks, what the flags `took`, `rs`,
  `tm`, `one4` stand for, the actions before the loop and their crash points in P1's wide case) is a second opaque
  predicate, `set_exit_facts`, proved once before the loop;
- the postcondition for an accepted change is a third, `set_post_ok` (the clauses of the `ensures`, word for word,
  for an `Ok` of a given list);
- `lemma_set_dead` (a deactivation, after the loop) and `lemma_set_live` (any other change) prove `set_post_ok` for
  the actions so far with the last action added; they hold the former last proof blocks. The body calls them before
  the last `push` and reveals `set_post_ok` after it.

Measured (Verus 0.2026.12.11, runs of the module): the body 18.7 million resource units in its two queries
together, `lemma_set_dead` 3.6, `lemma_set_live` 0.6. The body's figure moves with the file's other content: 20.6
and 21.6 in two runs of an earlier form of the same proof, and 27.8 in a run with three probe copies of the
function in the file, where the body's first query took about 21 and the loop's the rest.

| Id | Transformation | Where | Why |
|---|---|---|---|
| QT23 | `peers.iter().map(\|&peer_id\| (peer_id, init_state)).collect()` → a new map, then `while i < peers.len() { let peer_id = peers[i]; r.insert(peer_id, init_state); i += 1; }` | `replicas_with_state` (`iter_chains.rs`, as the next fourteen) | closure in `map`; `collect` into a map |
| QT23 | `mapping.entry(shard_key.clone()).or_default().extend(shards.iter().map(\|&(shard_id, _, _)\| shard_id))` → `let shard_ids = mapping.shard_key_to_shard_ids.entry(shard_key.clone()).or_insert(HashSet::new());` then `while i < shards.len() { let (shard_id, _, _) = &shards[i]; shard_ids.insert(*shard_id); i += 1; }` | `extend_key_mapping` | vstd specifies `or_insert`, not `or_default` (the default set is the empty one); closure in `map`; no `extend` |
| QT23 | `for shard_id in shard_ids { shards.remove(shard_id); }` → `for shard_id in shard_ids.iter() { shards.remove(shard_id); }` | `remove_shards` | vstd specifies `HashSet::iter`, not `IntoIterator for &HashSet` |
| QT23 | `transfers.iter().find(\|transfer\| key.check(transfer)).cloned()` → `for transfer in transfers.iter() { if key.check(transfer) { return Some(transfer.clone()); } } None` | `find_transfer` | closure in `find` |
| QT23 | `transfers.retain(\|transfer\| !key.check(transfer))` → `for transfer in transfers.iter() { if key.check(transfer) { dropped.push(transfer.clone()); } }`, then `while i < dropped.len() { transfers.remove(&dropped[i]); i += 1; }` | `retain_other_transfers` | no specification of `retain`; a set cannot lose elements while it is iterated, so the matching transfers are cloned first (at most one has the key in a state the gate admits) |
| QT23 | `for alias in remove { aliases.remove(alias); } for (alias, collection) in set { aliases.insert(alias.clone(), collection.clone()); }` → the same two loops over `remove.iter()` and `set.iter()` | `update_aliases` | vstd specifies `BTreeSet::iter` and `BTreeMap::iter`, not `IntoIterator` for the references |
| QT23 | `transfers.iter().find(\|transfer\| transfer.key() == key)` → `for transfer in transfers.iter() { if transfer.key() == key { return Some(transfer); } } None` | `transfer_set_find` | closure in `find` |
| QT23 | `replicas.iter().filter_map(\|(&peer_id, &state)\| state.is_active().then_some(peer_id)).collect()` → `for (peer_id, state) in replicas.iter() { if state.is_active() { r.push(*peer_id); } }` | `active_replica_peers` | closure in `filter_map` |
| QT23 | `transfers.iter().filter(\|transfer\| { if fixed_cancellation { transfer.is_source_or_target(peer_id, shard_id) } else { transfer.shard_id == shard_id && (transfer.from == peer_id \|\| transfer.to == peer_id) } }).map(ShardTransfer::key).collect()` → `for transfer in transfers.iter() { let keep = if fixed_cancellation { .. } else { .. }; if keep { r.push(transfer.key()); } }` (the condition verbatim) | `transfers_of_replica` | closure in `filter` |
| QT23 | the same chain with the pre-fix branch `transfer.from == peer_id \|\| transfer.to == peer_id` → the same loop | `transfers_of_removed_replica` | closure in `filter` |
| QT23 | `distribution.into_iter().map(\|(shard_id, peers)\| { let replicas = peers.into_iter().map(\|peer_id\| (peer_id, ReplicaState::Initializing)).collect(); (shard_id, ShardInfo { replicas }) }).collect()` → `for (shard_id, peers) in distribution { let mut replicas = HashMap::new(); for peer_id in peers { replicas.insert(peer_id, ReplicaState::Initializing); } r.insert(shard_id, ShardInfo { replicas }); }` | `initializing_shards` | closures in `map`; `collect` into maps (a later entry for a shard replaces an earlier one in both forms) |
| QT23 | `aliases.collection_aliases(collection).collect()`, with `collection_aliases` = `self.0.iter().filter(move \|&(_, target)\| target == collection_name).map(\|(alias, _)\| alias.clone())` → `for (alias, target) in aliases.0.iter() { if target.as_str() == collection { r.insert(alias.clone()); } }` | `aliases_of` | closures in `filter` and `map`; `String == str` as `as_str() == ` |
| QT23 | `transfers.iter().filter(\|existing\| existing.key() != transfer.key() && existing.shard_id == transfer.shard_id).find(\|existing\| existing.from == transfer.from \|\| existing.to == transfer.from \|\| existing.from == transfer.to \|\| existing.to == transfer.to)` → `for existing in transfers.iter() { if <the filter's condition> { if <the find's condition> { return Some(existing); } } } None` | `conflicting_transfer` | closures in `filter` and `find` |
| QT23 | `mapping.iter().find(\|(_, shard_ids)\| shard_ids.contains(&shard_id)).map(\|(key, _)\| key)` → `for (key, shard_ids) in mapping.shard_key_to_shard_ids.iter() { if shard_ids.contains(&shard_id) { return Some(key); } } None` | `shard_key_of` | closures in `find` and `map` (and QT3) |
| QT23 | `transfers.sort_by_key(\|&key\| (key.shard_id, key.to_shard_id, key.from, key.to))` → the same call with the closure's parameter typed and its result stated: `\|key: &ShardTransferKey\| -> (k: ..) ensures k == (key.shard_id, key.to_shard_id, key.from, key.to) { .. }` | `sort_transfer_keys` | a closure passed to a specified function carries its contract; no pattern parameter |
| QT23 | `shard_ids.into_iter().filter(\|&id\| id != shard_id).collect()` → `for id in shard_ids { if id != shard_id { r.push(id); } }` | `other_shard_ids` (`plan.rs`) | closure in `filter` |
| QT23 | `transfers.iter().filter(\|transfer\| { let is_related = ..; let should_skip = ..; is_related && !should_skip }).collect()` → `for transfer in transfers.iter() { let is_related = ..; let should_skip = ..; if is_related && !should_skip { list.push(transfer); } }` (the two lines verbatim); `transfers.sort_by_key(\|transfer\| transfer_sort_key(transfer.key()))` stays, with the closure's parameter typed and its result stated | `related_transfers` | closure in `filter` |
| QT23 | `Some(shard_key) => state.shards_key_mapping.get(shard_key).into_iter().flatten().copied().collect()` → `match ..get(shard_key) { Some(listed) => for shard_id in listed.iter() { ids.push(*shard_id); }, None => {} }`; `None => state.shards.keys().copied().filter(\|&shard_id\| shard_belongs_to_key(state, shard_id, None)).collect()` → `for shard_id in state.shards.keys() { let shard_id = *shard_id; if shard_belongs_to_key(state, shard_id, None) { ids.push(shard_id); } }`; `shard_ids.sort_unstable()` stays | `shard_ids_for_key` | `flatten`, `copied`, closure in `filter` (and QT3) |
| QT23 | `Some(shard_key) => ..get(shard_key).is_some_and(\|shard_ids\| shard_ids.contains(&shard_id))` → a match on the `Option` (QT16); `None => ..values().all(\|shard_ids\| !shard_ids.contains(&shard_id))` → `for shard_ids in ..values() { if shard_ids.contains(&shard_id) { return false; } } true` | `shard_belongs_to_key` | closures in `is_some_and` and `all` (and QT3) |
| QT23 | `for (&shard_id, shard) in &state.shards { .. for (&peer_id, &replica_state) in &shard.replicas { .. } }` → `for (shard_id, shard) in state.shards.iter() { let shard_id = *shard_id; .. for (peer_id, replica_state) in shard.replicas.iter() { let peer_id = *peer_id; let replica_state = *replica_state; .. } }`; the bodies, their four `continue`s and the `push` verbatim | `plan_restore_resharding_replicas` | vstd specifies `HashMap::iter`, not `IntoIterator for &HashMap`; no reference patterns in a `for` |
| QT16 (more) | `self.method.is_some_and(\|method\| method.is_resharding())` and `self.to_shard_id.is_some_and(\|to_shard_id\| key.shard_id == to_shard_id)` as matches; `collection.into()` as `collection.to_string()` | `ShardTransfer::is_related_to_resharding` (`deps.rs`), `plan_restore_resharding_replicas` | closures; as before |

Each loop over a hash table that the proof reads binds the iterator to a name first (`let iter = transfers.iter();`)
and loops over it (`for transfer in it: iter`), so that the invariant can speak of the items still to come; the
loop's ghost counter (`n`) is proof only.

Contracts QD18 adds or strengthens (none is trusted: the bodies are verified):

| Contract | Where |
|---|---|
| `shard_belongs_to_key` returns `code_belongs` (it had no contract; `plan_restore_resharding_replicas` and `shard_ids_for_key` read it) | `plan.rs` |
| `ShardTransferKey::check` is equality with the transfer's key; `ShardTransfer::is_source_or_target`, `is_source`, `is_target` and `is_related_to_resharding` state what they compute (`spec_source_or_target`, `code_related`) and moved into `verus!`, bodies verbatim | `deps.rs` |
| `AliasMapping::insert` and `remove` state their effect on the map | `deps.rs` |
| `transfer_sort_key` states its tuple | `plan.rs` |

Trusted, new (category 1a): `axiom_string_ord`, "`String`'s `Ord` obeys the comparison laws" (`support_specs.rs`,
admitted as the key model is).
vstd states the laws for integers, tuples and `Option`, not for `String`; the two alias helpers iterate and build
B-trees keyed by `String`. Removed from the trusted base: the twenty bodies above and their twenty contracts.

**QD18 (2026-12-14): one theorem for the four properties** (`roadmap.md` §18). No ported line changed. Contracts
and proof only: `apply_with_state_machine` (two postconditions, one invariant line, one proof block),
`apply_normal_entry` (one clause restated, its agreement case analysis replaced by `lemma_agree_step`),
`apply_entries` (the step contract `applied_entries`, one ghost binding, two proof blocks). Port-owned:
`host/agreement.rs` (the replay at the reading, P2's clause), `host/dist_bridge.rs` (the driven run and the
theorem), `protocol/Qdrant/dist_log.rs` (the reading that waits). No new trusted code and no new trusted
contract. The message reading of the send record changed: an answer that is a service error is no message of the
specification (`replies_sent`, `cans`).

| scope or premise added | category | where |
|---|---|---|
| a failed attempt is replayed in the run where the first slice's P1 covers the operation at the first state (`p1_scope`, `p1_premises`), not for a deletion nor a local operation; any other failed attempt ends the peer's reading (QD18) | 3a | `host/agreement.rs` (`retriable`, `retry_pt`) |
| the run's steps: a call of `apply_entries` by its contract, a restart that keeps what is on disk, the host's bookkeeping of the WAL and the apply queue (QD18; D3) | 2 | `host/dist_bridge.rs` (`p_step`, `p_init`) |

**QD19 (2026-12-15/16): the shard-key and peer plans verified** (`roadmap.md` §19). `plan_create_shard_key`,
`plan_drop_shard_key`, `plan_add_peer`, `plan_remove_peer` and `plan_remove_peer_from_collection` were trusted since
QD2-c; they are verified, with contracts. New port-owned file: `keys.rs` (the operations' readings, the premises, the
lemmas). `apply_action` gains one postcondition (the view after an action, read with the peers' two actions) and
proof text in four arms; `remove_shards` and `create_custom_shards_in_initializing_state` gain a contract each. No
executable line of `apply.rs` changed. The rewrites, each for something Verus rejects:

| id | Qdrant's text → the port's | where | what Verus rejects |
|---|---|---|---|
| QT17 (more) | `uri.parse().map_err(\|err\| StorageError::service_error(format!("Failed to parse peer URI: {err}")))?` → `parse_peer_uri(uri)?`, a trusted function with that text; the contract is the error's variant | `plan_add_peer`, `support_specs.rs` | `str::parse` into the opaque `Uri`; closure; `format!` |
| QT16 (more) | `Ok(vec![Action::AddPeer { peer_id, uri }])` → the vector bound to a name (`r`), then `Ok(r)` | `plan_add_peer`, `plan_create_shard_key` | the proof names the result |
| QT16 (more) | `.sharding_method.unwrap_or_default()` → `match .. { Some(sharding_method) => sharding_method, None => ShardingMethod::Auto }` | `plan_create_shard_key`, `plan_drop_shard_key` | `unwrap_or_default` has no specification (as in `plan_abort_resharding_up`) |
| QT3 (more) | `collection_state.shards_key_mapping.contains_key(shard_key)` and `.shards_key_mapping.get(shard_key)` → the same calls on the field `.shards_key_mapping.shard_key_to_shard_ids` | `plan_create_shard_key`, `plan_drop_shard_key` | `Deref` of `ShardKeyMapping` |
| QT17 (more) | five `StorageError::bad_request(format!(..))` → the trusted constructors `err_key_on_auto`, `err_key_exists`, `err_key_placement_empty`, `err_key_unknown_peers`, `err_key_drop_on_auto` with the messages verbatim; the contract is the variant (`BadRequest`) | `plan_create_shard_key`, `plan_drop_shard_key`, `support_specs.rs` | `format!` |
| QT23 (more) | `placement.iter().flatten().filter(\|peer_id\| !self.peer_address_by_id.contains_key(peer_id)).collect()` → `unknown_peers(placement, &self.peer_address_by_id)`: two nested `while` loops by index that push `&list[j]` when the map lacks it | `unknown_peers` (`iter_chains.rs`, as the next six) | `flatten`; closure in `filter` |
| QT23 (more) | `collection_state.shards_key_mapping.iter_shard_ids().max()` → `max_shard_id(&collection_state.shards_key_mapping)`: a loop over the map's `iter()` and each set's `iter()` that keeps the larger id (`if shard_id >= m`, as std's `max` keeps the last of equal elements) | `max_shard_id` | `impl Iterator` result; `max` |
| QT21 (more) | `max_id + 1` and `base_id + idx as ShardId` → `shard_id_add(max_id, 1)`, `shard_id_add(base_id, idx as ShardId)`: a trusted function whose body is `a + b`, with the sum stated where it fits `u32` | `plan_create_shard_key`, `new_key_shards`, `support_specs.rs` | Verus asks for a proof of no overflow; Qdrant's sum is unchecked (it panics in a debug build and wraps in a release build past `u32::MAX`), and the port keeps it |
| QT16 (more) | `initial_state.unwrap_or_else(\|\| { .. })` → `match *initial_state { Some(init_state) => init_state, None => { .. } }` with the closure's body verbatim | `plan_create_shard_key` | closure |
| QT23 (more) | `placement.iter().enumerate().map(\|(idx, replicas)\| (base_id + idx as ShardId, replicas.clone(), init_state)).collect()` → `new_key_shards(placement, base_id, init_state)`: a `while` loop by index that pushes the same triple | `new_key_shards` | `enumerate`; closure in `map` |
| QT18 (more) | `shard_key.clone()` → `clone_shard_key(shard_key)` | `plan_create_shard_key`, `plan_drop_shard_key` | the opaque `ShardKey` |
| QT13 (more) | `create_custom_shards_in_initializing_state()` now states its result (`spec_custom_init_version()`, an uninterpreted version) | `support_specs.rs` | the default state of a new key's replicas is a function of it |
| QT10 (more) | `if let Some(resharding) = &collection_state.resharding && let Some(resharding_shard_key) = &resharding.shard_key && resharding_shard_key == shard_key { .. }` → three nested `if`s | `plan_drop_shard_key` | let chain |
| QT22 (more) | `resharding_shard_key == shard_key` → `shard_key_eq(resharding_shard_key, shard_key)`, a trusted function with that expression | `plan_drop_shard_key`, `support_specs.rs` | `ShardKey` is opaque: its derived `PartialEq` is structural equality (as `opt_key_ne`) |
| QT16 (more) | `AbortReshardingScope::default()` → `AbortReshardingScope { skip_replica: None, skip_transfer: None }` | `plan_drop_shard_key`, `plan_remove_peer_from_collection` | a derived `Default` has no specification |
| QT16 (more) | `actions.extend(abort)`, `actions.extend(collection_actions)` → `extend_vec(&mut actions, ..)` | the three plans | `Vec::extend` |
| QT23 (more) | `shard_ids.iter().copied().collect()` then `shard_ids.sort_unstable()` → `sorted_shard_ids(shard_ids)`: a loop over `iter()` that pushes `*shard_id`, then `sort_unstable()` | `sorted_shard_ids` | `copied`, `collect` |
| QT16 (more) | `actions.extend([Action::InvalidateCleanLocalShards { .. }, Action::RemoveShardKey { .. }])` → two `push`es in that order | `plan_drop_shard_key` | `extend` with an array |
| QT23 (more) | `actions.extend(shard_ids.into_iter().map(\|shard_id\| Action::DropShard { .. }))` and `actions.extend(shards.into_iter().map(\|shard_id\| Action::RemoveReplica { .. }))` → `while j < v.len() { let shard_id = v[j]; actions.push(..); j += 1; }` | `plan_drop_shard_key`, `plan_remove_peer_from_collection` | closure in `map` |
| QT23 (more) | `self.collections.keys().cloned().collect()` then `collections.sort()` → `sorted_collection_names(&self.collections)`: a loop over `keys()` that pushes `name.clone()`, then `sort()` | `sorted_collection_names` | `cloned`, `collect` |
| QT16 (more) | `for collection in collections { .. &collection .. }` and `for key in transfers { .. }` → `while i < v.len()` by index (`&collections[i]`, passed as `collection.as_str()`; `transfers[i]`, with `i += 1` before the body's `continue`) | `plan_remove_peer`, `plan_remove_peer_from_collection` | `for` over a `Vec` by value |
| QT23 (more) | `state.resharding.as_ref().filter(\|resharding\| resharding.peer_id == peer_id)` → `match state.resharding.as_ref() { Some(resharding) => if resharding.peer_id == peer_id { Some(resharding) } else { None }, None => None }`, bound to a name (`resharding_of_peer`) | `plan_remove_peer_from_collection` | closure in `Option::filter` |
| QT16 (more) | `collection.into()` → `collection.to_string()` | `plan_remove_peer_from_collection` | `Into` |
| QT23 (more) | `.transfers.iter().filter(\|transfer\| transfer.from == peer_id \|\| transfer.to == peer_id).map(ShardTransfer::key).collect()` → `transfers_of_peer(&.. .transfers, peer_id)`: a loop over `iter()` with the same test that pushes `transfer.key()` | `transfers_of_peer` | closure in `filter` |
| QT8 (more) | `transfers.sort_by_key(\|&key\| transfer_sort_key(key))` → `sort_transfer_keys(&mut transfers)` | `plan_remove_peer_from_collection` | as in `plan_remove_replica` |
| QT23 (more) | `.shards.iter().filter_map(\|(&shard_id, shard)\| shard.replicas.contains_key(&peer_id).then_some(shard_id)).collect()` then `shards.sort_unstable()` → `shards_of_peer(&.. .shards, peer_id)`: a loop over `iter()` with the same test, then `sort_unstable()` | `shards_of_peer` | closure in `filter_map` |

| trusted item added | category | what it promises |
|---|---|---|
| `parse_peer_uri` | 1a (the `http` crate's parser) | a failure is a service error |
| `shard_id_add` | 1a (machine arithmetic) | the sum, where it fits `u32` |
| `shard_key_eq` | 1a (a derived `PartialEq`) | structural equality |
| `err_key_on_auto`, `err_key_exists`, `err_key_placement_empty`, `err_key_unknown_peers`, `err_key_drop_on_auto` | 1a (`format!`) | the error's variant |

| scope or premise added | category | where |
|---|---|---|
| `CreateShardKey` refines the model where the ids fit `u32`, every placement entry lists a peer, the replicas' state is a source of truth, and no shard has one of the new ids (L15, L16, L17) | 3a | `keys.rs` (`create_key_pre`) |
| `DropShardKey` refines the model where no resharding of the key's ring is in progress and no registered transfer or move names a shard of the key (K7) | 3a | `keys.rs` (`drop_key_pre`) |
| `RemovePeer` refines the model where, in every collection, the peer is idle (it drives no resharding and no transfer or move has it as source or destination) and no shard loses its last source of truth (K6) | 3a | `keys.rs` (`remove_peer_pre`) |
| the four operations are outside the run of `theorem_exec_qdrant` (`m_pre`): their refinement and P2 are statements about one plan (`keys::keys_refines`, `keys::theorem_keys_p2`) | 3a | `csm/mod.rs` (`plan`), `keys.rs` |
