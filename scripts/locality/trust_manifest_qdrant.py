#!/usr/bin/env python3
"""Split of the Qdrant port's trusted items into the groups of docs/ghost-log/qdrant/verification-summary.md.

The port has no `surface/trusted.txt`; the items are the ones scripts/locality/trust_loc.py finds in
src/ports/qdrant (same scan). Every item is placed by hand, keyed by `file:name kind` (`*n` when n items share the
key); the script fails when the scan holds an item that is not placed, a placed item is gone, or a count differs,
so the document's counts cannot drift from the source unnoticed. The placement is by item and not by file because
`support_specs.rs` mixes specifications of std, stand-ins for code outside the component, and Qdrant's own
expressions kept verbatim.

    python3 scripts/locality/trust_manifest_qdrant.py            # the counts
    python3 scripts/locality/trust_manifest_qdrant.py "T4 host"  # the items of the groups with that prefix
    python3 scripts/locality/trust_loc.py qdrant --groups        # the lines of each group
    python3 scripts/locality/trust_loc.py qdrant --own -v        # the summary's "Trusted code" figure
"""
import collections
import importlib.util
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent

GROUPS = {
    "T4 std": """
        support_specs.rs:as_ref assume_spec
        support_specs.rs:axiom_qdrant_keys admit
        support_specs.rs:axiom_str_key_of_string admit
        support_specs.rs:axiom_str_key_view admit
        support_specs.rs:clone_result external_body
        support_specs.rs:debug_check external_body
        support_specs.rs:debug_unreachable external_body
        support_specs.rs:log_error external_body
        support_specs.rs:str_key uninterp
    """,
    "T4 host": """
        host/action_applier.rs:apply_action external_body
        host/entry.rs:apply_conf_change_entry external_body
        host/entry.rs:operation_of_entry external_body
        host/mod.rs:applied_rest uninterp
        host/mod.rs:entry external_body
        host/mod.rs:env_ops uninterp
        host/mod.rs:save external_body
        host/mod.rs:save_if_dirty external_body
        host/mod.rs:spec_entry_op uninterp
        host/mod.rs:spec_wal_entry uninterp
        host/state_machine.rs:host_notify external_body
        host/state_machine.rs:read_cluster_state external_body
        host/validation.rs:compare external_body
    """,
    "T4 config": """
        csm/action.rs:apply external_body
        csm/mod.rs:collection_config external_body
        csm/mod.rs:spec_collection_config uninterp
        support_specs.rs:add_vector_to_config external_body
        support_specs.rs:config_diff_apply external_body
        support_specs.rs:json_is_null external_body
        support_specs.rs:remove_vector_from_config external_body
    """,
    "T4 opaque types": """
        support_specs.rs:clone*6 assume_spec
        support_specs.rs:new assume_spec
        support_specs.rs:spec_version uninterp
        support_specs.rs:update assume_spec
    """,
    "T4 ids": """
        support_specs.rs:axiom_skey admit
        support_specs.rs:axiom_uuid admit
        support_specs.rs:skey_id uninterp
        support_specs.rs:skey_of uninterp
        support_specs.rs:uuid_id uninterp
        support_specs.rs:uuid_of uninterp
    """,
    "T5 plans and configuration": """
        couple.rs:spec_plan_change_aliases uninterp
        csm/action.rs:apply_collection_config_diffs external_body
        csm/aliases.rs:apply_alias_actions external_body
        csm/mod.rs:shard_distribution external_body
        csm/state/plan.rs:plan_add_peer external_body
        csm/state/plan.rs:plan_change_aliases external_body
        csm/state/plan.rs:plan_create_shard_key external_body
        csm/state/plan.rs:plan_drop_shard_key external_body
        csm/state/plan.rs:plan_remove_peer external_body
        csm/state/plan.rs:plan_remove_peer_from_collection external_body
    """,
    "T5 iterator chains": """
        csm/state/plan.rs:other_shard_ids external_body
        csm/state/plan.rs:plan_restore_resharding_replicas external_body
        csm/state/plan.rs:related_transfers external_body
        csm/state/plan.rs:shard_belongs_to_key external_body
        csm/state/plan.rs:shard_ids_for_key external_body
        support_specs.rs:active_replica_peers external_body
        support_specs.rs:aliases_of external_body
        support_specs.rs:conflicting_transfer external_body
        support_specs.rs:extend_key_mapping external_body
        support_specs.rs:find_transfer external_body
        support_specs.rs:initializing_shards external_body
        support_specs.rs:remove_shards external_body
        support_specs.rs:replicas_with_state external_body
        support_specs.rs:retain_other_transfers external_body
        support_specs.rs:shard_key_of external_body
        support_specs.rs:sort_transfer_keys external_body
        support_specs.rs:transfer_set_find external_body
        support_specs.rs:transfers_of_removed_replica external_body
        support_specs.rs:transfers_of_replica external_body
        support_specs.rs:update_aliases external_body
    """,
    "value builders: error constructors": """
        csm/state/plan.rs:missing_transfer external_body
        deps.rs:already_exists external_body
        deps.rs:bad_input external_body
        deps.rs:bad_request external_body
        deps.rs:not_found external_body
        deps.rs:service_error external_body
        support_specs.rs:err_abort_committed external_body
        support_specs.rs:err_alias_exists external_body
        support_specs.rs:err_already_involved external_body
        support_specs.rs:err_another_resharding external_body
        support_specs.rs:err_collection_exists external_body
        support_specs.rs:err_collection_missing external_body
        support_specs.rs:err_destination_dead external_body
        support_specs.rs:err_destination_missing external_body
        support_specs.rs:err_hashring_missing external_body
        support_specs.rs:err_internal_signal external_body
        support_specs.rs:err_last_active external_body
        support_specs.rs:err_last_shard external_body
        support_specs.rs:err_max_collections external_body
        support_specs.rs:err_must_keep_active external_body
        support_specs.rs:err_no_replica external_body
        support_specs.rs:err_no_replica_set external_body
        support_specs.rs:err_not_active_on_peer external_body
        support_specs.rs:err_peer_missing external_body
        support_specs.rs:err_replica_from_state external_body
        support_specs.rs:err_replica_of_missing external_body
        support_specs.rs:err_replica_unexpected_state external_body
        support_specs.rs:err_replica_unknown external_body
        support_specs.rs:err_resharding_stage external_body
        support_specs.rs:err_same_shard external_body
        support_specs.rs:err_shard_doesnt_exist external_body
        support_specs.rs:err_shard_key_mismatch external_body
        support_specs.rs:err_shard_key_on_auto external_body
        support_specs.rs:err_shard_missing external_body
        support_specs.rs:err_shard_missing_bad_request external_body
        support_specs.rs:err_shard_of_collection_missing external_body
        support_specs.rs:err_target_shard_not_allowed external_body
        support_specs.rs:err_target_shard_unset external_body
        support_specs.rs:err_transfer_without_method external_body
    """,
    "value builders: derived Clone": """
        csm/action.rs:clone external_body
        csm/state/mod.rs:clone external_body
        deps.rs:clone*3 external_body
        support_specs.rs:clone_opt_shard_key external_body
        support_specs.rs:clone_reshard_key external_body
        support_specs.rs:clone_resharding external_body
        support_specs.rs:clone_shard_key external_body
    """,
    "T5 small helpers": """
        deps.rs:key external_body
        deps.rs:matches external_body
        deps.rs:new external_body
        support_specs.rs:opt_key_ne external_body
        support_specs.rs:shard_number_after external_body
        support_specs.rs:shard_number_differs external_body
        support_specs.rs:shard_number_of external_body
        support_specs.rs:stage_ge external_body
    """,
    "T5 versions": """
        csm/state/mod.rs:all_peers_at_version external_body
        csm/state/mod.rs:spec_all_peers_at_version uninterp
        support_specs.rs:abort_transfers_on_shard_drop_fix_from_version external_body
        support_specs.rs:create_custom_shards_in_initializing_state external_body
        support_specs.rs:spec_abort_fix_version uninterp
    """,
    "T5 driver": """
        host/entry.rs:err_unexpected_entry_type external_body
        host/state_machine.rs:diverged_panic external_body
        host/state_machine.rs:should_check_state_machine external_body
    """,
    "no claim: type shells": """
        support_specs.rs:ExCollectionConfigDefaults external_type
        support_specs.rs:ExCollectionParamsDiff external_type
        support_specs.rs:ExDateTimeUtc external_type
        support_specs.rs:ExFilter external_type
        support_specs.rs:ExHnswConfig external_type
        support_specs.rs:ExHnswConfigDiff external_type
        support_specs.rs:ExIdTrackerParams external_type
        support_specs.rs:ExJsonPath external_type
        support_specs.rs:ExJsonValue external_type
        support_specs.rs:ExOptimizersConfigDiff external_type
        support_specs.rs:ExOptimizersConfigRest external_type
        support_specs.rs:ExPayload external_type
        support_specs.rs:ExPayloadFieldSchema external_type
        support_specs.rs:ExPayloadStorageParams external_type
        support_specs.rs:ExQuantizationConfig external_type
        support_specs.rs:ExQuantizationConfigDiff external_type
        support_specs.rs:ExQuotaConfig external_type
        support_specs.rs:ExShardKey external_type
        support_specs.rs:ExSnapshotStatus external_type
        support_specs.rs:ExSparseVectorParams external_type
        support_specs.rs:ExSparseVectorsConfig external_type
        support_specs.rs:ExStrictModeConfig external_type
        support_specs.rs:ExUri external_type
        support_specs.rs:ExUuid external_type
        support_specs.rs:ExVectorNameConfig external_type
        support_specs.rs:ExVectorsConfig external_type
        support_specs.rs:ExVectorsConfigDiff external_type
        support_specs.rs:ExVersion external_type
        support_specs.rs:ExWalConfig external_type
        support_specs.rs:ExWalConfigDiff external_type
    """,
}


def scan():
    spec = importlib.util.spec_from_file_location("trust_loc", HERE / "trust_loc.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.scan("qdrant")


def main():
    place, want = {}, {}
    for group, text in GROUPS.items():
        for line in text.split("\n"):
            if not line.strip():
                continue
            name, kind = line.split()[:2]
            name, _, n = name.partition("*")
            key = f"{name} {kind}"
            assert key not in place, f"placed twice: {key}"
            place[key] = group
            want[key] = int(n) if n else 1
    count = collections.Counter()
    got = collections.Counter()
    items = collections.defaultdict(list)
    for rel, name, kind, st, body, line in scan():
        key = f"{rel}:{name} {kind}"
        if key not in place:
            sys.exit(f"not placed: {key}")
        got[key] += 1
        count[place[key]] += 1
        items[place[key]].append(f"{rel}:{line} {name} {kind} statement {st} body {body}")
    gone = sorted(set(place) - set(got))
    if gone:
        sys.exit("placed but not in the source: " + ", ".join(gone))
    off = sorted(f"{k} (placed {want[k]}, found {got[k]})" for k in want if want[k] != got[k])
    if off:
        sys.exit("count differs: " + ", ".join(off))
    prefix = sys.argv[1] if len(sys.argv) > 1 else None
    for group in GROUPS:
        if prefix is None:
            print(f"{count[group]:4}  {group}")
        elif group.startswith(prefix):
            for line in items[group]:
                print(f"{group} | {line[:150]}")
    if prefix is None:
        for head in ("T4", "T5", "value builders", "no claim"):
            print(f"{sum(v for k, v in count.items() if k.startswith(head)):4}  {head} in all")
        print(f"{sum(count.values()):4}  total")


if __name__ == "__main__":
    main()
