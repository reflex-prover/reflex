#!/usr/bin/env python3
"""Split of the delta-rs port's trusted items into the groups of docs/ghost-log/delta-rs/verification-summary.md.

The items are the ones scripts/locality/trust_loc.py finds in src/ports/deltars (same scan). Every item is placed by
hand, keyed by `file:name kind` (`*n` when n items share the key); the script fails when the scan holds an item that
is not placed, a placed item is gone, or a count differs, so the document's counts cannot drift from the source
unnoticed. The placement is by item and not by file because the stand-in files also hold written-out `Clone` impls
and specifications of std, and the port's own files hold stand-ins for the JSON code.

    python3 scripts/locality/trust_manifest_deltars.py                # the counts
    python3 scripts/locality/trust_manifest_deltars.py "T4 store"     # the items of the groups with that prefix
    python3 scripts/locality/trust_loc.py deltars --groups            # the lines of each group
    python3 scripts/locality/trust_loc.py deltars --own -v            # the summary's "Trusted code" figure
"""
import collections
import importlib.util
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent

GROUPS = {
    "T4 std": """
        shims/glue.rs:to_vec assume_spec
        shims/glue.rs:from_ref assume_spec
        shims/glue.rs:as_ref assume_spec
        shims/glue.rs:spec_as_deref uninterp
        shims/glue.rs:as_deref assume_spec
        shims/mod.rs:axiom_string_obeys_key_model admit
        shims/delta_kernel.rs:axiom_table_feature_obeys_key_model admit
        shims/mod.rs:clone*2 assume_spec
        kernel/snapshot.rs:clone assume_spec
        shims/delta_kernel.rs:clone assume_spec
    """,
    "T4 store": """
        logstore/mod.rs:object_store external_body
        logstore/mod.rs:committer external_body
        logstore/mod.rs:host_get_latest_version external_body
        logstore/mod.rs:host_read_commit_entry external_body
        logstore/mod.rs:write_commit_entry external_body
        logstore/mod.rs:abort_commit_entry external_body
        logstore/mod.rs:commit_uri_from_version external_body
        shims/object_store.rs:from assume_spec
        shims/object_store.rs:payload_bytes uninterp
        shims/object_store.rs:uri_version uninterp
        shims/object_store.rs:host_put_opts external_body
    """,
    "T4 snapshot replay": """
        coupling/history.rs:meta_id uninterp
        coupling/history.rs:table_files uninterp
        coupling/history.rs:axiom_table_files admit
        coupling/history.rs:no_protocol uninterp
        coupling/history.rs:meta_props uninterp
        kernel/snapshot.rs:snapshot_version uninterp
        kernel/snapshot.rs:snap_h uninterp
        kernel/snapshot.rs:snapshot_h uninterp
        kernel/snapshot.rs:crs_h uninterp
        kernel/snapshot.rs:ldh_h uninterp
        kernel/snapshot.rs:version external_body
        kernel/snapshot.rs:snapshot external_body
        kernel/snapshot.rs:protocol*2 external_body
        kernel/snapshot.rs:metadata*2 external_body
        kernel/snapshot.rs:table_properties*2 external_body
        kernel/snapshot.rs:conflict_read_set external_body
        kernel/snapshot.rs:log_data external_body
        kernel/snapshot.rs:read_schema external_body
        kernel/snapshot.rs:file_adds external_body
        kernel/snapshot.rs:host_snapshot_try_new external_body
        kernel/snapshot.rs:host_snapshot_update external_body
    """,
    "T4 DataFusion": """
        delta_datafusion.rs:parse_expr uninterp
        delta_datafusion.rs:parse_predicate_expression external_body
        delta_datafusion.rs:expr_matches uninterp
        delta_datafusion.rs:matching_files uninterp
        delta_datafusion.rs:axiom_matching_files admit
        delta_datafusion.rs:files_matching_predicate external_body
        kernel/transaction/state.rs:predicate_matches external_body
    """,
    "T4 JSON codec": """
        coupling/history.rs:decode uninterp
        coupling/store.rs:owner uninterp
        kernel/transaction/mod.rs:own_entry external_body
        kernel/transaction/mod.rs:new external_body
        kernel/transaction/mod.rs:get_bytes external_body
        kernel/transaction/mod.rs:update_retry_count_in_bytes external_body
        logstore/mod.rs:get_actions external_body
    """,
    "T5 derived Clone": """
        kernel/models.rs:clone*7 external_body
        shims/delta_kernel.rs:clone*2 external_body
        logstore/mod.rs:clone external_body
        shims/object_store.rs:clone external_body
    """,
    "T5 checker helpers": """
        kernel/transaction/conflict_checker.rs:newly_enabled_features external_body
        kernel/transaction/conflict_checker.rs:fmt_versions external_body
        kernel/transaction/conflict_checker.rs:fmt_features external_body
        kernel/transaction/conflict_checker.rs:feature_name external_body
        kernel/transaction/conflict_checker.rs:sort_strings external_body
    """,
    "T5 committer helpers": """
        logstore/committer.rs:put_options external_body
        logstore/committer.rs:payload_mismatch external_body
    """,
    "T6 identities": """
        coupling/checker.rs:file_id uninterp
        coupling/checker.rs:app_int uninterp
        coupling/checker.rs:proto_id uninterp
        coupling/checker.rs:axiom_file_id_injective admit
        coupling/checker.rs:axiom_app_int_injective admit
    """,
    "no claim: no ensures": """
        shims/mod.rs:new*2 assume_spec
        shims/mod.rs:state assume_spec
        shims/delta_kernel.rs:partition_columns assume_spec
    """,
    "no claim: type shells": """
        kernel/models.rs:ExDeletionVectorDescriptor external_type
        kernel/snapshot.rs:ExEagerSnapshot external_type
        kernel/snapshot.rs:ExSnapshot external_type
        kernel/snapshot.rs:ExConflictReadSet external_type
        kernel/snapshot.rs:ExLogDataHandler external_type
        kernel/snapshot.rs:ExArrowSchemaRef external_type
        logstore/mod.rs:ExLogStoreHandle external_type
        protocol.rs:ExStructField external_type
        protocol.rs:ExUrl external_type
        protocol.rs:ExConstraint external_type
        protocol.rs:ExTableFeatures external_type
        protocol.rs:ExMergePredicate external_type
        protocol.rs:ExOutputMode external_type
        protocol.rs:ExTableMetadataUpdate external_type
        shims/delta_kernel.rs:ExMetadata external_type
        shims/mod.rs:ExDynError external_type
        shims/mod.rs:ExError external_type
        shims/mod.rs:ExValue external_type
        shims/mod.rs:ExBytes external_type
        shims/mod.rs:ExExpr external_type
        shims/mod.rs:ExSessionContext external_type
        shims/mod.rs:ExSessionState external_type
        shims/object_store.rs:ExPath external_type
        shims/object_store.rs:ExTagSet external_type
        shims/object_store.rs:ExAttributes external_type
        shims/object_store.rs:ExExtensions external_type
        shims/object_store.rs:ExUpdateVersion external_type
        shims/object_store.rs:ExPutResult external_type
        shims/object_store.rs:ExPutPayload external_type
        shims/object_store.rs:ExDynObjectStore external_type
    """,
}


def scan():
    spec = importlib.util.spec_from_file_location("trust_loc", HERE / "trust_loc.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod.scan("deltars")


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
        for head in ("T4", "T5", "T6", "no claim"):
            print(f"{sum(v for k, v in count.items() if k.startswith(head)):4}  {head} in all")
        print(f"{sum(count.values()):4}  total")


if __name__ == "__main__":
    main()
