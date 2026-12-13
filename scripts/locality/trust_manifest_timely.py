#!/usr/bin/env python3
"""Split of the Timely manifest (src/ports/timely/surface/trusted.txt) into the groups of
docs/ghost-log/timely/verification-summary.md. Every item is placed by hand, keyed by `file:name kind`; the script
fails when the manifest holds an item that is not placed, or a placed item is gone, so the
document's counts cannot drift from the manifest unnoticed.

    python3 scripts/locality/trust_manifest_timely.py            # the counts
    python3 scripts/locality/trust_manifest_timely.py "T4 std"   # the items of the groups with that prefix
"""
import collections
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
MANIFEST = ROOT / "src/ports/timely/surface/trusted.txt"

GROUPS = {
    "T4 std gaps": """
        progress/frontier.rs:clone_from external_body
        progress/operate.rs:remaining uninterp
        progress/operate.rs:produces uninterp
        shims.rs:abort external_body
        shims.rs:binary_search_port external_body
        shims.rs:checked_add_*12 external_body
        shims.rs:clone_of external_body
        shims.rs:decrease*3 uninterp
        shims.rs:drain external_body
        shims.rs:drain_vec external_body
        shims.rs:from assume_spec
        shims.rs:from_buf external_body
        shims.rs:from_ref assume_spec
        shims.rs:from_slice external_body
        shims.rs:is_empty*5 external_body
        shims.rs:len external_body
        shims.rs:new*2 external_body
        shims.rs:next*3 external_body
        shims.rs:partition_point external_body
        shims.rs:peek external_body
        shims.rs:pop external_body
        shims.rs:push external_body
        shims.rs:record_count*3 external_body
        shims.rs:remaining*3 uninterp
        shims.rs:retain external_body
        shims.rs:retain_nonzero external_body
        shims.rs:retain_not_above external_body
        shims.rs:sort external_body
        shims.rs:sort_by_first_key external_body
        shims.rs:sort_dedup external_body
        shims.rs:sort_unstable_by external_body
        shims.rs:sort_unstable_by_key external_body
        shims.rs:sort_unstable_dedup external_body
        shims.rs:split2 external_body
        shims.rs:split_last assume_spec
        shims.rs:view uninterp
        shims.rs:produces*3 uninterp
        shims.rs:wrapping_add_i64 external_body
        shims.rs:wrapping_neg_i64 external_body
    """,
    "T4 shared cells": """
        shims.rs:borrow_mut*3 external_body
        shims.rs:clone_handle external_body
        shims.rs:deref*2 external_body
        shims.rs:deref_mut*2 external_body
        shims.rs:from_batch external_body
        shims.rs:inputs*2 uninterp
        shims.rs:outputs*2 uninterp
        shims.rs:release external_body
        shims.rs:set_pending external_body
        shims.rs:update external_body
    """,
    "T5 I/O wrappers": """
        progress/broadcast.rs:pull external_body
        progress/broadcast.rs:push external_body
        progress/broadcast.rs:shape uninterp
        shims.rs:batch uninterp
        shims.rs:pending uninterp
    """,
    "T5 construction": """
        progress/reachability.rs:allocate_with external_body
        progress/reachability.rs:connectivity_ports_below external_body
        progress/reachability.rs:refuse_zero_cycle external_body
        progress/subgraph.rs:assemble external_body
    """,
    "T5 scheduling and logging": """
        progress/broadcast.rs:log_recv external_body
        progress/broadcast.rs:log_send external_body
        progress/reachability.rs:log_changes external_body
        progress/subgraph.rs:schedule*2 external_body
        shims.rs:activate external_body
        shims.rs:as_slice external_body
        shims.rs:bound uninterp
        shims.rs:for_extensions_into external_body
    """,
    "T5 other own functions": """
        dataflow/operators/capability.rs:less_equal external_body
        dataflow/operators/capability.rs:less_than external_body
        progress/reachability.rs:insert_batch external_body
        progress/reachability.rs:into_sorted external_body
        progress/reachability.rs:position external_body
    """,
    "T6 assumed facts": """
        dataflow/channels/pushers/counter.rs:push assume
    """,
    "D timestamp type": """
        shims.rs:is_zero external_body
        shims.rs:zero_of external_body
    """,
    "no claim: type shells": """
        dataflow/operators/capability.rs:Capability external_type
        progress/broadcast.rs:ProgressChannel external_type
        progress/broadcast.rs:ProgressLogging external_type
        progress/reachability.rs:TrackerLogger external_type
        progress/subgraph.rs:ChildLogger external_type
        shims.rs:ActivationsCell external_type
        shims.rs:BinaryHeap external_type
        shims.rs:CountCell external_type
        shims.rs:CountGuard external_type
        shims.rs:Drain external_type
        shims.rs:IntoIter external_type
        shims.rs:PathRc external_type
        shims.rs:SharedBatchCell external_type
        shims.rs:SharedBatchGuard external_type
        shims.rs:SharedProgressCell external_type
        shims.rs:SharedProgressGuard external_type
        shims.rs:VecDrain external_type
    """,
    "no claim: other": """
        progress/subgraph.rs:name external_body
        progress/subgraph.rs:path external_body
        progress/subgraph.rs:shut_down external_body
        progress/subgraph.rs:validate_progress external_body
    """,
}


def main():
    place = {}
    for group, text in GROUPS.items():
        for key in text.split("\n"):
            key = key.strip()
            if key:
                assert key not in place, f"placed twice: {key}"
                place[key] = group
    count = collections.Counter()
    items = collections.defaultdict(list)
    seen = set()
    for line in MANIFEST.read_text().splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        name, kind = line.split()[:2]
        key = f"{name} {kind}"
        if key not in place:
            sys.exit(f"not placed: {key}")
        seen.add(key)
        m = re.search(r"\*(\d+)$", name)
        count[place[key]] += int(m.group(1)) if m else 1
        items[place[key]].append(line)
    gone = sorted(set(place) - seen)
    if gone:
        sys.exit("placed but not in the manifest: " + ", ".join(gone))
    prefix = sys.argv[1] if len(sys.argv) > 1 else None
    for group in GROUPS:
        if prefix is None:
            print(f"{count[group]:4}  {group}")
        elif group.startswith(prefix):
            for line in items[group]:
                print(f"{group} | {line[:150]}")
    if prefix is None:
        for head in ("T4", "T5", "no claim"):
            print(f"{sum(v for k, v in count.items() if k.startswith(head)):4}  {head} in all")
        print(f"{sum(count.values()):4}  total")


if __name__ == "__main__":
    main()
