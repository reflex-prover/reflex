#!/usr/bin/env bash
# The audit-surface budget (raftrs/roadmap.md §3 A16): dump the crate's VIR without verifying, and check that
# no category of any case's audit surface grew beyond its checked-in index. Growth is allowed only together
# with a regenerated index (audit_surface.py) and a commit message naming it. [A19] And every step of every case
# carries the step contract, up to the gaps step_contracts.py lists (theory/contract-framework.md §8.2).
#   scripts/locality/audit_surface_check.sh <verus> <outdir>
set -euo pipefail
verus=$1; out=$2
mkdir -p "$out/vir"
# shellcheck disable=SC2046  # the cfg flags the Verus release needs (none on older releases)
"$verus" $(bash scripts/verus_cfg.sh "$verus") --crate-type=dylib src/lib.rs --no-verify --log vir --log vir-option=no_type \
    --log-dir "$out/vir" --triggers-mode silent >/dev/null 2>&1
python3 scripts/locality/parse_vir.py "$out/vir/crate.vir" "$out/funcs.json" >/dev/null
rm -f "$out/vir/crate.vir"
rc=0
for pair in "kube cases/kube-rs-ported/docs/ghost-log/kube/audit-surface.md" \
            "pqsee docs/ghost-log/pqsee/audit-surface.md" \
            "raft-rs docs/ghost-log/raftrs/audit-surface.md" \
            "kad docs/ghost-log/libp2p/audit-surface.md" \
            "timely docs/ghost-log/timely/audit-surface.md" \
            "tikv docs/ghost-log/tikv/audit-surface.md"; do
    set -- $pair
    echo -n "$1: "
    python3 scripts/locality/audit_surface.py "$out/funcs.json" "$1" --check "$2" || rc=1
done
# [A19] the step contract at every step of every case (theory/contract-framework.md §8.2): no gap beyond the listed ones
python3 scripts/locality/step_contracts.py "$out/funcs.json" --check > "$out/step-contracts.md" || { cat "$out/step-contracts.md"; rc=1; }
tail -1 "$out/step-contracts.md"
exit $rc
