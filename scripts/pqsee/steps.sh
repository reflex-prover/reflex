#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
scripts/pqsee/check.sh --crate-name lib --log vir --log vir-option=no_type --log-dir "$tmp"
python3 scripts/locality/parse_vir.py "$tmp/crate.vir" "$tmp/functions.json"
python3 scripts/locality/step_contracts.py "$tmp/functions.json" pqsee --check | tee "$tmp/steps"
grep -q 'pqsee: 3 steps' "$tmp/steps"
python3 scripts/locality/audit_surface.py "$tmp/functions.json" pqsee --check docs/ghost-log/pqsee/audit-surface.md
python3 scripts/trusted_manifest_lint.py --port src/ports/pqsee --manifest src/ports/pqsee/surface/trusted.txt
