#!/usr/bin/env bash
# Reproduce the case checks. The repository-wide scons and CI jobs are separate.
set -euo pipefail
cd "$(dirname "$0")/../.."
export VERUS_BIN=$(command -v "${VERUS_BIN:-verus}")
VERUS_BIN=$(realpath "$VERUS_BIN")
"$VERUS_BIN" --version
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# Require every proof-bearing module and verify the top theorem directly.
args=()
modules=(protocol::Pqsee::{model,safety,compose}
         ports::pqsee::{coupling,entries,record,trace,io,exec_bridge}
         ports::pqsee::capture::{handshake,tcp,tls,udp,std_ops,ranges,connection,dnsside,flow,negotiation,ike})
for m in "${modules[@]}"; do
    args+=(--verify-only-module "$m")
done
scripts/pqsee/check.sh "${args[@]}" 2>&1 | tee "$tmp/case"
for m in "${modules[@]}"; do
    grep -Fxq "note: verifying module $m" "$tmp/case"
done
grep -q 'verification results:: 172 verified, 0 errors' "$tmp/case"
# The same for 32-bit processors. rustc rejects the size afterwards on a 64-bit host.
PQSEE_USIZE=4 scripts/pqsee/check.sh "${args[@]}" 2>&1 | tee "$tmp/case32" || true
grep -q 'verification results:: 172 verified, 0 errors' "$tmp/case32"
scripts/pqsee/check.sh --verify-only-module ports::pqsee::exec_bridge \
    --verify-function theorem_exec_pqsee 2>&1 | tee "$tmp/top"
grep -q 'verification results:: 1 verified, 0 errors' "$tmp/top"

scripts/pqsee/steps.sh
python3 scripts/statematch_lint.py
python3 scripts/ghost_fields_lint.py
python3 scripts/io_boundary_lint.py
scripts/pqsee/differential.py
scripts/pqsee/flow_compare.py
scripts/pqsee/ike_compare.py
scripts/pqsee/negative_controls.py

# Test a fresh copy of the Rust sources too.
# PQSEE_SOURCE names another PQSee tree to check instead.
if [ -n "${PQSEE_SOURCE:-}" ]; then
    cp -R "$PQSEE_SOURCE/." "$tmp/"
else
    git -C third_party/pqsee archive HEAD src/pqsee-rs data | tar -x -C "$tmp"
fi
(
    cd "$tmp/src/pqsee-rs"
    ./verify-verus.sh "$VERUS_BIN"
    rustup run 1.100.1 cargo test --locked
)
