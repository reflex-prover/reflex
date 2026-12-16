#!/usr/bin/env bash
# Runs the tests of the libp2p-kad issue drafts 01 to 05 (reports/upstream-drafts/libp2p-kad/) on a
# rust-libp2p checkout, each draft alone: first on the unmodified tree (the tests assert the correct
# behaviour, so they are expected to fail), then with the draft's patch (the crate's whole library
# suite, the new tests included, is expected to pass).
#
# Usage: run_part1.sh CHECKOUT [OUT_DIR] [DRAFT...]
#   CHECKOUT  a clean git checkout of libp2p/rust-libp2p; its protocols/kad is modified and restored
#   OUT_DIR   where the logs go (default: CHECKOUT/../logs)
#   DRAFT     01 02 03 04 05 (default: all)
# Set CARGO_TARGET_DIR to build outside the checkout. Needs the toolchain the checkout asks for.
set -uo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
SRC="${1:?usage: run_part1.sh CHECKOUT [OUT_DIR] [DRAFT...]}"; shift
OUT="${1:-$SRC/../logs}"; [ $# -gt 0 ] && shift
[ $# -gt 0 ] && DRAFTS=("$@") || DRAFTS=(01 02 03 04 05)
mkdir -p "$OUT"
KAD="$SRC/protocols/kad"

# draft -> patch, then "test file:target file" pairs
declare -A PATCH=( [01]=01_reply_matching.patch [02]=02_record_job.patch [03]=03_wire_ttl.patch
                   [04]=04_start_providing.patch [05]=05_put_quorum.patch )
declare -A TESTS=( [01]="01_reply_matching.rs:src/behaviour/test.rs"
                   [02]="02_record_job_unit.rs:src/jobs.rs 02_record_job_swarm.rs:src/behaviour/test.rs"
                   [03]="03_wire_ttl.rs:src/behaviour/test.rs"
                   [04]="04_start_providing.rs:src/behaviour/test.rs"
                   [05]="05_put_quorum.rs:src/behaviour/test.rs" )

restore() { git -C "$SRC" checkout -q -- protocols/kad; }
add_tests() { for pair in ${TESTS[$1]}; do { echo; cat "$HERE/${pair%%:*}"; } >> "$KAD/${pair##*:}"; done; }

echo "rust-libp2p $(git -C "$SRC" rev-parse --short HEAD), $(rustc --version)"
for d in "${DRAFTS[@]}"; do
    restore; add_tests "$d"
    (cd "$SRC" && cargo test -p libp2p-kad --lib repro_ -- --nocapture --test-threads 1) > "$OUT/$d-master.log" 2>&1
    echo "$d unmodified: exit $?, $(grep '^test result' "$OUT/$d-master.log" | head -1)"
    restore; git -C "$SRC" apply "$HERE/${PATCH[$d]}" || { echo "$d: the patch does not apply"; continue; }
    add_tests "$d"
    (cd "$SRC" && cargo test -p libp2p-kad --lib -- --nocapture) > "$OUT/$d-patched.log" 2>&1
    echo "$d patched:    exit $?, $(grep '^test result' "$OUT/$d-patched.log" | head -1)"
done
restore
