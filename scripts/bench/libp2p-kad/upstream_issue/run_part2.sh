#!/usr/bin/env bash
# Runs the tests of the libp2p-kad issue drafts 11 to 14 (reports/upstream-drafts/libp2p-kad/), and the
# test of one finding that has no draft (15), on a rust-libp2p checkout, each alone: first on the
# unmodified tree (the tests assert the correct behaviour, so they are expected to fail), then with the
# draft's patch (the crate's whole suite, the new tests included, is expected to pass).
#
# Usage: run_part2.sh CHECKOUT [OUT_DIR] [DRAFT...]
#   CHECKOUT  a clean git checkout of libp2p/rust-libp2p; its protocols/kad is modified and restored
#   OUT_DIR   where the logs go (default: CHECKOUT/../logs-part2)
#   DRAFT     11 12 13 14 15 (default: all)
# Set CARGO_TARGET_DIR to build outside the checkout. Needs the toolchain the checkout asks for.
set -uo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
SRC="${1:?usage: run_part2.sh CHECKOUT [OUT_DIR] [DRAFT...]}"; shift
OUT="${1:-$SRC/../logs-part2}"; [ $# -gt 0 ] && shift
[ $# -gt 0 ] && DRAFTS=("$@") || DRAFTS=(11 12 13 14 15)
mkdir -p "$OUT"
KAD="$SRC/protocols/kad"

# draft -> patch (none for 15), then "test file:target file" pairs (the test file is appended to
# the target, or becomes it).
declare -A PATCH=( [11]=p2_11_disjoint_outcome.patch [12]=p2_12_client_mode.patch
                   [13]=p2_13_config_durations.patch [14]=p2_14_stop_providing.patch [15]="" )
declare -A TESTS=( [11]="p2_11_disjoint_outcome.rs:src/behaviour/test.rs"
                   [12]="p2_12_client_mode_dialed.rs:tests/client_mode_dialed.rs"
                   [13]="p2_13_config_durations.rs:src/behaviour/test.rs"
                   [14]="p2_14_stop_providing.rs:src/behaviour/test.rs"
                   [15]="p2_15_late_reply.rs:src/behaviour/test.rs" )

restore() { git -C "$SRC" checkout -q -- protocols/kad; git -C "$SRC" clean -fdq protocols/kad; }
add_tests() {
    local pair t f
    for pair in ${TESTS[$1]}; do
        t="$HERE/${pair%%:*}"; f="${pair##*:}"
        { echo; cat "$t"; } >> "$KAD/$f"
    done
}

echo "rust-libp2p $(git -C "$SRC" rev-parse --short HEAD), $(rustc --version)"
for d in "${DRAFTS[@]}"; do
    restore; add_tests "$d"
    (cd "$SRC" && cargo test -p libp2p-kad --no-fail-fast -- --nocapture --test-threads 1 repro_ dialed_client) > "$OUT/$d-master.log" 2>&1
    echo "$d unmodified: exit $?, $(grep '^test result' "$OUT/$d-master.log" | tr '\n' ' ')"
    [ -n "${PATCH[$d]}" ] || continue
    restore; git -C "$SRC" apply "$HERE/${PATCH[$d]}" || { echo "$d: the patch does not apply"; continue; }
    add_tests "$d"
    (cd "$SRC" && cargo test -p libp2p-kad --no-fail-fast -- --nocapture) > "$OUT/$d-patched.log" 2>&1
    echo "$d patched:    exit $?, $(grep '^test result' "$OUT/$d-patched.log" | tr '\n' ' ')"
done
restore
