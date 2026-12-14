#!/usr/bin/env bash
# Row 24 (contract-audit.md §9): two Engine unit tests on upstream openraft. A Pre-Vote round is open on a
# node that is a voter of the committed membership only, and a delayed AppendEntries carries the commit of
# the membership that removes it. Refused for its vote, the request does not advance the commit; accepted,
# it ends the round. Both tests pass: no round reaches its quorum on a node that has left both memberships.
# Usage: scripts/bench/openraft/witness/upstream/run_row24.sh UPSTREAM_SRC [WORK_DIR]
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../../../.." && pwd)"
HERE="$ROOT/scripts/bench/openraft/witness/upstream"
SRC="$1"
WORK="${2:-${TMPDIR:-/tmp}/openraft_witness_row24}"
TC="${TC:-/tmp/verus-test/rustup/toolchains/1.100.1-x86_64-unknown-linux-gnu/bin}"
export RUSTUP_HOME="${RUSTUP_HOME:-/tmp/verus-test/rustup}" RUSTUP_AUTO_INSTALL=0
export CARGO_HOME="${CARGO_HOME:-$WORK/cargohome}" RUSTC="$TC/rustc" RUSTDOC="$TC/rustdoc" PATH="$TC:$PATH"
rm -rf "$WORK/openraft" && mkdir -p "$WORK" && cp -r "$SRC" "$WORK/openraft"
cd "$WORK/openraft"
rm -rf target
echo "upstream at $(git rev-parse --short HEAD 2>/dev/null || echo unknown)"
echo "${TC##*/toolchains/}" | sed 's#-x86_64.*##; s#/bin##' > rust-toolchain
rm -f rust-toolchain.toml
patch -p1 < "$HERE/row24_pre_vote_removed_voter_test.patch"
T=engine::tests::pre_vote_removed_voter_test
echo "== debug"
"$TC/cargo" test -p openraft --lib "$T" 2>&1 | grep -E 'panicked|assertion|^test |test result|^error' || true
echo "== release"
"$TC/cargo" test --release -p openraft --lib "$T" 2>&1 | grep -E 'panicked|assertion|^test |test result|^error' || true
