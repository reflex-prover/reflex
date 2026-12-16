#!/usr/bin/env bash
# [QD6 issue drafts] Run the drafts' tests on Qdrant `dev` (REV, default origin/dev) as it is, then with each patch
# (fixes/e1c.patch for 01, 05_candidate.patch for 05). The tests are appended to tests/ops/transfer.rs, the only
# change besides a patch.
#   run_all.sh [REV]
# Environment: QDRANT_REPO (a clone of qdrant/qdrant, default third_party/qdrant), QDRANT_DEV_TREE, QDRANT_DEV_TARGET,
# QDRANT_DEV_TOOLCHAIN (dev asks for a newer rustc than the pin: Cargo.toml `rust-version`).
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"; ROOT="$(cd "$HERE/../../../.." && pwd)"; REV="${1:-origin/dev}"
D=/dev/shm/zihao-qdrant; T="${QDRANT_DEV_TREE:-$D/tree-dev}"; Q="${QDRANT_REPO:-$ROOT/third_party/qdrant}"
TARGET="${QDRANT_DEV_TARGET:-$D/target-dev}"
git -C "$Q" fetch -q origin dev
[ -d "$T" ] || git -C "$Q" worktree add -q --detach "$T" "$REV"
git -C "$T" checkout -q --detach "$REV"; git -C "$T" checkout -q -- .
[ -d "$TARGET" ] || { [ -d "$D/target-pin" ] && cp -r "$D/target-pin" "$TARGET" || mkdir -p "$TARGET"; }
source "$ROOT/scripts/bench/qdrant/env.sh"; export CARGO_TARGET_DIR="$TARGET"
if [ -n "${QDRANT_DEV_TOOLCHAIN:-}" ]; then
  export RUSTUP_TOOLCHAIN="$QDRANT_DEV_TOOLCHAIN"; export PATH="$RUSTUP_HOME/toolchains/$RUSTUP_TOOLCHAIN/bin:$PATH"
fi
F=lib/storage/src/content_manager/consensus_state_machine/tests/ops/transfer.rs
T01="deactivating_transfer_destination_is_replay_safe"
T02="removing_transfer_source_keeps_an_active_replica deactivating_transfer_source_keeps_an_active_replica aborting_transfer_keeps_an_active_replica second_start_under_registered_name_is_one_record deactivating_transfer_source_is_replay_safe"
T03="start_to_destination_in_transfer_state_is_replay_safe"
T04="dropping_shard_key_leaves_no_transfer_of_its_shards aborting_transfer_of_dropped_shard_leaves_new_shard_alone finishing_scale_down_leaves_no_transfer_of_its_shard aborting_scale_up_leaves_no_transfer_of_its_shard"
T05="deactivating_scale_up_target_replica_in_transfer_is_replay_safe"
T06="resharding_transfer_into_other_shard_keeps_it_active finishing_scale_up_leaves_new_shard_active"
TESTS="$T01 $T02 $T03 $T04 $T05 $T06"
run() {
  echo "== $1 (qdrant $(git -C "$T" rev-parse --short HEAD))"
  for t in $2; do
    r=$(cd "$T" && cargo test -q -p storage --lib "$t" -- --nocapture 2>&1 | grep -E "^test result" | head -1 || true)
    echo "$t: ${r:-no result}"
  done
}
# Qdrant's own state machine tests, without the drafts' tests (those of the other drafts fail by design)
suite() {
  git -C "$T" checkout -q -- "$F"
  echo "consensus_state_machine: $(cd "$T" && cargo test -q -p storage --lib consensus_state_machine 2>&1 | grep -E "^test result|FAILED" | head -12 || true)"
}
fresh() { git -C "$T" checkout -q -- .; cat "$HERE"/0*.rs >> "$T/$F"; }
fresh
run "dev" "$TESTS"
suite
for patch in "$ROOT/scripts/bench/qdrant/fixes/e1c.patch:$T01" "$HERE/05_candidate.patch:$T05"; do
  file="${patch%%:*}"; tests="${patch#*:}"; fresh
  if (cd "$T" && git apply --check "$file" 2>/dev/null); then
    (cd "$T" && git apply "$file"); run "dev + $(basename "$file")" "$tests"; suite
  else
    echo "== dev + $(basename "$file"): the patch does not apply to $(git -C "$T" rev-parse --short HEAD)"
  fi
done
fresh
