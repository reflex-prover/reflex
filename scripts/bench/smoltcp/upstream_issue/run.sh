#!/usr/bin/env bash
# Runs one issue-draft test module (reports/upstream-drafts/smoltcp/06.., 07..) against an UNMODIFIED
# smoltcp checkout: the tree is exported to a scratch directory under /dev/shm and the module is
# appended to src/socket/tcp.rs; no library code changes. Needs cargo >= 1.91 (edition 2024).
# Usage: run.sh <smoltcp git checkout> <module.rs> [--release] [patch file]
set -euo pipefail
SRC="$1"; MOD="$(readlink -f "$2")"; PROFILE="${3:-}"; PATCH="${4:-}"
WORK="$(mktemp -d /dev/shm/smoltcp-issue-XXXXXX)"
trap 'rm -rf "$WORK"' EXIT
git -C "$SRC" archive HEAD | tar -x -C "$WORK"
echo "smoltcp @ $(git -C "$SRC" rev-parse --short HEAD)${PATCH:+ + $(basename "$PATCH")}"
[ -n "$PATCH" ] && ( cd "$WORK" && patch -p1 --quiet < "$(readlink -f "$PATCH")" )
printf '\n' >> "$WORK/src/socket/tcp.rs"; cat "$MOD" >> "$WORK/src/socket/tcp.rs"
cd "$WORK"
cargo test $PROFILE --lib repro -- --nocapture --test-threads=1 2>&1 | grep -E "^test |observed|panicked at|test result|^error|^warning: unused" || true
