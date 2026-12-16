#!/usr/bin/env bash
# [quinn upstream drafts] One issue test on a revision of a quinn clone (not third_party/quinn, so a re-check on
# upstream's current main needs no fetch into the repository). A detached worktree of the clone at REV under $OUT,
# the test file's body appended to `connection/streams/state.rs`'s `mod tests` (the only change), then
# `cargo test -p quinn-proto --lib NAME -- --nocapture`.
#   run_one.sh CLONE REV TESTFILE NAME      NAME = --all: quinn-proto's whole suite, nothing appended (TESTFILE = -)
#   PATCH=../fixes/q9.patch run_one.sh ...  the revision with a patch applied, in its own tree
#   CARGO_FLAGS=--release run_one.sh ...    a build without overflow checks
#   OUT (default /dev/shm/$USER-quinn-upstream-wt), CARGO (default: the rustup stable toolchain)
set -euo pipefail
CLONE="$1"; REV="$2"; TEST="$3"; NAME="$4"
OUT="${OUT:-/dev/shm/$USER-quinn-upstream-wt}"; mkdir -p "$OUT"
BIN="$(dirname "${CARGO:-$HOME/.rustup/toolchains/stable-x86_64-unknown-linux-gnu/bin/cargo}")"; export PATH="$BIN:$PATH"
SHA="$(git -C "$CLONE" rev-parse --short=8 "$REV^{commit}")"
W="$OUT/tree-$SHA${PATCH:+-$(basename "$PATCH" .patch)}"
[ -d "$W" ] || git -C "$CLONE" worktree add -q --detach "$W" "$SHA"
git -C "$W" checkout -q -- quinn-proto
[ -n "${PATCH:-}" ] && git -C "$W" apply "$PATCH"
export CARGO_TARGET_DIR="$W/target"
echo "== $SHA${PATCH:+ + $(basename "$PATCH")} ${CARGO_FLAGS:-} $NAME ($(rustc --version))"
if [ "$NAME" = "--all" ]; then
  (cd "$W" && cargo test -q ${CARGO_FLAGS:-} -p quinn-proto 2>&1) | grep -E "^test result|FAILED|panicked|^error" | tail -40
  exit 0
fi
python3 - "$W/quinn-proto/src/connection/streams/state.rs" "$TEST" <<'PY'
import sys
f, t = sys.argv[1], sys.argv[2]
s = open(f).read().rstrip()
assert s.endswith("}"), "state.rs must end with the tests module"
open(f, "w").write(s[:-1] + "\n" + open(t).read() + "}\n")
PY
(cd "$W" && cargo test -q ${CARGO_FLAGS:-} -p quinn-proto --lib "$NAME" -- --nocapture 2>&1) | grep -vE "^\s*(Compiling|Downloaded|Downloading)" | tail -30
