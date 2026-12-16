#!/usr/bin/env bash
# [delta-rs upstream drafts] Run the issue test of draft 01 on an upstream revision. The revision is the tree that
# ../witness/run.sh exported under $WORK_ROOT/<sha8> (run that first; it keeps one target directory per revision).
# The test is inserted at the end of `mod tests` of crates/core/src/kernel/transaction/mod.rs, the only change, and
# removed again afterwards.
#   run.sh <sha8> [test filter]     default filter: lost_commit_response; WORK_ROOT as for ../witness/run.sh
#   PATCH=01_lost_response_version_0.patch run.sh <sha8>     the same with the draft's patch applied (absolute path)
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
SHA="${1:?sha8 of an exported revision}"; shift || true
CARGO="${CARGO:-$HOME/.rustup/toolchains/1.96.0-x86_64-unknown-linux-gnu/bin/cargo}"
export PATH="$(dirname "$CARGO"):$PATH"
WORK="${WORK_ROOT:-${TMPDIR:-/tmp}/delta-witness}/$SHA"
F="$WORK/crates/core/src/kernel/transaction/mod.rs"
[ -f "$F.orig" ] || cp "$F" "$F.orig"
cp "$F.orig" "$F"
[ -n "${PATCH:-}" ] && (cd "$WORK" && patch -p1 -s < "$PATCH")
python3 - "$F" "$F" "$HERE/01_lost_response_version_0.rs" <<'PY'
import sys
src, dst, t = sys.argv[1:4]
s = open(src).read().rstrip()
assert s.endswith("}"), "mod.rs must end with the tests module"
open(dst, "w").write(s[:-1] + "\n" + open(t).read() + "}\n")
PY
echo "delta-rs @ $SHA, $("$CARGO" --version)"
cd "$WORK"
CARGO_TARGET_DIR="$WORK/target" CARGO_PROFILE_DEV_DEBUG=0 \
  "$CARGO" test -p deltalake-core --features datafusion --lib "${1:-lost_commit_response}" -- --nocapture --test-threads=1 2>&1 |
  grep -vE "^\s*(Compiling|Downloaded|Downloading|Checking)" || true
cp "$F.orig" "$F"
