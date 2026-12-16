#!/usr/bin/env bash
# Fetch exactly the pinned public source. Never reset an edited checkout.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
LOCK="$ROOT/third_party/pqsee.lock"
DEST="$ROOT/third_party/pqsee"
url=$(sed -n 's/^url=//p' "$LOCK")
commit=$(sed -n 's/^commit=//p' "$LOCK")
if [ ! -d "$DEST/.git" ]; then
    git clone --no-checkout --depth=1 "$url" "$DEST"
    git -C "$DEST" checkout --detach -q HEAD
fi
if [ -n "$(git -C "$DEST" status --porcelain --untracked-files=no)" ]; then
    echo "Local edits at $DEST, refusing to switch revisions" >&2
    exit 1
fi
if [ "$(git -C "$DEST" rev-parse HEAD)" != "$commit" ]; then
    git -C "$DEST" fetch -q --depth=1 "$url" "$commit"
    git -C "$DEST" checkout -q --detach "$commit"
fi
test "$(git -C "$DEST" rev-parse HEAD)" = "$commit"
echo "pqsee @ $commit"
