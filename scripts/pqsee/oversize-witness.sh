#!/usr/bin/env bash
# Add a private-module test to a temporary archive. Leave the checkout intact.
set -euo pipefail
cd "$(dirname "$0")/../.."
# The finding is in 0.3.5, before the correction, not in the pinned version.
commit=530f6cf238b32bfb092ff54064f768f451a4d317
scripts/fetch_pqsee.sh
git -C third_party/pqsee cat-file -e "$commit^{commit}" 2>/dev/null ||
    git -C third_party/pqsee fetch -q --depth=1 https://github.com/ncsa/pqsee "$commit"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
git -C third_party/pqsee archive "$commit" src/pqsee-rs | tar -x -C "$tmp"
cd "$tmp/src/pqsee-rs"
cat >>src/capture/udp.rs <<'RUST'

#[test]
fn oversized_handshake_followed_by_body() {
    let mut sink = CryptoSink::default();
    let mut out = Vec::new();
    // A 16,641 byte message, including its four byte handshake header.
    let first = sink.write(0, &[1, 0, 0x40, 0xfd], &mut out);
    assert_eq!(first, Err(()));
    assert!(out.is_empty());
    assert!(!sink.finished);
    // A later contiguous fragment, arriving after the earlier error.
    let mut out = Vec::new();
    let second = sink.write(4, &[0x41], &mut out);
    println!("length={} second={second:?} out={out:?}", sink.length);
    assert!(out.is_empty(), "rejected handshake forwarded unframed bytes");
}
RUST
rustup run 1.100.1 cargo test --locked --lib oversized_handshake_followed_by_body -- --nocapture
