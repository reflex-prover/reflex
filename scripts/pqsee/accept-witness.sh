#!/usr/bin/env bash
# Show PQ-02 and PQ-03 on PQSee 0.3.12, in a temporary archive. The tests state
# the behavior of 0.3.13, so both fail there: exit 101 confirms the findings.
# With an argument, test that PQSee commit instead.
set -euo pipefail
cd "$(dirname "$0")/../.."
commit=${1:-204d39edb75fb308a5a4be84b9c1e33e8d4a5960}
scripts/fetch_pqsee.sh
git -C third_party/pqsee cat-file -e "$commit^{commit}" 2>/dev/null ||
    git -C third_party/pqsee fetch -q --depth=1 https://github.com/ncsa/pqsee "$commit"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
git -C third_party/pqsee archive "$commit" src/pqsee-rs data | tar -x -C "$tmp"
cd "$tmp/src/pqsee-rs"
cat >>src/capture/tcp.rs <<'RUST'

#[test]
fn witness_longer_copy_keeps_its_tail() {
    let mut e = Endpoint { next_seq: Some(0), ..Default::default() };
    assert!(e.accept(5, b"wor").is_empty());
    // The retransmission starts at the same byte and carries three more.
    assert!(e.accept(5, b"world!").is_empty());
    let out = e.accept(0, b"hello").concat();
    assert_eq!(String::from_utf8(out).unwrap(), "helloworld!");
}

#[test]
fn witness_repeated_segment_loses_nothing() {
    let mut e = Endpoint { next_seq: Some(0), ..Default::default() };
    let held = vec![7; MAX_PENDING - 1000];
    e.accept(1, &held);
    assert!(!e.lost);
    // The same segment again needs no more memory.
    e.accept(1, &held);
    assert!(!e.lost, "a repeated segment ended the stream");
    assert_eq!(e.accept(0, b"x").concat().len(), held.len() + 1);
}
RUST
rustup run 1.100.1 cargo test --locked --lib witness_
