# Phase 0. Calibration

ReFlex base `acb2e8e7301f37d7dc45eb72b90fe3e1f412fd37`, macOS arm64,
Rust 1.100.1. Both the release API and the binary URL for the quickstart's
rolling `0.2026.12.11.db8bdff` returned 404. The next stable Verus
`0.2026.12.13.c2ee748` uses the same compiler and passes the hash-table
spec probe. The GitHub release digest for the arm64-macos zip was checked
against the download.

```sh
V=0.2026.12.13.c2ee748
export VERUS_BIN="$HOME/.local/opt/verus/$V/verus-arm64-macos/verus"
"$VERUS_BIN" --cfg vstd_hash_wf --crate-type=lib src/lib.rs \
  --verify-only-module examples::ghost_log_toy::model \
  --verify-only-module examples::ghost_log_toy::image \
  --verify-only-module examples::ghost_log_toy::server \
  --verify-only-module examples::ghost_log_toy::path
```

Targeted result was 35 verified, 0 errors, exit 0 in 97.64 s. This matches
the quickstart. The guide dates the playbook's 32 to an older revision.
The sequential delta-rs case (§9.1 of its roadmap) supplies the pattern for
one closed segment at a time, independent I/O histories and composition.

At PQSee `530f6cf238b32bfb092ff54064f768f451a4d317`, from
`src/pqsee-rs`, using the same verifier and compiler, the baseline was as follows.

| Command | Coverage | Result | Exit | Seconds |
|---|---|---|---|---|
| `./verify-verus.sh "$VERUS_BIN"` | 12 standalone parser modules | 46 verified, 0 errors | 0 | 5.742 |
| `rustup run 1.100.1 cargo test --locked` | library, binary and doctests | 165 passed, 0 failed | 0 | 1.043 |

These checks establish the baseline only. They leave the stateful paths to the new case.
