# PQSee capture streams

The [corrected port](../../../src/ports/pqsee/) delivers contiguous TCP
bytes at most once per logical offset and stops after loss, dispatches
complete TLS handshakes in order with explicit suffix and error rules, and
preserves earlier QUIC CRYPTO bytes while forwarding only the first
size-accepted handshake.

## PQSee 1.1.0

The sections after this one describe the first version of the case, for PQSee
0.3.5. This one describes the current sources, which follow
[PQSee 1.1.0](https://github.com/ncsa/pqsee/tree/ea410527d01249ad0b3452aa3c23d9f52de6b70a/src/pqsee-rs).
Since 0.3.13, `Endpoint::accept` adds the tail of a longer copy to a segment it
already holds and counts 96 bytes for each held segment.

| Change to the TCP contract | Effect |
|---|---|
| Each delivered byte was observed at its own offset. Before, each chunk was the suffix of a single observed segment. | Weaker, because a chunk can now join two copies |
| Bytes already held are never replaced | New |
| Without loss, the block held at the offset of a segment after a gap is at least as long as the segment | New, excludes [PQ-02](findings.md) |
| A segment after a gap causes loss exactly when the bytes and overhead it adds go over 4 MiB | Exact, before only sufficient. Excludes [PQ-03](findings.md) |

Both conditions that exclude PQ-02 and PQ-03 are in the contract of the recorded
entry, `TcpPort::accept`, and of `Endpoint::accept`.

The TLS and QUIC contracts are unchanged. `scripts/pqsee/verify.sh` ran on
Linux x86_64 in an Ubuntu 24.04 container on Rocky Linux 9, with Verus
0.2026.12.20.7c69201 and Rust 1.100.1.

| Check | Result |
|---|---|
| PQSee case, with the [flow and DNS](flow.md) and [IKE](ike.md) components of 1.1.0 | 181 verified, 0 errors, for 64-bit and for 32-bit processors |
| The same before them | 84 verified, 0 errors |
| With the shared ghost-log modules | 416 verified, 0 errors |
| Port compared with the Rust source | 1,006 TCP, 1,002 QUIC and 1,055 TLS sequences matched |
| Broken variants, twenty-four of them new for 1.1.0 | 43 of 43 rejected |
| Flows compared with PQSee's own `tcp.rs` | 4,541 of 4,541 matched |
| IKE negotiations compared with PQSee's own `ike.rs` | 200,000 of 200,000 matched |

**Trusted, not proved.** Verus, Z3, vstd and the Rust compiler; the four
standard-library operations in the [manifest](../../../src/ports/pqsee/surface/trusted.txt);
the [host contract](host-contract.md); and that the port behaves as the Rust
source, which the comparison supports but does not prove. The full repository
build was not repeated for this change. Everything listed under trust and
limits below still applies, including no guarantee of progress.

## The first version, PQSee 0.3.5

**What was proved.** The theorem covers a separate instance for each
[confirmed boundary](README.md). Its inputs are serialized calls to one
TCP direction, one TLS interpreter with two buffers, or one QUIC direction
within a Retry epoch. The host chooses the starting point and supplies
bounded input and memory. The proof covers the port. Testing and source
review connect it to the Rust application.

| Source | Revision |
|---|---|
| PQSee 0.3.5 | [530f6cf238b32bfb092ff54064f768f451a4d317](https://github.com/ncsa/pqsee/tree/530f6cf238b32bfb092ff54064f768f451a4d317/src/pqsee-rs) |
| Corrected PQSee | Local commit `e71b3e17bdf4bbcb10d1552c03b4cc8e8eab9719`, reproducible with the [patch](../../../third_party/pqsee-oversize.patch) |
| ReFlex | Base `acb2e8e7301f37d7dc45eb72b90fe3e1f412fd37`, branch `verify/pqsee` |
| Proof sources | `7d40e92b7ec6fce723ce311232c3eabae0999f8e` |
| Reproduction scripts and audit index | `ebc35c592927bb6ca9af6dc03780c129ac4da2da` with the same Rust sources |

## Finding PQ-01

At the public pin the QUIC sink rejected a 16,641-byte declaration but
accepted a later body fragment and forwarded it without a record header.
This breaks the required equality between cumulative output and the framed
prefix of an accepted handshake. The [two-write witness](findings.md) ran
on upstream before any port changes. The correction checks the stored
length at each delivery. Regression tests cover the 16,640-byte limit and
one byte over it. Removing that check now fails the proof.

## Proof and review

[Capture contract v1](spec.md) models a passive observer with arbitrary
inputs. The source is the confirmed stream contract and PQSee's handshake
framing. This case defines new passive actions because the active TCP and
QUIC STREAM models include endpoint and peer obligations. The approved
actions and guards stayed unchanged through the proof.

* [model.rs](../../../src/protocol/Pqsee/model.rs) defines `init`, `next`
  and the labeled TCP batch, TLS feed, dispatch, continuation and end,
  CRYPTO fragment and source actions. [theorem_safety](../../../src/protocol/Pqsee/safety.rs)
  proves safety and preservation over all ordered pairs of raw trace positions.
  The labels give the actual bytes, status, direction and ordered chunks.
* [theorem_exec_pqsee](../../../src/ports/pqsee/exec_bridge.rs) accepts a
  tracked execution built by the [start and run functions](../../../src/ports/pqsee/trace.rs).
  Its only requires clause is `host_ok`. The capture source satisfies its
  node contract, calls have consistent nonoverlapping times and each receipt
  has a matching earlier send. The proof derives a schedule and a
  [distributed behavior](../../../src/protocol/Pqsee/compose.rs), matches
  the last concrete view, and checks the ordered local actions and I/O.
  See the [premises and providers](host-contract.md).
* The [port ledger](port-audit.md) accounts for 200 verbatim and 79 adapted
  or omitted nonblank source lines across seven change categories, plus
  instrumentation. The [review index](audit-surface.md) covers the theorem
  definitions, ten entry points, three host methods and four trusted
  standard-library operations.

| Guide obligation | Evidence |
|---|---|
| 1. Protected ghost state | [Journal](../../../src/ports/pqsee/coupling.rs) holds the GLog. Channels and the execution retain GHist records. Constructors install them, and checked methods extend them. |
| 2. IOMatch | [Channel](../../../src/ports/pqsee/io.rs) equates each host history and its crossing record to the corresponding ordered projection. The three public steps prove input and output gains. |
| 3. Recorded handoff | [TCP and CRYPTO](../../../src/ports/pqsee/entries.rs) release exact returns. [TLS](../../../src/ports/pqsee/capture/tls.rs) checks the last send at the host method itself and records every terminal result. |
| 4. Interleaving | Each segment closes before another starts, including before a TLS callback. No pending action needs a ticket. |
| 5. Certification | [record](../../../src/ports/pqsee/record.rs) proves the complete action before opening, then uses `open_with`, `set_next`, the optional `send` and `close_done`. |
| 6. Composition | [CaptureWire](../../../src/ports/pqsee/exec_bridge.rs) connects the observer and arbitrary capture source through `theorem_exec_run` and `theorem_compose`. |

**Trust and limits.** In addition to the verifier, compiler and vstd,
the [manifest](../../../src/ports/pqsee/surface/trusted.txt) relies on the
standard library to return the least map key, the inclusive predecessor
and its byte length, the inclusive successor, and the exact suffix after
draining a vector prefix. The [handler](../../../src/ports/pqsee/capture/tls.rs)
can return arbitrary body and violation outcomes and change the stop and
flip flags. It has no access to the two buffers. The case adds no assumed
protocol steps or admitted proofs.

The host interprets TCP sequence numbers by signed displacement, bounds
arithmetic as in the [entry contracts](port-audit.md), supplies empty QUIC
output buffers and starts fresh after Retry. It retires TLS on stop,
malformed termination or I/O failure. Undrained bytes can remain on I/O
failure. No guarantee covers retrying that call, conflicting TCP payload
selection, progress, capture or decryption, body semantics, downstream
analysis, crash recovery, authentication, or composition of the three
components into the full application.

## Reproduction

All measurements here use macOS arm64, Rust 1.100.1 and Verus
`0.2026.12.13.c2ee748`. The named quickstart rolling artifact returned
404. The [calibration](calibration.md) records the replacement, digest
check, toy verification and original Rust results. Counts below overlap.

From the ReFlex root, with Verus on PATH, Python 3, Git and rustup available,
run the case independently of a local PQSee checkout.

```sh
export VERUS_BIN="$(command -v verus)"
scripts/pqsee/verify.sh
```

The [script](../../../scripts/pqsee/verify.sh) checks every proof module
and the top theorem explicitly. It then checks the case with all eight
shared ghost-log modules, inspects Verus intermediate code, runs the
comparison and mutations, and checks the Rust tests and parser proofs
in a temporary corrected archive. Run `scripts/pqsee/oversize-witness.sh`
separately to see the original regression fail.

## Negative controls

The [mutation script](../../../scripts/pqsee/negative_controls.py) first
requires a successful unmodified verification. It edits temporary copies,
expects exit 1 with a proof failure in the indicated source, and rejects
compiler errors and resource exhaustion as evidence.

| Change | Rejected |
|---|---:|
| Skip a TCP record, record the wrong QUIC result, certify without the action guard, return with the TLS status still owed | 4/4 |
| Assert false immediately before returning the top theorem's schedule | 1/1 |
| Change a recorded TLS direction, change only the host argument, discard the incomplete suffix | 3/3 |
| Replay a TCP prefix, cross a gap, resume after loss | 3/3 |
| Overwrite an earlier CRYPTO block, resume after rejecting an oversize declaration | 2/2 |

The unmodified theorem passes with default solver settings. At those
settings the false mutation exhausted the solver budget. For this pair
only, the script sets both Z3 quantifier instantiation thresholds to 5.0.
The original verifies 1/0 and the mutation fails 0/1 at `assert(false)`.
The resource limit is unchanged. The test checks for that exact diagnostic.

Separately, at `b24b41f1`, `scripts/glog_negative_controls.sh "$launcher"`
rejected 25/25 invalid handle operations and matched all 15 permitted
fresh/restart sites, exit 0 in 517.37 s. The launcher ran
`"$VERUS_BIN" --cfg vstd_hash_wf "$@"`. This shared test used a detached
worktree because it temporarily registers a module. The handle code and
the listed sites did not change afterward.

## Measured checks

| Tree and command | Result | Exit | Wall time |
|---|---|---:|---:|
| ReFlex `acb2e8e7`, [targeted quickstart command](calibration.md) | 35 verified, 0 errors | 0 | 97.64 s |
| PQSee `530f6cf`, `scripts/pqsee/oversize-witness.sh` from the ReFlex pin | 1 regression reproduced on original code | 101 | 6.670 s |
| PQSee `e71b3e1`, `./verify-verus.sh "$VERUS_BIN"` from src/pqsee-rs | 46 verified in 12 parser modules, 0 errors | 0 | 8.620 s |
| PQSee `e71b3e1`, `rustup run 1.100.1 cargo test --locked` from src/pqsee-rs | 161 library and 6 binary tests passed | 0 | 1.216 s |
| ReFlex `ebc35c59`, `scripts/pqsee/verify.sh` | 81 verified in 15 PQSee modules, 1 top theorem targeted, 316 including shared modules, 0 errors in the unmodified proofs | 0 | 186.68 s |
| Same script and revision, erased port against corrected Rust | 1,002 TCP, 1,002 CRYPTO and 1,055 TLS sequences matched, 13 mutations rejected, 46 parser proofs and 167 Rust tests passed in the fresh archive | 0 | Included above |

The same script checks StateMatch, ghost fields, I/O boundaries, the four
manifest entries, all three step contracts with zero gaps, and 161 items
in the audit index. Counts from the parser checks, the standalone crate
and the full ReFlex build measure different targets.

## Repository checks

Rust sources for these checks are at `7d40e92b`. The first full build on
`b24b41f1` encountered the existing RaftTla prefix lemma's resource limit.
At `1eedfd81` the inductive step moved into a separate proved lemma. This
removed the existing local limit of 40 and preserved the theorem and
protocol. No shared ghost-log source changed. A final binding check at
`7d40e92b` added the TLS callback precondition. Earlier builds superseded
by these changes were stopped and restarted.

The local jobs used Bash 5, SCons 4.11.1 and the same arm64 Verus release
for both launcher variables. The labels `verify` and `rolling` denote job
names. These runs do not establish compatibility with a separate historical
or rolling binary. The timing job used a separate worktree so both SCons
invocations could use their own native build directories.

```sh
export VERUS_BIN="$(command -v verus)"
export VERUS_BIN="$(realpath "$VERUS_BIN")"
export VERUS_PINNED="$VERUS_BIN" VERUS_ROLLING="$VERUS_BIN"
export VERUS_LIB_DIR="${VERUS_BIN%/*}" VERUS_PATH="$VERUS_BIN"
export RUST_TOOLCHAIN="$(dirname "$(rustup which --toolchain 1.100.1 rustc)")"
export RUST_TOOLCHAIN_ROLLING="$RUST_TOOLCHAIN"
export PATH="$RUST_TOOLCHAIN:$PWD/.git/pqsee-venv/bin:$PATH"
scons --verus-path="$VERUS_BIN" --skip-dotnet
scripts/ci_local.sh format lint test drift
scripts/ci_local.sh verify
scripts/ci_local.sh rolling
```

| Command | Result | Exit | Wall time |
|---|---|---:|---:|
| `scripts/ci_local.sh format lint test drift` at `ebc35c59` | All four jobs passed | 0 | 55.426 s |
| `scons --verus-path="$VERUS_BIN" --skip-dotnet` | **13,357 verified, 0 errors**. The subsequent native Linux runtime build failed on macOS | 2 | 999.25 s |
| `scripts/ci_local.sh verify` | **13,357 verified, 0 errors** with timing enabled. Same native build failure | 1 | 998.71 s |
| `scripts/ci_local.sh rolling` | Reused the verified rlib and encountered the same native build failure | 1 | 2.150 s |
| `scripts/locality/audit_surface_check.sh "$VERUS_BIN" "$out"` | All five indexes matched. No new step gaps, seven existing gaps across the repository and zero for PQSee | 0 | 172.60 s |
| `VERUS="$VERUS_BIN" scripts/bench/tikv/run.sh` | 672 trace lines matched | 0 | 36.557 s |
| Trigger inventory, timing guards and `VERUS_PATH="$VERUS_BIN" scripts/check_readme_quickstart.sh` from the verify job, run separately using its timing log | 0 trigger notes, checks passed, 2 quickstart obligations verified | 0 | 1.719 s |

The full Verus builds emitted warnings. The subsequent Cargo failure is in
[the Lion I/O crate](../../../runtime/lion-io/src/lib.rs), which explicitly
requires Linux `recvmmsg` and `sendmmsg`. The macOS socket address types
also require additional length fields. The runtime was left unchanged.

## Open work

All proof obligations for the stated PQSee boundary passed on macOS.
The native Lion runtime, its cluster tests and a complete green CI run
remain unconfirmed. The requester narrowed the handoff to macOS after the
two successful full proof checks. The extra Verita invocation and Linux
jobs were stopped. No Linux verification result is claimed. Applying the
result to the whole application still requires review of the host contracts
and of the source changes listed above.
