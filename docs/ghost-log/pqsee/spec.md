# Capture contract v2

[Model and LogProtocol](../../../src/protocol/Pqsee/model.rs) ·
[Safety](../../../src/protocol/Pqsee/safety.rs)

The source is the confirmed safety contract and the wire layout used by
PQSee's `capture/handshake.rs` (the one-byte type and big-endian uint24
length in TLS Handshake). All stream policies below belong to the monitor.
There is no handshake authentication, active TCP acknowledgement, QUIC
STREAM flow control or assumption that retransmissions agree. ReFlex's
active endpoint models have those endpoint or peer obligations. CRYPTO
offsets and the synthetic TLS record require their own passive model.

The host may provide any input. Each observer starts fresh in one mode.
`next` existentially hides the label of `action`. The model records ordered
batches and bytes, including empty returns. No representation invariant
is a guard of `next`. A change of mode requires a new run.

* **TCP.** A segment's start is the frontier plus its signed 32-bit
  sequence displacement. Add this range to the observed set. A returned
  chunk must be nonempty and start at exactly the next unread offset, and
  each of its bytes must have been observed at its own offset. The bytes of
  one chunk may come from several ranges, because a longer copy of a held
  segment adds its tail to it. Advance by the batch's total byte length, wrapping
  the sequence cursor modulo 2^32. Loss is permanent, with no output then
  or later. This is a safety relation. It leaves buffering policy, including
  the decision to drop data, to the port. It does not force delivery, pick
  a winner for inconsistent TCP duplicates, or assign distinct physical
  identities to packets with ambiguous sequence numbers.
* **TLS.** Append to the selected side. Only dispatch the next full frame,
  with its exact type, side and body. Advance by its declared size. Await a
  handler outcome before another dispatch. Continuation resumes at that
  cursor. Normal end requires an incomplete suffix (possibly empty) and
  retains exactly it. Stop clears that side. Malformed with successful
  violation reporting clears both. I/O failure, including reporting failure,
  retains both undrained buffers. Stop, malformed and I/O terminate this
  interpreter epoch. The nondeterministic handler outcome abstracts away
  body semantics, logging and event metadata.
* **QUIC.** Each input fills only absent positions of an unbounded byte
  map. The consumed prefix can only grow in agreement with that map. A
  successful nonempty new write drains to a gap. The cumulative output is
  empty before four bytes or for an oversized declaration. Otherwise it
  equals `16 03 03`, two big-endian size bytes and the available prefix
  through the first handshake, capped by its declared end. The size limit
  is 16,640 including the four-byte header. Consuming a block that exceeds
  either bound returns an error, preserving output through the allowed end.
  Empty and wholly old writes may succeed after an error.

`theorem_safety` quantifies over arbitrary ordered positions of every raw
initial/next trace. `safe` bounds cursors, checks both live TLS suffixes at
idle, and bounds first-handshake output. `keeps` proves frontier monotonicity
and permanent loss, terminal TLS states, persistence of every known QUIC
byte, and prefix growth of consumed and forwarded data. `batch` proves
per-chunk provenance and adjacency. The labeled action itself specifies the
exact payloads and error frames. These are proof obligations for the port.

One condition is weaker than in v1. `contiguous` required each chunk to be the
suffix of one observed segment. Now each byte of a chunk must have been
observed at its own offset, because PQSee 0.3.13 and later can join two copies
of a segment. The other TCP, TLS and QUIC conditions are as in v1, and the
oversized-input correction changed the implementation, not the contract. See
[findings](findings.md).

The models of connections, DNS over TCP and IKEv2 negotiations, new for PQSee
1.1.0, are described with their components: [flow and DNS](flow.md),
[IKE](ike.md).

## Phase 2 check

With the [calibration toolchain](calibration.md), run
`scripts/pqsee/check.sh --verify-only-module protocol::Pqsee::model --verify-only-module protocol::Pqsee::safety`.
The targeted run on the phase 2 sources verified 9 obligations, 0 errors,
exit 0, 1.448 s. A scan for `assume`, `admit` and `external_body` found none.
