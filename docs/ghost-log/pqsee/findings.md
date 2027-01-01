# Findings

| ID | Finding | Affected | Corrected in |
|---|---|---|---|
| PQ-01 | [QUIC emitted body bytes after rejecting the header](#pq-01-quic-emitted-body-bytes-after-rejecting-the-header) | 0.3.5 | the [patch](../../../third_party/pqsee-oversize.patch), and the 0.3.13 pin |
| PQ-02 | [TCP dropped the tail of a longer retransmission](#pq-02-tcp-dropped-the-tail-of-a-longer-retransmission) | 0.3.5 to 0.3.12 | 0.3.13 |
| PQ-03 | [A repeated TCP segment could end the stream](#pq-03-a-repeated-tcp-segment-could-end-the-stream) | 0.3.5 to 0.3.12 | 0.3.13 |

## PQ-01: QUIC emitted body bytes after rejecting the header

The obligation is that output must start with the TLS record prefix of a
size-accepted first handshake. At `530f6cf238b32bfb092ff54064f768f451a4d317`,
run `scripts/pqsee/oversize-witness.sh`. It appends a test to a temporary
archive, leaving all upstream function bodies untouched. Rust 1.100.1,
one failed test, exit 101, 6.670 s. This was a runtime witness found during
scope review, before the port.

1. Write `01 00 40 fd` at offset 0. The declared size including the header is
   16,641, one above the cap. The call returns an error with empty output,
   leaving a nonzero length and an unfinished sink.
2. Write `41` at offset 4. The sink returns success with output `[65]`.
   It skipped the initial length check and never emitted a TLS record header.

The caller passes nonempty output to TLS before checking the result. A
flow above 10 KiB can keep processing after a violation. The test establishes
the sink behavior. It does not exercise decryption or demonstrate a downstream
misclassification.

With the requester's authorization, `e71b3e17bdf4bbcb10d1552c03b4cc8e8eab9719`
checks the stored length on each delivery. Tests cover later writes and
the largest accepted handshake. From `src/pqsee-rs`,
`rustup run 1.100.1 cargo test --locked` passed 167 tests, 0 failed, exit 0
in 1.785 s on the corrected tree. This fix is separate from port adaptations.

## PQ-02: TCP dropped the tail of a longer retransmission

`Endpoint::accept` holds segments that arrive after a gap, keyed by offset. If
a segment was already held at an offset, it ignored any other segment that
starts there, even a longer one. A sender may well retransmit with more data.

1. The stream starts at 0. `wor` arrives at 5 and is held.
2. `world!` arrives at 5. Its last three bytes are dropped.
3. `hello` arrives at 0 and fills the gap. The analyzer gets `hellowor`, not
   `helloworld!`.

The receiver has all the bytes, so the sender has no reason to send them again.
The monitor then waits at the gap, and a TLS or SSH handshake there can stay
incomplete. The analyzer is never given a wrong byte.

## PQ-03: a repeated TCP segment could end the stream

The same code compared the size of the new segment with the 4 MiB budget
before it looked for a copy that it already held. With the budget nearly full,
a plain repetition of a held segment, which needs no memory, marked the stream
as lost. All held bytes were discarded and nothing more was delivered.

## Witness, correction and proof of PQ-02 and PQ-03

`scripts/pqsee/accept-witness.sh` adds one test for each to a temporary copy of
PQSee 0.3.12 (`204d39edb75fb308a5a4be84b9c1e33e8d4a5960`) and leaves its code
as it is. Both tests fail, exit 101. They also fail on 0.3.5
(`530f6cf238b32bfb092ff54064f768f451a4d317`) and pass on the pin, when the
script gets that commit as its argument.

An audit of the Rust code found PQ-02, and writing the witness for it showed
PQ-03. The first proof did not find them and could not: its contract was one of safety, which left
the port free to drop data and to declare a loss. The contract of `accept` now
excludes both. Unless the stream is lost, the block at the offset of a new
segment after a gap is at least as long as that segment (`held_to`), and the
stream is lost exactly when the bytes and overhead that the segment adds go
over the budget. `negative_controls.py` puts each behavior back into the port,
and the proof rejects it. These are conditions on `accept`. The top theorem
still promises safety, not delivery.

We did not measure how often real traffic triggers either one.
