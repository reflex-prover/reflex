# PQSee capture streams

[Verification results](verification-summary.md) · [Specification](spec.md) ·
[Port changes](port-audit.md) · [Host contract](host-contract.md) ·
[Review index](audit-surface.md)

## Claim

For [pqsee 1.1.0](https://github.com/ncsa/pqsee/tree/ea410527d01249ad0b3452aa3c23d9f52de6b70a/src/pqsee-rs),
which contains the [oversize fix](../../../third_party/pqsee-oversize.patch), given serialized,
bounded calls within a stream epoch, TCP `Endpoint::accept` with `advance` returns
contiguous bytes, each observed at its offset, at most once per offset and stops
on loss, TLS
`Tls::handshake_data` dispatches complete messages in order and retains the
incomplete suffix on normal return with explicit stop and error semantics,
and QUIC `CryptoSink::write` with `deliver` preserves the earliest byte at
each offset and forwards only the first size-accepted handshake in order.

Two newer components cover what happens around the streams: which connection a
packet belongs to and where DNS over TCP starts ([flow and DNS](flow.md)), and
what the record of an IKEv2 negotiation holds ([IKE](ike.md)). Each has its own
boundary, stated there. The list below is about the three stream components.

## Verified boundary

* One TCP receive direction with an initial sequence number, including wrap,
  duplicate and overlapping ranges, gaps, out-of-order blocks, and permanent
  loss at the 4 MiB pending budget, which counts 96 bytes per held segment. Observe returned chunks before further
  analyzer selection. Interpret sequence numbers by the signed 32-bit
  difference from the current frontier, as a passive monitor must. Physical
  identity across ambiguous sequence wraps requires the usual half-space
  interpretation. Bytes already held are never replaced by a
  conflicting retransmission. Bytes that arrive behind a held range that they
  overlap from an earlier offset have no such promise.
* One live TLS interpreter, both directions. Observe each attempted dispatch
  (type, body and direction), the remaining buffers, stop and I/O result.
  Body handling, events, and violation reporting supply outcomes. An I/O
  failure ends processing. The implementation can retain already dispatched
  bytes on that path, so retrying after an I/O failure is outside this claim.
* One QUIC direction between resets. Observe bytes appended to the fresh
  output vector and the result, including partial output before an error.
  A Retry starts a fresh sink. The size check counts the four handshake
  header bytes. The host can continue after a violation.
* No simultaneous mutation or replacement of a live component, disk state
  or crash recovery. Host input sizes and total stream extents must fit
  machine arithmetic and allocation. The concrete bounds belong in the
  entry contracts. The host provides the original inputs and observes
  results in order. Decryption, capture, connection routing (see [flow](flow.md)), handler
  semantics, logging and downstream interpretations are outside these
  claims. No progress property or end-to-end peer authentication is claimed.

## Source

Run `scripts/fetch_pqsee.sh` for the pristine [pin](../../../third_party/pqsee.lock).
The three source files under `src/pqsee-rs/src/capture` are `tcp.rs`, `tls.rs`
and `udp.rs`. Framing also uses `handshake.rs`. The pin contains the
correction. The first version of this case used 0.3.5 with the patch applied.
See [the witness](findings.md) and [toolchain and baseline](calibration.md).
The target specification is the passive analyzer contract above, revision 2.
The active Tcp and Quic STREAM models require sender and connection behavior
that is absent at these boundaries.
