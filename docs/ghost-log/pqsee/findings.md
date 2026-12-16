# Findings

## QUIC emitted body bytes after rejecting the header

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
