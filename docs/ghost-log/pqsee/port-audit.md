# Port ledger

All paths below are relative to `src/pqsee-rs/src/capture` in the corrected
[pin](README.md) and `src/ports/pqsee/capture` in ReFlex. The Apache-2.0
license is beside the port. Phase 3 is the executable baseline for later
instrumentation. [The oversize correction](findings.md) is a separate diff
against upstream. No transpiler output is involved.

| Site | Adaptation and reason |
|---|---|
| All modules | Keep the selected functions and their callees. Omit unrelated analyzers, tests outside the component, connection-only fields and imports. Expose fields and constructors to the comparison driver. Explicit zero, empty and false initializers replace derives. TCP also takes the host's optional starting sequence. Replace doc comments with provenance and proof explanations. |
| `handshake.rs` | The crate feature moves to the crate root for the loop attribute. Remaining lines copied byte for byte. |
| `tcp.rs` Endpoint | Omit seen, established and fin, which neither selected function reads. Split wrapping subtraction, signed truncation and sign extension to prove the half-space interpretation. Keep order of size update, loss, duplicate, insert and drain. Write vec literal as creation then push. Expand while-let as loop with identical break. Bind first key by value via std_ops. Use an explicit match for Option::map in advance. |
| `udp.rs` CryptoSink | Fold the constant to 16640. Bind predecessor key and length and successor key via std_ops, then match the Option instead of map_or. Expand the removal loop and error propagation without delaying chunk removal or delivery. Local slice cursor for the mutable argument. Empty check, first byte and tail for split_first. Match the optional declared size explicitly. Quotient and remainder by 256 for the big-endian u16 bytes after bounding length. |
| `tls.rs` Tls | Keep the handshake pair and stop/flip flags. Host trait callbacks stand for body dispatch, violation reporting and events. They receive the same arguments and can change the flags observed by the loop. The host owns other fields and cannot mutate the handshake pair. Map the opaque I/O error payload to unit, preserving whether the error occurred and where it returns. Boolean-to-index cast is 0 or 1. Use std_ops for copying and a drain wrapper. |
| `std_ops.rs`, `tls.rs::drain` | Trusted std boundaries for first key, greatest key at most the cursor, least key at least the cursor, and removal of a vector prefix. Their bodies call the original std operations. Verified copy_bytes uses extend_from_slice for the unsupported slice to_vec. Tree insertion, lookup, deletion and clearing use vstd. |
| Proof-only changes | verus! wrappers, imports, broadcast groups, erased inputs, requires/ensures, proof blocks, loop annotations and mathematical lemmas, including ranges.rs. No callback is moved across an update. |

The TCP gate allows nonempty payloads up to 2^32−1 bytes and a pre-call
frontier at most 0x7ffffffe00000000. This leaves room for signed sequence
adjustment and length arithmetic. QUIC offsets plus lengths must fit u64
(the caller's offsets are QUIC varints and payloads come from bounded
Initials). TLS concatenations must fit isize. The build uses the same
64-bit usize as the main ReFlex crate. Allocation failure is outside scope.

## Comparison

`scripts/pqsee/differential.py` compiles the checked modules to an rlib and
a separate rustc driver against actual function text extracted from a
temporary patched checkout. It compares every return, TCP counters and
pending maps, QUIC header, counters, map, flags and bytes, TLS dispatches,
events, both buffers, flags and error outcomes. The two TLS hosts use
identical scripted outcomes, including failed violation reporting. The
deterministic seed is in `scripts/pqsee/differential.rs`. On the phase 3
tree with the calibration toolchain, the standalone build (including its
shared modules) verified 275 obligations with 0 errors. The driver matched
1,002 TCP, 1,002 QUIC and 1,055 TLS sequences, exit 0 in 2.740 s. This
tests port fidelity and does not prove equality of the programs.
