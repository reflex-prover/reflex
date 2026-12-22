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
| `tcp.rs` Endpoint | Omit seen, established and fin, which neither selected function reads. Split wrapping subtraction, signed truncation and sign extension to prove the half-space interpretation. Keep order of size update, loss, duplicate, insert and drain. Write vec literal as creation then push. Expand while-let as loop with identical break. Bind first key by value via std_ops. Use an explicit match for Option::map in advance. For a held segment, match the Option and compare lengths instead of Option::map and saturating_sub, and remove, extend and insert the block instead of using the map entry. The contract also states the exact budget rule that held bytes are never replaced, and that a longer copy adds its tail. |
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

## Instrumentation after e08115af

`entries.rs` owns the two batch boundaries. The original TCP and QUIC
methods run under exclusive borrow. A caller cannot see the returned
chunks or access the lent output vector until the wrapper returns. A
whole state write at that boundary comprises the private changes, with a
postcondition from the inner call justifying it. No message crosses
between these changes. The QUIC binding uses the witnessed consumed prefix
of the concrete block removals. The TCP binding reads the actual batch.

TLS must expose the body at dispatch. The same loop now takes the pair
of interpreter and journal as receiver. It records feed, each dispatch,
each continuation and final status separately. The early return of
violation reporting is expanded so the same I/O error is recorded before
return. Every callback and error arm remains in order. The driver calls
the instrumented entries and reads the original state through their core.

`Journal::record` opens with the permission for a complete action, performs
the single abstract state write, sends the optional message and closes.
`grows` retains the original start, log prefix and ordered projections.
`scripts/pqsee/steps.sh` reads actual Verus intermediate code and requires
all three steps to appear. Phase 5 verified 286 obligations in the standalone
build and the comparison passed in 2.618 s, exit 0.

Phase 6 adds I/O wrappers to the three entries, limits the visibility of
the two private batch methods and moves the unchanged body callback to
`dispatch`. Empty outputs and I/O failures are recorded too. The input
record is advanced at entry. Both output records advance immediately before
dispatch or return. See [the crossing sites](coupling.md#actual-io).

The final TLS trait also takes an erased journal argument. Its body-dispatch
method requires the actual direction, type and bytes to equal the most recent
recorded send, with a closed log and matching I/O histories. A change to a
callback argument alone must fail verification. The outcome remains arbitrary.

## Source line accounting

The comparison script counts nonblank source lines before any test module,
including comments, attributes and braces. It matches lines in order with
Python's SequenceMatcher, retaining indentation and disabling autojunk.
The second count includes lines omitted with out-of-scope fields. New proof
and wrapper lines do not enter the denominator. These are textual counts.
The ledger and differential tests address the semantics of the changes.

| Corrected source selection | Selected | Verbatim | Adapted or omitted |
|---|---:|---:|---:|
| TCP budget and Endpoint through advance | 81 | 49 | 32 |
| CRYPTO limit and CryptoSink through deliver | 72 | 40 | 32 |
| TLS handshake_data | 37 | 15 | 22 |
| Handshake framing | 102 | 101 | 1 |
| Total | 292 | 205 | 87 |

The script separately requires byte equality of the full framing file,
including tests, after removing the crate feature line.
