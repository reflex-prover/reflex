# smoltcp (the TCP socket): verification summary

What is verified, how large it is, and what it rests on: the sizes, the trusted computing base and the
external contracts of the smoltcp case, in one place. The other documents hold the detail and stay the
authority for it: [`coupling.md`](coupling.md) (the correspondence, §11 the audit of the contracts against
upstream's code, §13 and §15 the I/O boundary), [`roadmap.md`](roadmap.md) §5 (the boundary rows and their
history), [`spec.md`](spec.md) (the specification and its theorems), [`findings.md`](findings.md) and
[`fixes.md`](fixes.md).

Everything here is read from the code at `c6641b57` (2026-12-05): the trust annotations by a search of
`src/ports/smoltcp/` and `src/protocol/Tcp/`, the premises from the `requires` of the socket's public functions
and of the theorem, the sizes from the VIR dump of that tree. Earlier counts in other documents were not used.
§5 says how to reproduce each.

## Sizes

| | Lines |
|---|---:|
| Specification | 300 |
| Verified implementation | 3,342 |
| Proof | 5,320 |
| Trusted code (§2, "Size in lines") | 119 |
| To audit for I/O (message readings and wrapper clauses) | 114 |

Non-blank, non-comment lines of this tree, counted by `python3 scripts/locality/paper_table.py` on the tree
of 2026-12-14. *Specification*: the non-proof lines of the specification's files; its safety proof (487
lines) is in no row. *Verified implementation*: the executable lines inside `verus!`, outside the unverified
functions. *Proof*: the protocol-side log instance (951) and the implementation side (4,369): every
verification line in the ported code (contracts, proof blocks, assertions, ghost variables, the records added
to the ghost log, spec and proof functions) and the port's proof modules. A line that mixes executable code
with an inline ghost argument counts as implementation.

*To audit for I/O*: what a reader checks by hand to know that the records are the real messages. It is the
message readings of §2 (T3, 107 lines; `python3 scripts/locality/message_views.py funcs.json smoltcp`, over
the VIR dump of the tree) and, for each of the 2 registered I/O wrappers, its signature and the clauses of its
contract that say what a send or receive record gains (7 lines; `python3 scripts/locality/trust_loc.py smoltcp
--io`, over the wrappers `scripts/io_boundary_lint.py` lists). The forms those clauses use (`sent_gains`,
`recvd_gains` and the others of `ghost_log_io.rs`) are the common library's and are read once. Not in this
figure: the top theorem, whose conclusion is the specification and whose premises are the external contracts
of §3; the instance's interface, one-line definitions that name the specification; and whether an entrance or
exit exists that no wrapper covers, which a count does not answer.

## 1. The claim and the three things under it

One theorem, `theorem_exec_smoltcp` (`src/ports/smoltcp/exec_bridge.rs`):

| Runs it covers | Conclusion |
|---|---|
| two sockets, each fresh from `Socket::new`, each call one of the verified entry points, the segments one consumes being those the other handed out | the stream properties S1 to S3 hold in both directions at the last boundary |

S1 to S3 (`streams_ok`, `src/protocol/Tcp/compose.rs`): what an application read is a prefix of what the peer's
application wrote; a byte the sender counts as acknowledged was received, with the sender's value; once the
peer's FIN is received, the received stream is exactly what the peer wrote.

The claim is refinement: each socket's ghost log is a run of the endpoint specification, the two logs have a
schedule that is a run of the two-endpoint specification, and S1 to S3 hold along it. `streams_ok` is stated
over `Socket::ep()`, which is the replay of the ghost log, not a reading of the socket's fields. What ties it to
the real system is what crosses the boundary: the segments in and out, and the bytes the application writes and
reads. `send_slice` and `recv_slice` state that the bytes taken and handed out are the bytes of the log's
`Write` and `Read` records, so S1 is about the bytes the application really got. Safety only: nothing here says
a byte written is ever delivered.

The specification also proves R1 to R4 for one endpoint under any incoming segments (`robust.rs`: no
acknowledgement of unsent data, a final FIN position, in-order delivery, the peer's window respected). They
apply to a socket through its invariant (`node_inv`, kept by every entry point: the log is a run of the
endpoint specification) and need none of the network's duties. No theorem of the port restates them.

What "safety" means is `streams_ok` and the statements of R1 to R4. Those are the claim and are to be read as
such. The rest of the specification is not trusted: its theorems are proved, and the code is proved to follow
it.

The claim is about the port: the code in `src/ports/smoltcp/`. That the port behaves as upstream smoltcp is not
part of the claim; the evidence is separate (`port-audit.md`, upstream's tests on the port, `perf.md`).

| | What it is | Who answers for it | If it is wrong |
|---|---|---|---|
| **Trusted computing base** (§2) | statements nobody checks mechanically: the tools, the library, how a wire segment is read, the contracts written for unverified code, facts assumed inside verified code | us | the theorem may be false of the running code, and nothing reports it |
| **External contracts** (§3) | premises about components outside the verified code: the interface, the device, the application, the network | whoever owns the component | the theorem does not apply to that deployment; the verified code is not at fault |
| **Scope** (§4) | executions the theorem does not speak about | nobody: it is a limit, not an assumption | nothing is claimed there |

## 2. Trusted computing base

| # | Item | Size | How it is checked |
|---|---|---|---|
| T1 | The tools: Verus, Z3, rustc, and the axioms of Verus's standard library | not ours | not by us |
| T2 | The common library's visible definitions (contracts, log rules, the composition and run statements) | 102 / 483 (the count of the raft-rs index) | read once, shared by the cases |
| T3 | The segment view: how a segment the socket sends or is handed reads as the specification's | 16 / 107 | read per case; this is the bridge from real I/O to the model |
| T4 | Platform contracts: std functions Verus has no contract for, and the order of derived comparisons | 9 items | each states documented library behaviour |
| T5 | Functions of smoltcp whose body is not verified | 15 / 16 | read; what each is trusted for is below |
| T6 | Facts assumed inside verified code | 2 | read; each is known to fail in a named situation |

**T3.** The theorem compares the segments that crossed with the specification's. The definitions that comparison
goes through:

| Part | Definitions / lines | What is in it |
|---|---|---|
| `out_seg`, `in_seg` | 2 / 30 | a `TcpRepr` as the specification's `Segment`: sequence and acknowledgement numbers as offsets from the socket's own initial sequence numbers, the window with the socket's scale. The two sockets read one `TcpRepr` through their own bases |
| helpers | 3 / 10 | `wrap32`, `wrapm` (the 32-bit wrap), `ep` (the replay the bases come from) |
| the records | 11 / 67 | `wire_of`, `out_seg_w`, `io_seg`, `rx_reads`, `emitted`, `reply_sends` (what `emit` took and what `process` was handed and returned, as record entries); `send_pkt`, `recv_pkt`, `out_pkts`, `in_pkts` (the run model's packets) |

The application's side has no view: a `Write` record holds the bytes of the slice, a `Read` record the bytes
handed out.

Not in the TCB: how the socket's fields read as the specification's endpoint (`state_view` and the `tie_*`
clauses of `coupling.md` §12). The claim is stated over the replay of the log and reads the real system through
segments and application bytes only; a wrong field view makes the proof fail.

**T4.**

| Item | Count | What it says |
|---|---|---|
| `assume_specification` (`shims.rs`) | 6 | `i64::unsigned_abs`, `i32::unsigned_abs`, `usize::leading_zeros`, `u32::div_ceil`, `Result::unwrap_or`, `<[T]>::fill` |
| the order of derived `PartialOrd` / `Ord` (`time.rs`) | 3 | `Instant` and `Duration` compare by their one field. Verus does not check a `SpecImpl` against a derived impl |

The other `SpecImpl`s of the port (the arithmetic of `Instant`, `Duration` and `SeqNumber`, `SeqNumber`'s
order) are for hand-written operators, which Verus checks against their bodies.

**T5.**

| Function | Count / lines | What it is trusted for |
|---|---|---|
| Cubic (`socket/tcp/congestion/cubic.rs`) | 12 / 12 | floating point, which Verus rejects. Trusted not to panic and to touch only its own state. What it decides (how much to send) needs no trust: the specification allows any amount within the window |
| `Context::has_ip_addr`, `get_source_address` (`socket/mod.rs`) | 2 / 3 | the port's stand-ins for the interface's address queries; the second promises an address of the destination's IP version |
| `TcpTimestampGenerator::call` (`wire/tcp.rs`) | 1 / 1 | the application's function pointer; no contract, any value |

Also `external_body` and carrying no claim: `abort` (`requires false`: reaching it is a proof failure), two
waker registrations (compiled only with the `async` feature) and a test-only `random_seq_no`. Ten functions of
the ring buffer and the assembler are `#[verifier::external]`: verified code cannot call them.

**T6.**

| Fact | Where | When it fails |
|---|---|---|
| An RTT sample is at most 2^29 − 1 ms (6.2 days) | `axiom_rtt_sample_bounded`, used in `RttEstimator::on_ack` | a host that stops polling for longer, or a clock step: the estimator's `u32` arithmetic then overflows (finding TCP-01) |
| TIME-WAIT ends no earlier than 2·MSL after both FINs and the last segment sent | `ng_tw`, a precondition of `dispatch` about the socket's own timer | smoltcp ends TIME-WAIT 10 s after the peer's FIN, a deliberate constant (P4, RFC 9293 MUST-13; kept by decision, `fixes.md` §4.4). It holds only for a network whose MSL is small enough; `msl()` is left uninterpreted |

Both are about the socket's own code, which is why they are here and not in §3: no caller can establish
`ng_tw`, it reads private state.

**Size in lines: 119.** The bodies of the port's own unverified functions, the code that runs and that Verus
does not check, are 119 lines in 18 functions: the CUBIC congestion controller 112 (floating point, which
Verus does not support), seven lines in three other files.
Not counted: the specifications of std operations that every case needs (collections, time, shared cells),
here 23 lines in 7 items (`shims.rs`), which state library behaviour and nothing about this system; and the
statements of the port's own unverified functions (signatures, `requires`, `ensures`). With everything
counted, all trusted items of the port come to 43 statement lines and 120 body lines. The split is by file:
`shims.rs` is the common part, the rest the port's own. Blank lines, comment lines and lines holding only a
brace are not counted; code outside the `verus!` blocks is not in the count.

## 3. External contracts

An external contract is something the verified socket cannot check and somebody else must keep: the interface
that drives it, the device, the application, the network. There are eight.

| # | Duty | Owed by | Formal statement |
|---|---|---|---|
| D1 | Build the socket with `Socket::new` and change it only by calling entry points, one call at a time | interface, application | `tcp_run_ok`: `tcp_fresh`, `tcp_call`, `timing_ok` (P1) |
| D2 | The buffers handed to `Socket::new`: each at most 1 GiB, the receive buffer empty | application | the two clauses of `Socket::new` |
| D3 | The context is in range: the clock reading in 0..2^62 µs, the IP MTU and the device's MTU in 68..65535 | interface, device | `ctx_ok` |
| D4 | The clock does not go back between calls | whoever passes the time | `log_now() <= cx.now` on `process` and `dispatch` |
| D5 | `process` is handed only a segment this socket accepts, parsed by the codec | interface, the wire codec | `spec_accepts`, `repr_ok` |
| D6 | `emit` takes any packet in a context in range and leaves the context in range | interface | the two closure clauses of `dispatch` |
| D7 | A hop limit, when set, is not 0 | application | `hop_limit != Some(0)` on `set_hop_limit` |
| D8 | The network hands a socket only segments the other socket handed out before, and both sockets read each such segment alike; loss, duplication, reordering allowed | network | `net_ok` (P2, P3) over the records read by `out_seg` and `in_seg` |

The list is complete in the following sense, checked on 2026-12-05 by reading: every clause of every `requires`
of the 53 public functions of `Socket` and both premises of `theorem_exec_smoltcp` fall under one row, with
these exceptions, which are not contracts:

- **`wf` and `node_inv`**, required by the entry points, are the socket's own invariants: `new` establishes
  them and every entry point restores them. They hold as long as D1 does.
- **`ng_tw`** is T6.
- **`opens_once`**, in `tcp_run_ok`, says which runs the theorem covers (§4).
- **The closure clauses of `send(f)` and `recv(f)`** (the closure returns at most its slice's length) belong to
  two functions outside the theorem (§4).
- **`call_requires(T::into, ..)`** on `new`, `listen` and `connect` asks only that the argument's conversion can
  be called.
- **`repr.control != Rst`** on `rst_reply` is the interface's rule not to answer a reset with a reset; the
  function builds a reply for a segment no socket took and touches no socket.

Which property needs which: R1 to R4 need D1 to D7 and not D8. S1 to S3 need all eight.

**D1. Drive the socket only through the entry points.** The socket is built by `Socket::new`; after that every
change is one call of a verified entry point, and the calls of one socket do not overlap (`timing_ok`). The
application reads and writes with `recv_slice` and `send_slice`. `Socket` has no public field, so the compiler
enforces the first half.

**D2. The buffers.** Each buffer handed to `Socket::new` is well formed and holds at most 1 GiB; the receive
buffer starts empty. Upstream panics on a receive buffer above 1 GiB and checks neither the transmit buffer's
size nor that the receive buffer is empty. Past 2^31 − 1 octets queued the sequence arithmetic overflows
(finding TCP-03); a buffer handed in with data is readable while the socket is closed (TCP-16).

**D3. The context is in range.** `ctx_ok`: the clock reading is between 0 and 2^62 microseconds, and the IP
MTU and the device's MTU are between 68 and 65535. Asked by `connect`, `process`, `dispatch`, `poll_at`. The
device documents an MTU of at least 576 or 1280 and at most 9216; nothing checks it. Upstream documents
negative instants as valid, so the lower bound on the clock is narrower than upstream's domain.

**D4. The clock does not go back.** The time passed to `process` and `dispatch` is at least the time of the
last record of the log. smoltcp documents `Instant` as monotonic, but `Instant::now()` reads the wall clock
(finding TCP-17).

**D5. What `process` is handed.** The segment is one the socket accepts (`spec_accepts`: the socket is not
closed, the addresses and ports are the connection's or the listening endpoint's, a listening socket gets no
ACK and no RST); the interface calls `accepts` and then `process` with the same arguments. And it came from the
codec (`repr_ok`: a window scale of at most 14, a payload of at most 65535 octets); `Repr::parse` is smoltcp's
own code outside the port.

**D6. `emit`.** The closure `dispatch` is given accepts any packet when the context is in range and leaves the
context in range. It need not send the packet: a packet it drops is a loss.

**D7. The hop limit.** `set_hop_limit` is not given `Some(0)`; upstream panics on it.

**D8. The network.** Every segment handed to a call of one socket was handed out by a call of the other socket
that had returned before, and the model segment the receiver read it as is the one the sender read it as
(`net_ok`, with the records read through `in_seg` and `out_seg`). The second half is TCP's own assumption about
its network: the receiver's initial sequence number for the peer is the peer's, the two ends are within 2^31
octets of each other, and the receiver scales the window by the shift the sender advertised
(`lemma_view_agree` states when the two readings agree). A forged segment, or one from an earlier connection of
the same address pair, breaks it. A receive buffer of exactly 1 GiB makes the sender advertise a shift of 15,
which the peer reads as 14 (finding TCP-15): such a run does not meet D8.

## 4. Scope

Not assumptions: places the theorem does not reach.

- One connection per socket: each socket opens once (`opens_once`). No statement across incarnations of an
  address pair (S4 of `spec.md` is not proved).
- A 64-bit target (`global size_of usize == 8`, crate-wide).
- `send(f)` and `recv(f)`, the closure forms: they keep `wf` only and leave no record. The wakers (`async`
  off).
- The interface, the socket set, the device, the IP layer and the packet codec are outside the port; so is the
  interface's own reset for a segment no socket accepts.
- The getters and predicates that state no result (`may_recv`, `can_send`, the capacities, the endpoints, the
  timeouts).
- No liveness: retransmission and timers are proved safe, not effective.

## 5. Where the numbers come from

The line counts of §2 ("Size in lines"): `python3 scripts/locality/trust_loc.py smoltcp --own -v` for the
port's own unverified bodies, `python3 scripts/locality/trust_loc.py smoltcp` for the statement and body
lines; both read the source, with the manifest lint's detection of trusted items.

T3, the message readings: `python3 scripts/locality/message_views.py funcs.json smoltcp -v` lists the
definitions and their lines; the roots and the files it stays in are in the script. `funcs.json` is
`scripts/locality/parse_vir.py` on a VIR log of the tree.

All from the tree at `c6641b57`.

- T4, T5 and the items that carry no claim: a search of `src/ports/smoltcp/` and `src/protocol/Tcp/` for
  `external_body`, `assume_specification`, `verifier::external`, `external_type_specification`, `admit`,
  `assume`, `uninterp` and `SpecImpl`. T5's lines are the functions' spans in the VIR dump (17 functions with
  an `external_body` there: the 15 of T5, `abort` and `axiom_rtt_sample_bounded`). The TCP specification has no
  trust annotation but the uninterpreted `msl()`.
- T3: the definitions reachable in the VIR dump from `out_seg`, `in_seg`, `wire_of`, `out_seg_w`, `io_seg`,
  `rx_reads`, `emitted`, `reply_sends`, `send_pkt`, `recv_pkt`, `out_pkts`, `in_pkts`, inside the port and
  `protocol/Tcp/view.rs`.
- T2 is the raft-rs index's count of the library.
- §3: the `requires` of every `pub` and `pub(crate)` function of `impl Socket` (53 functions, 29 with a
  `requires`), the closure clauses of `dispatch`, and `tcp_run_ok` and `net_ok` of the theorem.

The T3 closure and the list of functions were computed for this document. From reading: the eight duties, T6, and what T5's functions are trusted for.
