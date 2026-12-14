# quinn-proto (the stream layer): verification summary

What is verified, how large it is, and what it rests on: the sizes, the trusted computing base and the
external contracts of the quinn case, in one place. The other documents hold the detail and stay the
authority for it: [`coupling.md`](coupling.md) (the correspondence, §5 the premises, §6 and §8 the departures
D1 to D21 and what was decided for each), [`roadmap.md`](roadmap.md) (§2 the boundary and the host contracts,
§9 and §10 the log handle and the I/O records), [`spec.md`](spec.md) (the specification and its theorems),
[`port-audit.md`](port-audit.md) (every change to the code), [`findings.md`](findings.md).

Everything here is read from the code at `2e7ee9f9` (2026-12-14): the trust annotations from
`python3 scripts/locality/trust_loc.py quinn --items` and a search of `src/ports/quinn/` and
`src/protocol/Quic/`, each item read and placed; the premises from the `requires` of `theorem_exec_quinn` and
from the contracts of the entry points; the sizes from `scripts/locality/paper_table.py` on that tree. Earlier
counts in other documents were not used. §5 says how to reproduce each, and what was not done.

`coupling.md` numbers the departures between code and specification D1 to D21. The duties of §3 below are
numbered D1 to D13 as in the other summaries. The two numberings are unrelated; where §3 names a departure it
says "departure D10 of `coupling.md`".

## Sizes

| | Lines |
|---|---:|
| Specification | 627 |
| Verified implementation | 2,406 |
| Proof | 7,563 |
| Trusted code (§2, "Size in lines") | 202 |
| To audit for I/O (message readings and wrapper clauses) | 137 |

Non-blank, non-comment lines of this tree, counted by `python3 scripts/locality/paper_table.py`.
*Specification*: the non-proof lines of the specification's files; its safety proof (1,598 lines) is in no row.
*Verified implementation*: the executable lines inside `verus!`, outside the unverified functions. *Proof*:
the protocol-side log instance (578) and the implementation side (6,985): every verification line in the
ported code (contracts, proof blocks, assertions, ghost variables, the records added to the ghost log, spec
and proof functions) and the port's proof modules. A line that mixes executable code with an inline ghost
argument counts as implementation.

Two figures of the same script are not rows. Its "trusted" bucket (752 lines) is the two files `shims.rs` and
`support_specs.rs` whole, and the unverified functions with their contracts. Its "ported, unverified" bucket
(772 lines) is the code of the port outside the `verus!` blocks: the codec's primitives and the error type
(`varint.rs`, `coding.rs`, `transport_error.rs`, the encoders of `frame.rs`), the `fmt` impls, the pending
queue's methods, the parts of the `bytes` stand-in that no verified code calls. The "Trusted code" row is
neither: it is the bodies of the port's own unverified functions inside `verus!` and the specifications
written for quinn's codec (§2). The codec's bodies are in the 772 and in no row; §2 (T4) says what is assumed
of them.

*To audit for I/O*: what a reader checks by hand to know that the records are the real messages. It is the
message readings of §2 (T3, 123 lines; `python3 scripts/locality/message_views.py funcs.json quinn`, over
the VIR dump of the tree) and, for each of the 7 registered I/O wrappers, its signature and the clauses of its
contract that say what a send or receive record gains (14 lines; `python3 scripts/locality/trust_loc.py quinn
--io`, over the wrappers `scripts/io_boundary_lint.py` lists: the six `send_*` interfaces and
`couple::glog_rec`). The forms those clauses use (`sent_gains`, `recvd_gains` and the others of
`ghost_log_io.rs`) are the common library's and are read once. Not in this figure: the top theorem, whose
conclusion is the specification and whose premises are the external contracts of §3; the instance's interface,
one-line definitions that name the specification; the expression in each of the six reception handlers'
postconditions that builds the specification's frame from the frame handed in (§2, T3); and whether an
entrance or exit exists that no wrapper covers, which a count does not answer.

## 1. The claim and the three things under it

One theorem, `theorem_exec_quinn` (`src/ports/quinn/connection/streams/exec_bridge.rs`):

| Runs it covers | Conclusion |
|---|---|
| a client's and a server's `StreamsState`, each from the point where `set_params` started its coupling with an empty log, each later call keeping the coupling and extending the log by whole records, the calls of one endpoint not overlapping, every frame handed to a call written by a call of the other endpoint that had returned before | there is a schedule of the two logs' segments under which they form a behavior of the two-endpoint model (`protocol/Quic/dist.rs`); at every step of it both endpoints satisfy the invariant, so P1 to P5 hold, and a step that is a read hands over what the peer application wrote at those offsets, none delivered before (P6); the endpoints the two hold at the end satisfy the invariant |

P1 to P6 (`spec.md` §3, `safety.rs`, `delivery.rs`): the streams the peer opened are within the MAX_STREAMS
advertised; what was received is within the MAX_STREAM_DATA and MAX_DATA advertised; the MAX_DATA advertised is
at most the largest window configured plus the bytes consumed, each byte once; what was sent is within the
peer's credits; a final size, once known, bounds the stream and does not change; the bytes a read delivers are
the bytes the peer application wrote at those offsets, and no offset is delivered twice. Safety only: nothing
says a byte written is ever delivered, or that a credit is ever returned.

The claim is refinement: each endpoint's ghost log is a run of the endpoint specification from a fresh
endpoint, and the two logs have a schedule that is a run of the two-endpoint specification. The conclusion is
stated over the replay of the logs (`spec_g()`, `behavior_of`), not over a reading of the code's fields. What
ties it to the real system is what crosses the boundary, and that is stated per call, in the entry points'
contracts, not in the theorem:

- a reception handler states that the receive record gained the frame it was handed and that the log's new
  segment consumes that frame (`logged_recv`, `logged_recv_free`);
- the two frame writers state that the bytes appended to the caller's buffer begin with the encodings of the
  frames the new records send, in order (`logged_emits_io`, `wire_of`);
- `SendStream::write` and `write_chunks` state that the bytes of the `Write` step are the first bytes of the
  data given; `Chunks::next` states that a chunk's bytes are the bytes the specification's receive part holds
  at the chunk's offsets (`read_matches`), which are the offsets its `Read` or `ReadAny` step marks delivered.

So P6 is about the bytes the application really got, given `read_matches`; the theorem's own text speaks of
`read_bytes` of the replayed state.

The theorem takes each call as a premise in the form `q_call(a, b)`: the state after is coupled, the start
and the constants are the same, and the log grew by whole records. Each verified entry point ensures this
under its premises (§3). No statement in the tree starts from "state `b` is the result of calling entry point
`f` on state `a`" for the 29 steps and ends at `q_call(a, b)`; the step-contract check
(`scripts/locality/step_contracts.py`, quinn strict) reads the entry points' postconditions for the growth and
I/O clauses instead. `theorem_exec_quinn`'s comment says the behavior ends at the endpoints the two hold now;
its `ensures` states the invariant of those endpoints, and the equality of the schedule's last state with
them is in `theorem_port_run` (`state.rs`), which it calls.

What "safety" means is `safe_at` (`protocol/Quic/compose.rs`) and the statements of P1 to P5 over `inv`. Those
are the claim and are to be read as such. The rest of the specification is not trusted: its theorems are
proved, and the code is proved to follow it.

The claim is about the port: the code in `src/ports/quinn/`. That the port behaves as upstream quinn-proto is
not part of the claim; the evidence is separate (`port-audit.md`, quinn's tests on the fork, `perf.md`). The
port differs from the pin by four fixes (F-Q4, F-Q5, F-Q8, F-Q9, `port-audit.md` §4.10).

| | What it is | Who answers for it | If it is wrong |
|---|---|---|---|
| **Trusted computing base** (§2) | statements nobody checks mechanically: the tools, the library, how a frame reads as the specification's and as bytes, the contracts written for the codec and for unverified code, facts assumed of std | us | the theorem may be false of the running code, and nothing reports it |
| **External contracts** (§3) | premises about components outside the verified code: `Connection` (the host), the frame decoder, the application, the peer, the network | whoever owns the component | the theorem does not apply to that run; the verified code is not at fault |
| **Scope** (§4) | executions the theorem does not speak about | nobody: it is a limit, not an assumption | nothing is claimed there |

## 2. Trusted computing base

| # | Item | Size | How it is checked |
|---|---|---|---|
| T1 | The tools: Verus, Z3, rustc, and the axioms of Verus's standard library | not ours | not by us |
| T2 | The common library's visible definitions (contracts, log rules, the composition and run statements) | 102 / 483 (the count of the raft-rs index) | read once, shared by the cases |
| T3 | The frame readings: how a frame handed in or written reads as the specification's, and as bytes | 37 definitions / 123 lines | read per case; this is the bridge from real I/O to the model |
| T4 | Platform contracts: std and `bytes` operations Verus has no contract for, the table axioms, and the specifications of quinn's codec | 68 items of the script's list, 12 trusted impls, 3 trait specifications, 2 derives, 25 constants, 7 shared axioms | each states library or codec behaviour; listed below |
| T5 | Functions of the stream core whose body is not verified | 24 functions / 98 lines | read; what each is trusted for is below |
| T6 | Facts assumed inside verified code | 0 `assume`; 5 `admit` axioms, placed in T4 | read (below) |

`trust_loc.py quinn --items` lists 105 items: 37 `external_body` functions, 37 `assume_specification`s, 15
uninterpreted spec functions, 11 opaque types, 5 `admit`s; 228 statement lines and 115 body lines. They are
placed below: 68 in T4, 36 in T5 (24 functions with a body, and 12 items beside them that carry no body),
and `abort`, which carries no claim. The script does not detect four kinds of trusted statement that the port
also has; they were found by search and are in T4: 12 `assume_external_impl` blocks, 3
`external_trait_specification`s, 2 `external_derive`s, and the 25 frame-type constants that the macro
`frame_types!` writes as `external_body` constants. One of its lines is misnamed: `varint.rs:40 from_u32` is
the constant `VarInt::MAX` at line 27 (the script names the next `fn`).

**T3.** A record holds the specification's `Frame`, so the comparison of the records with the log is the
identity (`as_is`). What is trusted is how a frame of the code becomes that `Frame`, and how it becomes bytes.

| Part | Where | What is in it |
|---|---|---|
| ids and directions | `sid`, `side_v`, `dir_v` (`couple.rs`), over `StreamId`'s spec fields (`lib_items.rs`) | a stream id as (initiator, directionality, index) |
| a frame handed in | one expression in each of the six handlers' postconditions (`state.rs`) | the `Frame` built from the handler's arguments: id through `sid`, offsets and limits as numbers, a STREAM frame's data as its bytes. The error code of RESET_STREAM and STOP_SENDING is not in the specification's frame. These expressions are inline, not definitions, and are in neither count |
| a frame written | the `requires` of the six `send_*` interfaces; `wire_of`, `wires_ok`, `wframes`, `wcat` (`couple.rs`) | the `Frame` each interface records, from its arguments; and the bytes it stands for: the frame type's number and the values as `var_enc`, or the frame encoder's output (`reset_enc`, `stop_enc`, `meta_enc` followed by the data) |
| the records and the log | `sent_of`, `recv_of`, `recv_seq`, `io_rec`, `recv_rec`, `emit_rec` (`couple.rs`); `sent_last`, `sent_rec`, `recvd_rec` (`state.rs`) | which log entries are sends and receipts; the records as the log's |
| the run model's packets | `from_side`, `node_of`, `q_run`, and `QuicWire`'s `reads`, `recorded`, `dst`, `is_rcv`, `rcv_pos`, `at_close` (`exec_bridge.rs`) | a frame tagged with the side that sent it; where a segment's receipt is read (its `Close`) |

Two limits of this reading. The encodings are uninterpreted (`var_enc`, `meta_enc`, `reset_enc`, `stop_enc`):
the writers' clause says the buffer gained the codec's encoding of the recorded frames, not that the encoding
is RFC 9000's, and nothing relates it to the decoder. And the frames that come in are decoded values handed
over by `Connection`; the decoder is quinn's code outside the port (D3, D13).

The application's side: `SendStream::wrote` (the suffix the send buffer gained) and `Chunks::read_matches`
with `bytes_hold` state the bytes of `Write` and of a read. They are read with the handles' contracts and are
not in T3's count.

Not in the TCB: how the code's fields read as the specification's endpoint (`ep_view`, `rx_view`, `tx_view`,
the ties, `rel`; `coupling.md` §2). The claim is stated over the replay of the log and reads the real system
through frames and application bytes only; a wrong field view makes the proof fail.

**T4 by group.**

| Group | Items | What it says |
|---|---|---|
| `bytes` (`shims.rs`) | 15 | `Bytes` and `BytesMut` as a `Vec<u8>` with a `Seq<u8>` view: `new`, `len`, `is_empty`, `split_to`, `advance`, `with_capacity`, `extend_from_slice`, `split`, `freeze`. The verified build uses this stand-in; the fork links the real crate |
| std gaps | 15 | `Option::flatten`, `get_or_insert_with`, `filter`; `VecDeque::front_mut`, `capacity`, `shrink_to_fit`, `is_empty`; `Range::clone`; `u64::pow`; `usize::div_ceil`; `stream_keys_of` (a map's keys as a vector, a trusted four-line loop); a `BTreeMap` is finite and a `Vec<u8>` holds at most `isize::MAX` bytes (two `admit`s); two opaque address types |
| hash-table keys | 2, and 1 derive | `StreamId` obeys vstd's key model and its derived `==` is by value (two `admit`s, `support_specs.rs`); `external_derive(PartialEq)` on `StreamId` (`lib_items.rs`) |
| table well-formedness | 7 axioms, shared | `group_tables_wf` of `src/ports/hash_wf.rs` (`docs/dev/verus-2026-12.md` §1), enabled in four of this port's modules: `connection/assembler.rs`, `connection/streams/state.rs`, `connection/streams/mod.rs`, `connection/streams/recv.rs`. `range_set/btree_range_set.rs` does not enable it: `RangeSet::wf` carries `btree_map_wf` of its tree and the proofs use `group_hash_wf` only |
| `VarInt` and the errors (`varint.rs`, `transport_error.rs`, outside `verus!`) | 21, and 1 impl | a `VarInt` holds a `u64` below 2^62 (`vi`, one `admit`); its constructors and conversions (8); its derived order compares the values (`PartialOrdSpecImpl`); the six `TransportError` constructors carry the RFC 9000 code (`te_code`); four opaque types |
| the codec's output (`coding.rs`, `frame.rs`, outside `verus!`) | 12, with 11 impls, 3 trait specifications and 25 constants | `put_slice`, `Codec::encode`, `BufMutExt::write` and `write_var` append the value's encoding; a `VarInt`, a stream id and a frame type encode as `var_enc` of their number; `StreamMeta::encode`, `ResetStream::encode`, `StopSending::encode` append `meta_enc`, `reset_enc`, `stop_enc`; the encodings are uninterpreted; each frame-type constant has its number (`ft_val`) |
| derived and hand-written impls beside the core | 3, and 1 derive | `ReadableError::from(IllegalOrderedRead)` and `RecvState::default` (written outside `verus!`); `Written::default` is zero (the derive is an `external_derive`) |

The codec is quinn's own code, carried verbatim and not verified, as smoltcp's wire layer is outside its port.
Unlike there, the encoders are called by verified code, so their contracts are in the TCB: that
`ResetStream::encode` writes a RESET_STREAM for the frame it is given is assumed, with the encoding left
unnamed.

**T5 by purpose.**

| Group | Functions / lines | What it is trusted for |
|---|---|---|
| derived `Default` and `mem::take` (QT4) | 5 / 11 | `Assembler::new` and `reinit`, `SendBuffer::new` and `discard`, `RangeSet::new`: the value is the empty one and satisfies the type's invariant; `discard` keeps the offset |
| one std call chain Verus does not model (QT4, T9-call) | 10 / 32 | `RangeSet::pred`, `succ`, `min`, `peek_min` (the nearest key below, above, the least); the assembler's `insert_ordered` (the buffer is inserted at some position), `count_before`, `take_data`; `get_or_insert_recv` (a receive slot opened or created fresh); `ThinRetransmits::get` and `get_or_create` (no contract) |
| `SendBuffer::get` | 1 / 10 | the slice returned is non-empty and holds the buffer's bytes at the offsets asked. The STREAM frame's data clause of `logged_emits_io` rests on it |
| the application's byte sources | 4 / 27 | `ByteSlice` and `BytesArray`: `pop_chunk` returns at most `limit` bytes, the source's next bytes in order; the constructors say where the source starts. `Write`'s bytes being the caller's data rests on it |
| queries with no contract | 3 / 17 | `SendStream::priority`, `can_send_stream_data`, `can_send_flow_control`: `&self`, no postcondition; trusted not to panic |
| `VarInt::MAX` | 1 / 1 | the constant is 2^62 − 1 |

Beside these, with no body inside `verus!`: the pending-streams queue (`PendingStreamsQueue`, an opaque type,
and five methods specified with no postcondition; its code, a `BinaryHeap`, is outside `verus!` and decides
the order in which streams are written, which no property depends on); the four uninterpreted
views of the byte sources (`count`, `rest`) and their two opaque types.

`abort` (`shims.rs`) carries `requires false`: every `assert!`, `panic!` and `unreachable!` of the original
is routed to it, so reaching one is a proof failure. `Chunks`' `Drop` is outside `verus!`, one line calling
the verified `finalize_inner`.

**T6.** No `assume` is left in the port or in the specification (a search of both trees), and no entry point
carries a masked case: the two masks of `coupling.md` §8.3 and §8.7 were removed with fixes F-Q8 and F-Q9.
The five `admit`s are axioms about std and about quinn's own types and are in T4. `src/protocol/Quic/` has no
trust annotation.

**Size in lines: 202.** Two parts, as in the other summaries. The bodies of the port's own unverified
functions, the code that runs inside the verified files and that Verus does not check, are 98 lines in 24
functions: `streams/send.rs` 27 (the byte sources), `streams/state.rs` 18, `assembler.rs` 15, `send_buffer.rs`
15, `btree_range_set.rs` 12, `streams/mod.rs` 6, `spaces.rs` 4, `varint.rs` 1. The specifications in
`support_specs.rs` are 104 statement lines in 42 items with no body inside `verus!`: 69 lines in 31 items are
particular to this case (the codec, `VarInt`, the errors, the stream id's key model; their bodies are among
the 772 lines outside `verus!`), and 35 lines in 11 items are std specifications kept in the same file, which
the split by file counts here. Not counted:

- the specifications of std and `bytes` operations in `shims.rs`, 52 lines in 16 items (17 of the lines are
  the stand-in's bodies), which state library behaviour and nothing about this system;
- the statements of the trusted items in the port's own files (signatures, `requires`, `ensures`): 89 lines
  in 39 items.

With everything counted, the 105 items come to 228 statement lines and 115 body lines. The split is by file
(`shims.rs` and `support_specs.rs` hold library and codec specifications, the rest is the port's own); inside
`support_specs.rs` the 69 / 35 split is by item, done by hand for this document. Blank lines, comment lines
and lines holding only a brace are not counted; code outside the `verus!` blocks is not in the count. In the
VIR dump the port has 337 executable functions, 62 of them with an `external_body`.

## 3. External contracts

An external contract is something the verified stream core cannot check and somebody else must keep:
`Connection`, which drives it; the frame decoder; the application; the peer; the network. There are thirteen.

| # | Duty | Owed by | Formal statement |
|---|---|---|---|
| D1 | The coupling of each endpoint starts at `set_params` on the state `new` left; after that the state changes only by calls of the verified entry points, one at a time; one endpoint is the client, the other the server | `Connection`, the application | `q_run_ok`: `q_fresh`, `q_call`, `timing_ok` (P1); `spec_g0().me` of the two |
| D2 | After a call returned a stream-layer error, the core is not called again | `Connection` | no predicate of its own: `q_call` asks `coupled()` after every call, and only the six handlers state what a call outside the live coupling keeps (`gsame`) |
| D3 | A frame handed in was decoded: ids, offsets and lengths are below 2^62, and a STREAM frame's payload is at most `payload_len`, which is below 2^16 | the frame decoder, `Connection` | the `requires` of `received`, `received_reset`, `received_stop_sending`, `received_max_stream_data` |
| D4 | A STOP_SENDING for a receive-only stream or for an unopened local stream is rejected before the core is called | `Connection` | `stop_sending_checked` |
| D5 | The peer stays within the MAX_STREAMS and the MAX_DATA advertised to it | the peer | `peer_id_ok`, `peer_credit_ok` |
| D6 | The peer does not change the bytes at an offset it already sent | the peer | `peer_bytes_ok` |
| D7 | A STREAM frame ends below 2^62; on a stream the peer has reset, it sends no STREAM frame the specification rejects | the peer | `end < varint_bound()` and `!d5_masked` in `received` |
| D8 | The queues of RESET_STREAM and STOP_SENDING hold only frames the core queued or wrote | `Connection` (`Retransmits`) | `queues_ok` |
| D9 | The frame counters have room, the queued STOP_SENDING ids are below 2^62, and a queued MAX_STREAM_DATA value fits a `VarInt` | `Connection`; the run's length | `writing_ok` (`rest_ok`, `msd_fits`) |
| D10 | An acknowledged STREAM range was sent and is not queued for retransmission; a lost range was sent and is not acknowledged | `Connection`'s packet tracking | `ack_ok`, `lost_ok` |
| D11 | The application finishes or resets only a stream it opened or accepted | the application, through `Connection::send_stream` | `may_close` |
| D12 | The stream limits in the transport parameters and in the configuration are at most 2^60; the parameters are not below what is already opened and written | `Connection` (`TransportParameters::read`), the configuration | the `requires` of `set_params` and `set_max_concurrent` |
| D13 | Every frame handed to a call of one endpoint was written by a call of the other endpoint that had returned before; loss, duplication and reordering are allowed | the network, with the packet layer of both hosts | `net_ok` (P2, P3) over the records of `q_run` |

The list was made from the premises of `theorem_exec_quinn`, from the `requires` and the coupling clauses of
the entry points the step-contract check lists (`state.rs`, `streams/mod.rs`, `recv.rs`), and from
`coupling.md` §5 and §8.16. Not contracts:

- **`wf`, the handles' `ok`, `Chunks::inv`** are the core's own invariants: `new` establishes `wf` and every
  entry point restores it. They hold as long as D1 does.
- **`coupled`** is the core's own invariant from `set_params` on, kept under the duties above.
- **`queue_ok`**, required by `queue_max_stream_id`, reads the core's own limits.
- **`Chunks::live`**, required by `next`: no read after `finalize`. `finalize` consumes the `Chunks`, so the
  compiler enforces it.
- **`stream_counts_ok`** (the internal stream limit is at most 2^60) says which runs are covered (§4).
- **`zero_rtt_ok`, `zero_rtt_unacked`** belong to two functions outside the coupling (§4).

**How a duty enters the theorem.** The entry points require only the structural duties (D3, D9, D10, D11, D12
with `wf`): with them the code does not panic and keeps `wf`. The coupling is a conditional postcondition:
while the coupling is live and the duties of that call hold (D4 to D8), the state after is coupled and the
log grew by the step's records. `theorem_exec_quinn` asks for `q_call` at every call, so a run in which a
duty fails at some call is outside the theorem from that call on. D1 and D13 are the theorem's own premises.

**D2.** A handler that returns an error has logged the specification's close; the state is still `coupled`
(the state relation is asked only while the connection is open). The six handlers then state that a later
call leaves the ghost state as it is. The other entry points state their coupling clause only for a live
coupling, so nothing is known of the log after such a call. `Connection` closes the connection on the error.

**D5.** The code checks the peer against its internal limits (`max_remote`, `local_max_data`), which run
ahead of what a MAX_STREAMS or MAX_DATA frame has announced; RFC 9000 §4.1 and §4.6 ask for the advertised
ones. The specification keeps the advertised limits, and the clause carries the premise (finding Q7, decided
2026-11-05). The same premise excludes a STOP_SENDING above the stream limit, which the code ignores and the
RFC rejects (quinn issue #2650, finding Q3). Asked by `received`, `received_reset`, `received_stop_sending`
and `received_max_stream_data`.

**D6.** RFC 9000 §2.2 forbids it. The specification's store keeps the last copy of a byte and the assembler
the first, so the two agree only under this premise. For a peer that follows the specification it is proved:
`theorem_d14` (`delivery.rs`) shows on the two-endpoint model that every STREAM frame in flight agrees with
what its receiver stored. `theorem_exec_quinn` does not use that theorem; the premise stays in `received`.

**D7.** Two cases the clause of `received` leaves out. A frame that ends at or past 2^62 draws
FLOW_CONTROL_ERROR where the specification, with a known final size, asks for FINAL_SIZE_ERROR; the
specification leaves the 2^62 bound of the wire to the coupling (departure D19 of `coupling.md`). And the
code drops a STREAM frame on a stream in "Reset Recvd" unchecked, where RFC 9000 §4.5 says a receiver SHOULD
answer data past the final size with FINAL_SIZE_ERROR and the specification requires it (departure D5 of
`coupling.md`, kept as a mask in the predicate `d5_masked`). The second is a departure of the code written as
a duty of the peer: a peer that sends such a frame is not answered as the specification says, and the run is
outside the theorem.

**D8.** The core queues a RESET_STREAM or STOP_SENDING only after the step that makes its emission legal;
`Connection` owns the queues and puts lost frames back. Asked by `write_control_frames`.

**D9.** The counters are `u64`s incremented once per frame. A MAX_STREAM_DATA value (bytes read plus the
window) is not clamped to a `VarInt`; reaching the bound takes more than 2^62/9 bytes on one stream.

**D10.** Holds in quinn because a stream byte is in at most one packet in flight (`port-audit.md` §4.4).
Without it an acknowledged range left in the retransmission queue makes `SendBuffer::get`'s contract false
and `write_stream_frames` loop.

**D11.** `Connection::send_stream(id)` hands out a handle for any id the stream map holds, including a peer
stream the application has not accepted. Finishing such a stream makes `send_streams` underflow when the FIN
is acknowledged (finding Q6, witnessed on the pin). quinn's async API does not expose such a handle.

**D13.** The only duty about the network. A frame "written" is a frame whose encoding a writer appended to
the buffer `Connection` gave it; that `Connection` puts those bytes in a packet, that the peer's host decodes
the same frame from them, and that nobody else can inject a frame (packet protection) are all in this duty.

**Which statement needs which.** `wf` and the absence of panics need D3, D9, D10, D11, D12 and D1's "one call
at a time". The per-endpoint refinement (`coupled`, each log a run of the endpoint specification, so P1 to P5
of that endpoint) needs D2 and D4 to D8 as well. The two-endpoint behavior and P6 need all thirteen.

## 4. Scope

Not assumptions: places the theorem does not reach.

- The stream layer only (RFC 9000 §2 to §4): not `Connection`, packet number spaces, loss detection,
  congestion control, TLS, datagrams, connection IDs. The frame parser and the other frames stay in quinn.
- No 0-RTT. The coupling starts at `set_params` on a state with no stream; a second `set_params`,
  `zero_rtt_rejected` and `retransmit_all_for_0rtt` keep `wf` and leave the I/O records, and state nothing
  about the log (the two open rows of the step-contract check).
- A `received` that hits the reassembly limit returns INTERNAL_ERROR. Its postcondition then states the
  reception as logged and that the specification's `Close` may follow (`close_ok`); it does not state
  `coupled`, so `q_call` is not established for that call and the run theorem covers the run up to it.
- Runs in which the internal stream limit passes 2^60 (`stream_counts_ok`; about 2^60 streams opened and
  closed by the peer).
- The three BLOCKED frames (STREAMS_BLOCKED, DATA_BLOCKED, STREAM_DATA_BLOCKED) are outside the specification:
  written with no record. `logged_emits_io` says the buffer begins with the recorded frames' encodings, so
  these bytes are not claimed.
- Stream events (`poll`), priorities and the order in which streams are written, the transmit hints, the
  frame statistics: not in the view; `poll` and the setters state only that the coupling is kept.
- The host's reports of acknowledgement and loss are premises (D10) and take no step; nothing is stated of
  them over the send record.
- A 64-bit target (`global size_of usize == 8`, crate-wide, declared in `src/ports/raftrs/mod.rs`).
- No liveness: retransmission, credit return and stream completion are proved safe, not effective.

## 5. Where the numbers come from

The sizes: `python3 scripts/locality/paper_table.py` on the tree (the quinn row: 627, 1,598, 578, 6,985,
7,563, 2,406, 752, 772).

The line counts of §2: `python3 scripts/locality/trust_loc.py quinn --items` (one line per item) and
`python3 scripts/locality/trust_loc.py quinn` (by kind: 105 items, 228 statement lines, 115 body lines); both
read the source, with the manifest lint's detection of trusted items. "Size in lines" is `python3 scripts/locality/trust_loc.py quinn --own -v`: own
bodies 98 lines in 24 functions, case-specific external APIs 104 lines in 42 items, together 202; the common
specifications it lists apart are `shims.rs` (52 lines in 16 items).

T3, the message readings: `python3 scripts/locality/message_views.py funcs.json quinn -v` lists the
definitions and their lines; `funcs.json` is `scripts/locality/parse_vir.py` on a VIR log of the tree. The
roots are `sid`, `wire_of`, `wires_ok`, `wframes`, `wcat`, `sent_of`, `recv_of`, `recv_seq`, `io_rec`,
`recv_rec`, `emit_rec`, `sent_last`, `sent_rec`, `recvd_rec`, `from_side`, `node_of`, `q_run`, and
`QuicWire`'s `reads`, `recorded`, `dst`, `is_rcv`, `rcv_pos`, `at_close`, inside `src/ports/quinn/` and outside
`support_specs.rs` (the uninterpreted encodings are T4); the five one-line readers of a frame's fields in that
file (`stop_id`, `meta_id`, `meta_start`, `meta_end`, `meta_fin`) are added. The closure has 37 definitions and
123 lines.

The I/O wrappers: `python3 scripts/locality/trust_loc.py quinn --io` (7 wrappers, 14 lines), over the entry
`'quinn'` of `scripts/io_boundary_lint.py`.

Computed for this document, not part of a checked-in tool:

- 337 / 62: the executable functions of the port in the VIR dump, and those with an `external_body`;
- the placement of the 105 items in the groups of T4 and T5, and the split of `support_specs.rs` into the
  codec's part (31 items, 69 statement lines) and std's (11 items, 35 lines);
- the trusted statements the script does not list: a search of `src/ports/quinn/` and `src/protocol/Quic/`
  for `assume_external_impl` (12, all in `support_specs.rs`), `external_trait_specification` (3),
  `external_derive` (2), `assume(`, `admit`, `verifier::external` and `unsafe`, and the 25 entries of
  `frame_types!` in `frame.rs`;
- the modules that enable `group_tables_wf`: `grep -rn group_tables_wf src/ports/quinn`.

From reading, not from a tool: the thirteen duties and their sources, what each function of T5 is trusted
for, the scope.

There is no generated audit index and no trusted manifest for quinn on this tree.

Not done:

- The `requires` of every public function of the port were not enumerated one by one. §3 is made from the
  theorem's premises and from the contracts of the entry points that mention the coupling or a host
  contract; a precondition on a function outside that set would be missing.
- The bodies of the 24 unverified functions were read, not compared with their contracts clause by clause.
- Nothing was verified for this document: Verus was not run. The statement "no masked case is left" is from
  the source and from `coupling.md` §8.16.
- `docs/dev/verus-2026-12.md` §2 says `StreamsState` carries the well-formedness of its maps in `wf_open` and
  does not use the trusted table axioms. `streams/state.rs` and three other modules of the port enable
  `group_tables_wf`. Whether their proofs pass without it was not tested; T4 counts the group as trusted for
  those four modules.
- That `q_call` follows from each entry point's postcondition was not checked as a statement (§1): it is
  read off the postconditions by the step-contract check, and by eye here.
- The 772 lines outside `verus!` were not split into the part verified code calls (the encoders, `VarInt`,
  the error constructors, the pending queue) and the part it does not (decoders, `fmt` impls).
- The findings' witnesses (`findings.md`, `evidence/`) were not rerun.
