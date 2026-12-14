# quinn-proto (the stream layer): verification summary

What is verified, how large it is, and what it rests on: the sizes, the trusted computing base and the
external contracts of the quinn case, in one place. The other documents hold the detail and stay the
authority for it: [`coupling.md`](coupling.md) (the correspondence, §5 the premises, §6 and §8 the departures
D1 to D21 and what was decided for each), [`roadmap.md`](roadmap.md) (§2 the boundary and the host contracts,
§9 and §10 the log handle and the I/O records), [`spec.md`](spec.md) (the specification and its theorems),
[`port-audit.md`](port-audit.md) (every change to the code), [`findings.md`](findings.md).

Everything here is read from the code at `2e7ee9f9` (2026-12-14): the trust annotations by the manifest
lint's detection and a search of `src/ports/quinn/` and `src/protocol/Quic/`, each item read and placed; the
premises from the `requires` of `theorem_exec_quinn` and from the contracts of the entry points. Earlier
counts in other documents were not used. §5 says how to reproduce each, and what was not done.

The duties of §3 are numbered D1 to D13 as in the other summaries. `coupling.md` numbers the departures
between code and specification D1 to D21; the two numberings are unrelated.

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

The script's "trusted" bucket (752 lines: `shims.rs` and `support_specs.rs` whole, and the unverified
functions with their contracts) and its "ported, unverified" bucket (772 lines: the code outside `verus!`,
which includes the bodies of quinn's codec) are not rows; §2 (T4) says what is assumed of the codec.

*To audit for I/O*: what a reader checks by hand to know that the records are the real messages. It is the
message readings of §2 (T3, 123 lines) and, for each of the 7 registered I/O wrappers (the six `send_*`
interfaces and `couple::glog_rec`), its signature and the clauses of its contract that say what a send or
receive record gains (14 lines). Not in this figure: the top theorem; the instance's interface; the expression
in each of the six reception handlers' postconditions that builds the specification's frame from the frame
handed in; and whether an entrance or exit exists that no wrapper covers, which a count does not answer.

## 1. The claim and the three things under it

One theorem, `theorem_exec_quinn` (`src/ports/quinn/connection/streams/exec_bridge.rs`):

| Runs it covers | Conclusion |
|---|---|
| a client's and a server's `StreamsState`, each from the `set_params` that started its coupling, each later call keeping the coupling and extending the log by whole records, one endpoint's calls not overlapping, every frame handed in written by an earlier, returned call of the other endpoint | the two logs have a schedule that is a behavior of the two-endpoint model (`protocol/Quic/dist.rs`); at every step both endpoints satisfy the invariant, so P1 to P5 hold, and a read hands over what the peer application wrote there, no offset delivered before (P6); the endpoints held at the end satisfy the invariant |

P1 to P6 (`spec.md` §3): the stream limit, the receive credits, credit returned once, the send credits, the
final size, delivery of the peer's bytes with each offset once. Safety only: nothing says a byte written is
ever delivered.

The claim is refinement, stated over the replay of the logs. What ties it to the real system is what crosses
the boundary, stated per call in the entry points' contracts, not in the theorem:
the frame a handler was handed is the one its segment consumes (`logged_recv`); the bytes a writer appended
begin with the encodings of the frames its records send (`logged_emits_io`); the bytes of a `Write` are the
caller's, and a chunk read is what the specification's receive part holds there (`read_matches`), which makes
P6 a statement about the bytes the application got.

The theorem takes each call as a premise, `q_call(a, b)`: the state after is coupled and the log grew by
whole records. Each verified entry point ensures this under its premises (§3). No statement in the tree
starts from "state `b` is the result of calling entry point `f` on state `a`" for the 29 steps and ends at
`q_call(a, b)`; `scripts/locality/step_contracts.py` reads the postconditions instead. That the schedule
ends at the endpoints held is stated by `theorem_port_run` (`state.rs`), not by the theorem's `ensures`.

"Safety" means `safe_at` (`protocol/Quic/compose.rs`) and P1 to P5 over `inv`; the rest of the
specification is proved. The claim is about the port, which differs from the pin by four fixes
(`port-audit.md` §4.10); that it behaves as upstream quinn-proto is not part of it.

| | What it is | Who answers for it | If it is wrong |
|---|---|---|---|
| **Trusted computing base** (§2) | statements nobody checks mechanically: the tools, the library, the frame readings, the contracts of the codec and of unverified code | us | the theorem may be false of the running code |
| **External contracts** (§3) | premises about `Connection` (the host), the frame decoder, the application, the peer, the network | whoever owns the component | the theorem does not apply to that run |
| **Scope** (§4) | executions the theorem does not speak about | nobody: it is a limit | nothing is claimed there |

## 2. Trusted computing base

| # | Item | Size | How it is checked |
|---|---|---|---|
| T1 | The tools: Verus, Z3, rustc, vstd's axioms | not ours | not by us |
| T2 | The common library's visible definitions | 102 / 483 (the raft-rs index's count) | read once, shared |
| T3 | The frame readings: a frame handed in or written as the specification's, and as bytes | 37 definitions / 123 lines | read per case |
| T4 | Platform contracts: std, `bytes`, the table axioms, quinn's codec | 68 listed items, 42 statements found by search, 7 shared axioms | listed below |
| T5 | Functions of the core with an unverified body | 24 functions / 98 lines | read |
| T6 | Facts assumed inside verified code | 0 `assume`; 5 `admit` axioms, in T4 | read |

`trust_loc.py quinn --items` lists 105 items (37 `external_body` functions, 37 `assume_specification`s, 15
uninterpreted spec functions, 11 opaque types, 5 `admit`s): 68 in T4, 36 in T5 (the 24 functions and 12
items with no body), and `abort`, which carries no claim. Found by search, placed in T4: 12
`assume_external_impl` blocks, 3 `external_trait_specification`s, 2 `external_derive`s, 25 frame-type
constants.

**T3.** A record holds the specification's `Frame`, so comparing records with the log is the identity. What
is trusted is how a frame of the code becomes that `Frame` and its bytes: handed in, by one expression in
each of the six handlers' postconditions (inline, so in neither count; error codes are dropped); written, by
the `requires` of the six `send_*` interfaces and `wire_of`; then which log entries are sends and receipts,
and the run model's packets (`io_rec`, `QuicWire`, `q_run`).

Two limits. The encodings are uninterpreted: the writers' clause says the buffer gained the codec's encoding
of the recorded frames, not that it is RFC 9000's, and nothing relates it to the decoder. And the frames that
come in are decoded values from `Connection`; the decoder is outside the port (D3, D13). Not in T3's count:
the application's bytes (`wrote`, `read_matches`). Not in the TCB: how the code's fields read as the
specification's endpoint (`coupling.md` §2); a wrong view makes the proof fail.

**T4 by group.**

| Group | Items | What it says |
|---|---|---|
| `bytes` (`shims.rs`) | 15 | `Bytes` and `BytesMut` as byte sequences; the fork links the real crate |
| std gaps | 15 | `Option`, `VecDeque`, `Range`, integers; a map's keys; a `BTreeMap` is finite, a byte vector holds at most `isize::MAX` bytes (two `admit`s) |
| hash-table keys | 2, and 1 derive | `StreamId` obeys vstd's key model and its derived `==` is by value (two `admit`s) |
| table well-formedness | 7 axioms, shared | `group_tables_wf` (`docs/dev/verus-2026-12.md` §1), enabled in `assembler.rs`, `streams/state.rs`, `streams/mod.rs`, `streams/recv.rs`; not in the range set, whose invariant carries its tree's well-formedness |
| `VarInt` and the errors | 21, and 1 impl | a `VarInt` is below 2^62 (one `admit`) and ordered by value; an error constructor carries its RFC 9000 code |
| the codec's output | 12, with 11 impls, 3 trait specifications and 25 constants | a write appends the value's encoding, uninterpreted for the three frame encoders; a frame-type constant has its number |
| impls beside the core | 3, and 1 derive | two conversions and one derived `Default` return the stated value |

The codec is quinn's own code, verbatim outside `verus!`, and verified code calls it: that
`ResetStream::encode` writes a RESET_STREAM for its frame is assumed.

**T5 by purpose.**

| Group | Functions / lines | What it is trusted for |
|---|---|---|
| derived `Default`, `mem::take` | 5 / 11 | the value is empty and satisfies the invariant |
| one std call chain | 10 / 32 | the range set's nearest and least keys; an insertion; a receive slot opened or created |
| `SendBuffer::get` | 1 / 10 | the slice holds the buffer's bytes at the offsets asked; a STREAM frame's data clause rests on it |
| the application's byte sources | 4 / 27 | a chunk is the source's next bytes, within the limit; `Write`'s bytes rest on it |
| queries with no contract | 3 / 17 | not to panic |
| `VarInt::MAX` | 1 / 1 | its value, 2^62 − 1 |

The 12 items with no body: the pending-streams queue (an opaque type and five methods with no postcondition;
it only orders the writes) and the byte sources' two opaque types and four uninterpreted views.
`abort` carries `requires false`, so reaching a panic of the original is a proof failure. `Chunks`' `Drop`,
outside `verus!`, is one line calling the verified `finalize_inner`.

**T6.** No `assume` is in the port or the specification. The five `admit`s are T4's axioms. The two masked
findings are fixed and their masks removed (`coupling.md` §8.16); one mask remains, `d5_masked` (D7).

**Size in lines: 202.** The bodies of the port's own unverified functions are 98 lines in 24 functions:
`streams/send.rs` 27, `streams/state.rs` 18, `assembler.rs` 15, `send_buffer.rs` 15, `btree_range_set.rs` 12,
`streams/mod.rs` 6, `spaces.rs` 4, `varint.rs` 1. The specifications in `support_specs.rs` are 104 statement
lines in 42 items: 69 lines in 31 items are particular to this case (the codec, `VarInt`, the errors, the
stream id's key model; bodies among the 772 lines outside `verus!`), and 35 lines in 11 items are std
specifications, which the split by file counts here. Not counted: `shims.rs`, 52 lines in 16 items (17 of them
the stand-in's bodies), and the statements of the trusted items in the port's own files, 89 lines in 39 items.
In all, the 105 items come to 228 statement lines and 115 body lines. The split is by file; the 69 / 35 split
is by hand. Code outside `verus!` is not counted. In the VIR dump the port has 337 executable functions, 62 of
them with an `external_body`.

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
the entry points the step-contract check lists, and from `coupling.md` §5 and §8.16. Not contracts:

- **`wf`, the handles' `ok`, `Chunks::inv`, `coupled`** are the core's own invariants; they hold as long as
  the duties do. **`queue_ok`** reads the core's own limits.
- **`Chunks::live`** (no read after `finalize`) is enforced by the compiler: `finalize` consumes the value.
- **`stream_counts_ok`** says which runs are covered, and **`zero_rtt_ok`, `zero_rtt_unacked`** belong to two
  functions outside the coupling (§4).

**How a duty enters the theorem.** The entry points require only D3, D9, D10, D11 and D12, with `wf`. The
coupling is a conditional postcondition: while it is live and D4 to D8 hold at that call, the state after is
coupled and the log grew by the step's records. The theorem asks for `q_call` at every call, so a run in
which a duty fails at some call is outside it from that call on. D1 and D13 are the theorem's own premises.

**D5.** The code checks the peer against its internal limits, which run ahead of what it has advertised; RFC
9000 §4.1 and §4.6 ask for the advertised ones. The specification keeps those, and the clause carries the
premise (finding Q7). The same premise excludes a STOP_SENDING above the stream limit, which the code
ignores and the RFC rejects (quinn issue #2650, finding Q3).

**D6** is proved for a peer that follows the specification (`theorem_d14`, `coupling.md` §8.15); the theorem
does not use that result, and the premise stays in `received`.

**D7.** The second half is a departure of the code written as a duty of the peer. The code drops a STREAM
frame on a stream in "Reset Recvd" unchecked, where RFC 9000 §4.5 says a receiver SHOULD answer data past the
final size with FINAL_SIZE_ERROR and the specification requires it (departure D5 of `coupling.md`, kept as
the mask `d5_masked`). The first half is the wire's bound (departure D19).

**D11.** `Connection::send_stream(id)` hands out a handle for any id the stream map holds, including a peer
stream the application has not accepted; finishing it makes `send_streams` underflow when the FIN is
acknowledged (finding Q6). quinn's async API does not expose such a handle.

**D13** is the only duty about the network. That `Connection` puts the bytes written in a packet, that the
peer's host decodes the same frame from them, and that nobody else can inject a frame are all in it.

**Which statement needs which.** `wf` and the absence of panics need D3, D9, D10, D11, D12 and D1's "one call
at a time". The per-endpoint refinement (`coupled`, each log a run of the endpoint specification, so P1 to P5
of that endpoint) needs D2 and D4 to D8 as well. The two-endpoint behavior and P6 need all thirteen.

## 4. Scope

Not assumptions: places the theorem does not reach.

- The stream layer only (RFC 9000 §2 to §4); `Connection`, the frame parser and the other frames stay in quinn.
- No 0-RTT: a second `set_params`, `zero_rtt_rejected` and `retransmit_all_for_0rtt` keep `wf` and state nothing about the log.
- A `received` that hits the reassembly limit (INTERNAL_ERROR) states `close_ok`, not `coupled`: `q_call` is not established for that call, and the theorem covers the run up to it.
- Runs in which the internal stream limit passes 2^60 (`stream_counts_ok`).
- The three BLOCKED frames are outside the specification: written with no record, and not claimed by `logged_emits_io`.
- Stream events, priorities, the order in which streams are written, the frame statistics.
- Acknowledgement and loss reports are premises (D10); nothing is stated of them over the send record.
- A 64-bit target (`global size_of usize == 8`, crate-wide).
- No liveness.

## 5. Where the numbers come from

The sizes: `python3 scripts/locality/paper_table.py`. The line counts of §2: `python3
scripts/locality/trust_loc.py quinn --items` and `python3 scripts/locality/trust_loc.py quinn` (105 items, 228
statement lines, 115 body lines); "Size in lines" is `python3 scripts/locality/trust_loc.py quinn --own -v`
(own bodies 98 in 24 functions, case-specific external APIs 104 in 42 items, together 202; `shims.rs` apart,
52 lines in 16 items).

T3: `python3 scripts/locality/message_views.py funcs.json quinn -v` (37 definitions, 123 lines); `funcs.json`
is `scripts/locality/parse_vir.py` on a VIR log of the tree. The roots and the files it stays in are in the
script: inside `src/ports/quinn/`, outside `support_specs.rs`, with the five one-line readers of a frame's
fields in that file added.

The I/O wrappers: `python3 scripts/locality/trust_loc.py quinn --io` (7 wrappers, 14 lines), over the entry
`'quinn'` of `scripts/io_boundary_lint.py`.

Computed for this document: 337 / 62, from the VIR dump; the placement of the
105 items in T4 and T5 and the 69 / 35 split; the trusted statements found by a search of `src/ports/quinn/`
and `src/protocol/Quic/` (`assume_external_impl`, `external_trait_specification`, `external_derive`,
`assume(`, `admit`, the entries of `frame_types!`); the modules that enable `group_tables_wf`. From reading:
the duties, T5, the scope. quinn has no generated audit index.

Not done:

- The `requires` of every public function were not enumerated: §3 could miss one outside the entry points read.
- The 24 unverified bodies were read, not compared with their contracts clause by clause.
- Whether the four modules verify without `group_tables_wf` was not tested.
- The 772 lines outside `verus!` were not split into what verified code calls and the rest.
