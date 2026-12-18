# Coupling design for smoltcp (N3): the ghost log, views, sites, expected failures

Status: design, 2026-10-09. It replaces roadmap §4's sketch. It is written before any instrumentation,
as the evidence protocol asks (roadmap §6): the predictions in §5 are fixed here and checked against
the obligations that actually fail.

## 0. Summary

- **One endpoint, one log.** Each `Socket` carries a ghost log of the spec's actions
  (`crate::protocol::Tcp::endpoint`). The coupling is `alpha(socket) == replay(log)`. Every closed
  segment of the log is one `endpoint_step`.
- **The code keeps less than the spec.** The spec state includes history: every byte written, every
  byte received, the highest offset ever sent, everything read. The socket's view (`view`, §2) reads
  `open` off the code and every other field off the replay of the log, so StateMatch is the equation
  `view() == replay(log)`. What ties a replayed field to the code is that field's clause `tie_<field>`;
  the clauses together are `replay_fields_inv` (§2). Beside the log the socket keeps two ghost
  constants, the ISNs `iss` and `irs` (§2.4). (The design below first stored a ghost endpoint `g` and
  related the code to it by one relation `rel`; §2 is the form as built since 2026-11-20, §12.)
- **Granularity.** One call of `process` closes up to five reception actions, in RFC order, plus an
  `Emit` for its reply. One call of `dispatch` closes one `Emit`, or a timer action. The application
  calls close one action each. The log is appended in RFC order at the end of a call, so the order in
  which the code applies the effects (it takes a FIN before storing the text) does not matter.
- **New proof debt below the socket.** The ring buffer needs a content view (`Seq<T>`) and contracts
  stated with it. So far it has length and capacity only. This is N3-1.
- **Predictions (§5).**
  - The two first-cut findings are expected as failed obligations: #3, an ACK of unsent data, at
    `AckIn`; and #4, text after FIN, at `DataIn`.
  - TIME-WAIT's 10 s is expected at `Finish`.
  - A new candidate, TCP-09: a FIN is accepted from a segment whose text the window truncated. It is
    expected at `FinIn`.

## 1. The ghost log

### 1.1 Entries and segments

The log is the method's (`../method/design.md` §2), instantiated for one TCP endpoint. Every segment
the socket writes is closed within the call that opens it. The built module
(`src/protocol/Tcp/ghost_log.rs`, N3-2) therefore stores each closed segment as one record,
`Rec { step, now, recv, sent, post }`:
- `recv` is the `Recv` opener's segment;
- `sent` is the `Send`;
- `post` is the `Set`.

`replay` is the last record's `post`, or `init_endpoint()` for the empty log. `log_inv` makes every
record one `endpoint_step` from the replay of the records before it, with time non-decreasing.
`lemma_push` appends a record. The flat form the method describes is:

```rust
pub enum Entry {
    Recv(Segment, nat),          // opens a reception action: the segment (spec view, §3) and `now`
    Tick(nat),                   // opens an emission, a timer action or an application call: `now`
    Set(Endpoint),               // the endpoint after the action's update
    Send(Segment),               // what the action emits (at most one: `endpoint_step`'s `sent`)
    Close(Step),                 // closes the segment with the spec action that justifies it
}
```

**One `Set` per segment, carrying the whole `Endpoint`.** The method records `Set(field, value)`.
For TCP the field-wise form adds no checking: `alpha` is total and the coupling compares whole
endpoints at every call boundary. The whole-state `Set` keeps `replay` a one-line fold.

**Segmentation.**
- A segment is `opener (Set)? (Send)? Close(step)`.
- `opener` is `Recv(seg, now)` exactly when `consumes(step)`.
- `Send` is present exactly when `step == Emit`.
- `log_inv` requires, for every closed segment from boundary `b` to boundary `b'`:
  `endpoint_step(c, now, replay(log.take(b)), replay(log.take(b')), recv, sent, step)`.

**Where the log lives.** `Socket` gains `ghost_log: Ghost<Seq<Entry>>` and the ghost fields of §2.2.
These are instrumentation additions, recorded in the T ledger (port-audit) as `[N3]`. They change no
statement, and the fields are erased at compile time.

### 1.2 Who closes what

| Entry point | Closes |
|---|---|
| `Socket::new` | nothing. The empty log replays to `init_endpoint()`, which is the base case |
| `listen` | `Listen`; from TIME-WAIT first `Abort` (the spec's Listen needs CLOSED; leaving TIME-WAIT early is the application's abort) |
| `connect` | `Connect` |
| `send`, `send_slice` | `Write { bytes }` with the bytes actually enqueued (possibly none) |
| `recv`, `recv_slice` | `Read { n, bytes }`; `peek`, `peek_slice` are stutters |
| `close` | `Close`; from LISTEN or SYN-SENT the code goes to CLOSED, which is `Abort` |
| `abort` | `Abort`. The RST is a later `Emit` from `dispatch` |
| `process` | `ResetIn` \| (`SynIn`)? (`AckIn`)? (`WndIn`)? (`DataIn`)? (`FinIn`)? \| `Ignore`; then `Emit` for the returned reply, if any |
| `dispatch` | `Emit` for the emitted segment; a timeout is `Abort` (allowed at any time); the TIME-WAIT expiry is `Finish` |
| setters, `poll_at`, accessors | nothing (no spec state changes) |

`process` returns its reply to the interface, which emits it. The `Emit` is closed when `process`
returns the reply, under the NG-host contract that a returned reply is sent unchanged (roadmap §4).

## 2. State correspondence

This section is the form as built (2026-11-20, §12). §6 and §7 record how it was reached, in the names of
the time (`coupled` for the node invariant, `rel` for the relation).

### 2.1 The relation

The socket's ghost state is `gh: SocketGhost { log, iss, irs }`: the log (a `GLog<TcpP>`) and the two ISNs.
`ep()` is `replay(log)`. The node invariant `node_inv` (`socket/tcp.rs`) has five parts:

```
view()              :=  Endpoint { open: open_of(state), ..ep() }
coupled()           :=  view() == ep()                                   // StateMatch
replay_fields_inv(e) :=  tie_incarnation(e) && tie_peer_syn(e) && ... && tie_reset(e)   // fifteen ties
code_inv()          :=  the clauses on the code alone
node_inv()          :=  hlog_inv(log) && ep_ok(ep()) && coupled() && replay_fields_inv(ep()) && code_inv()
```

- `hlog_inv` is the log's own well-formedness: the handle's constants are the TCP configuration, it holds
  no permission, the history starts at `init_endpoint()`, and every closed segment is an `endpoint_step`
  (`log_inv`).
- `ep_ok` is a property of the replayed endpoint alone (what every reachable endpoint satisfies).
- `coupled` is StateMatch. `view` is written field by field, each line marked `// [code]` or `// [replay]`
  (`theory/contract-framework.md` §8.4, rule 2). `open` is the one field it reads off the code: CLOSED ↦
  `Closed`, LISTEN ↦ `Listen`, every other state ↦ `Active` (TIME-WAIT included until `Finish`). For every
  other field `view` takes the replay's own value, so the equation holds for it trivially.
- `replay_fields_inv(ep())` is where the code's state is checked against the spec's: one tie per field
  that reads the replay, in the order of `Endpoint`'s fields (§2.2). Each clause of a tie has its condition
  written in it, and the tie's doc comment gives, per clause, when it holds and the relation (`eq`, `ge`,
  `subset`, `window-eq`, and `eq modulo 2^32 through` a ghost constant). A clause that reads a second replayed
  field sits under one field and is named in the other's tie. A condition "open" is `open_of(state) ==
  Active`, read off the code; with `coupled` it is the replay's `open == Active`.
- `code_inv` holds the clauses that mention no spec field: LISTEN has nothing queued and no pending close;
  the close timer runs only in TIME-WAIT (or CLOSED after an abort from it); a close is pending only in
  SYN-RECEIVED; the SYN states have nothing reassembled. They are not StateMatch and sit beside it.

Why only `open` reads the code: the code's sequence numbers are modulo 2^32 and the spec's offsets are
not; its buffers hold a window of what the spec records in full; and several fields are fixed by the code
only in some states (`fin_queued` and `passive` while open, `peer_syn` while open). `view` does not put
state conditions in to make more fields read the code.

### 2.2 The fields

| Field | `view` reads | `tie_<field>` (its conjuncts) | Kind of relation |
|---|---|---|---|
| `open` | the code: `open_of(state)` | none: the equation | equal |
| `incarnation` | the replay | `true`: the code keeps no count of `Listen` and `Connect` | none |
| `peer_syn` | the replay | LISTEN: false. Not in: the RX buffer and the assembler are empty. Open: in exactly past SYN-SENT | equal while open; an implication to the code otherwise |
| `out` | the replay | LISTEN: empty. Open: the TX buffer is `unacked(e)` (`out` from `una_data(e)` on); `una == 0` ⇒ `out` empty | equal on a window |
| `fin_queued` | the replay | LISTEN: false. Open: `fin_state(state)`, or SYN-RECEIVED with a close pending | equal |
| `una` | the replay | LISTEN: 0. Open: `local_seq_no == (iss + una) mod 2^32`; `una == 0` exactly in SYN-SENT and SYN-RECEIVED; `una > fin_slot(e)` exactly in FIN-WAIT-2 and TIME-WAIT | equal modulo 2^32 through `iss`; relative to the state and to `out` |
| `max_sent` | the replay | LISTEN: 0. Open: `una + d <= max_sent` (or `una == 0 && d <= 1`, a SYN counted before it is emitted), `d` the distance from SND.UNA to SND.NXT; `remote_max_seq == (iss + max_sent) mod 2^32` | equal modulo 2^32 through `iss`; an inequality relative to `una` |
| `snd_edge` | the replay | LISTEN: 0. Open: the peer's current window ends within it; so does what was sent of the text | inequality (lower bounds only) |
| `rcvd` | the replay | LISTEN: empty. Peer's SYN in: the RX buffer is `rcvd` on `[consumed, consumed + rx_len)`. And not CLOSED: the assembler's data at `k` is `rcvd[rcv_nxt + k]`, in the RX buffer's free part | equal on a window; the rest is history |
| `rcv_nxt` | the replay | LISTEN: 0. Peer's SYN in: `rcv_nxt == consumed + rx_len` (CLOSED: `>=`, `reset()` may have discarded the buffer). SYN states: 0 | relative to `consumed` |
| `consumed` | the replay | LISTEN: 0. Peer's SYN in, not CLOSED: `remote_seq_no == (irs + 1 + consumed + [FIN in]) mod 2^32` | equal modulo 2^32 through `irs` |
| `peer_fin` | the replay | LISTEN: none. Not CLOSED: in exactly when `rx_fin_received`. Peer's SYN in, not CLOSED: at `rcv_nxt`. CLOSE-WAIT, LAST-ACK, CLOSING, TIME-WAIT: in | existence equal to the code's flag; the value relative to `rcv_nxt` |
| `app_in` | the replay | LISTEN: empty | equal, in LISTEN only |
| `passive` | the replay | LISTEN: false. Open: exactly CLOSE-WAIT and LAST-ACK | equal |
| `both_done_at` | the replay | LISTEN: none. TIME-WAIT: some | existence, in TIME-WAIT |
| `reset` | the replay | LISTEN: false | equal, in LISTEN only |

LISTEN's conjuncts are the fresh endpoint (`e == fresh(e.incarnation, Listen)`), one field per tie.

**The kinds of relation.** A tie is not an equation between a code expression and the field. The kinds:

- *Equal modulo 2^32, through a ghost constant* (`una`, `max_sent`, `consumed`). The code's 32-bit
  sequence number is the field's offset past the ISN, modulo 2^32. The ISN is a ghost constant (§2.4), not
  a function of the log. `una`, `max_sent` and `rcv_nxt` grow by less than 2^31 per call (N2 bounds every
  buffer by 2^30), so each update unwraps uniquely; the lemmas are N2's `wrap32` family and `types.rs`'s
  offset lemmas from the first cut (roadmap §2).
- *Equal on a window* (`out`, `rcvd`). The code's buffer is a contiguous part of the field: the
  unacknowledged text, the unread text. The part outside the window is history the code discarded.
- *Relative to another field* (`rcv_nxt` to `consumed`; `peer_fin`'s value to `rcv_nxt`; `max_sent` and
  `una` to each other). These tie the replayed fields to each other through the code's lengths.
- *Inequality* (`snd_edge`): the spec keeps the largest edge ever advertised; the code keeps the current
  window, which lies within it.
- *Existence* (`peer_fin`, `both_done_at`): the code keeps a flag, or a state, not the value.
- *In LISTEN only* (`app_in`, `reset`) and *none* (`incarnation`): the code keeps nothing of the field
  past the fresh endpoint.

### 2.3 Not in the view (α forgets)

The timers and RTT estimator, the congestion controller, Nagle, the delayed-ACK timer, SACK state,
`remote_mss`, the timestamp generator, `hop_limit`, `listen_endpoint`, `synack_paused`,
`challenge_ack_timer`, the assembler's contig layout (only its data enters the view).

### 2.4 The ghost constants `iss` and `irs`

The ISNs are ghost auxiliary constants, of the kind of raft-rs's and OpenRaft's `universe`
(`ghost_fields_lint.py` lists them as K). They cannot be read from the log: the spec's segments carry
offsets (`out_seg`, `in_seg`), never the wire's sequence numbers, and the one I/O record (`Context::wire`)
holds emitted packets only. `iss` is set by `connect` (and the SYN-RECEIVED transition from LISTEN) before
the SYN is emitted; `irs` at the peer's SYN. Each is constant for an incarnation. They are constrained only
through `tie_una`, `tie_max_sent`, `tie_consumed` and the segment views. Defining them from the state, as
`local_seq_no - una`, would make those ties trivial and drop what they say: that the difference stays the
same over the connection.

## 3. Segment views

A `TcpRepr` read by `process` or emitted by `dispatch` is a spec `Segment` through the ISNs:

| Segment | From `TcpRepr` |
|---|---|
| `syn`, `fin`, `rst` | `control` (`Psh` and `None` carry neither) |
| `seq` | for a received segment, `unwrap(irs, seq_number)`; for an emitted one, `unwrap(iss, seq_number)` |
| `ack` | `ack_number` unwrapped in the other space |
| `wnd` | `window_len << scale`, the scale negotiated (RFC 7323 §2). SYN and SYN-ACK windows are unscaled |
| `payload` | `payload` |

`unwrap` picks the offset within 2^31 of the current reference point (`rcv_nxt` for received text,
`una` for ACKs). A received segment more than 2^31 away has no view. The spec only constrains
segments the endpoint accepts, and the code's acceptability test rejects those outside the window,
except at the serial-arithmetic corner of failure-log #8, where premise `ng_fin_edge` already applies.

**The window view is where TCP-05 meets the spec.** The spec's `WndIn` and `R4` concern the window
this endpoint *uses*. TCP-05 concerns the window this endpoint *checks* against, which is not a spec
quantity: the spec lets a receiver take any text. So TCP-05 stays an N2 (panic) finding, with no
refinement obligation.

## 4. Path-by-path inventory

Notation: `⇒ A` = the segment closes action A; `stutter` = no segment.

### 4.1 `process` (the five helpers of NT7)

| Step | Code | Spec |
|---|---|---|
| `accepts` | 4-tuple, LISTEN without ACK/RST | no action; a rejected segment never reaches `process` (NG-host) |
| `process_check_ack` | unacceptable ACK: drop, RST or challenge ACK | ⇒ `Ignore`; an RST or challenge ACK reply is a following `Emit` |
| `process_check_window` | out of window: drop, ACK or challenge ACK; TIME-WAIT restarts its timer | ⇒ `Ignore` (+ `Emit`). The TIME-WAIT restart is no spec change: `both_done_at` moves at the `Emit` |
| `process_update_state`, RST arms | CLOSED or back to LISTEN | ⇒ `ResetIn`. The return to LISTEN keeps a stale `remote_last_ack` (TCP-07); the spec's `ResetIn` closes, and the code's LISTEN then re-opens with no `Listen` action: an expected `ResetIn`/`Listen` mismatch, see §5 |
| SYN in LISTEN / SYN-SENT | `remote_seq_no := seq + 1`, maybe ESTABLISHED | ⇒ `SynIn`; with an ACK, also `AckIn` (and `WndIn`) |
| ACK in SYN-RECEIVED, ESTABLISHED, … | `ack_len`, dequeue, `local_seq_no := ack` | ⇒ `AckIn` when `ack_len > 0` or the ACK moves SND.UNA past a SYN/FIN, then ⇒ `WndIn` |
| FIN arms | `remote_seq_no += 1`, `rx_fin_received` | ⇒ `FinIn`, logged **after** `DataIn` |
| `process_payload` | text into the assembler and the RX buffer | ⇒ `DataIn { lo, hi, nxt }` with `[lo, hi)` the text kept (the overlap) and `nxt` the new RCV.NXT |
| reply | `ack_reply` / `challenge_ack_reply` / `rst_reply` | ⇒ `Emit` |

### 4.2 `dispatch`

| Branch | Spec |
|---|---|
| no tuple, no reason to send | stutter |
| source address gone: `reset()` | ⇒ `Abort` |
| `timed_out` → CLOSED | ⇒ `Abort` (then the RST is the `Emit`) |
| RTO / fast retransmit | no spec change: `remote_last_seq` rewinds, `max_sent` does not |
| a segment emitted | ⇒ `Emit`. SYN: offset 0. Data: `out` at its offsets, `window_ok` with the zero-window probe's one octet. FIN: after the last byte. Keep-alive: `seq − 1` with one garbage octet, wholly below `una` (`emit_ok`'s keep-alive case) |
| TIME-WAIT expiry (`should_close`) → `reset()` | ⇒ `Finish`; expected to fail on time (§5) |

### 4.3 Application calls

`send`/`send_slice` close `Write` with the bytes enqueued. `recv`/`recv_slice` close `Read` with the
bytes dequeued. `close`/`abort`/`listen`/`connect` follow §1.2. Their guards are the code's own state
checks (`may_send`, `may_recv`, `is_open`).

## 5. Expected failures (predictions, before instrumentation)

| # | Spec clause | Site | Why | Expected classification |
|---|---|---|---|---|
| P1 = first-cut #3 | `AckIn`: `a <= max_sent` | `process_update_remote`, `local_seq_no := ack` | the ACK check bounds the ACK by the queued extent (`tx_len + control_len`), not by SND.NXT; an ACK of unsent bytes dequeues them | code violates; NG row "the peer never acknowledges beyond what was sent" on S1–S3; robustness finding (R1) |
| P2 = first-cut #4 | `DataIn`: `peer_fin.is_none()` | `process_payload` in CLOSE-WAIT and later | text after the peer's FIN is stored and readable | code violates; R2 |
| P3 = TCP-09 (new) | `FinIn`: `data_end(seg) == rcv_nxt` | `process_update_state`'s FIN arms with `process_payload` | the FIN is taken when no hole precedes the segment, even if the window cut the segment's text short. The stream then ends before the bytes the window dropped. With window scaling the advertised right edge can move back by less than 2^shift (rounding in `ack_reply`), so an honest peer sending to the old edge can trigger it | code violates; to witness in N5 (a data loss on an honest path if confirmed) |
| P4 = NG-tw | `Finish`: `now ≥ both_done_at + 2·MSL` | `dispatch`'s TIME-WAIT expiry | `CLOSE_DELAY` = 10 s | premise MSL ≤ 5 s, or a finding (roadmap §5) |
| P5 = TCP-07 | `ResetIn` then LISTEN | `process_update_state`, RST in SYN-RECEIVED | the code returns to LISTEN without the application's `Listen`. In the spec a reset closes, so the next SYN finds the endpoint CLOSED | spec too strict, or a widening (`ResetIn` may return a passively opened endpoint to LISTEN, RFC 9293 §3.10.7.4 first check, SYN-RECEIVED); decide when it fails |
| P6 | `Emit`: `ack ≤ rcv_point` | replies after TCP-08 (FIN past the right edge) | none expected: the spec takes a FIN without a window check | — |

Everything else is expected to go through. In particular:
- the RTO rewind is a view-only change;
- the keep-alive and the zero-window probe are allowed by `emit_ok`;
- simultaneous open and close need no extra action (roadmap §3.5).

## 6. Work order

| Step | Content |
|---|---|
| N3-1 | Ring buffer content view `RingBuffer@: Seq<T>`, every operation's contract in terms of it (the assembler already has its interval view) |
| N3-2 | `src/protocol/Tcp/ghost_log.rs`: `Entry`, `replay`, segmentation, `log_inv`, the append lemmas; the empty-log base case |
| N3-3 | Ghost fields on `Socket`, `rel`, the invariant; `new` and the setters/accessors keep it |
| N3-4 | Application calls: `send*`, `recv*`, `close`, `abort`, `listen`, `connect` |
| N3-5 | `dispatch`: `Emit` by kind (SYN, data, FIN, keep-alive, probe, RST, ACK), timers (`Abort`, `Finish`) |
| N3-6 | `process` by helper: the ACK check, the window, the state transitions, the update, the payload; replies |
| N3-7 | Failure log complete; NG rows for every code violation; no trigger notes; `coupling.md` §7 "as built" |

Each step ends with the whole port verified, and each failed obligation goes into `failure-log.md` as
it happens (roadmap §6 step 4).

## 7. As built

### 7.1 N3-1: the ring buffer's content view (2026-10-09)

**The views.**
- `spec_content()` is the queued elements, front first.
- `spec_free(j)` is the element `j` places past the queue (the unallocated part, where `process`
  writes out-of-order text before the assembler releases it).

**Contracts in those terms.** All are proved, with 384 items in the port and 0 errors.

| Operation | Socket use | Contract |
|---|---|---|
| `clear` | reset | the content is empty |
| `get_allocated` | `dispatch`, `peek` | the slice is `content[offset .. offset + len]` |
| `read_allocated` | `peek_slice` | the copied prefix is `content[offset .. offset + r]` |
| `dequeue_allocated` | ACK | the content loses its front `count`, the free part is kept |
| `dequeue_slice` | `recv_slice` | `data[..r]` is `content[..r]`, the content loses it, the free part is kept |
| `enqueue_slice` | `send_slice` | the content gains `data[..r]` |
| `enqueue_many_with` | `send` | the old content stays in front (behind it, what the application wrote) |
| `get_unallocated`, `write_unallocated` | `process` | the content is kept; the free part holds `data[..r]` from `offset`, elsewhere unchanged |
| `enqueue_unallocated` | `process` | the content gains `free[..count]`, and the free part shifts by `count` |

**One T3.** The original `enqueue_slice` passes `enqueue_many_with` two closures that copy from
`data`. The same two steps are now each a helper, `enqueue_into`, with the closure's body inlined, as
the N2 port already did for `dequeue_slice` (`dequeue_into`). The proof needs to see the copy.

**Open: the closure APIs `send(f)` and `recv(f)`.** Their closure receives a slice of the buffer
borrowed for the socket's whole lifetime `'b`, and the closure's result may keep that slice.
- **The semantics.** An application can write through the kept slice after the call returns. With
  `recv(f)` that rewrites bytes still queued for later reads. With `send(f)` it rewrites bytes
  already queued for sending.
- **The proof.**
  - For `send(f)`, the content contract above holds: the old content stays in front, and the new
    part is whatever the application leaves there.
  - For `recv(f)`, "the rest stays queued" needs the slice's final value, which is a prophecy that
    outlives the call. Verus relates neither it nor `final(self)` to the storage's concatenation.
    The NG-app premise ("the closure leaves the elements it does not dequeue alone") is
    expressible, but the step from that premise to the storage does not go through.
- **Status.** `dequeue_many_with` keeps its N2 contract. `recv(f)` is outside the gate for now:
  `recv_slice`, `peek` and `peek_slice` are inside. To revisit, either when Verus relates the
  prophecy, or by a premise that the closure's result holds no reference into the buffer.

### 7.2 N3-2 and N3-3: the log and the invariant (2026-10-09)

**The log.** `src/protocol/Tcp/ghost_log.rs`: `Rec`, `replay`, `log_inv`, `lemma_push` (§1.1).

**The socket's ghost part.** `Socket` gains one field, `gh: SocketGhost`, holding the log and the
two ISNs.
- It is erased at compile time.
- Its `Debug` prints nothing; `Ghost` has none, and `Socket` derives `Debug`.

**The invariant.** It is defined in `tcp.rs`, next to `wf`, so that the socket's proofs see the
bodies:
- `ep()` is `replay(log)`.
- `rel()` maps the open state, then, for an open connection, `rel_active` gives §2.2's views:
  - the RFC states;
  - SND.UNA modulo 2^32 (`wrapm`, `src/protocol/Tcp/view.rs`);
  - SND.NXT within `max_sent`;
  - the TX buffer as `unacked(e)`;
  - the peer's window within `snd_edge`;
  - RCV.NXT and the RX buffer as `rcvd[consumed .. rcv_nxt]`;
  - the reassembler's text within `rcvd`;
  - the peer's FIN at `rcv_nxt`.
- `coupled()` is `log_inv && rel`.

`Socket::new` establishes `coupled()`. Each entry point takes it on as it is instrumented (N3-4 to
N3-6); until then, a function that does not mention it is unaffected. The whole port and the TCP
spec modules give 412 items verified, 0 errors.

### 7.3 N3-4: the application calls (2026-10-09)

**Entry points that keep `coupled()` and close their spec actions.**

| Entry point | Spec action |
|---|---|
| `listen` | `Listen`, preceded by `Abort` from TIME-WAIT |
| `connect` | `Connect`, preceded by `Abort` from TIME-WAIT; the random ISN becomes the ghost `iss` |
| `close` | `Close` in SYN-RECEIVED, ESTABLISHED and CLOSE-WAIT; `Abort` in LISTEN and SYN-SENT; nothing elsewhere |
| `abort` | `Abort` |
| `send_slice` | `Write { data[..size] }` |
| `recv_slice` | `Read { n, rcvd[consumed .. consumed + n] }`, and its `ensures` states that the application's slice holds exactly those bytes |
| `peek`, `peek_slice` | stutters (the socket is unchanged) |
| every setter | stutter; it reads no field the coupling reads |

**Supporting changes.**
- `send_slice` is a T3 inline of `send_impl` with its closure, as `recv_slice` already was in N2.
  `send_impl` lends the transmit buffer for the socket's whole borrow, after which the proof cannot
  read it.
- `rel` now holds the receive side in every state, keyed on the peer's SYN: after a reset the
  application may still read what is buffered.
- `ep_ok` (`robust::inv`, plus nothing sent past the bytes written, the SYN and the FIN) is part of
  `coupled`.

**Premises and gate.**
- **NG-app (new):** `Socket::new` requires an empty receive buffer. Without it, a never-connected
  socket would deliver whatever the caller pre-filled, and the spec's `Read` forbids that. The usual
  `SocketBuffer::new(vec![..])` is empty.
- **Gate:** the closure APIs `send(f)` and `recv(f)` are outside (§7.1).

The result: 426 items verified, 0 errors (da95ca4a says 428 in error).

### 7.4 N3-5: `dispatch` (2026-10-09)

**What closes where.**

| Path | Spec action |
|---|---|
| `dispatch_decide`: source address gone (`reset()`) | `Abort` |
| `dispatch_decide`: `timed_out` | `Abort`; the RST that follows is an `Emit` |
| `dispatch_decide`: TIME-WAIT expiry | `Finish` at `now`; fails on time (failure-log #9, P4), premise `ng_tw` |
| `dispatch_send`: LISTEN, or `emit` fails | stutter |
| `dispatch_send`: a segment emitted | `Emit` of `out_seg(repr)` at the clock read before `emit` |

**The segment view (`out_seg`).** The sequence number is an offset from SND.UNA:
`una + wrap32(seq − local_seq_no)`. The acknowledgment is an offset from RCV.NXT:
`rcv_point + wrap32(ack − wrapm(irs + rcv_point))`. The lemma shows the code's acknowledgment is
exactly RCV.NXT, so this is `rcv_point`. The window and the payload are copied.

**The proof's shape.** `dispatch_send` builds the segment while it borrows the transmit buffer. That
borrow lasts until after `emit`, so the function cannot call a `&mut self` helper in between.
- The body hides `coupled` and `wrap32`. It establishes only `built(..)`, a field-by-field description
  of what it built: the offset into the buffer, whether the segment is a fast retransmission, a probe
  or a keep-alive, and the sequence number and payload before a keep-alive rewrote them.
- `lemma_emit_ok` derives `emit_ok` from `built`, `wf`, `coupled` and the premise, case by case: RST,
  SYN, FIN-WAIT-2/TIME-WAIT, and the data states with and without SND.UNA past the SYN.
- `lemma_emit_step` closes the `Emit` record.
- A free function `log_push` appends to the ghost field alone, which the borrow allows.
- `lemma_send_post` re-establishes `coupled` after SND.NXT moves (`max(rls, seq + len)`, by
  `lemma_wrap32_max`), at each of the three exits: probe, keep-alive, and the end.
- `dispatch_send` hides the log's shape predicate and carries `rlimit(200)`; it passes at 100 (`fixes.md` §4.2).

**New invariant clauses in `rel_active`.**
- In SYN-SENT and SYN-RECEIVED, SND.UNA is at the ISN. With SND.UNA at the ISN nothing is written,
  and the state is SYN-SENT, SYN-RECEIVED or FIN-WAIT-1 (after a close in SYN-RECEIVED).
- The FIN is acknowledged exactly in FIN-WAIT-2 and TIME-WAIT.
- While SND.NXT is not past the text, it lies within the largest window the peer advertised
  (`una + d <= max(snd_edge, una)`). This is what makes the zero-window probe's octet allowed.

All the N2 and N3-4 entry points keep these clauses without new proof.

**Predictions against the outcome.**
- The probe needs no premise. Successive probes do not move SND.NXT (the probe returns before
  `remote_last_seq` is updated), so they resend the same octet, which `max_sent` already covers.
- The keep-alive is not always "wholly below `una`", as §4.2 expected (failure-log #12).
- Two more obligations fail that §5 did not predict: the FIN on the SYN's sequence number (#10) and
  the fast retransmission past the window (#11).
- §5's P6 (the acknowledgment within RCV.NXT) goes through for `dispatch`, as predicted. The replies
  sent from `process` are N3-6.

**Premise.** `ng_send(now)` holds clauses #10 to #12. It is stated on the socket as `dispatch` finds
it, before its timers fire at `now`:
- an RTO due rewinds SND.NXT;
- a fast retransmission due becomes pending;
- the timer then goes `Idle`.

`dispatch_decide` passes it on to `dispatch_send`.

**Contracts added.** These are ensures only, with no code change:
- `TcpRepr::is_empty`;
- `Timer::should_keep_alive`, `should_retransmit` and `should_zero_window_probe`;
- `Timer::set_for_idle` (the timer is `Idle`).

**One T3.** The keep-alive payload `b"\x00"` is written as the array literal `&[0u8]`, the same
byte. Verus does not know a byte-string literal's contents (`port-audit.md` §5.17).

The result: 435 items verified (port and TCP spec), 0 errors, no trigger notes.

### 7.5 N3-6: `process` (2026-10-09)

**What closes where.** All of a segment's steps close in the `process` call that receives it, so
the coupling is needed only at `process`'s exits, not between its five helpers.

| Path | Spec actions |
|---|---|
| `process_check_ack` or `process_check_window` drops the segment | `Ignore`, then `Emit` of the reply (an RST, or an ACK of RCV.NXT) if any |
| `process_update_state`, an RST | `ResetIn`. In SYN-RECEIVED from a passive open, `ResetIn` then `Listen` (RFC 9293 §3.10.7.4, first check) |
| `process_update_state` drops the segment | `Ignore`, then `Emit` of LAST-ACK's challenge ACK if any |
| the segment is accepted | `SynIn` (LISTEN, SYN-SENT), `AckIn` (when SND.UNA moves), `WndIn`, `DataIn` (when text is stored), `FinIn`, `Finish` (LAST-ACK, the FIN acknowledged), then `Emit` of the reply |

**The received segment's view (`in_seg`).**
- The sequence number is an offset from RCV.NXT in the peer's space; a SYN that fixes the peer's
  ISN is offset 0.
- The acknowledgment is an offset from SND.UNA.
- The window is scaled as `process_update_remote` scales it.

The ghost ISNs are set where the code picks them: `iss` from the random ISN in LISTEN, `irs` from the
peer's SYN.

**The order problem, and the proof's shape.** The code takes the FIN in `process_update_state`,
before the text is stored, but the spec's `FinIn` follows `DataIn`. So the helpers do not keep the
coupling. Each states exactly what it changed, as a named predicate:
- `us_post`: the state table, the sequence numbers, the ISNs;
- `ur_post`: SND.UNA, SND.NXT, the transmit buffer's content, the peer's window;
- `pl_post`: the receive buffer's queue and free part, the reassembler;
- `drop_frame` and `reset_frame`: the early exits.

`process_check_window` also states which slice of the segment it took, and at what offset.

Lemmas then compose these:
- `lemma_early`: the early exits.
- `lemma_ack_phase`: `SynIn`, `AckIn`, `WndIn`; split by entry state into `lemma_ack_listen`,
  `lemma_ack_synsent` and `lemma_ack_sync`. It establishes the send side of the coupling
  (`rel_send`).
- `lemma_data_phase`: `DataIn`, `FinIn`, `Finish`, the reply. It is built on:
  - `lemma_text_phase`: the receive buffer against `store`;
  - `lemma_fin_phase`: the FIN after all its text;
  - `lemma_data_chain`: an endpoint-level run of at most four steps;
  - `lemma_data_rel`: the coupling at the end.
- `lemma_main`: joins the two phases.

`process` itself calls two ghost-only helpers, `log_early` and `log_main`, and hides the predicates'
bodies. It carries `rlimit(60)` and passes at 30.

**Invariant changes.**
- `rel_active` is split into `rel_send` and `rel_conn`.
- New clauses:
  - LISTEN is a fresh endpoint with an empty transmit buffer;
  - before the handshake completes, nothing is received;
  - from CLOSE-WAIT, CLOSING, LAST-ACK and TIME-WAIT, the peer's FIN is in.
- Two clauses are relaxed:
  - SND.NXT may count a SYN not yet emitted, before the SYN is acknowledged (SYN-SENT sets SND.NXT
    past the SYN when the peer's SYN arrives first);
  - the peer's window is related to `snd_edge` only once the SYN is acknowledged (smoltcp stores
    the SYN's window; RFC 9293 takes the window only from the ACK of the SYN).

**Predictions against the outcome.**

| Prediction | Outcome |
|---|---|
| P1 (`AckIn`: `a <= max_sent`) | fails: failure-log #13, premise `ng_ack` |
| P2 (`DataIn` after the peer's FIN) | fails: #14, premise `ng_after_fin` |
| P3 (`FinIn` with text cut by the window) | fails: #15, premise `ng_fin_text` |
| P5 (TCP-07, RST in SYN-RECEIVED back to LISTEN) | goes through as `ResetIn` then `Listen`; the reset discards nothing the spec still holds |
| P6 (the replies' ACK within RCV.NXT) | goes through |
| #10 on the receive side, not predicted | FIN-WAIT-1 with the SYN unacknowledged reads the SYN's ACK as the FIN's: premise `ng_fw1_syn` |

Each premise was checked by removing it: the obligation named in the failure log fails.

**Reassembler contracts added** (ensures only):
- `add_find` fails only past offset 0;
- `add_at` fails only for a range inside a hole;
- `add` succeeds from the front when the range reaches past the front hole;
- `add_then_remove_front` at offset 0 never fails (smoltcp's own comment), and leaves no data at
  the front;
- `remove_front` leaves no data at the front.

The result: 465 items verified (port and TCP spec), 0 errors, no trigger notes. Every entry point in
the gate keeps `coupled()`. The exception is the closure APIs `send(f)` and `recv(f)`, which are
outside the gate (§7.1).

### 7.6 N3-7: the gate, the trusted base and the audit (2026-10-09)

**The gate.** Every `Socket` entry point is in one of three groups.

| Group | Entry points |
|---|---|
| Keeps `coupled()` and closes its spec actions | `new` (establishes it), `listen`, `connect`, `close`, `abort`, `send_slice`, `recv_slice`, `process`, `dispatch` |
| Keeps `coupled()` as a stutter | `peek`, `peek_slice` (the socket is unchanged); every setter (it reads no coupled field) |
| Reads only | every getter and predicate, `accepts`, `poll_at` |
| Outside the gate | `send(f)`, `recv(f)` (closure APIs, §7.1); the wakers (`async` off) |

**The trusted base** of the port, apart from the boundary rows of `roadmap.md` §5:
- `emit`'s contract (NG-host, N10): the interface records on `Context::wire` the packet it sends, and
  only it (§9);
- `shims.rs`: T7 specifications of standard functions (`unwrap_or`, `fill`, `unsigned_abs`,
  `leading_zeros`, `div_ceil`) and `abort`. Since the merge of `main` on Verus 0.2026.10.18 (2026-10-29),
  `copied` is vstd's, and `cmp::min` / `cmp::max` are the crate-wide specifications in
  `ports/openraft/shims/verus_glue.rs` (an `assume_specification` can be stated once per crate);
- `time.rs`: `Duration`'s `OrdSpecImpl` and `PartialOrdSpecImpl`, and `Instant`'s `PartialOrdSpecImpl`
  (T7: what the derives do);
- `Context::has_ip_addr` and `get_source_address` (NG-host);
- Cubic (NG-cubic);
- the timestamp generator, a function pointer (NT1);
- `axiom_rtt_sample_bounded` (NG-clock, #1);
- the iterator and the ring-buffer operations the TCP socket does not reach: `#[verifier::external]`,
  never called from verified code.

There is no `assume` in the TCP socket, the storage modules or the TCP spec.

**The transition-relation audit.**
- *What a log record can be.* Records enter the log only through `log_step`, `log_steps` and
  `log_push`. Each requires `endpoint_step` from the endpoint the log replays to. So the log is a
  run of the spec by construction, and every guard of every step is proved from the code's state
  through the views.
- *Ghost freedom.*
  - The ghost ISNs are set to the code's values where the code picks them (`connect`, a SYN in
    LISTEN or SYN-SENT).
  - A record's time is `cx.now` at the call.
  - A received segment's view is fixed by those values (`in_seg`), and so is an emitted one's
    (`out_seg`).
  - No step is chosen to fit: each path's records are the function of the path that `early_recs`,
    `main_recs` and the `*_rec` functions spell out.
- *Guards that carry the theorems.* Three guards are what R1 to R4 rest on. Each is an obligation the
  code discharges or a numbered premise, never a hypothesis of the coupling:
  - `Emit`'s text guard: the payload is the application's bytes at their offsets;
  - `Read`'s byte guard: the application gets `rcvd[consumed ..]`, and `recv_slice`'s `ensures` ties
    the slice to it;
  - `FinIn`'s position guard.
- *Coupling relaxations.* Two clauses of `rel_send` were relaxed in N3-6 (§7.5). They weaken the
  relation, not the spec, so they cannot hide a spec violation. A weaker relation only makes the
  proof harder.
- *What the refinement covers.*
  - Every segment `dispatch` hands to `emit` is an `Emit` record of its view.
  - Every reply `process` returns is one, too, recorded at the return. The interface's sending it is
    NG-host; not sending it is a loss.
  - Every received segment that passes `accepts` closes at least one record.
  - Every byte the application reads is a `Read` record's.
  - Segments the device drops before `process`, and replies the interface fails to send, are network
    loss, which the spec allows.
- *What N4 still needs.* The two endpoints' views of one wire segment must agree:
  - the sender's `out_seg`, relative to its SND.UNA;
  - the receiver's `in_seg`, relative to its RCV.NXT.
  
  They agree while the two reference points are within 2^31 of each other, which is NG-net's
  "fewer than 2^31 bytes per MSL".

## 8. N4: composition (2026-10-09)

> [N10, 2026-10-29] The fold below (events `(endpoint, Rec)`, `schedule_ok`) is retired; the composition
> now runs on the shared library (§9). The premises and limits stated here carry over.

**The spec side** (`src/protocol/Tcp/compose.rs`).
- A schedule is a sequence of events. Each event is one endpoint's record (`(p, Rec)`).
- `proj(evs, p)` is endpoint `p`'s log, in schedule order.
- `schedule_ok` asks for four things:
  - each projection is a run of the spec from the initial endpoint (`log_inv`);
  - time does not go back along the schedule;
  - a received segment was emitted, as the same segment, by an earlier event of the other endpoint
    (`causal`);
  - each endpoint opens once (`one_open`; several incarnations are S4's, N0c).
- `theorem_compose` builds the two-endpoint model's behavior from such a schedule: a clock tick to
  each event's time, then the event's step. Endpoint `p` is at `replay(proj(evs.take(k), p))` before
  event `k`, and the network holds what the earlier events emitted.
- `theorem_compose_streams` then gives S1–S3 (`streams_ok`) at every point of the schedule, from
  `stream.rs`.

**The port side** (`socket/tcp.rs`).
- `theorem_port_compose` applies to two sockets that keep `coupled()` and whose ghost logs are the
  projections of a schedule meeting `net_contract`. It gives S1–S3 in both directions:
  - what one application has read is a prefix of what the other wrote;
  - what a sender counts as acknowledged was received with its values;
  - after a FIN, the received stream is exactly the peer's.
- Through the output coupling (`recv_slice` and `send_slice`, §7.3), "read" and "wrote" are the bytes
  the applications passed through those calls.

**The network contract, and when its "same view" holds.**
- `net_contract` is the NG-host and NG-net premise: the host delivers to `process` only what the
  other socket's `dispatch` or `process` emitted, and both ends read it the same way.
- `lemma_view_agree` shows when the reading agrees: the segment `a` emits (`out_seg`) reads at `b`
  (`in_seg`) as the same spec segment when all of these hold:
  - `b`'s ISN of `a` is `a`'s ISN, and the other way round for the acknowledgment;
  - each reading lies within 2^31 of the other end's reference point (RCV.NXT for the sequence
    number, SND.UNA for the acknowledgment): NG-net's "fewer than 2^31 octets apart";
  - `b` scales `a`'s window by the shift `a` advertised.
- It rests on two lemmas in `view.rs`:
  - `unwrap`: reading a 32-bit number against a reference point;
  - `lemma_unwrap_agree`: two readings agree when one lies within 2^31 of the other's reference.

For the third condition, the emitted view's window is now scaled by the advertised shift (a SYN's is
not). Until N4 `out_seg` carried the raw 16-bit field, and with window scaling the two views would
never have matched. This changed only the view: `emit_ok` does not read the window.

**Limits.**
- One connection per socket pair: a socket that reopens (including the automatic return to LISTEN of
  §7.5) leaves the model. Several incarnations are S4's, N0c.
- `lemma_view_agree` covers a sender with an open connection. An RST a CLOSED socket sends after an
  abort is not covered: there the coupling no longer relates SND.UNA to the wire. The spec's
  `ResetIn` reads no sequence number, so the contract's equality is stronger than the RST needs; a
  widened contract for RSTs is left to N0c.
- The handshake that makes the ISNs agree (`b` takes `a`'s SYN) is the contract's to state, not a
  lemma's.

The result: 481 items verified (port and TCP spec, including `compose`), 0 errors, no trigger notes.

## 9. N10: the shared library, and IOMatch in the contracts (2026-10-29)

The audit of 2026-10-29 (roadmap N10) found Couple (`rel`) and LogRefines (`log_inv`) kept at every
entry point, but the I/O not stated: the entry points ensured `coupled()` only, so nothing said that the
log grew by the records of *this* call's input and output, and the composition took the wire-to-log
correspondence as part of `net_contract`. N10 moves the line onto the shared library and states that
binding in every contract.

**The log** (`src/protocol/Tcp/ghost_log.rs`). The records are the core's `Entry<TcpP>`
(`protocol::ghost_log_core`). `TcpP` implements `LogProtocol` (`action_holds` is `endpoint_step`) and
`LocalInv`. A closed segment is `Tick`, one `Set` of the whole endpoint, at most one `Send` to the peer,
and `Close(TcpLabel { step, now, recv })`: the segment consumed lives in the label, as in kad's
`KadLabel`. A `Rec` stays as the description of one closed segment that the port's proofs build;
`rec_entries` / `entries_of` lay it out as records. `log_inv` is the library's `group_ok_from` on a fully
closed log. `lemma_push` and `lemma_push_chain` run on the library's group operations
(`ghost_log_local`). The socket's ghost log is `Seq<Entry<TcpP>>`; `log_step`, `log_steps` and `log_push`
append `rec_entries` / `entries_of`.

**The composition** (`src/protocol/Tcp/compose.rs`). `TcpP` implements the library's `ComposeProtocol`:
two endpoints, the network of `dist.rs`; one `dnext` is a clock tick to the segment's reading followed by
the endpoint's step; `admits` is the clock not going back, the consumed segment in the network from the
other endpoint, and one open per endpoint. The fine-grained behavior `stream.rs` consumes is built on the
library's fold, as kad's is. The line's own fold over `(endpoint, Rec)` events is retired.
`theorem_port_compose` takes the two sockets' logs and a schedule of their segments
(`net_contract`: the library's `sched_ok`, `causal`, every segment run) and gives S1–S3 both ways.

**IOMatch, per entry point** (`socket/tcp.rs`). Every clause is a postcondition; `grows_by(l0, l1, rs)` is
`l1 == l0 + entries_of(rs)`, and `lemma_new_sends` reads a run's sends as the `Send` records it adds.

| Entry point | What its records are, as I/O |
|---|---|
| `process(repr) -> r` | the log grows by a run whose records that consume a segment consume `in_seg(repr)`, and one does (the main path's segment is a SYN or carries an ACK: `us_post`, `ap_pre`); its sends are exactly the reply `r`, as the socket reads it (`reply_sends`) |
| `dispatch(cx, emit)` | the log grows by a run that consumes nothing; what `emit` put on the context's wire during the call, read as this socket's segments (`out_seg_w`), is exactly that run's sends (`wire_ok`: nothing, or one packet and its `Send`) |
| `listen`, `connect`, `close`, `abort` | the log grows by records that neither receive nor send (`app_recs`); `connect` leaves the wire as it was |
| `send_slice(data) -> Ok(n)` | the record is the `Write` of `data[..n]` |
| `recv_slice(data) -> Ok(n)` | the record is the `Read` of `n` bytes, which are `data[..n]` |
| the setters, `peek`, `peek_slice` | no records |

The interface's side is a contract on `emit` (NG-host, formal since N10): on `Ok` the packet's wire
record (`wire_of`) is appended to `Context::wire`, on `Err` the wire is unchanged. A reply `process`
returns is sent by the interface (NG-host, as before). The record of a sent segment is written after
`emit` returns `Ok`, and `lemma_wire_view` shows the socket still reads the packet as that segment
afterwards (`Emit` moves neither SND.UNA nor RCV.NXT).

**What the network contract still assumes.** With the binding above, `net_contract`'s `causal` says only
that the network delivered to a socket's `process` a packet the other socket's interface put on the wire
(its `Send` record), read alike at both ends (`lemma_view_agree`'s premises: ISNs, 2^31, the window
scale). Gate unchanged: the closure APIs `send(f)` / `recv(f)` stay outside.

The result: 515 items verified (port and TCP spec), 0 errors, no `assume`.

## 10. A18-2: the run theorem (2026-10-30)

`net_contract` was a premise over the whole schedule. The library's run theorem
(`protocol/ghost_log_run.rs`, `../raftrs/roadmap.md` §3 A18) derives it from contracts about one call or
one packet, and the port's top theorem is now `theorem_port_run`:

```
a.coupled() ∧ b.coupled() ∧ run_ok(logs, stamp)  ⇒  S1–S3 both ways
```

`run_ok` asks, for a stamp per segment (the real time at which the call that opened it began):
- **C1.** Along one socket's log the stamps do not decrease: a socket runs one call at a time.
- **C2.** Every segment a socket consumed, the other socket emitted in a segment whose stamp is smaller:
  the network delivers only what was sent, to the other socket, after it was sent, and the two sockets
  read it alike (`lemma_view_agree`'s premises).
- **Scope.** Each socket opens once (`opens_once`); several incarnations are S4's.

The model change this needed: `dist.rs` has no global clock any more. The old model moved one shared
clock to each segment's reading, so the schedule had to keep both sockets' readings in order, which two
machines' clocks need not do. No S1–S3 clause compares the two endpoints' times.

**The order inside `dispatch_send`.** Until A18-2b, `emit` ran first and the segment's records were
appended after it returned `Ok`, so a socket that crashed between the two left a segment on the wire with
no record. Since A18-2b (`port-audit.md` §5.20) the record is appended before `emit` and taken back on
`Err` (ghost code, plus `?` spelled out as a `match`): at every point of a run the log holds the record of
every segment on the wire, and a record whose packet never left reads as a lost packet. C2 holds at every
point, not only at call boundaries.

## 11. The external contracts, audited (2026-10-31)

Every contract the proof places on the code outside the verified region, checked against that code on the
pin `87b463f5` and on upstream `master` `24bda3b4`: the interface (`iface/interface/`), the device
documentation (`phy/mod.rs`), the `Instant` helpers (`time.rs`), the ring buffer, Cubic, and what the public
API lets an application do. Four outcomes: **held** (the outside meets it, by its code or its documented
contract; the row stays trusted and is true), **eliminated** (the contract is gone from the proof),
**broken** (a legitimate outside does not meet it; a finding of the audit, `findings.md` §5, with a witness), and
**scope** (a stated limit of the theorems, not a claim about the outside).

| Contract | Where in the proof | Outcome | Why |
|---|---|---|---|
| `spec_accepts(ip_repr, repr)` | `process` requires | held | the interface calls `accepts` and then `process` with the same arguments (`iface/interface/tcp.rs`) |
| `repr_ok`: window scale ≤ 14, payload ≤ 65535 (NG-codec) | `process`, `rst_reply` | held | `Repr::parse` replaces a scale above 14 by 14 (`wire/tcp.rs`); the IP length fields bound the payload |
| `ctx_ok`: IP MTU and device MTU in 68..65535 | every entry point with a context | held, under the device's documented contract | `DeviceCapabilities::max_transmission_unit` is documented as an IP MTU of at least 576 (IPv4) or 1280 (IPv6) and at most 9216. Nothing checks it, and `DeviceCapabilities::default()` has 0 |
| `ctx_ok`: the clock reading is in 0..2^62 µs | as above | held with `std`; elimination deferred | `Instant::now()` panics before the Unix epoch (`From<SystemTime>`'s `expect`), so a `std` host never passes a negative reading. Upstream documents negative instants as valid ("a value less than 0 indicates a time before the starting point"), so a host with its own timer may pass one. No theorem needs the lower bound: shifting the spec's time by a constant removes it. Tried (`now_min()` = −2^60, spec time `micros − now_min()`): every function verifies except `dispatch_send`, which then exceeds its rlimit of 120, also in its own solver. Its profile puts the cost in a fuel axiom (196k instantiations) and the `From`/`Into` trait bounds (47k each), not in the clock arithmetic, and unrelated edits of the same size tip it over too. Deferred rather than raising the rlimit |
| NG-clock: the clock does not go back (`log_now() <= cx.now`) | `process`, `dispatch` | **broken: TCP-17** | `Instant` is documented as monotonic, but `Instant::now()` is the wall clock |
| `axiom_rtt_sample_bounded` (NG-clock): an RTT sample is at most 2^29 ms | `RttEstimator::on_ack` | **broken: TCP-01** | the sample is a clock difference truncated to `u32`; a host suspension or a clock step makes it anything |
| NG-config: receive buffer at most 1 GiB | `Socket::new` | held | upstream panics on a larger receive buffer |
| (the same row, its consequence) the advertised shift is at most 14 | `lemma_view_agree`, the composition | **broken: TCP-15** | at exactly 1 GiB the shift is 15 |
| NG-config: transmit buffer at most 1 GiB (needed: at most 2^31 − 1 octets queued) | `Socket::new` | **broken: TCP-03** | nothing bounds the transmit buffer |
| NG-app: the receive buffer starts empty | `Socket::new` | **broken: TCP-16** | `Socket::new` takes any buffer, and `may_recv` is true in any state with octets buffered |
| NG-app: a `send(f)` / `recv(f)` closure returns at most its slice's length | `send`, `recv` (outside the gate) | held, enforced | `enqueue_many_with` / `dequeue_many_with` `assert!` it |
| `hop_limit != Some(0)` | `set_hop_limit` | held, enforced | upstream panics on 0 |
| `peek_slice`: `data.len() <= isize::MAX` | `peek_slice` requires | **eliminated** | `RingBuffer::read_allocated` now requires only `offset <= isize::MAX`: the octets it reads are within the buffer, so `offset + read` cannot pass the buffer's bound. `ring_buffer` and `socket::tcp` verify with 0 errors |
| NG-host: `emit` takes any packet, keeps the context in range, and records on the wire exactly what it sends | `dispatch` | held | the interface's `respond` returns `Exhausted` when the device has no token and `Dispatch` when the neighbour is unresolved, and `Ok` only after handing the packet to the device; it changes neither the clock nor the MTU |
| `Context::has_ip_addr`, `get_source_address` (NG-host) | `listen`, `connect`, `accepts` | held | the interface returns an address of the destination's version, as the stubs state |
| NG-cubic: Cubic only decides how much to send | `congestion/cubic.rs`, `external_body` | **broken: TCP-18** | its arithmetic overflows on a 32-bit target; the trust covered what Cubic decides, not that it runs without panicking |
| the timestamp generator (NT1), NG-rand | `wire/tcp.rs`, `connect` | held | no contract: any value |
| T7 specifications of std (`unsigned_abs`, `div_ceil`, `unwrap_or`, `fill`, `leading_zeros`) and the time orders | `shims.rs`, `time.rs` | held | they state std's documented behaviour; `leading_zeros`' is the 64-bit one, as the crate's `global size_of usize == 8` |
| NG-net (MSL, under 2^31 octets apart, no forged segments), C2, one incarnation per socket | S1–S3, `theorem_port_run` | scope | the network assumptions of TCP itself; R1–R4 need none of them |
| 64-bit `usize` (`global size_of usize == 8`) | the whole crate | scope | smoltcp's main targets are 32-bit; TCP-18 is the first 32-bit-only defect found, by a witness, outside the proof |

**The premises on code violations** (not contracts on the outside, for completeness): after the two batches of
fixes (`fixes.md`), only `ng_tw` (P4, a documented constant) is left, kept by decision as a deliberate deviation (`fixes.md` §4.4). `ng_syn_window`, `ng_synack_window`,
`ng_fin_edge`, `ng_fin_text` and `ng_send` were removed by the fixes TCP-05 to TCP-09 and TCP-12; the window
relation in `wf` was widened to what the fixed code keeps (RCV.NXT up to one past the right edge, one more after
a FIN, read as an empty window by `process`).

## 12. StateMatch in the uniform format (2026-11-20)

The cases write StateMatch in different shapes. They are being brought to one shape, by changing the definitions,
not by wrapping them:

```
StateMatch        :=  view(c) == replay(H)
replay_fields_inv :=  tie_<field1>(c, replay(H)) && tie_<field2>(c, replay(H)) && ...
```

`view` builds the whole spec state. Each field either **reads the code** (computed from executable fields only)
or **reads the replay** (the replay's own field, for what the code does not determine). For a field that reads the
replay the equation holds trivially. What ties it to the code is its `tie_<field>` clause, and all these clauses
make up `replay_fields_inv`, next to `view`. A field the code does not constrain at all has the clause `true`, with
the reason. The node invariant reaches the clauses only through `replay_fields_inv`. raft-rs and OpenRaft are
being converted elsewhere. That work puts the format in `theory/contract-framework.md` and adds a checker; neither
was on origin when this started (a local worktree `statematch-format` existed, with no commits). This section
therefore follows the format as briefed, the field table is written by hand, and the names are `view`,
`replay_fields_inv` and `tie_<field>`, for the checker to read later. smoltcp is the first *relational* case: its
result is the model for quinn, TiKV and delta-rs.

### 12.1 Before: what `coupled` is

`coupled` (`socket/tcp.rs`) is `hlog_inv(log) && ep_ok(ep()) && rel()`, with `ep() = replay(log)`. There is no
view function: `rel` relates the executable fields to the replayed endpoint `e`, through `rel_recv` (always),
and `rel_active = rel_send && rel_conn` (when `e.open == Active`). §0 and §2.1 above describe an older design
(a stored ghost endpoint `g` and history fields beside the log), which the code no longer has: since N3 the
endpoint is the replay and the only ghost fields beside the log are `iss` and `irs`.

Every clause, with a label (the state conditions are written out; `d` is `wrap32(remote_last_seq - local_seq_no)`):

| Label | Clause (as in the code) | Condition | Fields | Goes to |
|---|---|---|---|---|
| R1 | `(state == Closed) == (e.open == Closed)` | always | `open` | `view` (`open` reads the code) |
| R2 | `(state == Listen) == (e.open == Listen)` | always | `open` | `view` |
| R3a | `e == fresh(e.incarnation, Listen)` | `state == Listen` | all but `incarnation` | split: one `Listen` conjunct in each `tie_` but `tie_incarnation` (and `open`, which `view` fixes) |
| R3b | `tx_buffer.spec_len() == 0 && !close_pending` | `state == Listen` | none | code-only (§12.4) |
| R4 | `e.peer_fin.is_some() == rx_fin_received` | `state != Closed` | `peer_fin` | `tie_peer_fin` |
| R5 | `timer is Close ==> state == TimeWait \|\| state == Closed` | always | none | code-only |
| A1 | `rx_buffer.spec_content() =~= range(e.rcvd, e.consumed, rx_len)` | `peer_syn && Closed` | `rcvd` (window at `consumed`) | `tie_rcvd` |
| A2 | `e.consumed + rx_len <= e.rcv_nxt` | `peer_syn && Closed` | `rcv_nxt`, `consumed` | `tie_rcv_nxt` (noted in `tie_consumed`) |
| B1 | `remote_seq_no.0 == wrapm(irs + 1 + e.consumed + [e.peer_fin is Some])` | `peer_syn && !Closed` | `consumed`, `peer_fin` | `tie_consumed` (noted in `tie_peer_fin`) |
| B2 | `e.rcv_nxt == e.consumed + rx_len` | `peer_syn && !Closed` | `rcv_nxt`, `consumed` | `tie_rcv_nxt` |
| B3 | as A1 | `peer_syn && !Closed` | `rcvd` | `tie_rcvd` |
| B4 | assembler data at `k` is `e.rcvd[e.rcv_nxt + k]`, in the RX buffer's free part | `peer_syn && !Closed` | `rcvd`, `rcv_nxt` | `tie_rcvd` |
| B5 | `e.peer_fin matches Some(f) ==> f == e.rcv_nxt` | `peer_syn && !Closed` | `peer_fin`, `rcv_nxt` | `tie_peer_fin` |
| N1 | `rx_len == 0 && assembler.spec_extent() == 0` | `!peer_syn` | `peer_syn` | `tie_peer_syn` |
| S1 | `local_seq_no.0 == wrapm(iss + e.una)` | Active | `una` | `tie_una` |
| S2 | `e.una + d <= e.max_sent \|\| (e.una == 0 && d <= 1)` | Active | `max_sent`, `una` | `tie_max_sent` |
| S3 | `max_ok(remote_max_seq, iss, e.max_sent)`, i.e. `remote_max_seq.0 == wrapm(iss + e.max_sent)` | Active | `max_sent` | `tie_max_sent` |
| S4 | `tx_buffer.spec_content() =~= unacked(e)` (`out` from `una_data(e)` on) | Active | `out`, `una` | `tie_out` |
| S5 | `e.una >= 1 && remote_win_len > 0 ==> e.una + remote_win_len <= e.snd_edge` | Active | `snd_edge`, `una` | `tie_snd_edge` |
| S6 | `d <= tx_len ==> e.una + d <= max(e.snd_edge, e.una)` | Active | `snd_edge`, `una` | `tie_snd_edge` |
| S7 | `e.una == 0 ==> e.out.len() == 0` | Active | `out`, `una` | `tie_out` |
| C1 | `e.peer_syn == (state != SynSent)` | Active | `peer_syn` | `tie_peer_syn` |
| C2 | `e.fin_queued == (fin_state(state) \|\| (state == SynReceived && close_pending))` | Active | `fin_queued` | `tie_fin_queued` |
| C3 | `close_pending ==> state == SynReceived` | Active | none | code-only |
| C4 | `e.passive == (state == CloseWait \|\| state == LastAck)` | Active | `passive` | `tie_passive` |
| C5 | `state == TimeWait ==> e.both_done_at.is_some()` | Active | `both_done_at` | `tie_both_done_at` |
| C6 | `state in {CloseWait, LastAck, Closing, TimeWait} ==> e.peer_fin is Some` | Active | `peer_fin` | `tie_peer_fin` |
| C7a | `e.una == 0 && e.rcv_nxt == 0` | Active, `state in {SynSent, SynReceived}` | `una`, `rcv_nxt` | `tie_una`, `tie_rcv_nxt` |
| C7b | `assembler.spec_extent() == 0` | Active, `state in {SynSent, SynReceived}` | none | code-only |
| C8 | `e.una == 0 ==> state in {SynSent, SynReceived}` | Active | `una` | `tie_una` |
| C9 | `(e.una > fin_slot(e)) == (state == FinWait2 \|\| state == TimeWait)`, `fin_slot(e) = e.out.len() + 1` | Active | `una`, `out` | `tie_una` (noted in `tie_out`) |

"Active" is `e.open == Active`, which R1 and R2 make `state` not `Closed` or `Listen`.

### 12.2 The field table (the target)

Only `open` reads the code. The other fifteen read the replay: the code's sequence numbers are modulo 2^32, its
buffers hold a window, and several fields are fixed by the code only in some states. `view` does not put state
conditions in to make more fields read the code. `fin_queued` and `passive` are fixed by the code whenever the
endpoint is Active or Listen, so they could read the code piecewise. The format as briefed has no rule for a
piecewise field, so they read the replay here, and the question goes to the format.

| Field | Reads | `tie_` clause (conjuncts, from §12.1) | Holds when | Kind |
|---|---|---|---|---|
| `open` | code: `Closed`, `Listen`, else `Active` by `state` | (none: the equation) | always | equal |
| `incarnation` | replay | `true`: the code keeps no count of `Listen`/`Connect` | always | none |
| `peer_syn` | replay | R3a (false), N1, C1 | Listen; `!peer_syn`; Active | equal (C1); implication to the code (N1) |
| `out` | replay | R3a (empty), S4, S7 | Listen; Active | equal on the window from `una_data`: the acknowledged prefix is history |
| `fin_queued` | replay | R3a (false), C2 | Listen; Active | equal |
| `una` | replay | R3a (0), S1, C7a, C8, C9 | Listen; Active | equal modulo 2^32 through `iss` (S1); relative to `state` and `out` |
| `max_sent` | replay | R3a (0), S2, S3 | Listen; Active | equal modulo 2^32 through `iss` (S3); inequality relative to `una` (S2) |
| `snd_edge` | replay | R3a (0), S5, S6 | Listen; Active | inequality (lower bounds only) |
| `rcvd` | replay | R3a (empty), A1/B3, B4 | Listen; `peer_syn` (B4: and not Closed) | equal on the window `[consumed, consumed + rx_len)` and the assembler's data; the rest is history |
| `rcv_nxt` | replay | R3a (0), A2, B2, C7a | Listen; `peer_syn` (Closed: `<=`); Active in SYN states | relative to `consumed` (equal, or `>=` in Closed) |
| `consumed` | replay | R3a (0), B1 | Listen; `peer_syn && !Closed` | equal modulo 2^32 through `irs` |
| `peer_fin` | replay | R3a (None), R4, B5, C6 | Listen; not Closed; `peer_syn && !Closed`; Active in four states | existence equal to `rx_fin_received`; value relative to `rcv_nxt` |
| `app_in` | replay | R3a (empty) | Listen | equal (Listen only) |
| `passive` | replay | R3a (false), C4 | Listen; Active | equal |
| `both_done_at` | replay | R3a (None), C5 | Listen; TIME-WAIT | existence (TIME-WAIT) |
| `reset` | replay | R3a (false) | Listen | equal (Listen only) |

### 12.3 Corrections to the starting table

The brief's starting table (measured at `208409e2`) differs from the code in four places:
- **R3a constrains every field but `incarnation` in LISTEN.** `app_in` and `reset` are constrained there
  (empty, false), so their clause is not `true`. Only `incarnation` is unconstrained everywhere.
- **`peer_syn` is constrained in CLOSED too**, by N1: when the code holds received bytes or assembler data, the
  peer's SYN was taken. The relation is weak (an implication), but not absent.
- **`peer_fin`'s value** is tied to `rcv_nxt` only when `peer_syn && !Closed` (B5), not whenever the socket is not
  CLOSED. Its existence (R4) is tied whenever it is not CLOSED.
- **`max_sent` is an equation modulo 2^32** (`max_ok` is `remote_max_seq == wrapm(iss + max_sent)`), plus the
  inequality S2 relative to `una`.

### 12.4 Decisions

- **`iss` and `irs` stay, as ghost auxiliary constants** (the kind of raft-rs's and OpenRaft's `universe`;
  `ghost_fields_lint.py` already has them as K). They cannot be read from the log: the spec's segments carry
  offsets (`out_seg`, `in_seg`), never the wire's sequence numbers. `irs` comes from a received SYN, and the only
  I/O record is of emitted packets (`Context::wire`). `iss` is assigned by `connect` before the SYN is emitted.
  Defining them from the state, as `wrapm(local_seq_no - una)`, would make S1 and B1 trivial and drop what they
  say: that the difference stays the same over the connection. They are constant per incarnation, set at the SYN
  (`connect`, the SYN-RECEIVED transition, the SYN-ACK's arrival), and constrained only through S1, S3 and B1
  (`tie_una`, `tie_max_sent`, `tie_consumed`) and the segment views `out_seg`/`in_seg`.
- **Names.** `coupled` becomes StateMatch, `view() == ep()`, as in the other cases. The old three-part
  conjunction becomes the node invariant `node_inv`, `hlog_inv(log) && ep_ok(ep()) && coupled() &&
  replay_fields_inv(ep()) && code_inv()`. `hlog_inv` is the log's own well-formedness, `ep_ok` the replayed
  endpoint's own property; neither is StateMatch. The uses of `coupled()` in contracts and proofs
  (`socket/tcp.rs`, `exec_bridge.rs`) become `node_inv()`; the run theorem's statement changes in that name
  only. (`node_inv`, not `inv` as first planned: `socket/tcp.rs` already has `RttEstimator::inv` and
  `Timer::inv`, and Qdrant's node invariant has the same name.)
- **The code-only clauses** (R3b, R5, C3, C7b) are not StateMatch: they mention no spec field. They move to a
  predicate `code_inv`, conjoined in `inv`, with the same conditions. `wf` and `rwin_ok` are out of scope and
  unchanged.
- **The step-contract checker** (`scripts/locality/step_contracts.py`) names smoltcp's IOMatch halves
  `['rel_send', 'app_recs']` and `['rel_recv', 'app_recs']`. A step passes a column when any name is reachable
  from its postcondition, and every step that restates `coupled` reaches `rel_send` and `rel_recv`. So smoltcp's
  two IOMatch columns were satisfied by StateMatch alone. With `rel_*` gone, the row names IOMatch's own
  predicates (`wire_ok`, `app_recs`), and any gap that shows is reported, not hidden.

### 12.5 Plan and size

1. `view()` and the new `coupled()`; the node invariant `inv` (with `rel` unchanged inside it); the 59 uses
   renamed. Verified and committed with `rel` still present.
2. `replay_fields_inv` and the sixteen `tie_` clauses, split from `rel_*` as in §12.1, each with its condition
   written in; `code_inv`; `rel_*` deleted. `rel()` is named at 7 sites, `rel_recv` at 4, `rel_active` at 2,
   `rel_send` at 10, `rel_conn` at 4; most of the proofs reach the clauses by unfolding `coupled` inside the
   module, so the risk is the solver's unfolding (rlimit), not the number of names.
3. This document: §0 and §2 rewritten to the new definitions, the field table from §12.2 as built.

Negative controls (at least three): `view`'s `open` mapped wrongly, `tie_una`'s `iss` replaced, `tie_out` made
`true`; each in a definition the verified module uses, and that module verified. There is no smoltcp negative
control script that names `rel_*` (`glog_negative_controls.sh` only lists `GLog::new` sites).

### 12.6 As built (phases 1 and 2)

**Phase 1** (`d2f47b3d`). `view()` and `coupled() := view() == ep()`. The old conjunction is renamed `node_inv`
and gains `coupled()` as a conjunct (which `rel`'s first two clauses imply). 72 call sites `.coupled()` become
`.node_inv()`; `lemma_coupled_intro`/`_elim` become `lemma_node_inv_intro`/`_elim`; `hide(Socket::coupled)`
becomes `hide(Socket::node_inv)`. Gate green on the pushed tree (10,387/0, logs
`~/gate-logs/smoltcp-statematch-p1-d2f47b3d`).

**Phase 2** (`5a38aa0f`, then aligned with §8.4). `rel`, `rel_recv`, `rel_active`, `rel_send` and `rel_conn` are
gone. `node_inv` is `hlog_inv && ep_ok(ep()) && coupled() && replay_fields_inv(ep()) && code_inv()`, with the
fifteen ties of §2.2.

- *The strength is the same.* Before `rel` was deleted, a temporary lemma
  `rel() <==> coupled() && replay_fields_inv(ep()) && code_inv()` was verified (1/0), then removed with `rel`.
- *Where the clauses went* is §12.1's last column, with one change: a condition "Active" is read off the code
  (`open_of(state) == Active`) instead of the replay (`e.open == Active`). Under `coupled` the two are equal.
  The reason is the ACK phase: its bundle `ap_post` (and the data phase's `dp_pre`) states the send side at an
  intermediate pair, the socket `s_ur` after `process_update_state` and the endpoint `e3` after the ACK's
  records. There the socket may already be CLOSED (LAST-ACK, its FIN acknowledged) while `e3` is still open.
  With the code's condition, the four send ties (`tie_una`, `tie_max_sent`, `tie_out`, `tie_snd_edge`) hold at
  that pair and replace `rel_send`; with the replay's, `tie_una`'s state clauses would not. One fact was added
  there: `next_state` is never LISTEN or SYN-SENT.
- *Proof changes.* `ap_post`, `dp_pre` and the ACK phase name the four send ties. The four lemmas that ensured
  `X.rel()` of a socket with its new log (`dp_post`, `lemma_data_match`, the main phase, `lemma_early`) ensure
  `coupled`, `replay_fields_inv` and `code_inv` of it. `process` hides `replay_fields_inv`, `code_inv` and the
  four send ties where it hid `rel` and `rel_send`. `lemma_max_sent_bound` and `lemma_view_agree` name the ties
  they read. Renamed, no other change: `lemma_ap_coupled` to `lemma_ap_log_ok`, `lemma_data_rel` to
  `lemma_data_match`. No `rlimit` was raised, no executable line changed, nothing is assumed.
- *Theorem statements.* Every statement that named `coupled()` (the eight steps' contracts, `theorem_port_run`,
  `theorem_port_compose`, `lemma_view_agree`, the run model's instance in `exec_bridge.rs`) now names
  `node_inv()`, which is the old `coupled` plus `coupled()`'s equation, itself implied by the old `rel`. Each
  statement is equivalent before and after; none changed otherwise.
- *The step contracts.* `scripts/locality/step_contracts.py` named smoltcp's IOMatch columns `rel_send` and
  `rel_recv`, StateMatch's send and receive clauses. Every step reached them through its invariant, so
  StateMatch alone met both IOMatch columns. The row now names the predicates the steps state about their
  I/O: `reply_sends`, `wire_ok`, `app_recs` (send) and `consumes_seg`, `no_recv`, `app_recs` (receive). All
  eight steps meet both columns with them; no new gap.
- *Times* (the tcp module, 238/0, default rlimit, with other Verus runs alongside): 535 s before phase 2,
  664 s and 557 s after.

**Negative controls** (each a mutant worktree of `5a38aa0f`, the tcp module verified at the default rlimit):

| Mutation | Definition | Result | Where it fails |
|---|---|---|---|
| `open_of` reads LISTEN as open | `view`'s one `[code]` field | 236/2 | `listen` (cannot establish `coupled`), `lemma_early` (the reset back to LISTEN) |
| `tie_una`'s `iss` replaced by `irs` | `tie_una`, the modulo-2^32 clause | 232/6 | `connect`, `lemma_send_post`, the three ACK-phase lemmas, `lemma_view_agree` (composition) |
| `tie_out` is `true` | `tie_out`, the window clause | 229/9 | `send_slice`, `lemma_emit_ok`, `lemma_send_post`, `lemma_max_sent_bound`, the three ACK-phase lemmas, `lemma_us_timer`, `lemma_early` |
| `tie_incarnation` is `incarnation == 0` | the one `true` tie | 235/3 | `listen`, `connect`, `lemma_early`: each starts an incarnation, so the code cannot keep the clause; `true` is the strongest tie it keeps |

**Gate** on the pushed tree after phases 2 and 3 (`ef0ebc52`): green, the six jobs, 10,387/0, about 29 minutes;
logs `~/gate-logs/smoltcp-statematch-ef0ebc52`. The one trigger note is `src/ports/qdrant/reshard.rs:511`, on
main before this branch (the gate of `208409e2` has it too); smoltcp has none.

**Aligned with §8.4** (`theory/contract-framework.md` on branch `statematch-format`, 3a598d5c, which appeared
while phase 2 ran). `view` is written field by field with `// [code]` / `// [replay]`; each tie's doc comment
gives per clause when it holds and the relation; `tie_incarnation` has a `reason:`; a clause that reads a
second replayed field says "Also `f`" and `f`'s tie names it. The StateMatch function keeps the name `coupled`,
as in raft-rs and OpenRaft.

### 12.7 Where this case and the format differ

Recorded for the format (§8.4), not settled here:

1. **Equality modulo 2^32 through a ghost constant** (`una`, `max_sent`, `consumed`) is not in §8.4's list of
   relations (`eq`, `subset`, `le`/`ge`, `bound`, `window-eq`). The ties say `eq modulo 2^32 through iss`
   (`irs`). quinn, TiKV and delta-rs have no such numbers; any TCP-like case will.
2. **`iss` and `irs`** are constant per incarnation, set at the SYN, not at construction, so they are not §8.3's
   K as §8.4 defines it ("fixed at construction"). They are not MIRROR either (no spec field copies them) and
   cannot be read from the log (§2.4). `view` does not read them; the ties do. The format needs a place for a
   ghost constant per incarnation.
3. **A field the code fixes in some states** (`fin_queued` and `passive` while open; `peer_syn` while open) has
   no source in §8.4: `[mixed]` is for a sequence's position ranges. Here they read the replay, and their ties
   hold the open-state equation.
4. **Clauses on the code alone** (`code_inv`: R3b, R5, C3, C7b) have no slot in §8.4. Rule 4 places clauses on
   the replay alone. Here they sit beside StateMatch in `node_inv`.
5. **Conditions read off the code.** Rule 3 moves clauses "unchanged". Here the "open" condition moved from the
   replay to the code, for the reason in §12.6 (a proof state the log does not describe, rule 5's situation).
   The format could say which side a condition may read.
6. **Rule 5 beyond StateMatch.** Predicates outside StateMatch still read `self.ep()`: the record builders
   (`write_rec`, `emit_rec`, ...), the segment views (`out_seg`, `in_seg`), `ng_tw`, the phase bundles. They
   were not changed; the phase bundles already take the endpoint where it differs (`e3`).
7. **The step-contract checker** finds a step's IOMatch names anywhere in the closure of its postcondition. In
   raft-rs (`sent_ok`, `recvd_ok`), kad (`recv_ok`), TiKV (`io_out`), OpenRaft (`recorded`) and Qdrant (`reads`)
   those names are conjuncts of the invariant, so restating the invariant meets the column. That is the
   design there (IOMatch is part of the invariant), but the column then checks the invariant, not the step.
   smoltcp's columns named StateMatch clauses, which is what was wrong; it now names its I/O predicates.

## 13. The I/O boundary on the library's records (A24, 2026-11-21)

The statements about segments (IOMatch at the steps, the run model's network premise) are over the log. What
connects the log to the packets that really leave and enter is the I/O wrapper (`theory/contract-framework.md`
§8.5): the function a packet crosses in, whose contract says the I/O record gains exactly what crossed. smoltcp is
the first case after step 0 (`protocol/ghost_log_io.rs`: `IoRec`, `sent_gains` / `recvd_gains` / `sent_same` /
`recvd_same`, `scripts/io_boundary_lint.py`, the checker's `strict_io`). Started from origin/main `67ee577d`, where
step 0 is merged.

### 13.1 Before (read from the code at `67ee577d`)

- **Out, two ways.** `dispatch(cx, emit)` hands one packet to the host's closure `emit`, through the private
  `emit_recorded` (its one call site). `process(cx, ip_repr, repr)` returns a reply for the interface to send,
  built by `rst_reply`, `ack_reply` or `challenge_ack_reply` at one of its four returns (three early, one main).
  `rst_reply` is `pub(crate)` but has no caller outside `process` in the port. (Upstream's interface also calls it
  for a segment no socket accepts; that reset belongs to no socket and is outside the endpoint model.)
- **In, one way.** The arguments of `process`. `accepts(&self, ..)` reads a segment to decide whether it is this
  socket's, and changes nothing.
- **The send record** is `Context::wire: Tracked<GHist<WireSeg>>`, a `pub` field, covering the closure's path only.
  Nothing in the port writes it. `emit_recorded`'s equation on it is forwarded from a premise on the closure: "on
  `Ok` the closure pushes `wire_of(p)` onto `wire`, on `Err` it leaves it". `dispatch` ties `wire`'s growth to the
  log's new `Send` (`wire_ok`). `process` states on the log only: the segment consumed is its argument
  (`consumes_seg`), the log's new sends are its reply (`reply_sends`); `cx.wire` is not mentioned.
- **No receive record.**
- **The application calls** state `app_recs` (records that neither receive nor send); `connect` and `abort` also
  say `wire` is unchanged. The closure forms `send` and `recv` ensure `wf()` only, and do not keep `node_inv`.
- **The run model** (`exec_bridge.rs`, `tcp_run`) reads both `sent` and `recvd` off the log (`gx::picks`).

### 13.2 Decisions

**Where the records live: on the socket.** `SocketGhost` gains `sent` and `recvd`, both `IoRec<TcpIo>`;
`Context::wire` goes.
- In smoltcp one `Context` belongs to an interface and is shared by its sockets, while the run model asks what
  *this endpoint* sent and received, and its runs are sequences of `Socket` states (`tcp_run(i, st, ..)`). A
  record in `Context` would mix the sockets' packets and would not be in the states the run model reads.
- The closure `emit` is handed `&mut Context` and nothing else; while `dispatch` runs, the socket is mutably
  borrowed by it, so the closure cannot reach the socket's ghost state. With the record on the socket, "the
  closure does not touch the record" is a fact of the types, not a premise. The premise "the closure records
  on `wire`" goes, and with it `wire`, which nothing else uses. (`Context::wire` is ghost: the struct the host
  builds, `Context::new`, and its exec fields are unchanged.)
- There is no use left for an interface-level record: no statement is about the interface's packets as a whole.

**The element type: `TcpIo { wire: WireSeg, seg: Segment }`, the same in both directions.** `wire` is the packet
as it crossed (`wire_of(ip_repr, repr)`, which the closure's premise already used); `seg` is the segment the socket
read it as when it crossed (`out_seg_w` going out, `in_seg` coming in). Both are needed:
- `wire` is what makes the record the real I/O: two packets that differ in ports, addresses or options read as
  the same segment.
- `seg` cannot be computed later from `wire`: the reading depends on the state at that moment (SND.UNA,
  RCV.NXT, the ISNs, the window scale), and the ISNs change with each incarnation. The run model's packets are
  `(sender, Segment)` (the two sockets read a `TcpRepr` through different bases; agreement is
  `lemma_view_agree`'s premise), so to read the run from the records it needs `seg` as recorded.

**Who extends the records.**
- *`dispatch`'s packet: `emit_recorded`, after the closure returns `Ok`.* The log's `Send` is appended before
  `emit` and taken back on `Err` (A18-2b, unchanged); the record crosses only on `Ok`, so a failed send has
  nothing to take back. `IoRec` having no rollback is no difficulty here: the outcome is known when the record
  crosses. On `Err` the interface did not take the packet (no device token, neighbour unresolved, §11's NG-host
  row), so nothing crossed.
- *`process`'s reply: `process`, at each of its four returns,* when it hands the reply to the interface, as
  raft-rs's `ready` hands out its `Ready`. If the interface then fails to send it, the reply is a lost packet,
  which the spec allows; the log keeps its `Emit` either way.
- *`process`'s segment: `process`, at entry,* as raft-rs's `step` does.
- *The window.* While `emit` runs, the packet may be on the wire and not yet in the record. The log holds its
  `Send` throughout (A18-2b), so the log-level C2 holds at every point as before; the run model reads the records
  at call boundaries, and its network premise (P2) asks that the sending call returned before the consuming
  call began, so the window is outside the runs it covers.

**The wrapper's form.** `emit_recorded` is `&self` today, and it cannot become `&mut self`: the packet's
payload borrows the transmit buffer across the call (`repr` is used after it, `repr.segment_len()`), so the call
cannot borrow the whole socket mutably. It becomes an associated function that takes the record as a tracked
argument, `Tracked(sent): Tracked<&mut IoRec<TcpIo>>`, passed as `self.gh.sent.borrow_mut()` (a borrow of a
field disjoint from the buffer), with the socket's ghost view as a `Ghost` argument for its premise. Its exec
body (`emit(cx, meta, pkt)`) and exec arguments are unchanged; only the unused receiver goes. This is port
scaffolding (`emit_recorded` was added by the port, `[port, SR]`), so it is recorded in `port-audit.md`. If that
is not acceptable, the alternative changes no exec text: the crossing moves to `dispatch_send`, after the call,
and `dispatch_send` is the listed wrapper.

**The wrappers and their contracts.**
- `emit_recorded`: requires the log ends with this packet's record and the record's `Send` is the packet as the
  socket reads it (kept from today); ensures `x is Ok ==> sent_gains(sent0, sent1, seq![io])`,
  `x is Err ==> sent_same(sent0, sent1)`, with `io == TcpIo { wire: wire_of(pkt), seg: out_seg_w(wire_of(pkt)) }`.
- `process`: `recvd_gains(recvd0, recvd1, seq![TcpIo { wire: wire_of(ip_repr, repr), seg: in_seg(repr) }])` and
  `sent_gains(sent0, sent1, reply_io(r))`, where `reply_io(None)` is empty and `reply_io(Some(p))` is the reply's
  `TcpIo`; the log-level clauses (`consumes_seg`, `reply_sends`) stay.

**`accepts` is not a crossing.** The interface asks every socket whether a segment is its own; only the one that
accepts is handed it, in `process`. A record at `accepts` would hold segments the socket never took, and the run
model would count them as received.

**The I/O invariant `io_inv`: beside `node_inv`, not inside it.** Every step requires and ensures `node_inv() &&
io_inv()`, and the run model's calls carry both. `io_inv` ties the records to the log:
- *sent:* the record's segments are the log's `Send`s, in order (`segs(sent) == sends_between(log, 0, len)`): every
  packet handed out was recorded first, and every recorded send left (or was handed to the interface).
- *recvd:* every segment the log consumed (a `Close` whose label has `recv: Some(s)`) was handed in, and every
  segment handed in was consumed. Equality in order is not possible: one segment is consumed by up to five
  records (`SynIn`, `AckIn`, `WndIn`, `DataIn`, `FinIn`).

The two directions the run model needs (`bound_ok`: every sent packet is a `Send` of the log; every consumed
segment is a received packet) are the ones raft-rs keeps in `wf` (`sent_ok`, `recvd_ok`). Why beside `node_inv`:
- `node_inv` is the premise of `theorem_port_run`, `theorem_port_compose` and `lemma_view_agree`. Inside it,
  `io_inv` would change what those statements mean; beside it, they are untouched.
- Inside a call the records and the log are out of step: `process` takes the segment in before the log consumes
  it, and the log records the reply before it leaves. `process`'s internal lemmas take `node_inv` at those
  states. Beside `node_inv`, they need not carry the records; `io_inv` is proved once per step, at its end, from
  the step's own facts (the log grew by these records, the records by these packets).
- It is separate, as the brief asks: not in `replay_fields_inv` or `code_inv`. It is a lifetime clause of
  IOMatch, not StateMatch.

**Every step, both directions.**

| Step | sent | recvd |
|---|---|---|
| `process` | `sent_gains(.., reply_io(r))` | `recvd_gains(.., seq![the segment])` |
| `dispatch` | `sent_gains(.., ios)`: what `emit` took, one packet at most, read as the log's new `Send`s | `recvd_same` |
| `listen`, `connect`, `close`, `abort`, `send_slice`, `recv_slice` | `sent_same` | `recvd_same` |

The setters (`set_nagle_enabled` and the others) are not steps (they do not require `node_inv`), but the run
model counts any verified call: they keep the records with the rest of the ghost state, and say so
(`sent_same`, `recvd_same`). The closure forms `send` and `recv` are not steps and not calls of the run model:
they hand the application's closure the transmit or receive buffer, so the text written or read is not
recorded and `node_inv` is not kept. They do no network I/O; they state `sent_same` and `recvd_same` where
their contracts can say it cheaply.

**The run model.** `tcp_run`'s `sent` and `recvd` are read off the records (`(i, io.seg)` and
`(other(i), io.seg)`). `tcp_call` and `tcp_fresh` gain `io_inv` and the records' growth (fresh: empty).
`theorem_exec_smoltcp`'s text is unchanged; its premise `net_ok` is now over the records, which is the point of
the change: what one socket was handed was handed out by the other. `theorem_port_run` and `theorem_port_compose`
are unchanged.

**The checker and the lints.** `step_contracts.py`: smoltcp's row takes the library's four names, `strict_io`,
`emit = [process, dispatch]`, `take = [process]`, `io_sig` on `TcpRepr`. `io_boundary_lint.py`: wrappers
`emit_recorded`, `process`; constructor `new`; fields `SocketGhost.sent`, `SocketGhost.recvd`; smoltcp leaves
`PENDING`. `ghost_fields_lint.py`: `Context.wire` gives way to the two records (IO). `glog_negative_controls.sh`:
`socket/mod.rs`'s `GHist::new` leaves the allowed list.

**Negative controls** (a re-runnable script, with last round's four StateMatch controls): the cross in
`emit_recorded` removed; `process`'s `sent_gains` replaced by `sent_same`; its `recvd_gains` by `recvd_same`
(these three must fail verification, in the module that uses them); a `.cross(` outside the wrappers (the lint
must report it).

### 13.3 Plan

1. Send: the records' type and fields, `Context::wire` out, `emit_recorded` the wrapper, `process`'s reply,
   `dispatch`'s statement.
2. Receive: `process`'s segment.
3. Every step both directions; `io_inv` at every step; the setters; `send` / `recv`.
4. The run model on the records; the checker and the lints.
5. Docs (this section as built, §8.5's row and an "as built" paragraph) and the negative-control script.

The tcp module takes about nine minutes; `process` and `dispatch_send` are the heavy proofs (`dispatch_send` runs
at rlimit 500 in its own solver), so `io_inv` is opaque and reached through lemmas, and the records' clauses are
kept out of the intermediate lemmas.

### 13.4 As built (phases 1 to 4)

**The records.** `SocketGhost::sent` and `SocketGhost::recvd`, both `IoRec<TcpIo>`, empty at `Socket::new`, read as
`sent_io()` and `recvd_io()`. `Context::wire` is gone, and with it the premise on the host's closure.

**The host's closure, before and after.** Before, `dispatch` (and `dispatch_send`, `emit_recorded`) required:

```
forall|c, m, p, x| emit.ensures((c, m, p), x) ==>
    (x is Ok ==> final(c).wire@@ == c.wire@@.push(wire_of(p.0, p.1))) && (x is Err ==> final(c).wire@@ == c.wire@@)
```

After, that clause is gone. What stays is what it required before A24 as well: `emit` accepts any packet in a
context in range, and leaves the context in range. The closure is handed `&mut Context` only, so it cannot reach the
socket's records; "it does not touch the record" is a fact of the types, not a premise.

**The wrappers.**
- `emit_recorded` (the send wrapper of `dispatch`), an associated function since A24 (`port-audit.md` §5.22):

  ```
  requires s.gh.log@@ == lb + rec_entries(r), r.sent == Some(s.out_seg_w(wire_of(pkt.0, pkt.1))), ctx_ok(old(cx)),
           <emit takes any packet in range, and keeps the context in range>
  ensures  ctx_ok(final(cx)),
           x is Ok ==> sent_gains(old(sent)@, final(sent)@,
                                  seq![TcpIo { wire: wire_of(pkt.0, pkt.1), seg: s.out_seg_w(wire_of(pkt.0, pkt.1)) }]),
           x is Err ==> sent_same(old(sent)@, final(sent)@) && *final(sent) == *old(sent),
  ```

  The record crosses after `emit` returns `Ok`; on `Err` the caller takes the log's record back (A18-2b) and there is
  nothing to take back in `sent`.
- `process` (the send wrapper of its reply and the receive wrapper of its segment) ensures
  `process_io(*old(self), *ip_repr, *repr, r)`, which is

  ```
  sent_gains(o.sent_io(), self.sent_io(), self.reply_io(r))                 // the reply returned, as it crossed
  && recvd_gains(o.recvd_io(), self.recvd_io(), o.seg_io(ip_repr, repr))    // the segment handed in, as it crossed
  ```

  Both records cross at each of its four returns, where the reply is handed to the interface.

**Changed from §13.2.**
- *The segment crosses at `process`'s returns, not at its entry.* Crossed at entry, the socket `process`'s helpers
  see is no longer the socket on entry, and `process` (rlimit 60) went over its limit. `io_inv` is a boundary
  invariant, so where inside the call the record crosses changes nothing at the boundaries; inside the call the
  receive record lags the log until the return.
- *`io_inv` is proved along runs, not restated by every step.* Each step states its own I/O equations (the table
  below); `Socket::io_step(a, b)` collects them by kind of call, and `lemma_io_inv_step` shows each kind keeps
  `io_inv`. The run model proves `io_inv` at every boundary (`lemma_tcp_io`, from `lemma_io_inv_fresh`). Restating
  it in every contract would add a proof obligation to `process` and `dispatch_send` (both near their limits) and
  say nothing the per-call equations do not.
- *`io_inv`'s form.* `sent_logged`: `io_segs(sent) == sends_between(log, 0, len)`; `recvd_logged`: every
  `consumed_at(log, q)` is a segment of the record, and every segment of the record is consumed somewhere.

**Every step, both directions** (the checker's strict mode, `step_contracts.py`):

| Step | sent | recvd |
|---|---|---|
| `process` | `sent_gains(.., reply_io(r))` (in `process_io`) | `recvd_gains(.., seg_io(ip_repr, repr))` (in `process_io`) |
| `dispatch` | `emitted`: `sent_same` and no `Send`, or `sent_gains(.., seq![io])` with `io.seg` the records' one `Send` | `recvd_same` |
| `listen`, `connect`, `close`, `abort`, `send_slice`, `recv_slice` | `sent_same` | `recvd_same` |
| the ten setters (not steps) | `sent_same` | `recvd_same` |
| `send`, `recv` (closure forms, not steps) | `sent_same` | `recvd_same` |

**The run model.** `tcp_run`'s `sent` and `recvd` are the records (`out_pkts(i, sent_io())`,
`in_pkts(i, recvd_io())`: the segment of each packet, with its sender). `tcp_call(a, b)` is `b.node_inv() &&
Socket::io_step(a, b)`; `tcp_fresh` adds empty records. `bound_ok` comes from `io_inv` (`lemma_io_inv_bound`),
`call_ok`'s record growth from `lemma_io_step_grows`. The text of `theorem_exec_smoltcp` is unchanged; its premise
`net_ok` is now over the records (what one socket was handed, the other handed out), which is what A24 asked.
`theorem_port_run`, `theorem_port_compose` and `lemma_view_agree` are unchanged in text and meaning (`node_inv` is
unchanged).

**The solver.** `process` and `dispatch_decide` (both rlimit 60) sit near their limits with the records' clauses, and
each went over in a whole-crate run while it passed in the module's (the gates of `188d7c2c` and `b4717fbe`). Both
now run in their own solver (`spinoff_prover`); no rlimit was raised. Spun off, four hides in `process` that no term
of its body or its callees' contracts reaches (`early_recs`, `ack_recs`, `data_recs`, `main_recs`) made Verus emit
undeclared fuel constants (an internal error); they are removed. `process`'s I/O statement is one hidden predicate
(`process_io`) given at each return by `lemma_process_cross`, and the five `process_*` helpers state `io_kept` (both
records unchanged), so that the frames do not have to come out of the hidden `drop_frame`, `reset_frame` and
`us_post`.

### 13.5 Controls, gates, cost, what stays trusted

**Negative controls** (`scripts/smoltcp_negative_controls.sh <verus> [word]`, re-runnable; each control edits one
definition, verifies the one function named, and restores the file; the last runs the lint). On `1dd4763c`:

| # | Control | Expected | Result |
|---|---|---|---|
| 1 | `open_of` reads LISTEN as open (StateMatch) | `Socket::listen` fails | rejected |
| 2 | `tie_una` through `irs` (StateMatch) | `connect` fails | rejected |
| 3 | `tie_out` is `true` (StateMatch) | `lemma_max_sent_bound` fails | rejected |
| 4 | `tie_incarnation` is `incarnation == 0` (StateMatch) | `Socket::listen` fails | rejected |
| 5 | `emit_recorded` does not cross | `emit_recorded` fails | rejected |
| 6 | `process_io` with `sent_same` for `sent_gains` | `lemma_process_cross` fails | rejected |
| 7 | `process_io` with `recvd_same` for `recvd_gains` | `lemma_process_cross` fails | rejected |
| 8 | a crossing in `listen` (outside the wrappers) | `io_boundary_lint.py` reports it | rejected (it verifies: only the lint stands in the way) |

The first run named `listen` for controls 1 and 4; `--verify-function` matches by substring, so it also matched
`listen_endpoint` and Verus stopped with "more than one match" (the script printed that as accepted). The script now
names `Socket::listen` and reports an ambiguous name as no verdict.

**Gates.** Phase 1 (`188d7c2c`): red, `process` over its rlimit in the whole-crate run. Phase 2 (`71bd6e47`): green,
10,403/0. Phase 3 (`b4717fbe`): red, `dispatch_decide` over its rlimit in the whole-crate run. Phase 4 (`1dd4763c`):
green, 10,414/0, about 32 minutes; logs `~/gate-logs/smoltcp-io-p<n>-<commit>[-FAILED]`. The one trigger note in
every gate is `src/ports/qdrant/reshard.rs:511`, on main before this branch; smoltcp has none.

**Cost.** The socket module: 238 items before A24, 246 after (`lemma_process_cross`, the three `*_logged` lemmas and
the four `io_inv` lemmas). Its module-level time went from about 535-580 s to 720 s (with another Verus run beside
it). The TCP log module gained `lemma_sends_between_from`, `lemma_consumed_rec` and `lemma_consumed_entries` (27
items). Exec: one port-scaffolding change (`emit_recorded`'s receiver, `port-audit.md` §5.22).

**What stays trusted, and the host contracts.**
- The host's `emit`: accepts any packet in a context in range, keeps the context in range (unchanged since N2). It
  no longer has to record anything.
- The interface hands `process` only segments this socket accepts (`spec_accepts`, unchanged), and sends the reply
  `process` returns unchanged (NG-host). If it drops the reply, the record still says it crossed: a lost packet,
  which the spec allows.
- The interface's own reset for a segment no socket accepts is not a socket's I/O; it is outside the endpoint model.
- P1 to P3 of the run model (calls do not overlap; a segment consumed was handed out by the other socket's call that
  returned first; one incarnation), unchanged. P2 is now over the records.
- The window while `emit` runs (the packet may be on the wire, not yet in `sent`) is outside the runs P2 admits; the
  log holds its `Send` throughout (A18-2b).
- The closure forms `send` and `recv` are outside the certificate, as before: they keep no `node_inv`.

## 14. IOMatch at the step, against the log, in the library's words (§8.6 of the contract framework, 2026-11-23)

Until now the two steps that do I/O stated half 2 (the record's gain against what the call wrote into the log) in
the case's own words: `emitted` at `dispatch`, `process_io` with `consumes_seg` and `rec_sends(rs) ==
reply_sends(r)` at `process`. They now state the library's forms (`protocol/ghost_log_io.rs`).

**As built.**
- *Readings.* `io_seg()`: a packet of an I/O record is read against the log as its segment. `rx_reads()`: a `Close`
  whose label consumed a segment is a receipt, and it reads a packet handed in whose segment that is.
- *`dispatch`, send.* `emitted(s0, s1, sends)` is `emitted_gain(s0, s1)` (half 1: the record is as it was, or gained
  one packet, read as this socket reads its wire record) and `sent_equal(s0, s1, io_seg(), sends)` (half 2: the
  gain, read as segments, is the call's new `Send`s, in order). The old body is `emitted_parts`;
  `lemma_emitted_parts` (broadcast) proves the two the same, and the four functions that opened the old definition
  (`dispatch`, `dispatch_send`, `lemma_io_inv_step`, `lemma_io_step_grows`) use it. Their proofs are unchanged.
- *`process`, send and receive.* The postcondition gained `sent_equal(.., io_seg(), rec_sends(rs))` beside
  `rec_sends(rs) == reply_sends(r)` (the reply is the call's one new `Send`, or there is none) and
  `recvd_among(.., old log's length, the log, rx_reads())`: every receipt the log gained reads the segment handed
  in. One lemma (`lemma_process_log`) derives both from what each return already establishes; it is called at the
  four returns, after the crossing.
- *The check.* `scripts/locality/step_contracts.py`: smoltcp is `log_io`; `dispatch` reads `=log`, `process` `=log`
  (send) and `in log` (receive).

**What the library's forms say and do not say here** (the report §8.6 asks for).
- `sent_equal` fits as it is. Its `new` is the case's `rec_sends(rs)` under `grows_by(l0, l1, rs)`: the form takes
  the new sends as a sequence, so the case names them through its records, not through the two logs. A reader has
  to see `grows_by` next to it; nothing awkward beyond that.
- The receive half is not an equation in order (one segment is consumed by up to five records), so it is
  `recvd_among`. The converse, *the segment handed in was consumed by at least one record*, is not in `recvd_among`
  and is kept in the case's own words beside it (`consumes_seg`'s second clause, in the same postcondition). No
  third form was needed in the library for this case; if another case wants the converse at the step, that is the
  place for one.

**Controls** (`scripts/smoltcp/negative_controls.py`, each rejected): the definition without half 2 (`sm8-def`: the
step check reports `dispatch`), one step without the statement (`sm8-step`: it reports `process`), the gain counted
twice against the new sends (`sm8-sends`), the receive half from the start of the log instead of this call
(`sm8-recv`).

No executable line changed.

**Gate.** Green on `55e30e01` (from `origin/iomatch-step` `84ca86d4`), six jobs: 10,596 verified, 0 errors, 0 trigger
notes; step contracts no new gap. Logs: `~/gate-logs/smoltcp-iostep-55e30e01`.

## 15. N11: the channels other than the wire (2026-11-29, the user; raft-rs A26's kinds, `theory/contract-framework.md` §8.8)

A socket has no storage. What crosses its boundary besides segments is the application: bytes read and written,
the calls that open and close a connection, and the queries. The survey of 2026-11-28 found the reads and writes
already steps of the log with their bytes stated (`recv_slice`, `send_slice`), and three things open. No executable
line changed; the statements are postconditions.

**Queries, as projections of the replay.** `Socket::ep()` is the replay of the ghost log, so a postcondition over
`ep()` is a statement about the log. Each holds under `node_inv` (stated as a premise of the clause, so the queries'
preconditions are as they were):

| Query | Its result, in the replay's terms |
|---|---|
| `peek`, `peek_slice` | the bytes shown are `range(rcvd, consumed, n)`: the received bytes from the application's read position |
| `recv_queue` | none before the peer's SYN; after it `consumed + r <= rcv_nxt`, with equality while the socket is not CLOSED (a reset discards the buffer) |
| `send_queue` | while the connection is open, the length of `unacked`: the bytes written and not acknowledged |
| `can_recv` | true only if the peer's SYN is in and `consumed < rcv_nxt` |
| `state` | `open_of(r) == ep().open`. The specification's endpoint keeps `open` only, so the state's eleven values are tied to the log by whether the connection is open, not one by one |

`is_open` and `may_send` state their result against the code's state as before; `may_recv`, `can_send`, the
capacities, endpoints and timeouts are left without a statement (they read `state()`, a buffer's capacity, or
configuration).

**The opening and closing calls name their step.** Each already kept `node_inv` and stated `app_recs`. Now `abort`
states that the log gains its `Abort` record; `close` that it gains a `Close`, or an `Abort` (LISTEN, SYN-SENT), or
nothing; `listen` that it gains the records of a `Listen` (`open_recs`) or nothing, and nothing on an error;
`connect` the records of a `Connect` on success and nothing on an error.

**Excluded, with the reason.**
- `send(f)` and `recv(f)`: the application's closure is lent the buffer's slice; the call is not a step and keeps
  `wf` only (NG-app, `port-audit.md`). A host that uses them goes past the log; `send_slice` and `recv_slice` are the
  recorded entries.
- The wakers: a notification with no data (N2 R1).
- `Socket::new`, the setters, `Context`: configuration and environment (NG-app, NG-config, NG-clock, NG-host, NG-rand).
- Direct access: `Socket` has no `pub` field; the ghost state is reachable through the private `gh` only.

**Verified.** The 28 smoltcp and TCP modules: 554 verified, 0 errors (553 at `771d3177`; the one more is
`lemma_rx_window`). Controls, each a wrong claim put in place of a statement, the function re-verified alone, each
rejected at that postcondition: `recv_queue` off by one; `peek_slice` from one past the read position; `abort`
claiming a `Close`; `connect` claiming a `Listen`; `state` claiming the replay always open.

**Gate.** Green on `f8b311ee`, six jobs: 10,625 verified, 0 errors, 0 trigger notes; the audit surfaces match; step
contracts no new gap; harness 671 lines identical; tests 2,733/0; Mako and drift pass. Logs:
`~/gate-logs/smoltcp-channels-f8b311ee`.
