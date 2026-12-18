# smoltcp: the fixes, proved (branches `smoltcp-fixes`, `smoltcp-contracts`)

> Started 2026-10-31 at the user's request: report the findings that are still open upstream, each with a fix
> that removes the finding's premise and still passes verification. The branch starts from `main` `b8ebe113`.
> On this branch the port is no longer upstream's code: each fix changes the code on purpose, unlike the port's
> own changes (`port-audit.md`), which change no logic.

## 0. Status (2026-10-31)

**Second batch (§4, branch `smoltcp-contracts`).** Six more findings are fixed and proved: TCP-05, TCP-06,
TCP-07, TCP-08, TCP-09 and TCP-12. Their premises are gone: `ng_syn_window`, `ng_synack_window`, `ng_fin_edge`,
`ng_fin_text` and the last part of `ng_send`. Of the code premises only NG-tw (P4) is left, kept by decision as
a deliberate deviation from RFC 9293 (§4.4).

**First batch (§1 to §3).** Five findings are fixed and proved: TCP-02, TCP-10, TCP-11, TCP-13 and TCP-14. These
are the five that are still open on upstream `master` (`24bda3b4`), as the witnesses re-run there show
(`findings.md` §4).

For each fix:
- the port's code changed;
- the premise that had excluded the finding is gone;
- the socket module verifies with the default Verus of the gate (1018): 228 verified, 0 errors, no
  automatically chosen triggers. On `main` it is 221.

The same fixes, written against upstream `master`, are in [upstream-patches/](upstream-patches/), one file per
finding. With each patch applied on its own, upstream's `cargo test --lib` passes (681 tests), and the
finding's witness no longer shows the behaviour.

Not fixed here:
- TCP-05 and TCP-09: reported upstream by a third party (#1227, #1228), so not ours to fix first.
- TCP-06 and TCP-12: fixed upstream (`336a1dd`; `bd424c8` and `bfe5f95`).
- TCP-07 and TCP-08: no consequence found.
- P4: a documented constant.

Their premises stay: `ng_syn_window`, `ng_fin_edge`, `ng_fin_text`, `ng_send`'s #12 and NG-tw.

Reported upstream on 2026-10-31 (no PRs, the fix described in each issue): TCP-13 #1231, TCP-14 #1232,
TCP-10 #1233, TCP-11 #1234, TCP-02 #1235 (smoltcp-rs/smoltcp).

## 1. Record

| Finding | Premise removed | What the code does now | Upstream patch |
|---|---|---|---|
| TCP-14 | `ng_after_fin` (`process`, failure-log #14) | Once `rx_fin_received` is set, an in-window segment's text is ignored; the acceptability test and the rest of the segment's processing are unchanged | [tcp14.patch](upstream-patches/tcp14.patch) |
| TCP-02 | `opt_duration_ok` on `set_timeout`, `set_ack_delay` and `set_keep_alive` (NG-config, failure-log #2) | The three setters clamp the duration to 2^60 µs (`clamp_timer_duration`), so a clock reading plus a setting stays within `Instant` | [tcp02.patch](upstream-patches/tcp02.patch) |
| TCP-11 | `ng_send` #11 (`dispatch`, failure-log #11) | A fast retransmission is also capped by `flight_size()`: only text already sent is resent | [tcp11.patch](upstream-patches/tcp11.patch) |
| TCP-13 | `ng_ack` (`process`, failure-log #13) | A new field `remote_max_seq` (SND.MAX) is set at the ISS and moved by every segment sent that occupies sequence space. A retransmission timeout does not rewind it. An ACK past it is refused: with a reset in SYN-SENT and SYN-RECEIVED, with a challenge ACK afterwards | [tcp13.patch](upstream-patches/tcp13.patch) (also seven test fixtures that set `remote_last_seq`) |
| TCP-10 | `ng_fw1_syn` (`process`) and `ng_send` #10 (`dispatch`, failure-log #10) | `close()` in SYN-RECEIVED sets `close_pending` and stays there. The ACK of the SYN then moves to FIN-WAIT-1, or to CLOSING with the peer's FIN. An RST closes instead of re-listening. `reset()` clears the field | [tcp10.patch](upstream-patches/tcp10.patch) (also `test_syn_received_close`) |

## 2. How each fix was proved

### TCP-14

The overlap clause of `process_check_window`, "the text taken is the window's overlap", now holds only before
the peer's FIN. Every "text was taken" fact now carries `!rx_fin_received`. `lemma_text_phase` then gets from
the code what `ng_after_fin` used to assume: no text is taken after the FIN. The FIN-taking path
(`lemma_fin_phase`) needed nothing new, since it already required `!rx_fin_received`.

### TCP-02

`clamp_timer_duration` ensures `opt_duration_ok` of its result. The setters' `requires opt_duration_ok` is
gone, and `wf` keeps its clause unchanged.

### TCP-11

`built` records that a fast retransmission's text is no longer than what is in flight (`pl_b.len() <= d`).
In `lemma_emit_ok`, the fast-retransmit case then puts the text within `max_sent`, from the coupling
`una + d <= max_sent`. The disjunct over the peer's window, which needed #11, is gone. `lemma_send_post`
no longer requires #11.

### TCP-13

The coupling gains `max_ok(remote_max_seq, iss, max_sent)`: SND.MAX is the spec's `max_sent` past the ISS.
`max_ok` is opaque: only the proofs that need it reveal it, and the others carry it along unopened.
- `spec_ack_ok` records the new check, `wrap32(ack - remote_max_seq) <= 0`.
- `lemma_ack_le_max_sent` turns that check into `una + k <= max_sent`, the conclusion `ng_ack` used to
  assume. It does so through `lemma_wrapm_diff`: the wrapped difference of two wrapped offsets is their
  difference, when that difference is small.
- `lemma_max_sent_bound` supplies the range that this needs, `una <= max_sent <= una + 2^30 + 4`.
- `lemma_send_post` shows that `dispatch`'s update matches the spec's `Emit`. It uses `lemma_wrap32_plus_big`
  and `lemma_wrapm_shift`, and it relies on `dispatch` moving SND.MAX only for a segment of non-zero length,
  as `Emit` moves `max_sent`.
- The field-wise frames (`set_state`, `us_post`, `ur_post`, `same_rel_fields`) list the new field.
- `lemma_send_post` carries `#[verifier::rlimit(120)]`; it passes at 60.

### TCP-10

The coupling changes in three places:
- `fin_queued` holds in the FIN states, or in SYN-RECEIVED with `close_pending`;
- a pending close implies SYN-RECEIVED;
- LISTEN has none.

`una == 0` now implies SYN-SENT or SYN-RECEIVED only, where FIN-WAIT-1 was a third possibility.

The rest of the proof follows from that:
- `next_state` takes SYN-RECEIVED with a pending close to FIN-WAIT-1, or to CLOSING on a FIN.
- `us_post` clears the flag on any accepted segment in SYN-RECEIVED.
- `reset_frame` re-listens only without a pending close.
- `reset()` ensures the flag is clear.
- `lemma_emit_ok` no longer has a FIN-WAIT-1 case with the SYN unacknowledged.
- `lemma_ack_sync`, `lemma_data_rel` and `process_update_state` each have one more case to cover. The first
  two carry `#[verifier::rlimit(30)]`. `process_update_state` carries `#[verifier::rlimit(120)]` and passes
  at 60.

## 3. Checks

- Verus 0.2026.10.18 (`verus-1018`): `--verify-module ports::smoltcp::socket::tcp`, 228 verified, 0 errors,
  0 automatically chosen triggers.
- Upstream `master` `24bda3b4` with each patch, cargo 1.98.0: `cargo test --lib`, 681 passed.
- The witnesses of `scripts/bench/smoltcp/witness/witness.rs`, re-run with each patch applied:
  - TCP-14: `recv_slice` returns `Err(Finished)`.
  - TCP-11: the fast retransmission carries the 100 octets in flight.
  - TCP-02: no panic in the debug build.
  - TCP-13: the 100 octets stay queued and the next `dispatch` sends them.
  - TCP-10, case (a): the SYN|ACK is sent first, then the FIN at ISS + 1 after the ACK of the SYN.
  - TCP-10, case (b): FIN-WAIT-1 after the ACK of the SYN, the FIN at ISS + 1, and FIN-WAIT-2 once that
    FIN is acknowledged.
- The repository gate at `e2c079df` passed (format, lint, test, rolling, mako, drift): 7,206 verified, 0 errors, 0 trigger
  notes; the three audit-surface indexes match; Mako 413 verified, 0 errors.

## 4. Second batch: the code premises left after N11 (2026-10-31, branch `smoltcp-contracts`)

The user asked to fix the findings whose premises were still in the theorem. These were not fixed in the
first batch for reasons that do not bear on the port: TCP-05 and TCP-09 had been reported by someone else,
TCP-06 and TCP-12 were fixed upstream after the pin, and TCP-07 and TCP-08 showed no consequence. As in the
first batch, each fix changes the port's code on purpose.

### 4.1 Record

| Finding | Premise removed | What the code does now | Upstream patch |
|---|---|---|---|
| TCP-05 | `ng_synack_window` (`dispatch`), the #5 part of `ng_syn_window` (`process`) | A SYN's window is not scaled, but `remote_last_win` is read shifted. For a SYN, `dispatch` now records the scaled window the next segment advertises (`scaled_window()`), not the SYN's unscaled field | [tcp05.patch](upstream-patches/tcp05.patch) |
| TCP-06 | the #6 part of `ng_syn_window` | The acceptability test reads a right edge before RCV.NXT as an empty window. `last_scaled_window` gives 0 there instead of underflowing (upstream `336a1dd` saturates the same value) | upstream `336a1dd`, and [tcp08.patch](upstream-patches/tcp08.patch) |
| TCP-07 | the #7 part of `ng_syn_window` | An RST in SYN-RECEIVED that returns the socket to LISTEN also clears `remote_last_ack` and `remote_last_win` | [tcp07.patch](upstream-patches/tcp07.patch) |
| TCP-08 | `ng_fin_edge` (`process`) | As TCP-06: a right edge before RCV.NXT (after a FIN taken at the edge of a zero window) is an empty window, so a segment 2^31 − 1 past RCV.NXT no longer passes the test. The FIN on a zero window is still taken, as upstream intends (PR #845) | [tcp08.patch](upstream-patches/tcp08.patch) |
| TCP-09 | `ng_fin_text` (`process`, failure-log #15) | A FIN is disregarded when its text does not fit: the segment ends past the window, or the reassembler holds text (which then lies past the FIN). The text in the window is still taken | [tcp09.patch](upstream-patches/tcp09.patch) |
| TCP-12 | `ng_send` #12, its last part (`dispatch`) | A keep-alive is SND.UNA − 1 (was SND.NXT − 1), so its garbage octet lies in acknowledged sequence space whatever is in flight. Linux does the same (`tcp_xmit_probe_skb`) | [tcp12.patch](upstream-patches/tcp12.patch) (upstream closed the witnessed paths differently, `bd424c8` and `bfe5f95`) |

### 4.2 How the fixes were proved

**The window relation (TCP-05 to TCP-08).** `rwin_ok` changes in two ways.
- RCV.NXT may now pass the right edge by one, and by one more after a FIN. Before, it could pass it only by one
  after a FIN. The two cases are the peer's SYN taken in SYN-SENT, whose edge is the peer's ISN plus the window
  recorded for smoltcp's SYN (0 before that SYN left), and a FIN at the edge of a zero window.
- A new clause: the window recorded, read with the shift, fits the receive buffer.

`wf` gains two clauses: LISTEN has no ACK recorded (TCP-07), and SYN-SENT has received nothing.

The code then needs the relation only where it holds:
- `process_check_window` reads a negative window as empty (`win_end`), so only `lemma_overlap` is needed and
  `lemma_overlap_neg` is unused.
- `last_scaled_window` is called before a FIN only, and gives 0 when RCV.NXT is past the edge.
- In `process_update_state`, the SYN-SENT branch's relation follows from `lemma_syn_rel` (RCV.NXT lies the
  recorded window minus one before the edge) and `lemma_shl_win` (dropping the shift to 0 does not grow the
  window). The LISTEN branch starts from no ACK.
- `ack_reply` and `challenge_ack_reply` are not called in LISTEN. `process_payload` states that it takes text
  only in the synchronized states, and `process_update_state` that a synchronized state stays synchronized.

**TCP-09.** `eff_ctl`, the control flag `process_update_state` acts on, takes a fourth argument: whether the
FIN's text fits (`fin_fits`).
- `process_check_window` computes the flag where the window's edges are known and returns it.
  `process_update_state` disregards the FIN without it.
- `fin_fits` reads the socket's fields through `fin_fits_at`, which is opaque. Two sockets that agree on those
  fields (the socket before and after `process_check_window`) then agree on the flag without unfolding it.
- `lemma_fin_phase`, called only when the FIN is taken, gets from the flag what `ng_fin_text` used to assume.

**TCP-12.** `built` records the keep-alive at SND.UNA − 1. In `lemma_emit_ok` the keep-alive's octet then ends at
SND.UNA in every state, and `emit_ok` allows it as acknowledged sequence space. `ng_send` is empty and removed.

**The solver.** The larger `wf` pushed two functions past their limits.
- `process_update_remote` hides `rwin_ok` and gets it back from `lemma_rwin_frame`: the window relation reads
  only fields that the function does not touch. It runs in its own solver at `rlimit(60)` (was 30).
- `dispatch_send` hides `rwin_ok` as well. It gets the relation from `lemma_rwin_frame` before the segment is
  sent and from `lemma_rwin_sent` after. It runs in its own solver at `rlimit(500)`; before the fixes it ran
  at `rlimit(120)` and passed at 60.
  - Measured: verified alone, it passes at 300 and fails at 240. In its own solver within the module run, it
    fails at 300 and passes at 500. The version before the fixes passes alone at 120.
  - Profiles of both versions show most of the work in one matching loop: vstd's blanket `From`/`Into` trait
    axioms (about 230,000 instantiations of each) and the function's fuel axiom (about 500,000). The loop is the
    same before and after the fixes; the fixes add arithmetic on top.
  - No single change carries the increase. Reverting any one of the six parts above, alone, still fails at 120.
  - Moving the code after `emit` into a function of its own was tried: it compiles, since the ghost segment
    does not hold the borrow, but the part before `emit` alone still needs between 200 and 300.
  - 2026-12-18, Verus 0.2026.12.18: the function no longer passed at 500 (alone it passed at 700). A profile on
    that release showed 310,000 instantiations, most of them in vstd's sequence lemmas (append with an empty
    sequence, index after append and after push, extensional equality) and in the two quantifiers of the log's
    shape predicate `ghost_log_local::wf`, about 20,000 each; the `From`/`Into` axioms were no longer among the
    first ten. Moving the function's one `try_from` call into a helper changed nothing. With `wf` hidden in the
    body, so that the log's shape reaches the proof through the lemmas only, the function passes alone at 100 and
    not at 60. It now runs at `rlimit(200)`.

### 4.3 Checks

- Verus 0.2026.10.18 (`verus-1018`): `--verify-module ports::smoltcp::socket::tcp`, 236 verified, 0 errors,
  0 automatically chosen triggers.
- Upstream `master` `24bda3b4`, cargo 1.98: `cargo test --lib` passes 681 tests with each patch applied alone, and
  with the five patches applied together.
- The witnesses, re-run on `master` with the five patches applied (debug and release builds):
  - TCP-05, both witnesses: no panic.
  - TCP-06: `poll_at` does not panic (this is upstream's fix, `336a1dd`).
  - TCP-07: no panic.
  - TCP-08: the FIN on a zero window is still taken (CLOSE-WAIT), as upstream intends.
  - TCP-09: the FIN is not taken. The socket stays ESTABLISHED and acknowledges the 64 octets taken (ACK 65), so
    the peer resends the rest and its FIN.
  - TCP-12: the socket retransmits (upstream's own fix; the patch only hardens the keep-alive).

### 4.4 P4 (NG-tw): kept as a deliberate deviation

**Decision (2026-11-01, the user):** P4 stays a premise, recorded as a deliberate deviation from RFC 9293
(MUST-13): upstream chose the 10 s constant, and the fix below would also change when TIME-WAIT is extended.
The work below is kept for reference only.

P4 is the one code premise left: TIME-WAIT ends `CLOSE_DELAY` (10 s) after the timer starts, at the peer's
FIN, while the spec's `Finish` waits 2·MSL after the last segment sent. It is a deliberate constant upstream.
The work so far is in [p4-wip.diff](p4-wip.diff) (against `234a8903`; not applied, not pursued).

The fix:
- **The code.** Every segment sent in TIME-WAIT restarts the close timer from the time it is sent: in
  `dispatch_send` after `emit`, on the ACK `process_check_window` sends to an out-of-window segment, and in
  `challenge_ack_reply` when the ACK is not rate-limited. Upstream restarts the timer before it decides
  whether to reply. The fix restarts it only when a reply goes out, so a rate-limited challenge ACK no longer
  extends TIME-WAIT.
- **The spec's parameter.** `msl()` is 5 s, so that 2·MSL is `CLOSE_DELAY`.

The proof:
- `rel_conn` gains the timer clause: in TIME-WAIT, the close timer runs out no earlier than 2·MSL after
  `both_done_at`.
- `drop_frame` takes the time of the drop, and states that the timer restarts exactly when a reply goes out
  in TIME-WAIT.
- `process_update_state` states that the main path never starts in TIME-WAIT and enters it with the timer
  started at `now`. `ap_pre` and `dp_pre` carry that fact to the data phase, and `ur_post` keeps a running
  close timer as it is.

Where it stopped: the socket module verified except `lemma_data_rel` and `lemma_data_sync`. The data phase must
show that a TIME-WAIT entered by this segment has `both_done_at` equal to the segment's time. That needs
`both_done_at` to have been empty before, that is, an invariant that it is set only once the peer's FIN is in
and this endpoint's FIN is acknowledged. That invariant holds of the spec, since `mark_done` sets the field
only then, and `Emit` only moves it. It is not proved yet: what is left is a lemma over the spec's steps, used
in `lemma_data_rel`, `lemma_send_post` and `lemma_early`.
