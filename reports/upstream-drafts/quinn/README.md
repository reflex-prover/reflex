# quinn-proto issue drafts (2026-11-06, re-checked 2026-12-16)

Drafts for quinn-rs/quinn. **Not posted.** Each draft corresponds to one or two of our findings
(`docs/ghost-log/quinn/findings.md`).

**Re-checked on upstream `main` c3adb769 (2026-12-15), on 2026-12-16** (`recheck-2026-12-16.txt`, rustc 1.98.1).
Since the first check (`main` 765abecf, 2026-11-06), 19 commits touched `quinn-proto/src/connection/streams/`, and
two of the three drafts are overtaken:

| Draft | State on `main` c3adb769 | What to do |
|---|---|---|
| 01 (Q4, Q5 as a note) | **Q4 fixed upstream** by `abd6dc64` (PR #3012, another contributor, opened 2026-11-17, merged 2026-11-27): `ingest` returns FINAL_SIZE_ERROR for a FIN below received data, the change of `q4-q5.patch`'s first hunk. The draft's two FIN tests pass on main (run). The Q5 note is **still open**: `credit_consumed_by` still computes `received + new_bytes`, and `received_data_counter_overflow` still panics in a debug build (`recv.rs:238`) and passes in release (run) | do not post |
| 02 (Q8) | **Fixed upstream** by `815162be` (the same PR #3012): the early return for a stream already reset now comes before the credit check, the change of `q8.patch`. The draft's test passes on main (run) | do not post |
| 03 (Q9) | **Still present.** `set_receive_window` is unchanged (now `state.rs:928`); the test fails on main as the draft shows (MAX_DATA 6 MiB), `q9.patch` applies unchanged, and with it the test passes and quinn-proto's suite passes, 374 unit tests and 3 doc tests (run). No report found | post; first replace `765abecf (2026-11-06)` by `c3adb769 (2026-12-15)` in "Where" and in the patch's heading, and `351 unit tests` by `374 unit tests`. The quoted code and the output are unchanged |

Both fixes are also on the `0.11.x` branch (`e533a3fd`, `e388a7e6`, PR #3034) and in no release yet: quinn-proto
0.11.19 (2026-09-30) is still the latest tag. Q9's and Q6's code is the same on `0.11.x` (read).

**The references the drafts make:**
- **PR #2954** (RESET_STREAM_AT): still open (updated 2026-12-07); a second PR with the same title, #3081, was opened
  on 2026-12-07. Only draft 02 mentions it.
- **#2650** (Q3): still open, not updated since 2026-05-20; PR #2652 open, not updated since 2026-08-08. `#2918`,
  which this file listed, does not resolve (404).
- **The Q1 fix** (`6c69f9f4`, #2953): on `main` and now on `0.11.x` (`4b52785a`); still not released.
- **Reports of Q4, Q8, Q9 by others:** Q4 and Q8 arrived as PR #3012, with no issue. For Q9 nothing was found:
  searches for "shrink debt", `receive_window_shrink_debt` and `set_receive_window` (issues and PRs, open and
  closed), and the titles of all issues and PRs opened since 2026-11-01. PR #3032 (merged 2026-11-29) adds a
  per-stream `RecvStream::set_window`; it keeps `sent_max_stream_data` monotonic and has no debt, and it does not
  touch the connection-level branch.

**First check, on upstream `main` 765abecf (2026-11-06).** Its `quinn-proto/src/connection/streams/` was unchanged
since our pin `aea1e538`, and the code the drafts quote is the same in release quinn-proto 0.11.19. The findings were
witnessed on 0.11.19 too (`evidence/q5-witnesses.txt`).

**Tests.** Each draft carries its tests, taken from `scripts/bench/quinn/upstream_issue/`. They are the witnesses W3,
W4, W5, W8 and W9 with three changes:
- new header comments, without our finding ids;
- neutral print labels;
- `let _ =` on results the tests ignore.

They assert the correct behaviour: each failed on main 765abecf and passes with the draft's patch. Draft 04's tests
are `upstream_issue/04_send_half_unaccepted.rs`, written from W6 the same way, with a second test added.

**Patches.** Each draft carries its patch, taken from `scripts/bench/quinn/fixes/`. `q8.patch` and `q9.patch` are the
two halves of `q8-q9.patch`. `upstream_issue/run_all.sh` runs everything for 01 to 03 on `third_party/quinn`. Draft
04's patch is `upstream_issue/04_send_half_unaccepted.patch`; it is new and not from the verified port.
`upstream_issue/run_one.sh` runs one test on a revision of any quinn clone, which the re-check used.

**Run on 2026-11-06** (rustc 1.98.1, `evidence/q7-upstream-drafts.txt`):
- On main 765abecf, every test fails as each draft describes, in debug and in release builds. There is one exception:
  `received_data_counter_overflow` passes in release, which has no overflow checks, as 01 says.
- With each patch, its draft's tests pass, and so does quinn-proto's whole suite: 351 unit tests and 3 doc tests.

| File | Finding | What breaks | Priority | State (2026-12-16) |
|---|---|---|---|---|
| 01-fin-below-received-data.md | Q4, with Q5 as a note | A peer's FIN below data already received is accepted, and that stream never finishes. A RESET_STREAM after it panics in debug builds and switches off connection-level flow control in release builds | high | fixed upstream (#3012); do not post |
| 02-retransmitted-reset-stream.md | Q8 | A conforming peer's retransmitted RESET_STREAM closes the connection with FLOW_CONTROL_ERROR (finite `receive_window`) | medium | fixed upstream (#3012); do not post |
| 03-receive-window-shrink-then-grow.md | Q9 | Shrinking and then growing the receive window raises MAX_DATA with nothing read, without bound | medium | present on main; post |
| 04-send-half-freed-before-accept.md | Q6 | The send half of a peer's bidirectional stream, finished or reset before the application accepts the stream, is freed on acknowledgement and `send_streams` underflows: a panic with overflow checks, `usize::MAX` without | low | new draft; present on main (run) |

**Posting.** Post 03, then 04 if wanted, as issues only, not PRs: each issue carries its patch.

**Filter for Q6 and Q7 (2026-12-16; the user asked for a fresh decision).**
- **Q6: report, low priority (draft 04).**
  - Present on main c3adb769 (run, debug and release) and on `0.11.x` (read).
  - No report found: searches for `send_streams`, "subtract with overflow", `stream_freed`, "send_stream not
    accepted". Open PR #3036 adds getters next to `Streams::send_streams` and does not touch the count.
  - Reach: not through the `quinn` crate, which creates a `SendStream` only in `open_bi`, `open_uni` and `accept_bi`
    (read). A direct quinn-proto user reaches it by finishing or resetting a peer's bidirectional stream before
    `accept` returns it. This is more than addressing a stream by a guessed id: quinn-proto itself reports
    `StreamEvent::Stopped { id }` for a stream that has not been accepted (run: a peer whose first frame on the stream
    is STOP_SENDING), and answering that event with `reset` is the ordinary reaction.
  - Against it: `Connection::send_stream` already asserts on a wrong direction, so a panic on misuse is in the API's
    style, and the effect in release builds is a wrong counter only. Hence low.
  - The patch (count only opened or accepted streams; `accept` does not count a send half already freed) passes
    quinn-proto's suite, 374 and 3. It is not verified: the port excludes the case by a precondition.
- **Q7: skip as an issue.**
  - Present on main c3adb769: W7 gives the same two acceptances (run).
  - No report found: searches for `sent_max_data`, "advertised MAX_DATA", "advertised MAX_STREAMS",
    STREAM_LIMIT_ERROR, FLOW_CONTROL_ERROR.
  - RFC 9000 §4.1 and §4.6 require the errors against the advertised limits (as quoted in `findings.md` Q7). But the
    departure only tolerates a peer that sends past what it was told, by an amount the receiver has already committed
    to internally: no buffer grows beyond `local_max_data`, no stream beyond `max_remote`, and a conforming peer never
    sees a difference.
  - The maintainers' record on this class: #2650, the neighbouring strictness gap (frames at or above the internal
    limit are ignored instead of rejected), was opened by a maintainer as "bug, good first issue" in 2026-05 and is
    still open with three closed PRs and one stale one. The gap between the internal and the advertised MAX_STREAMS
    is being discussed from the other side, as credit advertised too late (#3071, PR #3074).
  - If it is to be said at all, it fits as one sentence on #2650 for whoever fixes it: `validate_receive_id` and the
    connection credit check compare against `max_remote` and `local_max_data`, not `sent_max_remote` and
    `sent_max_data`.
- **Q5 on its own: skip.** With Q4 fixed upstream, draft 01 will not carry it. It needs a stream receive window near
  2^62 (or about 2^64 / window resets) and a build with overflow checks; release builds are unaffected. If wanted, it
  is the one-line change of `q4-q5.patch`'s second hunk (`new_bytes > max_data - received`); the open PR #3113
  (overflow hardening elsewhere in quinn-proto) shows such changes are taken as PRs.

**Not drafted:**
- **Q1:** fixed on main by `6c69f9f4` (#2953, 2026-10-20). Not yet released: 0.11.19 still has it.
- **Q2:** GHSA-53rm-773f-4q8c, fixed in 0.11.19.
- **Q3:** #2650 is open, with PR #2652.
- **Q5:** was a note in 01; still on main, minor. See the filter above.
- **Q4 and Q8 (drafts 01, 02):** fixed on main by PR #3012 (2026-11-27), not by us. Not yet released.
- **Q6:** drafted on 2026-12-16 (04), low priority.
- **Q7:** not drafted; see the filter above.

**Posted 2026-12-16.** 03 as quinn-rs/quinn#3123 and 04 as #3124. Before posting, both drafts' tests were run
again on main c3adb769 (rustc 1.98.1): 03's test fails without `q9.patch` and passes with it; 04's two tests fail in
debug and in release builds and pass with its patch (debug); with either patch quinn-proto's suite passes (374 unit
tests, 3 doc tests). 03 was brought to c3adb769 first (commit id, test count, the patch's position).
