# openraft issue drafts (2026-10-31)

Drafts for databendlabs/openraft, posted on 2026-10-31 as written: 01 as
[#2245](https://github.com/databendlabs/openraft/issues/2245), 02 as
[#2246](https://github.com/databendlabs/openraft/issues/2246). Each draft corresponds to one of our findings
(`docs/ghost-log/openraft/findings.md`), was re-checked on upstream `main` 1aa68b0 (2026-10-31) with the test
adapted to main's test fixtures (`scripts/bench/openraft/witness/upstream/`), and carries that test. The pinned
copy the proof works against is `49488dd5` (2026-10-04).

Both fixes are verified (branch `openraft-fix`, `docs/ghost-log/openraft/fixes.md`): each patch is the same change
as the one made in the Verus port, where the verifier proves the property the finding broke and rejects upstream's
code against the same contract. F-O3's first fix (e1e00652) was wrong: it still dropped covered requests whose
responses had not arrived (fixes.md §2). It is replaced by per-response attribution, proved across calls.

On `main` 1aa68b0 with both current patches (2026-10-31): upstream's `make verify` passes (671 library tests; the
F-O3 patch replaces five unit tests with four), and so do the `replication`, `client_api` and `append_entries`
integration suites (21, 42, 13). The F-O3 witness reproduces 20/20 on main, and with the patch the read fails with
`QuorumNotEnough` after its 5 s wait.

| File | Finding | What breaks |
|---|---|---|
| 01-stream-commit-from-later-term.md | F-O1 | State Machine Safety: a follower applies an overwritten entry |
| 02-ack-credited-with-later-sending-time.md | F-O3 | the ReadIndex contract: a read is answered without a quorum acknowledgement of any RPC sent after it (pipelined streams only) |
| 03-snapshot-below-uncommitted-tail.md | F-O5 | a debug-build panic in `LogIdList::purge` when a snapshot from an older term replaces a newer term's uncommitted entries (Engine; release builds unaffected). Not posted; with the patch, `make verify` passes (677 library tests) |

Not drafted:
- F-O2 (a restored leader reuses a lost entry's log id): already reported upstream by @nremond as #2167
  (2026-10-17, found by deterministic simulation), fixed by #2236 "re-elect former leaders during startup"
  (2026-10-30). Our witness (`run.sh`, 20/20 on the pin) predates the report by eight days but was not posted.
- F-O4 (`change_membership` without the own-term barrier from a joint parent): fixed on main by #2194 "require
  a committed blank log to change membership" (2026-10-20), whose rationale is the same scenario (two children
  of a committed joint `[c0, c1]` with disjoint quorums); no issue was filed for it. Our witness (`run_f_o4.sh`,
  20/20 on the pin) is against the pre-fix code.

**Re-checked 2026-12-16** (03 still not posted; the draft is unchanged).
- *#2245 and #2246.* Both were answered and closed by the maintainer within two days: #2245 fixed by #2253 (our
  proposed change) and #2254 (a follower-side check), #2246 by #2251 (a conservative sending-time bound, not our
  per-response attribution). The reply thanked for the reproducer, the fix and the use of formal verification.
- *03.* Upstream `main` is `a7aae613` (2026-12-16), 617 commits after `1aa68b0`. The assertion is still there, now
  at `openraft/src/engine/log_id_list.rs:287`; the branch condition above it was rewritten with the same meaning
  (`if self.last().is_none_or(|last| upto_index > last.index())`). `install_full_snapshot` changed around this path,
  but still truncates nothing when the local log has no entry at the snapshot's index. Run on
  `a7aae613` (rustc 1.100.1) with `n1_install_snapshot_test.patch`, which applies with an offset: the debug build
  panics at `log_id_list.rs:287:13` (`assertion failed: Some(upto) > self.last()`), the release build passes.
  `f_o5_fix.patch` no longer applies (the rewritten condition is in its context); `make verify` with a rebased
  patch was not run. No upstream issue or PR mentions the assertion.
- *Before posting 03.* Give the new commit, line and code quote, rebase the patch, re-run `make verify` for the
  test count (677 is from October), and name a current release in place of v0.10.0-alpha.37. The draft says
  `b49795b7` where this file says `1aa68b0`; the code was the same at both.

**Draft 03 brought to main a7aae613 (2026-12-16).** The code quote, the panic line (287) and the patch are
updated; `f_o5_fix.patch` is rebased. Run that day on a7aae613 (rustc 1.100.1): the test panics in a debug build
without the fix; with it, `cargo test -p openraft --lib` passes (1057 tests) and the test passes in a release build.
`make verify`'s format and clippy steps were not run.
