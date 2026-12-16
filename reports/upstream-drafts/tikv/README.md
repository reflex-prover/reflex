# TiKV issue drafts (2026-11-01)

These are drafts for tikv/tikv, plus one comment for pingcap/tidb. **None has been posted.** Each draft
corresponds to one of our findings (`docs/ghost-log/tikv/findings.md`):
- Five drafts are new tikv/tikv issues. They follow the repository's bug-report template, with the
  sections of our smoltcp drafts (`reports/upstream-drafts/smoltcp/`) added.
- One draft is a comment on an open TiDB issue, because the defect it shows is already reported there.

| File | Finding | Post to | Priority |
|---|---|---|---|
| 06-tidb-69833-comment.md | T-1 | comment on pingcap/tidb#69833 | high (a deleted row is resurrected, on default settings) |
| 01-force-lock-over-own-commit-panics.md | T-3, first variant | tikv/tikv | high (five valid requests crash a node) |
| 02-relock-behind-in-memory-lock.md | T-5 | tikv/tikv | medium (the in-memory lock table is incoherent under the default configuration) |
| 03-pessimistic-async-min-commit-ts.md | T-4 | tikv/tikv | medium (an update is lost if a client sends an old `for_update_ts`; stock TiDB does not) |
| 04-commit-success-without-commit.md | T-3, second variant | tikv/tikv | low (a success reply without a commit) |
| 05-1pc-overwrites-rollback-record.md | T-6 | tikv/tikv | low, and possibly by design (see below) |

Two caveats apply before posting:
- Only T-1 (06) is shown with stock TiDB.
  - The crash (01), the wrong reply (04) and the rolled-back commit (05) each need a client to send a request
    that a correct client does not send.
  - For 02 we have not shown a stock-TiDB sequence.
  - For 03, stock TiDB keeps the condition in the flows we tried.

  The drafts say so.
- 04 and 05 both start from the unprotected rollback record that `BatchRollback` writes. TiKV's own comments
  treat that record as allowed to be overwritten:
  - `mark_rollback_on_mismatching_lock` says "A non-protected rollback record is ok to be overwritten";
  - `Cleanup` and `CheckTxnStatus` push `max_ts` so that no commit lands on a protected record.

  We found this while writing 05. It means the harm in 05 needs a client to commit after its own
  `BatchRollback`, as in 04. 05 is therefore drafted as a question about the intended contract, together with
  the inaccurate comment in `handle_1pc_locks`. Posting 05 is optional; posting 04 is low priority.

Verified fixes (branch `tikv-fix`, merged into `main` 2026-11-01): 01, 03 and 04 carry a "Formally verified fix"
section with a patch against TiKV master `2ee9caf` (`patches/`). Each patch is the change made in the Verus port, where
it verifies with the corresponding gate row removed or narrowed (`docs/ghost-log/tikv/fixes.md`). The patches were
built into TiKV v8.5.8 and master with regression tests: the `storage::` tests pass, five existing tests were updated,
and the witnesses rerun on a patched v8.5.8 show the fixed behaviour (`fixes.md` §3, `patches/test-logs/`). 02 (T-5),
05 (T-6) and 06 (T-1) have no fix.

Provenance:
- **Programs.** Each draft's program is the witness under `scripts/exp/` (`p1-stale-lock`, `im1-stale-lock`,
  `p3-pess-async-min`, `p1-commit-reply`, `p4-1pc-rollback`), copied verbatim with three kinds of change:
  - the header comment and the usage line;
  - a `go.mod` with module `repro`;
  - one inaccurate code comment, corrected in 04.

  On 2026-11-01, each program built from its draft's `go.mod` with `go mod tidy && go build`.
- **Outputs.** The quoted outputs come from the witnesses' `results/` directories on v8.5.8.
- **Code locations.** We compared the code paths with TiKV master `2ee9caf` (2026-10-28) by reading the
  source: they are unchanged, and the drafts give master's line numbers where they differ. We did not re-run
  the witnesses on a nightly build.
- **T-1's script.** The script in 06 is `scripts/exp/gc-lease/run.sh`, with its internal references removed.

Not drafted:
- T-2: already reported and fixed upstream (tikv/client-go#2062, fixed by #2063 and back-ported to the 8.5
  branches).

**Re-checked 2026-12-16** (nothing posted by us; the drafts are unchanged).
- *Reported upstream meanwhile.* On 2026-12-16 a TiKV collaborator (cfzjywxk) filed, within seconds of each other,
  the content of five of the six drafts, in short form and without reproduction programs or patches:
  - 06: a comment on pingcap/tidb#69833 with the etcd-session route (the same steps on v8.5.8);
  - 02: tikv/tikv#20497 (`type/bug`, `severity/moderate`; a contributor took it the same day). The defect was
    already tikv/tikv#19864 (2026-07-23), with fix PR #19896 open since 2026-07-28; we had missed both;
  - 01: tikv/tikv#20498, proposing both changes 01 proposes;
  - 03: tikv/tikv#20499, proposing 03's one-line change;
  - 05: tikv/tikv#20501, as a documentation task: the overwrite "matches the existing design"; correct the
    comments and document that a client must not commit after its own `BatchRollback`.

  The issues do not mention this project. The drafts have been public in `reflex-prover/reflex` since 2026-12-13.
  04 was not filed; its trigger is the commit after the client's own `BatchRollback` that #20501 proposes to rule
  out by contract. #20500 (shared lock requests in `WakeUpModeForceLock`) was filed with them and is not one of ours.
- *Upstream code.* TiKV master is `83b716fd` (2026-12-16), 24 commits after `2ee9caf`. By reading: the cited logic
  is unchanged. `scheduler.rs`, `mvcc/reader/reader.rs`, `actions/prewrite.rs`, `actions/commit.rs` and
  `commands/{commit,rollback,prewrite}.rs` are untouched. Line numbers moved in three files (#20342, #20423):
  `acquire_pessimistic_lock.rs` by one or two lines (171–193 → 172–194, 196–224 → 197–225, 447–448 → 450–451),
  `check_txn_status.rs` (`rollback_lock` 309–315 → 431–437, `collapse_prev_rollback` 423 → 558) and `mvcc/txn.rs`
  (`mark_rollback_on_mismatching_lock` 207 → 213). The three patches still apply to `83b716fd` with offsets
  (`git apply --check`); they were not built there, and no witness was re-run.
- *Referenced items.* pingcap/tidb#69833 is open (`severity/critical`). tikv/tikv#20228 and tikv/client-go#2145 are
  open without a maintainer's review. pingcap/tidb#43540, tikv/client-go#2062 and tikv/tikv#19891 are closed.
- *What is left for us.* No draft should go out as a new issue. What the upstream issues lack and we have: the
  reproduction programs, and the verified patches with tests for #20498 (01) and #20499 (03).

**Posted 2026-12-16** (the user's decision): two comments, `comment-20498.md` on tikv/tikv#20498 (draft 01's program
and patch) and `comment-20499.md` on tikv/tikv#20499 (draft 03's). Each opens by saying that we found the same issue
independently while verifying the transaction layer, and carries a **Verified version** paragraph that links the
public port. Before posting, each patch was applied alone to master `83b716fd` and `cargo test -p tikv --lib storage::`
was run (452 passed, 1 ignored; `patches/test-logs/master-83b716fd-2026-12-16.txt`). The client programs were not
re-run; the comments say they ran on v8.5.8. Nothing was posted on #20497, #20500 or #20501.
