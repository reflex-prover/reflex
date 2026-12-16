# delta-rs: upstream drafts for D1, D2, D3 (not posted)

Nothing here has been posted: reporting upstream is the maintainer's (our) decision.

## State on 2026-12-16 (upstream `main` 05b90103, 2026-12-15)

Upstream has moved since the pin (`460c9040`, 2026-11-03). Of the three findings
(`docs/ghost-log/delta-rs/findings.md`), two are now known upstream under other reporters' issues and one of them is
fixed; the third was known and is fixed. One draft remains, for the part of D1 that upstream's fix left out.

| Finding | Upstream today | On `main` 05b90103 (run, `recheck-2026-12-16.txt`) | Verdict |
|---|---|---|---|
| D1, a landed commit retried as another writer's | Reported by another user as #5086 (2026-11-17), fixed by #5094 (merged 2026-11-29, `52664b63`). On `main` only: no release has it (`rust-v1.1.5` is from 2026-11-26) | W1–W4 give the correct outcome: the append is in the log once, the delete reports its version | skip: known and fixed. Its version-0 case is not fixed: draft 01 |
| D2, the creator that loses version 0 | Reported by another user as #4982 (opened 2026-10-30, open). Fix PR #5140 is open (split out of #4997, last updated 2026-12-12) | W5 and W6 still show the bug. On #5140's head `81ae2b14` both give the correct outcome | skip: known, fix in review |
| D3, Removes with `dataChange = false` | #4851 closed by #4943 (merged 2026-11-06, `ccaa2782`), released in `python-v1.7.0` | W7 and W8 report a conflict | none (was never to be reported) |

#4982 predates our search of 2026-11-03, which did not find it (`findings.md` says "no report found" for D2).

| Draft | What | Priority |
|---|---|---|
| `01-lost-response-on-version-0.md` | D1 at version 0. #5094 covers the retry loop only; the branch that commits version 0 still takes its own landed commit for another writer's table and commits it again as version 1. With PR #5140 the same case reports a failed create after it committed. Carries its test (fails on main, passes with the patch) and a patch against main | low |

**Checked on** `main` 05b90103 (2026-12-15), on 2026-12-16. **Not posted.**

**How draft 01 can be posted.** As an issue that refers to #5086, or as a review comment on #5140, which rewrites
the same branch: its check fits in front of #5140's change.

**Duplicates searched (2026-12-16, delta-io/delta-rs issues and PRs, open and closed).** "lost response", "ambiguous
put", "commit twice", "idempotent commit", "txnId own commit", "lost response version 0" for D1; "concurrent table
creation", "create race version 0", "version 0 already exists", "ErrorIfExists concurrent", "create if not exists
race", "initial table creation multiple writers" for D2. Found #5086 and #5094 (D1), #4982, #4997, #5140, #5085
and the older #3505 and #3513 (D2). Nothing covers the version-0 case of draft 01: #5094's review and #5140's
review do not mention it. In apache/arrow-rs-object-store ("AlreadyExists retry", "PutMode::Create retry", "put create
retry idempotent", "If-None-Match retry 412") the related reports are on the client's side of the same problem: #912
(open, 2026-11-21; an incomplete response retried for a non-idempotent `PutMode::Create`, PR #913) and #852 (merged,
retry of 409 for conditional puts on S3). Both were read by title only. object_store 0.13.2's retry of 5xx, 429 and
408 responses for a create-only put, which is what makes `AlreadyExists` ambiguous, is as `findings.md` D1 records it
at the pin; it was not re-read on object_store's current main.

**What was run for this re-check** (`recheck-2026-12-16.txt`; cargo 1.96.0):
- the witnesses W1–W8 and a new W9 (one creator, lost response on version 0) on unmodified `main` 05b90103 and on
  #5140's head `81ae2b14` (`scripts/bench/delta-rs/witness/run.sh`);
- draft 01's test in `deltalake-core`'s own test module, without and with its patch, and the 70 `kernel::transaction`
  library tests with the patch (`scripts/bench/delta-rs/upstream_issue/run.sh`).

**Not covered by #5094, by reading only.** The `TmpCommit` payload (the default log store's rename-if-not-exists):
`unconfirmed_attempt` is recorded for `LogBytes` only. Not drafted: no witness, and a rename is not retried by the
object store client the way a put is.

## The patches against the pin (2026-11-04)

Patches against delta-rs `460c9040` (the pin, `third_party/delta-rs.lock`), one per finding. They carry the fixes
that the verified port has (`docs/ghost-log/delta-rs/fixes.md`), written in delta-rs's own style. **None of the three
applies to `main` 05b90103** (`git apply --check` fails for each), and none is needed as it stands: upstream fixed D1
by comparing the bytes it sent with the winning commit it reads anyway (no extra read, the variant the cost note
below suggests), D3 by #4943, and has #5140 open for D2. They are kept as the record of what the port's fixes look
like upstream.

| Patch | Finding | Change |
|---|---|---|
| `0001-fix-core-recognise-one-s-own-commit-after-an-ambiguo.patch` | D1 (new) | `CommitData::new` puts a fresh `txnId` into the commitInfo (Spark's field). On `Conflict` / `AlreadyExists`, the commit loop and the creator's branch read the version back (`is_own_commit`) and report it as committed when it carries this transaction's id. Both payload kinds (`LogBytes`, `TmpCommit`) |
| `0002-fix-core-fail-the-creator-that-loses-the-race-for-ve.patch` | D2 (new) | The creator that loses version 0 to another creator, and finds version 0 is not its own, reports `CommitConflict(MetadataChanged)`, the verdict of the check against version 0. It no longer continues from a snapshot at the latest version |
| `0003-fix-core-count-every-Remove-in-the-remove-vs-remove-.patch` | D3 (known: #4851) | The remove-vs-remove check counts every Remove, whatever its `dataChange`. Same change as the open PR #4943, with its update of #4568's two tests |

Applied in order, the three patches give the scratch clone's branch `ghostlog-fixes-split` (`f1025b66`). Its library
code is that of commit `206dee95`, which the tests below and the performance runs (`docs/ghost-log/delta-rs/perf.md`)
used; patch 0003 has since gained the two tests' update (2026-11-04).

## Tests

The witnesses (`scripts/bench/delta-rs/witness/commit_witness.rs`) double as regression tests:
- with `FIXED=1`, `run.sh` sets `DELTA_WITNESS_FIXED`, and each scenario asserts the correct outcome instead of
  the bug;
- the scenarios and their printed `WITNESS` lines are unchanged.

| Run | Result | Evidence |
|---|---|---|
| fix `206dee95`, `FIXED=1` | 8 passed | `docs/ghost-log/delta-rs/evidence/regression-fix-206dee95.txt` |
| pin `460c9040`, `FIXED=1` | 8 failed | `docs/ghost-log/delta-rs/evidence/regression-pin-460c9040.txt` |
| pin `460c9040`, witnesses | 8 passed (the bugs) | `docs/ghost-log/delta-rs/evidence/witness-pin-460c9040-rerun-2026-11-04.txt` |

On the fix:
- **D1.** A landed append is reported at its own version (W1 v1, W2 v3, W3 v2) and is in the log once, with no
  duplicated or resurrected file. A landed DELETE is reported committed (W4).
- **D2.** The losing creator reports `MetadataChanged` under `Ignore` and under `ErrorIfExists`, and the table keeps
  its id, schema and `appendOnly` (W5, W6).
- **D3.** The overwrite and the predicate-free DELETE report `ConcurrentDeleteDelete` against the OPTIMIZE (W7, W8).

delta-rs's own library tests (`cargo test -p deltalake-core --lib`): 548 passed and 32 failed on the fix, and the
same on the pin. The 32 failures are the same set on both, test-data paths relative to the workspace root. The 19
`kernel::transaction` tests, which include the conflict checker's, all pass.

With the `datafusion` feature, 1,253 passed and 122 failed on `206dee95`. Two of the failures are in the checker:
`test_compaction_remove_does_not_conflict_with_real_delete` and `test_concurrent_compaction_double_delete_still_conflicts`.
They are #4568's tests of the behaviour D3 fixes, and assert that a compaction's `dataChange = false` Remove does
not count in the remove-vs-remove check. Patch 0003 now changes them as #4943 does: both expect
`ConcurrentDeleteDelete`, and the first is renamed `test_compaction_remove_conflicts_with_real_delete`. With them,
the checker's tests pass: 29 passed, 0 failed (`cargo test --release -p deltalake-core --features datafusion --lib
kernel::transaction::conflict_checker`, `docs/ghost-log/delta-rs/evidence/regression-fix-checker-tests-2026-11-04.txt`;
the one ignored test is the performance micro-benchmark). The other 120 failures are test-data paths.

Not run: the end-to-end scenarios with the Python package (they need a wheel built from the patched tree).

## Cost (2026-11-04, `docs/ghost-log/delta-rs/perf.md` §5–§6)

The fixes cost nothing measurable in delta-rs's own write and merge benchmarks, in lagged commits, or under contention
on in-memory and local stores. Under contention with S3-like latencies (8 writers; GET 15 ms, PUT 30 ms, LIST 25 ms per
call), the run takes 9% longer with them, and the commit latency distribution changes: median 148 ms against 977 ms,
p99 11.6 s against 2.3 s. This is patch 0001's read-back: one GET per lost race. A variant could reuse the read of the
winning commit that the conflict check makes anyway. Upstream's fix (#5094) is that variant: it compares its bytes with the winning commit the loop reads anyway, and
reads the version back only when the last attempt runs out of retries. Draft 01's patch adds one read of version 0,
only when version 0 answers `AlreadyExists`.
