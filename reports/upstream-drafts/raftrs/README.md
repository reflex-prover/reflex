# raft-rs issue drafts (2026-11-01)

Drafts for tikv/raft-rs and tikv/tikv. **Posted: 01 only, as tikv/raft-rs#600 (2026-11-02); the rest not yet.** Each draft corresponds to one of our findings
(`docs/ghost-log/raftrs/findings.md`) and was re-checked against upstream master on 2026-11-01. raft-rs master is
`ad13f3d`, the same commit as our pin. TiKV master is `2ee9caf3`, and the files on its read path are unchanged
since `c61d92c2`, where the TiKV test was run. Each draft carries its test module verbatim, taken from
`scripts/bench/raftrs/upstream_issue/` (the TiKV module from `scripts/bench/raftrs/tikv_witness/`).
`scripts/bench/raftrs/upstream_issue/run.sh` runs the raft-rs tests on a fresh clone of upstream.

| File | Finding | Target | What breaks |
|---|---|---|---|
| 01-read-context-reuse-stale-read.md | 9 | tikv/raft-rs, issue: **#600** | a stale read: when a read context is reused, a late heartbeat echo confirms reads at a deposed leader |
| 02-tikv-read-index-retry-reuses-context.md | 9, TiKV side | tikv/tikv, issue | TiKV's follower read retry reuses its context and so triggers 01; the deposed leader's lease is renewed from the stale read |
| 03-removed-node-campaign-aborts.md | 7 | tikv/raft-rs, issue | a removed node asked to campaign wins and panics in `become_leader` |
| 04-campaign-after-unapplied-snapshot.md | 8 | tikv/raft-rs, issue | an election timeout between `advance_append` and `advance_apply` of a snapshot panics |
| 05-comment-584-removed-leader-aborts.md | 5, 6 | comment on tikv/raft-rs#584 | a leader that applied its own removal panics in `maybe_commit` or `on_persist_entries` |
| 06-restart-applied-ahead-of-commit.md | 1 | tikv/raft-rs, issue (optional) | the first `advance()` after a restart with `applied` above the stored commit index panics |

Posting order: 01 first (posted, #600), then 02 (its `NNN` is now #600; once posted, edit #600's Impact section to
link it), then 03, 04 and 05. 06 is optional.
Maintainers may call it the host's duty, as etcd did for an analogous hazard (etcd-io/etcd#20055).

The tests, compared with the witnesses in `scripts/bench/raftrs/origbench/tests/`:
- `read_index_ctx_reuse.rs` is `witness_readindex_ctx.rs` with a new header comment.
- `removed_node_campaign.rs` is new. `witness_a9.rs`'s `removed_follower_campaign_aborts_on_winning` injected
  both vote grants after the node had stepped down on a heartbeat from a higher term. A real node 2 leading that
  term would have a newer log and refuse the vote. The new test runs three real nodes and delivers every
  message: node 2 removes node 1, node 1 is asked to campaign, and both other nodes grant the vote.
- `unapplied_snapshot_campaign.rs` is `witness_a10.rs`'s test plus a new one that fires the election timer
  instead of calling `campaign()`.
- `removed_leader_aborts.rs` is `witness_a9.rs`'s `maybe_commit` test, verbatim, plus a new test for
  `on_persist_entries`. The earlier evidence for that site was the differential harness (`diff.sh`, cfg 5).
- `restart_applied_ahead.rs` is built from the first test of `witness_0b1.rs` and the second of `witness_a12.rs`.
  Both were revised after review. They called `ready()` while `has_ready()` was false, and the second restarted
  from an empty store, losing the term and vote reported persisted at the election. Now both restart a voter of
  three, keep what was reported, wait for the election timer's Ready, persist it, and call `advance()`.
- The TiKV module is `tikv_witness/test_read_index_ctx_reuse.rs`, whose header comment was rewritten.

**Run on 2026-11-01** with `run.sh` on a fresh clone of upstream `ad13f3d` (rustc 1.98.1): all 9 tests pass, the
new ones included, so every faulty behaviour reproduces. The revised `restart_applied_ahead` tests were re-run
the same day and pass. The output blocks in 01, 03, 04, 05 and 06 are copied from these runs. The logs were in `~/raftrs-issue-tests/*.log`. The TiKV test (02) was not re-run; its numbers are
from the 2026-10-07 run on `c61d92c2`. That run is a controlled scenario: the election is forced by an injected
`MsgTimeoutNow`, so it shows the mechanism, not that a natural partition produces the timeline. 01 and 02 say
so.

Drafts 01, 03, 04 and 05 carry a formally verified fix (2026-11-01): the same change is made in the Verus port,
the gate row the finding needed is deleted, and the proof goes through without it (`docs/ghost-log/raftrs/fixes.md`).
Each patch (`scripts/bench/raftrs/upstream_issue/patches/`) was applied to upstream `ad13f3d` with `run_fix.sh`:
raft-rs's `cargo test --all` passes (271 tests), and so do the regression tests of `upstream_issue/fixed/`, which
assert the fixed behaviour and fail on unpatched `ad13f3d` (fixes.md §3). Each draft carries its regression tests, the
output with the patch and how they fail without it. 01's fix needed the specification's read
to carry the requester's context as a separate tag (fixes.md, Finding 9); its proof assumes the per-term request
counter does not overflow, as 01 says. 05's patch
is PR #584's source change. 02's TiKV-side fix is neither verified (TiKV is outside the verified code) nor tested,
and 06's fix is untested.

**TiKV's unsafe recovery (2026-11-04, `docs/ghost-log/tikv/perf.md` §4.1, `docs/ghost-log/raftrs/fixes.md` §3).**
With our port as TiKV v8.5.8's `raft` crate, six of TiKV's `test_unsafe_recovery` integration tests fail, and they
pass on stock TiKV. Force leader asks a learner to campaign, which F7's `promotable` check forbids (03). A joint
configuration that demotes the force leader is finished through that leader, which F5/F6 and PR #584 step down
(05). 03 and 05 now say so and propose a narrower change: refuse, or step down, only a node with no progress of its
own, which is exactly the panic condition. With those checks in the port, the six TiKV tests pass. On `ad13f3d`
(`patches/f7-narrow-hup-refuses-node-without-progress.patch`, `patches/f5-f6-narrow-removed-leader-steps-down.patch`,
`run_fix.sh`), raft-rs's 271 tests and the drafts' regression tests pass. The narrower changes are not verified: a
learner's election and a demoted leader in office are outside our specification.

Not drafted:
- Finding 2 (a `MsgReadIndex` without entries panics the leader) was reported independently as tikv/raft-rs#595
  (2026-09-28, by N0zoM1z0), with fix PR #596 open.
- Finding 3 (a term-0 node that refuses a lower-priority pre-vote panics) is issue #511 (2023, open).
- Finding 4 is not a defect: the specification is stricter than needed.

**Re-checked 2026-12-16** (nothing posted; the drafts are unchanged and still cite `ad13f3d`).
- *Upstream.* raft-rs master is `b7a2521a` (2026-12-08), three commits after `ad13f3d`: #606 (Clippy), #604 (a
  leader that has not committed in its term keeps forwarded `MsgReadIndex` messages instead of dropping them) and
  #603 (Prost 0.14). #604 rewrote the `MsgReadIndex` arm of `step_leader` and added code above the sites the drafts
  cite, so `src/raft.rs` line numbers moved: `Raft::new`'s `applied` block 384–388 → 395–399, `maybe_commit`'s
  unwrap 945 → 960, `on_persist_entries`' unwrap 1077 → 1160, `become_leader`'s unwrap 1256 → 1339, `hup`
  1539 → 1622, `has_unapplied_conf_changes` 1583 → 1666 and its `fatal!` 1606 → 1689. `src/raw_node.rs` and
  `applied_to` in `src/raft_log.rs` are unchanged. The logic at every cited site is the same.
- *Run.* The five test modules (the nine tests of `run.sh`'s 2026-11-01 run) were run on a fresh checkout of
  `b7a2521a` with rustc 1.98.1: all nine pass, so every faulty behaviour still reproduces (panics at
  `src/raft.rs:1339:36`, `1689:13`, `960:18`, `1160:54` and `src/raft_log.rs:329:13`). The patches of 03, 04 and 05
  (`f7-*`, `f8-*`, `f5-f6-*`, both variants) apply to `b7a2521a` with offsets; with each, `cargo test --all`
  passes (282 tests now, not 271) and the draft's regression tests pass; without a patch the regression tests fail.
  `run.sh` and `run_fix.sh` still pin `ad13f3d`; the runs used copies of their steps. `f9-*` (01's patch, in #600)
  and `f2-*` no longer apply: #604 moved the code they change into `handle_read_index`. `f1-*` (06) applies with an
  offset and was not run. The TiKV test of 02 was not re-run.
- *02's TiKV side.* TiKV master is `83b716fd` (2026-12-16). `retry_pending_reads` is unchanged and now at
  `peer.rs:4425`. tikv/tikv#20447 (merged 2026-12-11, closing #20448) changed the same file: a replica read left
  without a read index is now re-proposed instead of hitting an assert, and TiKV's raft-rs moved to `975ce71`
  (#604 included). 02's "unchanged since c61d92c2" no longer holds for the file, only for the function.
- *Reports.* No issue or PR on tikv/raft-rs or tikv/tikv reports 02, 03, 04 or 06 (searched by the panic messages,
  function names and keywords). #600 has no maintainer reply; on 2026-11-14 a third party offered a PR porting
  etcd-io/raft#397 and asked whether we plan one (unanswered); #604's description calls #600 independent. #584 is
  open, still at `186842e4`, with the maintainer's request to port etcd-io/raft#79 unaddressed in the diff; #594
  (open) carries the same step-down. #595 and #596 are open, #596 without a maintainer's review; #511 is open. #593 (open,
  `commit_since_index` and a lower snapshot after restart) met a maintainer's doubt about the host-side state, which
  is the likely answer to 06.
- *Before posting.* 03, 04, 05 and 06 need the new commit, line numbers, panic locations and test count (and the
  patches' hunk headers); 02 needs the new TiKV commit and line, a sentence on #20447, and its test re-run on a
  TiKV that carries raft-rs #604, or a statement that it was not.

**Posted 2026-12-16.** 03 as tikv/raft-rs#609, 04 as #610, and 05 as #611. 05 was rewritten from a comment on
PR #584 into an issue of its own that links #584 and #594, because the PR has been idle since March. All three
were brought to master b7a2521a first (line numbers, panic locations, patches; `cargo test --all` is 282 tests
there), with the reproduction and regression runs of that day. 02 and 06 are not posted.

**02 posted 2026-12-16** as tikv/tikv#20507. Before posting, its integration test was built and run on TiKV master
83b716fd (raft-rs 975ce71; `tikv_witness/run.sh` with that commit): the stale read in 3 of 3 runs, the control in
3 of 3. The draft carries that run, the new line number (4425) and the earlier runs on c61d92c2. 06 is not posted.
