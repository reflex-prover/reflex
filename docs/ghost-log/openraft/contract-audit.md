# openraft: which trusted contracts does upstream violate? (2026-10-31)

The openraft proof trusts facts it cannot prove. Each one enters the proof in one of three ways:
- a `boundary_row` call (`external_body`, `ensures b`);
- a `finding_row` or `check_host` call;
- a precondition that the host must meet, i.e. a K row.

Each one is a contract the verification forced us to write down. This audit asks which of them upstream openraft
actually violates, at our pin and on current `main`. It also asks the reverse question: which upstream bugs fixed
since June violate one of our contracts, and which violate none of them.

The answer has four parts:
- the four findings of this line (F-O1 to F-O4);
- upstream bugs that others found, one of them in the Engine itself;
- three rows that were false or too narrow although upstream behaves correctly;
- one new upstream defect, N1 (F-O5), a debug-build assertion failure, witnessed by an Engine unit test.

The audit also found that the docs overstated how much of the proof is discharged: 25 of the 27 O3 boundary rows
are still trusted in the code (§3).

## 1. Method

**Scope.** Every trusted row:
- boundary rows 1–27 (`port-audit.md` §10.2);
- rows 28–60 and finding rows 1–4 (`coupling.md` §10);
- host contracts K1–K13 (`roadmap.md` §3).

**Versions.** The pin is 49488dd5 (2026-10-04). Current main is b49795b7 (2026-10-31).

**What each row was checked for:**
- whether it is still trusted, i.e. whether its call is live in `src/ports/openraft`;
- what makes it true: host code, the protocol, or the configuration;
- whether upstream code at both versions makes it true.

**Two passes.** The forward pass reads upstream code and its issues/PRs row by row. The reverse pass collects
upstream bug fixes in host code from 2026-06-01 to 2026-10-31 (124 issues, 142 fix PRs scanned, 32 host defects
kept) and maps each to a row, or marks it uncovered.

**How the work was done.** All of it was static reading by four parallel audits.
- Items marked **checked** were re-read by hand against the code.
- Items marked **derived** follow from a finding's run by reasoning and were not reproduced.
- No upstream code was run except as noted in §6.1.

**Verdicts:**
- **holds**;
- **violated**, with the issue, the PR or our finding;
- **false, upstream correct**: the row states something false, but upstream behaves as intended;
- **scope restriction**: a configuration or usage limit, not a code property;
- **discharged**: proved in the code.

## 2. Results at a glance

| Category | Rows | Evidence |
|---|---|---|
| Violated by our findings | F-O1: B39, finding row 3, K60's premise. F-O2: finding rows 1–2, B38. F-O3: K49. F-O4: finding row 4 | #2245, #2167 (fixed, #2236), #2246, #2194 (fixed) |
| Derived from our findings (not reproduced) | F-O1: rows 4, 25, 26, B37, B59 (the leader variant). F-O2: row 8. F-O4: row 5 (pin only) | §6.8 |
| Violated by upstream bugs others found | K3's readability clause (#2116, #2247, #2248); K41 and rows 19, 20 (#2177, #2222); row 2 (d3e8d70e, an Engine bug); row 9 (#2169) | **checked** for row 2, row 9 and K41 |
| False, upstream correct | B51, K54 clause 2 (both fixed in 351dd942); K13c (open) | §6.4–6.6, **checked** for B51 and K54 |
| New upstream defect | N1 = F-O5 (row 1), a debug-build assertion failure, witnessed by an Engine unit test; N2 (row 3), a config underflow, not run | §6.1, §6.7 |
| Scope restrictions that documented usage leaves | K2 (several nodes call `initialize`), K9/K48 (LeaseRead), K1 (a new node id), K41 (a leader crashing with unflushed entries in flight), K10 on main (transfer to a learner) | §5 |
| Holds | everything else, including the network-input rows. RaftCore validates none of the peers' messages; those rows hold because the peers are assumed honest | §4 |

**Two kinds of gap.**
- Rows 1, 2 and 9 sit inside the verified Engine. The proof verified those paths under a fact that is false on
  reachable runs (rows 1, 9) or was false at the pin (row 2).
- B51, K54 and K13c are false or too narrow while upstream is correct. They make the proof unsound (B51) or leave
  common runs outside the theorem (K54, K13c).

## 3. The O3 boundary rows: what the code still trusts

`coupling.md` §3 said all 27 rows were discharged by O4, and the roadmap treated them as closed. In the code (2026-10-31):
- Only rows 6 and 7 are proved (`following_handler/mod.rs`).
- Rows 1–5, 8 and 10–27 are still `boundary_row` calls. Row 18 goes through `check_host`.
- Row 9 is now finding row 5 (§6.3).

Rows 31 and 34 (§4) are also still trusted, although the docs said they had been removed. Corrected in
`coupling.md` §3 and §10.

The coupling does argue several rows, e.g. rows 4, 21 and 25–27 from the follower's commit bound. But the handlers
the calls sit in do not take `inv`. Removing a call means threading the fact into that handler's precondition from
the carrier.

| Row | Kind | Fact | Pin | Main | Evidence |
|---|---|---|---|---|---|
| 1 | B | a snapshot purge past the log's end lies above the last log id | **violated: N1** | **violated: N1** | §6.1, **checked** |
| 2 | B | the policy purge target is at or above the scheduled one | **violated** | holds | Engine bug fixed by d3e8d70e (2026-10-18), **checked** |
| 3 | B | the log holds an id at `purge_end - 1` | scope restriction | same | `purge_batch_size >= 1`; `validate` accepts 0 (N2); **proved** 2026-12-05 (§9), with no configuration premise |
| 4 | B | a membership entry from the leader lies above the effective one | derived from F-O1 | same | §6.8; **proved** 2026-12-05 (§9), from row 26 |
| 5 | B | the snapshot-conflict cut is at or above the purged prefix and the committed membership | derived from F-O4 | holds | §6.8 |
| 6, 7 | B | snapshot io ≥ accepted io; snapshot ≥ apply and snapshot cursors | discharged | discharged | `following_handler/mod.rs` |
| 8 | B | a snapshot membership with the committed id is the committed membership | derived from F-O2 | holds | §6.8 |
| 9 | B | `append_membership` runs on a leader in its membership | **violated** | **violated** (asserts removed) | #2169, #2196; now finding row 5, **checked** |
| 10 | B | the leader's new membership entry lies above the effective one | holds | holds | the entry goes at last + 1 |
| 11, 22, 27 | S | progress updater keeps ids; clock reorder keeps ids; truncation keeps `wf` | holds | holds | structural; 11 **proved** 2026-10-31, 22 and 27 **proved** 2026-12-05 (§9) |
| 12, 21 | B | the commit rule (leader; follower) | holds | holds | `min` with the accepted id keeps the follower's commit in its own log even under F-O1 |
| 13 | K | every progress target is a node of the effective membership | holds | holds (default `Membership`) | the membership type is pluggable on main; **proved** 2026-12-05 for the port's `Membership` (§9) |
| 14, 15, 16 | B | `searching_end` ≤ next index; `next_send` non-empty; matching moves the right way | holds | holds | #2120's fix predates the pin |
| 17 | K | a client batch holds at most one membership entry | holds | holds | callers build only `Payload::normal`; 2026-12-05 a precondition of the write path, no longer a call (§9) |
| 18 | K | the quorum-loss probe interval is non-zero | scope restriction | same | `Raft::new` never calls `Config::validate` |
| 19, 20 | B | the log has an id at the purge index; the purge target is at or above the scheduled one | **violated** | holds | the #2177/#2222 restart state |
| 23 | K | voters are nodes of the membership | holds | holds | **proved** 2026-12-05 (§9) |
| 24 | B | a pre-vote winner is still a member | holds | holds | **proved** 2026-12-14 (§9): `Engine::round_member`, a clause of `Engine::wf`; the sequence recorded on 2026-12-05 does not reach it false on upstream (two Engine tests) |
| 25 | B | a conflict lies above the purged prefix and the committed membership | derived from F-O1 | same | §6.8; stays (§9) |
| 26 | B | the batch continues the truncated log | derived from F-O1 | same | §6.8; **proved** 2026-12-05 (§9), from row 25 |

## 4. Rows 28–60 and the finding rows

| Row | Kind | Contract | Pin | Main | Evidence |
|---|---|---|---|---|---|
| K28 | K | a vote request leaves after the vote IO, which follows earlier log IO | holds | holds | write IO serialized, `save_vote` durable on return, commands run in order |
| K29, K32, K36, K44, K47 | K | network inputs are well formed (vote and append requests and replies, `HigherVote`, snapshot requests) | holds | holds | RaftCore passes them unchecked; honest peers assumed. K36 contains K2 (scope restriction) |
| B30, B33 | B | static voters; a batch holds no membership entry | discharged | discharged | |
| B31 | B | an election winner holds a log | holds | holds | still trusted (`engine_impl.rs:1234`), contrary to the doc; **proved** 2026-12-14 (§9) |
| S34 / K34 | S/K | the matching updater; a success names a log id this leader sent | holds | holds | S34 is still trusted (`replication_handler/mod.rs:302`), contrary to the doc |
| K35 | K | a flushed log io of this leader names an id of its log | holds | holds | |
| B37 | B | request content at or below this node's commit is its log | violated (F-O2), derived (F-O1) | derived (F-O1) | §6.8 |
| B38 | B | at the accepted io's vote, content up to the accepted id is its log | violated (F-O2) | holds | |
| B39 | B | the request's commit lies in one log with the accepted id | violated (F-O1) | violated (F-O1) | #2245 |
| B40 | B | request ids lie in one log with the cluster commit | open | open | settle by extending the F-O1 witness |
| K41 | K | the restart rebuilds the certificate's state | **violated** (#2177, #2222) + scope restriction | holds within scope | §6.6, **checked** |
| K42, K45 | K | the restart and `refresh_server_state` membership and vote | scope restriction | scope restriction | a restarting learner is outside |
| K46 | K | a built snapshot lies at or below the commit | holds | holds | |
| B47, B25, S43 | B/S | the snapshot lies in one log; the conflict point; the conflict updater | holds | holds | S43 **proved** 2026-12-14 under K8, now a stated premise (§9) |
| K48 | K | ReadIndex and a monotone clock | scope restriction (LeaseRead) | same | there is no default; the caller picks per read |
| K49 | K | the credited time is the answered RPC's | violated (F-O3) | violated (F-O3) | #2246 |
| K50, K52, K53, K57, K58 | K | read queue; commit channel; log reader; one leader state per request; heartbeat shape | holds | holds | main's new `.await` in `next_request` comes after the request is built |
| B51 | B | a self quorum means a one-node universe | **false, upstream correct** | same | §6.4, fixed; **proved** 2026-12-05 (§9) |
| K54 | K | `get_membership`: the committed one is the earlier of the last two | **too narrow** | same | §6.5, fixed |
| B55, B56 | B | the proposed membership is well formed; its quorums meet the active one's | holds (K1 aside) | holds for the default type | |
| B59 | B | the leader's cluster commit lies within its local commit | derived (F-O1, leader variant) | same | |
| K60 | K | the fixed stream reads the commit first | the premise is F-O1 | same | |
| finding rows 1, 2 | | the restored leader's sent and committed entries are durable | violated (F-O2) | holds (#2236) | deleted on `openraft-fix` (2026-11-02): #2236 ported, no resume |
| finding row 3 | | the stream commit is the stream leader's | violated (F-O1) | same | deleted on `openraft-fix` |
| finding row 4 | | `change_membership` refines or has the barrier | violated (F-O4) | holds (#2194) | |

## 5. Host contracts K1–K13

| Row | Contract | Pin | Main | Note |
|---|---|---|---|---|
| K1 | a static universe | scope restriction | same | the O8 form covers any finite run; adding a node id outside the universe is outside |
| K2 | exactly one node calls `initialize` | scope restriction | same | the docs allow several nodes with the same config |
| K3a, K4 | a flush is reported only after durability | holds | holds | #2118, the one breach, was fixed before the pin (#2133) |
| K3b | commands run in order, except postponement | holds | holds | |
| K3c | entries in (applied, upto] stay readable until applied | **violated** (#2116) | **violated** (#2247, #2248) | closed by #2249 after b49795b7 |
| K3s | a snapshot install is reported only once durable | open | open | the trait asks only that the snapshot be "saved" |
| K5 | the replication stream (retired; now K53/57/58/60) | commit clause violated (F-O1) | same | |
| K6 | a monotone clock | holds | holds | |
| K7, K8 | `enable_leader_restore` on; `allow_log_reversion` off | scope restriction (defaults inside) | same | main replaced the direct resume (#2236); K7 dropped on `openraft-fix` (2026-11-02) with #2236 ported. K8 is stated in the code since 2026-12-14: `EngineConfig::no_reversion`, required by `handle_notification`, and `!allow` in `allow_next_revert` (§9) |
| K9 | LeaseRead out of scope | scope restriction | same | LeaseRead is a supported policy |
| K10 | a transfer-induced election checks voter status | holds in practice | the voter wording fails | a learner target campaigns on main |
| K11 | SaveVote finishes before the next command | holds | holds | the executor enforces it given the storage contract; the old "nothing enforces it" note is corrected |
| K12 | — | — | — | cited at `roadmap.md:127`, never defined |
| K13a | the saved commit covers superseded configuration entries | discharged (S9) | | |
| K13b | a resuming leader's saved commit is its own | violated (F-O2) | holds (#2236) | |
| K13c | the rebuilt committed id lies in the durable log | **false, upstream by design** | same | §6.6 |

## 6. The items in detail

### 6.1 N1 (F-O5): a snapshot below a higher-term tail (row 1)

`LogIdList::purge` (`engine/log_id_list.rs:283`, the same at the pin and on main) asserts, when a snapshot purge
reaches past the log's end, that the snapshot's id is greater than the last log id:
`debug_assert!(Some(upto) > self.last())`.

Log ids compare by leader first. So a snapshot whose last included entry belongs to an older term, and which
reaches past an uncommitted entry of a newer term, is smaller, and the assertion fails. A run like Raft's Figure 8
reaches that state (`findings.md` F-O5 has the steps):
- a follower holds (4,1,9) committed and an uncommitted (5,2,10) from a deposed term-5 leader;
- term 4's entries through (4,1,2000) are committed later by a term-6 leader;
- a term-7 leader whose snapshot ends at (4,1,2000), and which has purged past index 10, sends that snapshot.

This needs the term-4 leader to have appended more than `max_in_snapshot_log_to_keep` (1000 by default) entries past
index 10 before losing leadership.

`FollowingHandler::install_full_snapshot` lets the install through:
- its only guards are "snapshot > local committed" and "the index is greater than the committed index";
- the follower has no entry at index 2000, so nothing is truncated.

The purge then asserts (4,1,2000) > (5,2,10), which is false. With debug assertions enabled the core panics. Without
them, the purge clears the log, which is the correct outcome.

Upstream's tests cover only a snapshot from a higher term (`test_install_snapshot_advance_last_log_id`), and no
issue reports this.

**Status:** witnessed (2026-10-31) by an Engine unit test on main b49795b7:
- patch `scripts/bench/openraft/witness/upstream/n1_install_snapshot_test.patch`;
- runner `run_n1.sh`, which runs it in a debug and a release build.

The debug build panics at `engine/log_id_list.rs:283:13` with `assertion failed: Some(upto) > self.last()`. The
release build passes, with the log replaced by the snapshot. The test builds the follower's state directly; the run
that reaches that state is argued above, not run end to end. Recorded as F-O5 in `findings.md`. Fixed in the port by removing the assertion; row 1 is gone and the path verifies
without it (`fixes.md`). Issue draft: `reports/upstream-drafts/openraft/03-snapshot-below-uncommitted-tail.md`.

### 6.2 Row 2: an Engine bug the proof could not see

Upstream commit d3e8d70e (2026-10-18, "never move a scheduled purge back", found by upstream's turmoil fuzzer)
fixes `schedule_policy_based_purge`. It could schedule a purge point below the one already scheduled, which fails
a debug assertion and moves the purge back in release.

The bug is in the pinned Engine. The proof did not flag it, because row 2 trusts exactly the fact the bug breaks.

### 6.3 Row 9: a leader outside its membership (#2169)

`ReplicationHandler::append_membership` asserted, in debug builds, that the caller is a leader in its membership.
A leader that the membership in force no longer contains still reaches it, e.g. by `change_membership` from a
joint config.

Upstream judged the behavior legitimate and removed the two assertions (#2196). Row 9 trusted the assertion's fact.
It is now finding row 5, marked as not a trusted assumption (351dd942).

### 6.4 B51: a self quorum is not a one-node universe

The read path's fast case, `is_self_quorum` (the read clock's one voter is the leader), was trusted to mean that the
universe is this node alone. After a membership change from {1,2,3} to {1}:
- `rebuild_progresses` gives the clock the single voter 1;
- the ghost universe is still {1,2,3}.

So the row was false and the proof assumed a falsehood. The lemma's conclusion, that the leader's own
acknowledgement is a quorum, stays true.

Restated as `self_conf`: the active configuration is this node, and the outgoing one is empty or this node.
`lemma_self_quorum` reads it (351dd942).

It was still trusted, because no `VecProgress` invariant tied `voter_count` and the first entries to the quorum
set's voters. Proved on 2026-12-05 with such an invariant, `voters_ok` (§9).

### 6.5 K54: restarts after an applied membership change

K54 required the restored committed membership to be the earlier of the last two. Upstream's `get_membership`
returns the applied membership twice whenever no membership entry follows the applied index. That holds after any
applied `add_learner` or `change_membership`, so every such restart fell outside the restart theorem.

Widened (351dd942):
- **Port:** `restart_mem_ok(commit)` admits both forms. `get_initial_state` re-applies the log to the commit before
  `get_membership`, so the applied index is the commit.
- **Spec:** the eager `LRestart` takes the same value (`restart_conf_committed`, S9 §4f).
- **Proof:** `lemma_cc_restart` proves the new case from `ServerCommitPrefix`.

### 6.6 K41 and K13c: the restart contract

At the pin:
- `get_initial_state` purged past an older snapshot (PR #2177, 0631ec4a).
- It accepted a state machine behind the purged logs (#2222, 0c66f774).

Both broke K41's "the rebuilt state lies in the durable log" (rows 19 and 20 with it). Both are fixed on main.

K13c (derived, not reproduced) is a third window that K41 does not list.
- A follower submits entries without flushing them, learns their commit, and applies them.
- A state machine that persists in `apply()` keeps them; the crash loses the log tail.
- The restarted node's commit then lies past its durable log.

Upstream allows this by design: the entries are committed on a quorum (`log_pointers.md`). Our restart theorem
excludes it.

### 6.7 N2: `purge_batch_size = 0`

`Config::validate` accepts 0. With nothing purged and a snapshot below `max_in_snapshot_log_to_keep`,
`calc_purge_upto` computes `purge_end - 1` at 0. That is an underflow panic in debug builds and harmless in release.

The port's `sub_sat` hides the difference. Minor; not reported.

### 6.8 Derived cascades of our findings

These follow from a finding's run and were not reproduced:
- **F-O1, membership entry at index 9.** Make F-O1's applied entry X a membership entry. The follower then commits
  it as its committed membership, and the term-3 leader's conflict at index 9 asks it to truncate below that. This
  breaks rows 25, 26 and 4.
- **F-O2 with membership entries.** It breaks row 8.
- **F-O4's first-term `change_membership` with a whole-log-purged leader.** It breaks row 5 at the pin.

## 7. The reverse pass: upstream host bugs, June–October 2026

There are 32 host-code defects in the window.
- **7 violate a recorded contract:**
  - K3c, twice: #1761, #1780;
  - K53, as it read then: #1795;
  - K10: #1805;
  - the membership-configuration row: #1949;
  - K49's order clause: #2120's host half;
  - K41: #2222.
- **25 are uncovered, and outside the method:**
  - 18 liveness or performance bugs, e.g. #2230's channel deadlock;
  - 2 client-semantics bugs (#2095, #1825);
  - 3 executor or storage-helper crash/stall bugs (#2170, #2177 part 2, #2188);
  - 2 example-store bugs (#1999, #2183).
- **No bug breaks safety while meeting every row.**

Two rows hold only because of a fact we never wrote down:
- **K53 asks more than openraft's reader contract.** The reader may leave out purged entries at the start of a
  range. K53 quietly assumes that a stream never asks for a range at or below the store's purge point. #1795 broke
  exactly that. Split it into "the store returns what it holds" and "the range starts above the purge point".
- **The host writes Engine state between entry points.** These writes are `submit` on the log, apply and snapshot
  cursors, and `disable_lease`, and no row lists them. The refinement is unaffected only because `inv` reads
  neither the cursors nor the lease. #2170 shows the writes can break openraft's own `flushed ≤ submitted`. A K row
  should name the fields the host may write.

## 8. Changed, and left to do

**Changed in 351dd942:**
- B51 restated;
- row 9 turned into finding row 5;
- K54 widened, in the port, the spec and the proof;
- the docs now say which rows are still trusted (`coupling.md` §3 and §10, `port-audit.md` §10.2, the K11 note).

The touched modules verify (95 + 244 items, 0 errors, 0 trigger notes).

**Left:**
- **N1 (F-O5):** decide on reporting (witnessed; no upstream issue).
- **The 25 trusted O3 rows:** discharge each by adding its fact to the handler's precondition and proving it at the
  carrier from `inv`, as the coupling already argues for rows 4, 21 and 25–27.
- ~~**B51:** a `VecProgress` invariant would let the row be proved.~~ Done 2026-12-05 (§9).
- **K13c:** list it as a third lossy window, or widen `LRestart` to an applied prefix.
- **K53:** the split above.
- **A K row for the host's writes to Engine cursors.**
- **K12:** define it, or fix the reference at `roadmap.md:127`.
- **B40:** settle it with an extended F-O1 run.

## 9. Discharging the O3 rows (started 2026-10-31)

The rows the coupling argues turned out to need invariants it never stated. Most of these invariants are upstream's
own debug-time checks, `RaftState::validate`, which the port marks `external` and so never proved.

**Rows 19 and 20: proved.** `snap_in` gains two clauses from `validate`:
- the scheduled purge target is a log id of this log, and nothing is purged before a target is scheduled
  (`last_purged_log_id <= purge_upto`);
- the target is at most the snapshot (`purge_upto <= snapshot_last_log_id`).

`purge::lemma_purge_index` proves both rows from them, and the two `boundary_row` calls are gone.

The clauses hold on every entry point with two exceptions:
- **K row 46** gains "a built snapshot is not behind the scheduled purge target". The state machine's applied state
  never is; upstream #2222 broke this at the pin.
- **The restart contract (K41)** asks the same of the rebuilt state. `get_initial_state` sets the target to the
  last purged id.

`ghost_snap_stale` and `establish_leader` needed a one-line hint each to stay within the default rlimit, and
`ghost_vote_req` one to stay within its `rlimit(200)`. The K row 54 widening (351dd942) put the spec lemma
`lemma_lotl_same_leader` over its limit; it now hides `restart_conf_committed`, as it already hid
`accepted_after_step_aside`. Gate at 3576edc5 (2026-10-31): format, lint, test, mako and drift pass; the whole crate
7,206 verified, 0 errors, 0 trigger notes (verus-1018); the raft-rs, kad and timely audit surfaces match their
indices.

**Rows 12 and 21: proved.** `commit_ok` compares the new commit with the effective membership's log id in log-id
order, so it needs the membership's log id to be this log's. `mem_ok` tied the membership to the log by index and
content only. A new invariant clause, `mem_ids_in`, closes the gap: the effective and committed memberships' log ids
are held at their indices, at or below the purged index (a snapshot's), or at index 0. It is kept by:
- the leader's append (`lemma_append_mem_ids`); `leader_append_entries` now states that the batch is at the
  leader's own id;
- the follower's accept (`lemma_acc_mem_ids`); the conflict is past the commit, so past the purged id;
- the restart: K row 54 gains "the rebuilt memberships' ids are read from the log".

With it, `lemma_commit_ok_here` derives `commit_ok` for a new commit that is a log id of this log at or above the
commit:
- **Row 21 (the follower):** `update_committed` now requires `commit_ok`, and the carrier proves it.
  `lemma_learn_lc` is the pre-step half of `lemma_learn_facts`, factored out so the carrier can use it before the
  call.
- **Row 12 (the leader):** `lemma_commit_guard` now states what it already proved about the granted id.

`update_local_committed` asks for `commit_ok` only for a commit that moves. Whole crate 7,211 verified, 0 errors,
0 trigger notes (verus-1018).

**Row 2: proved, with upstream's fix ported.** Row 2 was false at the pin: the Engine bug d3e8d70e fixed on
2026-10-18 (§6.2). The fix makes `schedule_policy_based_purge` update the target only when it lies above the
scheduled one. Ported as `[fix, B row 2]`, it lets `update_purge_upto`'s precondition (the target never moves
back) verify without the row.

Negative control: with the pin's unconditional update and without the row, the verifier rejects that
precondition. Had row 2 not been trusted, the proof would have flagged the bug. We checked this after the fact,
knowing the bug from upstream.

**Row 10: proved.** The leader's new membership entry must lie above the effective one, by index and in log-id
order. These are upstream's two `debug_assert!`s in `MembershipState::append`.
- The index half follows from `mem_ids_in`.
- The log-id half needs the effective membership's leader to be at most the vote's. That held for a membership
  in the log (its shadow log term is at most the current one), but not for one from a snapshot or the
  initialization entry.

`id_in` is strengthened:
- a snapshot's membership id is at most the purged id in log-id order;
- the index-0 entry is of term 0.

The purge and the install keep the strengthened clause (`lemma_id_in_purge`: below the new purged id means at
most it, one log). K row 47 gains "the snapshot's membership id is at most its last id, of term 0 at index 0":
the state machine's applied membership.

The chain:
- `lemma_eff_below_vote` derives `eff_below_vote` from `mem_ids_in`, in the leader-id order (no universe needed);
- `leader_append_entries` requires it for a membership payload;
- `append_membership` requires the entry above the effective id, which proves the row.

Whole crate 7,213 verified, 0 errors, 0 trigger notes (verus-1018).

**Rows 11, 14, 15 and 16: proved.** Rows 11 and 16 (and S row 34) were trusted because the progress updater is a
returned `&mut` handle: the verifier lost what it wrote. Verus's prophecy operator `final` now specifies the handle
(`new_updater`, `Updater::new`, `update_matching`, `update_conflicting`), so the caller sees the entry's id, matching
and search window after the update.

- **Row 14** (`searching_end` at most one past the log's last index, upstream's `next_send` debug check) is a new
  clause of `Leader::wf`, `ends_ok`. A fresh entry starts there; an acknowledgement moves the window to one past an
  id of the log (`lid_in`); a conflict only lowers it; the vector's reorderings keep the entries.
- **Row 15** (the probe range is non-empty) needs row 14 and two more facts, together `RaftState::probe_ok`:
  nothing is purged past the scheduled target (upstream's `validate` check `last_purged_log_id <= purge_upto`),
  and the log's leaders do not decrease. The invariant gives `probe_ok` (`snap_in`, `log_mono`, `log_ids_agree`);
  a leader's append keeps it; the become-leader chain and the write path pass it down to `next_send`.

S row 34 (the updater at the acknowledgement site) is proved the same way. One large lemma,
`lemma_append_coupled`, ran out of resources once `Leader::wf` had the new clause; its final invariant check is now
split into three `assert ... by {}` queries (no rlimit change). Whole crate 7,217 verified, 0 errors, 0 trigger
notes (verus-1018).

**Rows 22, 23 and B51: proved (2026-12-05).** Rows 23 and B51 each needed an invariant that upstream checks and the
port never stated; row 22 needed a postcondition.

- **Row 23** (a voter is a node of the membership). `mem_wf` gains `voters_noded`: upstream's `ensure_voter_nodes`,
  the third check of `Membership::ensure_valid`. Every membership the invariant holds is `mem_wf`, so
  `RaftState::lemma_voter_member` gives the row for the effective membership. The three calls are gone:
  - the election reads its own `is_voter_in_effective_or_committed` check, which now has a postcondition;
  - `VoteHandler::accept_vote`, `update_vote` and `update_internal_server_state` take `voter_noded(config.id)`, and
    the Engine's callers prove it from the invariant (`lemma_inv_voter_member`).

  The inputs that hand in a membership now state the check as well, since they say `mem_wf`: K rows 36 and 47 (a
  membership entry or a snapshot's membership from the network), K row 54 (the restart's rebuilt memberships) and
  B row 55 (the proposed membership; upstream's `change_membership` builds it through `ensure_valid`).
- **B51** (a single voter: the active configuration is this node, the outgoing one empty or this node).
  - `QuorumSet` gains `ids_spec`, its voters as a set, and `ids` is specified against it. The two `ids` loops got
    iterator labels for their invariants (T3, `port-audit.md` §23).
  - `VecProgress::voters_ok`: the voter prefix holds exactly the quorum set's voters. `Leader::wf` requires it of
    the read clock. `new` and `upgrade_quorum_set` establish it: a fresh entry carries the id it is made for, and
    the sort is a permutation. `update_at` and `increase_to` keep it: a rotation stays within the prefix.
  - `is_self_quorum` is specified. `Engine::lemma_self_conf` derives `self_conf` from it: the one voter is the
    quorum set's only voter; the quorum set is a copy of the effective membership (`qs_inv`); that membership's
    configurations are non-empty (`mem_wf`); so each of them is this node alone.
- **Row 22** (the read clock keeps the target's entry when the leader's own entry moves). `update_at` and
  `increase_to` now ensure `ids_kept`: every id before is the id of an entry after. A rotation keeps every entry
  (`lemma_rotated_members_all_back`); setting a progress keeps the ids in place. `update_clock` reads it after its
  first increase.

**Rows 3, 13, 17 and 27: proved (2026-12-05).** Same day, same branch.

- **Row 3** (the log holds an id at `purge_end - 1`). `update_snapshot` now says that a `true` answer leaves a
  snapshot id (`None` is below every id, so only a newer, real id replaces the old one). `calc_purge_upto` and
  `schedule_policy_based_purge` require the state's invariant parts `snap_in` and `has_room` and that snapshot id.
  The index then lies at or past the purged id (the batch check) and at or below the snapshot, which the log holds
  or has purged (`low_in`). No configuration premise is needed: with `purge_batch_size = 0` the batch check still
  keeps the index at or past the purged id. The N2 underflow (`purge_end - 1` in the assertion's message) is never
  evaluated, since the assertion is proved.
- **Row 13** (every progress target is a node of the effective membership). `rebuild_replication_streams` requires
  `entries_noded` of the leader's progress, and `get_node` and `learner_ids` are specified. The progress is built
  in one place, `VecProgress::new_from`, which now ensures `ids_from`: every entry carries a voter id of the quorum
  set or one of the learner ids it was given (its learner loops got iterator labels, T3). The three callers each
  show the targets are nodes:
  - `RaftState::new_leader` and `rebuild_progresses` count a copy of the effective membership and pass its learners;
    the effective membership's voters are nodes (`voters_noded`, row 23's clause, from the invariant through
    `lemma_inv_voter_member`, or after a membership append from B row 55's `mem_wf`).
  - `establish_leader` builds the leader from the candidate. `candidate_wf` gains a clause: the candidate's learners
    are nodes of the membership it counts. `new_candidate` establishes it; `grant_by` now says it leaves the
    learners alone.
- **Row 17** (a client batch holds at most one membership entry) is now a precondition of
  `LeaderHandler::leader_append_entries` and of `CoreProtocol::write_entries`, the loop invariant it already was. The
  callers in `verus!` pass a single payload; `Node::write_entries` is outside `verus!`, so its host bears the clause.
  The row is now a K row at the client boundary.
- **Row 27** (truncating the log keeps the state invariant). `truncate_logs` and its three callers (`append_entries`,
  `ensure_log_consecutive`, `install_full_snapshot`) require `probe_ok` and room below `u64::MAX`; the Engine has both
  from the invariant (`lemma_inv_probe_ok`, `has_room`). After the cut, the last id is one the log held before, at
  a lower index, so its leader is at most the old last id's (`probe_ok`'s leader order), which is at most the vote.

Whole crate on 67a14ea7 (verus-1018, default rlimit): 10,882 verified, 0 errors, 0 trigger notes. Gate on 7d265539
(docs only above 67a14ea7) green: rolling 10,882/0, 0 trigger notes; mako 413/0; format, test, lint pass; drift
passed on a rerun (the first run lost a race in the shared cargo registry, `clap_builder`'s `.cargo-ok`).

**Rows 26 and 4: proved (2026-12-05).** Same branch. Both rest on row 25, which stays trusted (see below).

- **Row 26** (the batch after the conflict point continues the truncated log; upstream's `debug_assert!`s in
  `do_append_entries`). `coupling/follow.rs`, `lemma_conflict_continues`:
  - The id right below the conflict (the prev, or the batch entry before the conflict) is present, and the request
    agrees with this log where this node must know it (B row 37, `ids_agree_at`). The conflict lies above the commit
    and above the purged id (row 25). So that id is this log's id at its index (`lemma_present_held`), the cut log
    ends exactly there, and the conflict entry is the next one, above it.
  - After the cut, the effective membership lies below the conflict (`lemma_cut_eff`): a cut-away effective entry
    reverts to the committed one, which row 25 puts below the conflict. In the log before the cut it is at most the
    cut log's last id (`probe_ok`: the log's leaders do not decrease), or it is the initialization entry, at term 0.
    Every batch entry from the conflict on has a leader at least the conflict entry's (`lemma_batch_leaders`).
  - `append_entries` now requires what the request already promised: K row 36's consecutive indices, its
    `u64::MAX` bound and terms above index 0; B row 37's agreement; the first entry's leader at least the prev's.
    It also requires the prev's presence (`ensure_log_consecutive`'s answer) and the invariant's commit and
    membership clauses. `Engine::handle_append_entries` passes them.
  - Index 0 needed two new invariant clauses. The initialization entry (index 0) is outside the view, so `lid_in`
    admitted a commit at index 0 over an empty log, and `id_in` an effective membership there. In either state the
    row is false, and so are upstream's assertions: an entry at index 1 does not continue an empty log, and an
    entry at index 0 does not lie above a membership at index 0. `commit_in` and `mem_ids_in` now say that the log
    then holds index 0 or has purged (`zero_held`), as `acc_ok` already said of the accepted id. The restart's
    rebuilt state must meet them too: they join K row 41's coupling clauses (`commit_in`) and K row 54
    (`mem_ids_in`). A store that kept a commit or a membership at index 0 has the entry or a purged id.
- **Row 4** (a membership entry from the leader lies above the effective one). `append_membership` requires the
  batch's consecutive indices, which `do_append_entries` has. The first membership entry lies above the effective
  membership by row 26's last clause. The second lies above the first, since the batch ascends with consecutive
  indices (`lemma_batch_leaders`).
- **Row 25 stays.** Its purged half could be proved from the invariant (a conflict lies above the commit, and the
  purged id at or below it, `commit_in`). Its committed-membership half cannot. The committed membership is the second-to-last
  configuration entry of the log (`mem_ok_log`), which may lie above this node's commit. That a conflict never cuts
  it needs "an entry the cluster committed is in every later leader's log", which only B rows 37 and 47 carry, and
  only at or below this node's own commit. Rows 5 and 8 (the snapshot-side rows) are the same.

Whole crate with rows 4 and 26 on d6b6384e (verus-1018, default rlimit): 10,888 verified, 0 errors, 0 trigger
notes. Gate on d6b6384e green: rolling 10,888/0, 0 trigger notes; mako 413/0; format, test, lint, drift pass. The
`commit_in` clause pushed `ghost_learn_commit` past its rlimit (120); it now hides `commit_in` and carries it over
with `lemma_commit_in_frame` (the commit step changes neither the log nor the apply progress), with no rlimit change.

**Row 24 stays, and looks violable (2026-12-05).** The row says that a pre-vote round that reaches a quorum belongs
to a member (in the effective membership, or a voter of the committed one), which `elect` requires. openraft's tick
checks the membership before `pre_elect`; nothing checks it again when the pre-vote quorum is reached.
- The attempt: a clause of `Engine::wf`, "a pre-candidate that is not a leader is a member". A leader may be
  excluded: `do_elect` returns at once on a leader. Every membership change of a non-leader seemed to follow a vote
  update to another node's vote, whose `become_following` drops the round.
- It fails at the carrier's commit step. `RaftCore::handle_append_entries_request` runs `update_committed` after
  `handle_append_entries` whatever its outcome, so a request refused for its lower vote still moves the commit.
  The commit can commit the effective membership (the committed one becomes the effective one) with the round
  still open. The verifier rejected the clause there (`lemma_learn_post`), and at the accept and conflict steps,
  where the round is in fact closed but the lemmas do not say so.
- A sequence that reaches the row false, not yet witnessed: N is a voter of the committed membership only (the
  effective one removes it). N grants a vote to a candidate (its vote is no longer committed), its lease expires,
  and it starts a pre-vote round (`pre_elect` refuses only a live lease of a committed vote). A delayed
  AppendEntries from the earlier leader is refused for its lower vote, but its commit index is processed: the
  cluster commit at that leader's vote advances, the local commit with it (`local_commit_spec`: the accepted io is
  at that vote), and the removing membership becomes the committed one. N is no longer a member. The round reaches
  its quorum and `elect` starts a real election: a new term, a saved vote, vote requests to the new membership's
  voters. N cannot lead (`is_leading` reads the membership), so the effect is a removed node's disruption, the one
  pre-vote is meant to stop.
- Next: an Engine unit test that drives this sequence (as for F-O1), then the row becomes a finding row or a
  scope note. The code edits of the attempt are not kept.

**Row 24: the sequence does not reach it false (2026-12-14).** Two Engine unit tests on unmodified upstream at
the pin (49488dd5) drive the sequence above and its neighbour; both pass in debug and in release
(`scripts/bench/openraft/witness/upstream/run_row24.sh`, patch `row24_pre_vote_removed_voter_test.patch`; rustc
1.100.1). The tests call `Engine::append_entries` and then `RaftState::update_committed`, which is what
`RaftCore::handle_append_entries_request` does less the reply.
- The recorded sequence stops at its fourth step. The delayed request is refused and its commit step runs, but
  the local commit does not move. The vote that N granted replaced the accepted io by a vote io
  (`update_vote` calls `accept_log_io(IOId::new(vote))`), and `do_calculate_local_committed` returns nothing
  unless the accepted io is a log io of a committed vote. The 2026-12-05 note read the accepted io as still at
  the earlier leader's vote; it is not. N stays a voter of the committed membership, and the election that the
  quorum starts is one upstream allows (`is_voter_in_effective_or_committed`).
- The neighbour: N's vote is still the leader's, its lease has run out, the round is open, and the delayed
  request is the current leader's. It is accepted, the commit moves, and N is in neither membership. Accepting it
  ends the round (`update_vote` reaches `become_following` for a vote that is not this node's), so the responses
  that arrive later start nothing.
- Why no third way was found, by reading the code, not by proof. A non-leader's commit moves only in
  `update_committed`, and only when the accepted io is a log io whose vote is at least the cluster commit's. Every
  change of the vote resets the accepted io to the new vote with no log id; it gets a log id again from an
  accepted AppendEntries (which ends the round, and whose own commit step raises the cluster commit to that
  vote), from a snapshot (which ends the round, and whose log id is the new commit itself), or on a leader. A
  restart builds the accepted io from the stored vote, again with no log id.
- So the row is not a finding. It is still assumed: the clause of 2026-12-05 was rejected because the commit
  lemma does not carry the two facts above, that a refused request's commit step leaves the local commit where it
  was, and that an accepted one closes the round. A proof would add them to `lemma_learn_post` and the accept and
  conflict lemmas.

**Rows 31 and 43: proved (2026-12-14).** Two of the three rows about the code's own state that were left in
`coupling.md` §10. Row 31 followed from the invariant as it stood; row 43 needed K8 written down.

- **Row 31** (the winner of an election holds a log, which `ghost_become_leader` needs for the spec's
  `LBecomeLeader`). No invariant had to change. `RaftState::lemma_member_holds_log` (`coupling/member.rs`):
  - a campaigner is a node of the effective membership or a voter of the committed one (`candidate_wf`'s member
    clause);
  - a membership with a node or a voter is not the default one, so the effective membership has a log id
    (`mem_ok`: with no membership entry, both memberships are empty);
  - that id is the log's (`mem_ids_in`, rows 12 and 21's clause): held at its index, or at most the purged id, or
    the initialization entry's at index 0, which the log holds or has purged (`zero_held`, row 26's clause). In
    each case the log-id list has a key or a purged id, so `last_spec()` is `Some`.

  `Engine::lemma_inv_member_holds_log` states it under `inv_g1`; `establish_leader` calls it in place of the row.
  `coupling.md` §10 had expected "a `RaftState` invariant relating the membership's log id to the log ids": that is
  `mem_ids_in` with `zero_held`, both added for other rows.
- **Row 43** (after the conflict updater the entry keeps its id and its matching). The id half was proved with rows
  11 and 16. The matching half is true only with log reversion off: `Updater::update_conflicting` resets the
  matching to `None` exactly when the entry's `allow_log_reversion` or the configuration's is set and the conflict
  lies below the matching. Until now nothing in the code said the two flags were off (K8 was a scope note).
  - The updater now ensures: with both flags off the matching is unchanged; and the entry's flag is only ever
    cleared.
  - **The entry's flag** is an invariant, a new clause of `Leader::wf`: `Leader::no_reversion` (`no_revert` of the
    progress entries, opaque, as row 14's `ends_le`). A fresh entry has the flag off (`ProgressData::new`,
    `ProgressEntry::empty`, the two entry closures); `next_send`, the matching updater and the two stream loops
    leave it; the conflict updater only clears it; the vector's reorderings keep the entries
    (`lemma_no_revert_members`); `lemma_after_flush` and `lemma_after_ack` carry it. The one function that sets
    it, `ReplicationHandler::allow_next_revert`, now requires `!allow`. No verified function calls it, so the
    clause costs no step anything.
  - **The configuration's flag** is an external contract, stated by name: `EngineConfig::no_reversion()`
    (`!allow_log_reversion`). `ReplicationHandler::update_conflicting` requires it, `update_progress` passes it
    up, and the carrier's `handle_notification` requires it of its Engine's configuration: the host that builds
    the configuration owes it (`Config::allow_log_reversion` unset or `false`, the default;
    `verification-summary.md` §3, D14). It was not made a clause of `Engine::wf`: the configuration comes from an
    unverified constructor (`EngineConfig::new`), so the clause would be a premise on the fresh node all the same,
    and `wf` is revealed at about 150 sites, through which a clause about the configuration would have to be
    carried. A premise at the one entry point whose code reads the flag is the smaller change and hides nothing.

  With an entry's flag or the configuration's on, the row is false (the matching is reset): that is the K8 scope,
  unchanged.

Whole crate on eeb1220b (Verus 0.2026.12.11 with `--cfg vstd_hash_wf`, default rlimit): 13,270 verified, 0 errors,
0 trigger notes. Nothing else went over its limit with the new `Leader::wf` clause; no rlimit was added or raised.
The Python lints (`port_diff2_lint.py`, `ghost_fields_lint.py`, `io_boundary_lint.py`, `openraft_channel_lint.py`)
pass; the full gate (`scripts/ci_local.sh`) was not run on this branch. 20 calls of `boundary_row` are left (7 of
them protocol facts: rows 5, 8, 24, 25, 39, 47, 59).

**Row 24: proved (2026-12-14).** The last row about the code's own state. The call in
`Engine::handle_pre_vote_resp` is gone; the fact is a clause of the invariant, and the two facts the tests showed
(above) are now in the lemmas.

- **The clause.** `Engine::round_member` (`engine/engine_impl.rs`), a conjunct of `Engine::wf`: a node with an open
  Pre-Vote round that is not a leader is a node of the effective membership or a voter of the committed one. A
  leader is left out because its membership changes under an open round (it proposes and commits memberships, its
  own removal included). `elect` and `do_elect` now ask for the membership only of a node that is not a leader:
  `do_elect` returns at once on a leader, before anything reads it. `pre_elect` still requires the membership (the
  carrier's tick checks it), and it is where a round opens.
- **Accepted requests close the round.** `VoteHandler::update_vote` already ensured that a vote of another node,
  once accepted, leaves no pre-candidate. The accept step's and the conflict step's premises (`acc_req`,
  `conflict_req` in `coupling/follow.rs`) now say so (`mid.pre_candidate is None`), and `Engine::append_entries`
  proves it at both calls with no new proof text. The snapshot install's premises did not change: its lemma
  takes the Engine's `wf` after the install as a premise, and the handler proves it as before. These are the
  three steps of a node that is not a leader at which a membership is installed or cut.
- **A refused request's commit step moves no commit past the node's membership.** This is the step the
  2026-12-05 attempt failed at. Three additions carry it:
  - `inv_owed(v)`, the invariant between `append_entries` and the carrier's commit step, gains "a request at the
    current vote left no pre-candidate" (`v == vote ==> pre_candidate is None`). So with the round open the
    request's vote is strictly below the current one, and nothing is owed: `cc_vote_ok` holds, not its
    `owed` alternative.
  - `RaftState::cc_vote_ok` gains `commit_not_due` (`coupling/view.rs`): when the cluster commit is of the accepted
    io's own vote and the accepted io names a log id, the local commit is already at least the smaller of the two
    log ids, which is the value `do_calculate_local_committed` would return (`local_commit_spec`). The clause
    that was there covered only a cluster commit of a lower vote (the accepted id is within the commit). The new
    one is the fact the 2026-12-05 note missed: a commit step that finds the cluster commit unchanged computes
    nothing new. The commit step itself establishes it (the new commit is the greater of the old one and that
    minimum); a vote change resets the accepted io to one without a log id, where it holds trivially; the
    snapshot install keeps it (`lemma_snap_not_due` in `coupling/snap.rs`: the commit becomes the snapshot's id,
    and the accepted io is the snapshot's or one whose minimum was within the old commit). Every other step of
    a node that is not a leader proved it without help.
  - `Engine::lemma_learn_round` (`coupling/fcommit.rs`), called by `lemma_learn_post`: with the round open and no
    leader, the commit step keeps the node a member. If the cluster commit stays, it is of the accepted io's
    vote (`commit_not_due`: no move) or of a lower one; if it becomes the request's, the old one was at most the
    request's vote, which is below the accepted io's (the current vote, committed: a log io that names a log id
    is not the demoted vote's). In both lower cases the accepted id is within the commit by index (the older
    clause of `cc_vote_ok`), and so is the new commit, the smaller of it and the cluster commit's id
    (`lemma_learn_lc` now states `l.index <= a.index`; `lemma_learn_round_low` does the vote order).
- **One case does move the commit: index 0.** "Within the commit by index" leaves a commit that goes from none
  to the initialization entry's id (the invariant does not exclude an accepted id at index 0 with no commit; no
  run that reaches this case was looked for). The commit can then make the effective membership the committed
  one. It keeps the node a member all the same (`RaftState::lemma_member_commit_zero`, `coupling/member.rs`): the effective
  entry is then at index 0, so is the committed one if it has a voter at all, both read as the initial
  configuration (`mem_ok`), a well-formed membership with no outgoing configuration is a single configuration
  (`lemma_one_config`), and ranks are injective on the universe, so the two have the same voters.
- **The limit.** Two lemmas of the accept step that take the whole invariant and read none of this went over
  their limits with the two new clauses (`lemma_acc_log` at the default, `lemma_acc_mono_order` at its 20). Both
  now hide what they do not read (`commit_not_due`; `lemma_acc_log` also `cc_vote_ok`, `round_member` and the
  leader's and the wire's parts, as `lemma_acc_agree` already did). No limit was added or raised.
- **What the proof does not say.** It is the port's invariant, so it holds of the port under the port's premises
  (the host rows, B rows 37 to 40 at the request). `pre_elect`'s own premise, that the node is a member when the
  round opens, is the carrier's check and unchanged.

Whole crate on f72ae765 (Verus 0.2026.12.11 with `--cfg vstd_hash_wf`, default rlimit): 13,275 verified, 0 errors,
0 trigger notes (13,270 before, and five new proof functions). The Python lints (`port_diff2_lint.py`,
`ghost_fields_lint.py`, `io_boundary_lint.py`, `openraft_channel_lint.py`, `statematch_lint.py`) pass; the full
gate (`scripts/ci_local.sh`) was not run on this branch. 19 calls of `boundary_row` are left (6 of them protocol
facts: rows 5, 8, 25, 39, 47, 59).

**Status of the 27 O3 rows (2026-10-31; row 9 updated 2026-11-02, rows 3, 4, 13, 17, 22, 23, 26 and 27 2026-12-05,
row 24 2026-12-14):**
- **Proved:** 2 (with the ported fix), 3, 4, 6, 7, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 26, 27. Row 17
  is a K row at the client boundary (a precondition of the write path).
- **Gone:** row 1 (F-O5's fix removed the assertion it served); row 9, which had become finding row 5, deleted with
  upstream's fix #2196 for #2169, ported (`fixes.md`).
- **Still trusted:** 5, 8, 18, 25. Rows 5, 8 and 25 need the cluster-committed prefix in every later leader's
  log (above this node's commit), which no local fact gives; row 18 is a configuration check (`check_host`).

