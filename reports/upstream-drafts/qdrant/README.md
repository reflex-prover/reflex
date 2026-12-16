# Qdrant issue drafts (2026-11-09, extended 2026-12-16)

Drafts for qdrant/qdrant. **Posted 2026-12-16** (the user's decision, which lifts the hold of 2026-11-10): 04 is
qdrant/qdrant#12176, 02 is #12177, 03 is #12178, 06 is #12179, and 05 is a comment on #11696. 01 is not posted (fixed
upstream by #11569). Before posting, 02–06 were brought to `dev` 8c84cd48c (commit, line numbers; 02 and 03 no longer
refer to 01, and 02 names #11601 and #11679 as related), every test was rerun there (`rerun-2026-12-16.txt`: all
fail on `dev`; 05's test passes with its patch), and each got a **Verified version** paragraph that links the public
port. Each draft corresponds to findings in
`docs/ghost-log/qdrant/findings.md`.

**Checked on `dev` 826386851 (2026-12-16)** for 04–06, and `master` f3b7a4fba (1.20.4) by reading. 01–03 were checked
on `dev` 2cf6695c5 (2026-11-09); the planner has changed since (see "Status of 01–03" below). Our pin is 0dc965afc
(2026-11-03).

**Tests.** They are the CSM-level witnesses, with neutral labels and assertions of the right behaviour: each fails
on `dev`. `scripts/bench/qdrant/upstream_issue/run_all.sh` appends them to `tests/ops/transfer.rs` and runs them on
`dev`, then with each patch. `dev` now asks for rustc 1.100 (`QDRANT_DEV_TOOLCHAIN`), and the script takes the clone
from `QDRANT_REPO`. Output of 2026-12-16: `evidence-2026-12-16.txt`. Nothing was run on a cluster.

| File | Findings | What breaks | Priority |
|---|---|---|---|
| 01-deactivate-transfer-destination-replay.md | E1c | A failing transfer destination's deactivation, crashed after the abort, is rejected on replay: the transfer stays registered with its driver stopped. With a patch (#10887's fix applied to this path) | high (see status) |
| 02-destination-active-during-transfer.md | K1, L8, E1b (and E1's state) | A destination set Active during its transfer (shard snapshot recovery): removing, deactivating or aborting then leaves no Active replica; a second start registers a second record, and peers diverge on the abort; the source's deactivation is not replay-safe | high |
| 03-start-to-destination-in-transfer-state-replay.md | L9 | A start to a replica already in a transfer state (snapshot recovery's `ManualRecovery`) is rejected on replay after `RegisterTransfer` | low |
| 04-dropped-shard-keeps-its-transfers.md | K7, K3, K5 | `DropShardKey`, the finish of a scale-down and the abort of a scale-up drop a shard and leave its transfers registered. If the shard id is taken again, the old transfer's abort marks the new shard's replica `Dead`; a resharding transfer finished after its scale-down marks its destination `Dead`. `DropShardKey` needs no resharding | medium |
| 05-deactivate-scale-up-target-replica-replay.md | L14 | A comment for #11696, not a new issue: the same drop-then-replay rejection through `SetShardReplicaState(Dead)`, which the two PRs for #11696 do not touch. With a patch tried on the state machine (`upstream_issue/05_candidate.patch`) | low |
| 06-resharding-steps-without-active-replica.md | K4, K2 | A resharding transfer is not checked to go into the scale-up's new shard, and a scale-up's finish is not checked for an Active replica: both leave a shard with only a `Resharding` replica. Only an API caller's wrong step gets there | low |

**Posting.** Issues only, not PRs; 01 carries its patch. Post 01 first; 02 and 03 refer to it (`#DRAFT01` stands for
its number). 04 stands alone. 05 goes as a comment on #11696 while that issue is open. 06 last, if at all: it asks for
two validations, and Qdrant's own `test_resharding_state_transitions` issues K2's sequence and expects it to succeed.
Qdrant's contribution guide asks AI-assisted contributions to say so; each draft has a disclosure line.

**How the new ones were filtered (2026-12-16).** For each finding: is it still on `dev` (run), is it reported
(issue and PR searches, open and closed), can a cluster produce the operation sequence (read from the API handlers
in `src/common/collections.rs` and the transfer driver, not run), and what it costs.
- Resharding is behind `cluster.resharding_enabled` (off by default; the API answers "resharding is only supported
  in Qdrant Cloud"), and the resharding driver in the open tree is commented out, so every resharding step is an API
  call by an operator or a control plane. K2, K4 and K5 need such a caller to issue a wrong or early step; K3 needs
  an ordinary transfer to overlap a finish or an abort; K7 needs only `drop_sharding_key` during a transfer, on any
  cluster with custom sharding.
- Searches (terms such as `finish_resharding`, `plan_finish_transfer`, `plan_drop_shard_key`, "drop shard key"
  transfer, resharding transfer "dropped shard", `ReshardingStreamRecords` finish Dead, resharding "no active
  replica", `replay_after_crash_converges`, `SetShardReplicaState` resharding replay) found no report of K2, K3, K4,
  K5 or K7. For L14 they found #11696 (the removal) with PRs #11700 (closed) and #11709 (open), neither of which
  covers the deactivation. Nearby and different: #11618/#11621 (`DropShardKey` action order), #11784 and #11916
  (the destination replica's state in a resharding transfer), #11528 (a comment that notes K3's state).

**Not drafted:**
- L10 (a scale-up onto an existing shard) is fixed on `dev` and `master` by #11623 (28d79209a, 2026-11-25):
  `validate_resharding_target` rejects the start (W9 on `dev`: `start ok=false`).
- E1 is #10894 (open). L13 is #11696 (open).
- K6, L15, L16, L17 are observations, not bugs. L15 (an empty replica list) is now rejected too (#11623).
- L5 (node-local configuration in plans) is by design (`NodeContext`'s doc). L1 (the snapshot's index) is not
  reachable with the current single-threaded loop (`roadmap.md`, QD5).

**Status of 01–03 on `dev` 826386851 (2026-12-16; the drafts themselves are unchanged).**
- 01: its test now **passes** on `dev`. #11569 (a948d6ff4, merged 2026-11-17, for #11568) made
  `plan_set_shard_replica_state` abort with `skip_replica`, which is the state-machine half of the draft's patch;
  `fixes/e1c.patch` no longer applies. `Collection::set_shard_replica_state` still aborts with the default scope.
  The draft should not be posted as it is.
- 02: its five tests still fail on `dev`. #11601 (open, 2026-11-18) and PR #11679 report the removal of a transfer's
  source validated before the abort; read them against case 1 before posting.
- 03: its test still fails on `dev`.
