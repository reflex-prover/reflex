# Upstream issue drafts: what is reported, what is drafted, what is left out

This directory holds the bug reports we have written for the upstream projects. Nothing here is posted by
being here: a draft is posted only when a person decides to post it. This page is the index over all systems
as of **2026-12-16**, when every bug of `docs/verified-systems.md` without an upstream report was checked
again on the upstream project's current code. Each system's `README.md` has the details: the upstream commit
checked, what was run and what was only read, the searches for earlier reports, and the edits a draft needs.

The ids are the public ones of `docs/verified-systems.md`, except kube-rs's
KUBE ids, which are defined in the kube-rs case's [findings](https://github.com/reflex-prover/kube-rs-ported/blob/main/docs/ghost-log/kube/findings.md).

## How a bug was filtered

1. Is it still in upstream's current code? A bug fixed upstream is not reported.
2. Has anyone reported it? A bug with an upstream issue or pull request is not reported again.
3. Is it a defect that someone can reach: a remote peer, normal operation, an operator's API call, only a
   local configuration nobody would choose, only a misuse of the API? Could upstream call it intended?
4. What is the harm: a wrong result, lost data, a stall, a crash, or a departure from the specification with
   no effect?

A draft says "reproduces on <branch> <commit>" only where its test was run on that commit.

## Drafts ready to post

| System | Draft | Bugs | Priority | Before posting |
|---|---|---|---|---|
| raft-rs | `raftrs/03-removed-node-campaign-aborts.md` | R-07 | medium | **posted 2026-12-16: tikv/raft-rs#609** |
| raft-rs | `raftrs/04-campaign-after-unapplied-snapshot.md` | R-08 | medium | **posted 2026-12-16: tikv/raft-rs#610** |
| raft-rs | `raftrs/05-removed-leader-aborts.md` | R-05 | medium | **posted 2026-12-16: tikv/raft-rs#611** (an issue that links PR #584) |
| raft-rs | `raftrs/02-tikv-read-index-retry-reuses-context.md` | R-01, TiKV's side | medium | **posted 2026-12-16: tikv/tikv#20507** (rerun on TiKV master that day) |
| raft-rs | `raftrs/06-restart-applied-ahead-of-commit.md` | R-02 | low, optional | new line numbers |
| OpenRaft | `openraft/03-snapshot-below-uncommitted-tail.md` | OR-04 | medium | not to be posted (decided 2026-12-16); the draft is current for main a7aae613 |
| quinn | `quinn/03-receive-window-shrink-then-grow.md` | QUIC-05 | medium | **posted 2026-12-16: quinn-rs/quinn#3123** |
| quinn | `quinn/04-send-half-freed-before-accept.md` | QUIC-06 | low | **posted 2026-12-16: quinn-rs/quinn#3124** |
| delta-rs | `delta-rs/01-lost-response-on-version-0.md` | what upstream's fix of DL-01 leaves at version 0 | low | choose: an issue, or a review comment on PR #5140 |
| Qdrant | `qdrant/04-dropped-shard-keeps-its-transfers.md` | QD-07, QD-10, and a new finding (a dropped shard key) | medium | **posted 2026-12-16: qdrant/qdrant#12176** |
| Qdrant | `qdrant/02-destination-active-during-transfer.md` | QD-01, QD-03, QD-04 | high | **posted 2026-12-16: qdrant/qdrant#12177** |
| Qdrant | `qdrant/03-start-to-destination-in-transfer-state-replay.md` | QD-05 | low | **posted 2026-12-16: qdrant/qdrant#12178** |
| Qdrant | `qdrant/05-deactivate-scale-up-target-replica-replay.md` | QD-11 (comment on #11696) | low | **posted 2026-12-16: a comment on qdrant/qdrant#11696** |
| Qdrant | `qdrant/06-resharding-steps-without-active-replica.md` | QD-06, QD-09 | low, if at all | **posted 2026-12-16: qdrant/qdrant#12179** |
| Kademlia | `libp2p-kad/01-reply-matched-by-query-id-only.md` | KAD-01, KAD-02 | medium | **posted 2026-12-16: libp2p/rust-libp2p#6877** |
| Kademlia | `libp2p-kad/02-record-job-acts-on-stale-snapshot.md` | KAD-04 | medium | **posted 2026-12-16: libp2p/rust-libp2p#6878** |
| Kademlia | `libp2p-kad/11-disjoint-paths-lost-answer.md` | KAD-09 | medium | **posted 2026-12-16: libp2p/rust-libp2p#6879** |
| Kademlia | `libp2p-kad/03-wire-ttl-floors-subsecond-lifetime.md` | KAD-05 | low | **posted 2026-12-16: libp2p/rust-libp2p#6880** |
| Kademlia | `libp2p-kad/04-start-providing-succeeds-without-local-record.md` | KAD-07 | low | **posted 2026-12-16: libp2p/rust-libp2p#6881** |
| Kademlia | `libp2p-kad/05-put-quorum-counts-duplicate-destinations.md` | KAD-03 | low | **posted 2026-12-16: libp2p/rust-libp2p#6882** |
| Kademlia | `libp2p-kad/12-client-mode-peer-in-routing-table.md` | KAD-15 | low | **posted 2026-12-16: libp2p/rust-libp2p#6883** |
| Kademlia | `libp2p-kad/13-config-durations-panic.md` | KAD-10, KAD-11, KAD-12 | low | decide whether the security policy asks for a private report |
| Kademlia | `libp2p-kad/14-publication-after-stop-providing.md` | KAD-13 | low | **posted 2026-12-16: libp2p/rust-libp2p#6884** |
| smoltcp | `smoltcp/06-buffer-size-checks.md` | TCP-03, TCP-12 | low | see the note on smoltcp below |
| smoltcp | `smoltcp/07-rtt-sample-overflow.md` | TCP-01, with TCP-14 as its trigger | low | see the note on smoltcp below |

**smoltcp.** Its contribution rules bind issues to a policy on text written by language models: the text of a
contribution is to be written by a person. Our five issues of 2026-10-31 (#1231 to #1235) have no maintainer
reply. Drafts 06 and 07 are material for a report (locations, tests, output, patches), not text to paste, and
they are better held until the earlier issues get an answer.

**Qdrant.** Its contribution guide asks for a disclosure when a contribution is AI-assisted; each draft has
the line. The drafts were put on hold on 2026-11-10 and stay so until decided otherwise.

**kube-rs (2026-12-19).** Its AI policy forbids AI-written issue text and AI-generated commits, so
[`reports/upstream-drafts/kube/README.md`](https://github.com/reflex-prover/kube-rs-ported/blob/main/reports/upstream-drafts/kube/README.md) in the case's repository holds material for a report on KUBE-01 and KUBE-02 (locations, tests, output) and no drafts. The
live scenario of KUBE-01 was reported in #1280, without the effect on the store, and closed by a maintainer, so a
report has to answer that. KUBE-03 is
the subject of open, unreviewed kube-rs PR #2191. The port's four fixes are recorded on the same page; on 2026-12-20 it was decided
not to submit them.

## Not to be reported

| System | Bugs | Reason |
|---|---|---|
| TiKV | TX-01 (draft 01) | filed by someone else on 2026-12-16 as tikv/tikv#20498, proposing the same two changes; our program and tested patch were **posted there as a comment on 2026-12-16** |
| TiKV | TX-02 (draft 03) | filed the same day as tikv/tikv#20499; our program and tested patch were **posted there as a comment on 2026-12-16** |
| TiKV | TX-03 (draft 05) | filed the same day as tikv/tikv#20501, as a documentation task: upstream reads it as intended |
| TiKV | drafts 02, 04, 06 (not in the public list by themselves) | 02 is tikv/tikv#20497, and was #19864 before our search; 04's trigger is what #20501 proposes to forbid; 06's route was posted on pingcap/tidb#69833 |
| Qdrant | QD-02 (draft 01) | fixed upstream by qdrant/qdrant#11569 (2026-11-17) |
| Qdrant | QD-08 | fixed upstream by qdrant/qdrant#11623 (2026-11-25) |
| quinn | QUIC-01 (draft 01) | fixed upstream by quinn-rs/quinn#3012 (2026-11-27) |
| quinn | QUIC-04 (draft 02) | fixed by the same pull request, with our change |
| quinn | QUIC-02 | still present; needs a stream window near 2^62 and overflow checks; too weak alone |
| quinn | QUIC-03 | only tolerates a peer that exceeds the advertised limit |
| delta-rs | DL-01 | reported as delta-io/delta-rs#5086 (2026-11-17), fixed by #5094 |
| delta-rs | DL-02 | reported as delta-io/delta-rs#4982 (2026-10-30, before our search); fix in review as #5140 |
| Timely | TM-01 | reported as TimelyDataflow/timely-dataflow#824 (2026-10-23), fixed by #825, released in 0.32.0 |
| smoltcp | TCP-13 | a misuse of the constructor; the application reads back what it put in |
| smoltcp | TCP-14 | the documented behaviour of `Instant::now()`; kept only as the trigger in draft 07 |
| Kademlia | KAD-08 | a peer returned twice needs a routing key that differs from the local one in the last bit only |
| Kademlia | KAD-14 | the reported record is genuine and the trigger is narrow; needs rework before any report |
| Kademlia | KAD-06 | already upstream as libp2p/rust-libp2p#6728 |

## What this changes in `docs/verified-systems.md`

These rows have no upstream link there, and upstream now has a report or a fix: DL-01, DL-02, QUIC-01,
QUIC-04, TM-01, QD-02, QD-08, and TX-01 to TX-03. QD-11 is the mechanism of #11696 through another operation.
DL-02 was reported upstream before we searched, so it was not unknown. KAD-08's sentence ("return a peer more
than once") holds only for constructed keys. The page has not been changed.
