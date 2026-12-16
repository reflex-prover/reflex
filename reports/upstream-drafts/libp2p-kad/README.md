# libp2p-kad issue drafts (2026-12-16)

**Posted 2026-12-16** (the user's decision), after a rerun of every posted draft on master 7105dc9 that day (`rerun-2026-12-16.txt`: each draft's tests fail on the unmodified tree, and the crate's suite with the tests passes with the draft's patch): 01 is libp2p/rust-libp2p#6877, 02 is #6878, 11 is #6879, 03 is #6880, 04 is #6881, 05 is #6882, 12 is #6883, 14 is #6884. Each carries a **Verified version** paragraph that links the public port. 13 is not posted. 01 was posted without the measured frequency.

Drafts for libp2p/rust-libp2p, crate `libp2p-kad`. Nine drafts cover twelve of the fifteen
Kademlia bugs of `docs/verified-systems.md`; KAD-06 is upstream as PR #6728, and KAD-08 and KAD-14 are not
worth an issue (reasons below). The drafts were prepared in two parts, and each part keeps its own record:
files `01` to `05` are part 1, files `11` to `14` are part 2.

Suggested order over both parts: 01, 02 and 11 (medium) first, then 03, 04, 05, 12, 13, 14 (low).

## Part 1: KAD-01 to KAD-08

Drafts for libp2p/rust-libp2p, crate `libp2p-kad`. This part covers the public ids KAD-01 to
KAD-08 of `docs/verified-systems.md`; for these eight the public id equals the id in
`docs/ghost-log/libp2p/findings.md`.

**Checked on upstream `master` 7105dc9 (2026-12-11) on 2026-12-16.** Since our pin `4c083786`, `protocols/kad/src`
changed only in three one-line clean-ups (`handler.rs`, `kbucket/bucket.rs`, `lib.rs`) and in test set-up, none
in code the drafts cite. The cited line numbers were taken over from the check on c449090 (2026-10-27), and a
sample of fourteen was re-read on 7105dc9. The released crate is still 0.49.0; master is 0.50.0, unreleased.

**Origin.** The drafts are the ones of the unmerged branch `libp2p-kad-upstream-drafts` (8d522b09, 2026-10-31),
brought to current master, with three changes:
- the sections of rust-libp2p's bug-report form (Summary, Expected behavior, Actual behavior, Relevant log output,
  Possible Solution, Version), with ours inside them, and a step-by-step scenario;
- the tests assert the correct behaviour, so they fail on master and pass with the draft's patch (the earlier
  drafts asserted the faulty behaviour);
- no finding ids in the bodies, test names or labels.

**Tests and patches.** Each draft carries its tests and its patch, taken from
`scripts/bench/libp2p-kad/upstream_issue/` (`0N_*.rs`, `0N_*.patch`). `run_part1.sh CHECKOUT` runs each draft
alone: its tests on the unmodified tree, then the crate's library suite with the patch and the tests.

**Run on 2026-12-16** (master 7105dc9, rustc 1.98.1; `run-part1-2026-12-16.txt`):
- Unmodified master: the crate's 73 library tests pass. Every draft's tests fail as the draft describes
  (4, 4, 2, 1 and 1 tests).
- With each draft's patch, which applies to 7105dc9 unchanged: the 73 library tests and the draft's tests pass.
- Draft 02's swarm test depends on timing: it failed on master in 6 of 6 runs and passed with the patch in 6 of 6.
- Not re-run on 7105dc9: the alternative fixes that 02 and 04 describe and the two-PR split that 01 describes.
  They were run on master c449090 (2026-10-27), and the drafts say so.

| File | Public id | Internal finding | What breaks | Priority |
|---|---|---|---|---|
| 01-reply-matched-by-query-id-only.md | KAD-01, KAD-02 | KAD-01, KAD-02 | A reply is applied to whatever its query is doing. A dishonest peer's `GET_VALUE` reply for another key is reported as the record found, and a wrong `PUT_VALUE` echo meets the quorum. With honest peers, a bootstrap lookup takes a peer's reply to the previous lookup and drops the reply to its own request | medium |
| 02-record-job-acts-on-stale-snapshot.md | KAD-04 | KAD-04 cases A and D | The record job deletes a fresh record because its snapshot copy expired, and publishes a replaced or removed record, which overwrites the new value at other peers. Needs the jobs' query budget to be used up | medium |
| 03-wire-ttl-floors-subsecond-lifetime.md | KAD-05 | KAD-05 | A record in its last second is sent with `ttl = 0`, and the receiver keeps it for its own record TTL (48 h by default) | low |
| 04-start-providing-succeeds-without-local-record.md | KAD-07 | KAD-07 | `start_providing` returns `Ok` for a key whose provider list is full, but the node's own record is not stored, so it is never republished | low |
| 05-put-quorum-counts-duplicate-destinations.md | KAD-03 | KAD-03 | `put_record_to` with a repeated peer requires more acknowledgements than the query can collect and reports `QuorumFailed`. Local caller only | low |

**Posting.** In this order, as issues; each carries its patch. 03 mentions the open PR #6728, which changes what a
receiver without a record TTL does with such a record. 04 is an API-contract question: upstream ignores newcomers
to a full provider list on purpose (#5536), and the draft argues only about the node's own record and the `Ok`.

**Not drafted:**
- **KAD-02:** included in 01. It has the same cause as KAD-01 (a reply is matched to its query by `QueryId` only)
  and the same patch. It is case 3 of that draft, the one that needs no misbehaving peer.
- **KAD-06:** already upstream as PR #6728 (open, unmerged, last updated 2026-11-17).
- **KAD-08** (`ClosestBucketsIter` visits bucket 0 twice): the code is unchanged on 7105dc9 (`kbucket.rs`, lines
  428–443, read) and no upstream report exists. It is not worth an issue: a peer returned twice needs a peer in
  bucket 0, whose SHA-256 routing key differs from the local key in the last bit only. Our witness uses constructed
  keys. What is reachable is one extra visit of an empty bucket, which no public API can observe. The user decided
  on 2026-10-31 not to report it; the text is kept on branch `libp2p-kad-upstream-drafts` under `not-reported/`.
- **KAD-04, other cases:** case B (the provider job announces a provider that was stopped) belongs to the
  `stop_providing` draft of part 2 (public KAD-13). Case C (replaced provider addresses) was never ruled a
  violation.

**Duplicate search (2026-12-16).** GitHub issue and PR search in libp2p/rust-libp2p, open and closed, with 29
keyword sets (among them: `put_record_to`, `kad wrong record key`, `kad bootstrap same QueryId`,
`PutRecordJob`, `kad stale record`, `kad record ttl`, `record_to_proto`, `max_providers_per_key`,
`ClosestBucketsIter`), and the list of every issue and PR updated since 2026-10-20. No report of any of these
defects. Related items are cited in the drafts: #4948 and #4971, #1567, #1144, #6217 (01); #4817, #2140 (02);
#6728, #5856 (03; #5856 was closed unmerged on 2026-12-09); #5536, #5980 (04).

**Open point.** 01 says that we have not measured how often its cases occur on a public network.
`findings.md` §3 quotes 10 to 31 occurrences of KAD-02's condition per 10-minute run on the public IPFS DHT, from an
instrumented build, and calls the figure conservative. The earlier review left that figure out of the draft,
because a reply names its query and not its request. Decide before posting whether to quote it.

## Part 2: KAD-09 to KAD-15

Drafts for libp2p/rust-libp2p, crate `libp2p-kad`. This part covers the public ids KAD-09 to
KAD-15 of `docs/verified-systems.md`. For these seven the public id differs from the id in
`docs/ghost-log/libp2p/findings.md`; the table gives both.

**Checked on upstream `master` 7105dc9 (2026-12-11) on 2026-12-16.** Since our pin `4c083786`, `protocols/kad/src`
changed only in three one-line clean-ups (`handler.rs`, `kbucket/bucket.rs`, `lib.rs`) and in test set-up. One
of them is a context line of draft 12's patch, which was rebased. Every line number the four drafts cite was
re-read on 7105dc9. One change outside the crate matters: the workspace moved from futures-timer 3.0.3 to 3.0.4
on 2026-11-19 (a86856b), and with it two of the eight panics of the earlier configuration draft are gone (see 13).

**Origin.** The drafts are 07, 02, 01 and 06 of the unmerged branch `libp2p-kad-upstream-drafts` (8d522b09,
2026-10-31), brought to current master with the same three changes as part 1:
- the sections of rust-libp2p's bug-report form, with ours inside them, and a step-by-step scenario;
- the tests assert the correct behaviour, so they fail on master and pass with the draft's patch;
- no finding ids in the bodies, test names or labels.

**Tests and patches.** Each draft carries its tests and its patch, taken from
`scripts/bench/libp2p-kad/upstream_issue/` (`p2_NN_*.rs`, `p2_NN_*.patch`). `run_part2.sh CHECKOUT` runs each
draft alone: its tests on the unmodified tree, then the crate's whole suite with the patch and the tests.
`p2_11_disjoint_lookups_example.rs` is draft 11's frequency example. `p2_15_late_reply.rs` is the test of the
finding that has no draft.

**Run on 2026-12-16** (master 7105dc9, rustc 1.98.1; `run-part2-2026-12-16.txt`):
- Unmodified master: the crate's 73 library tests and the 4 tests of `tests/client_mode.rs` pass. Every
  draft's tests fail as the draft describes (2, 2, 6 and 2 tests).
- With each draft's patch, which applies to 7105dc9: the 73 library tests, `tests/client_mode.rs` and the
  draft's tests pass.
- Draft 11's example: 11 of 600 lookups took 10 s or more on master (in 4 of 10 runs), 0 of 600 with the patch.
- Draft 12's patch together with the open PR #6649: all tests pass, #6649's own included.
- Not re-run on 7105dc9, and marked so in the drafts: the zero-length-timer variant in 12; the "check in the
  provider job only" row of 14's table; the October runs of 11's example.

| File | Public id | Internal finding | What breaks | Priority |
|---|---|---|---|---|
| 11-disjoint-paths-lost-answer.md | KAD-09 | KAD-10 | With `disjoint_query_paths(true)`, an answer that arrives after its path has finished is recorded nowhere. A path that reaches the peer later waits 10 s for it, and the lookup's result lacks that peer. Honest peers, timing only; about 1 to 2% of lookups in a 30-node in-memory network | medium |
| 12-client-mode-peer-in-routing-table.md | KAD-15 | KAD-17 | A server-mode node that dialed a client-mode peer inserts it into the routing table when the client opens a Kademlia stream. Its lookups then send the client requests that fail. With identify, only if the stream arrives before the identify information | low |
| 13-config-durations-panic.md | KAD-10, KAD-11, KAD-12 | KAD-11, KAD-12, KAD-13 | `Duration::MAX` or zero durations accepted by `Config` panic the node. With a `Duration::MAX` record or provider TTL, any peer's PUT_VALUE or ADD_PROVIDER does. Local configuration only; the default configuration is not affected | low |
| 14-publication-after-stop-providing.md | KAD-13 | KAD-15, KAD-04 case B | ADD_PROVIDER is still sent after `stop_providing`, by a running publication and by the periodic republication. Peers hold a provider record the node no longer backs, for up to 48 h | low |

**Posting.** In this order, as issues; each carries its patch. 13 is one issue for three public ids, as on the
earlier branch: the three have one cause (the setters store any `Duration`) and one patch. The TTL case is its
lead, because a peer's ordinary request triggers it once the value is set. 12 mentions the open PR #6649, and
14 the open PR #6196.

**Not drafted:**
- **KAD-14** (internal KAD-18, a reply reported after its peer failed): still on master (the test
  `p2_15_late_reply.rs` fails on 7105dc9: X reports `FoundRecord` from Y with the query's statistics at 2
  requests, 0 successes, 1 failure). Not worth an issue as it stands. The record is genuine and the peer was
  asked, so reporting it harms nobody, and the trigger is narrow: a dial to an already connected peer that
  fails (a non-default `PeerCondition`), or a request parked for a dial that failed and sent on a later
  connection. The decision of 2026-10-31 on the earlier branch was the same: the defect worth reporting would
  be that a dial failure fails a request still in flight on a working connection, and our verified fix (report
  only what the query takes) goes the other way. It needs rework before any report.
- **KAD-10, KAD-11:** included in 13.

**Duplicate search (2026-12-16).** GitHub issue and PR search in libp2p/rust-libp2p, open and closed, with 35
keyword sets (among them: `ClosestDisjointPeersIter`, `kad disjoint path stall`, `disjoint_query_paths timeout`,
`kad contacted_peers waiting`, `kad interval zero panic`, `kad check_ready`, `kad "overflow when adding duration
to instant"`, `"Duration::MAX" panic`, `set_record_ttl panic`, `set_kbucket_pending_timeout`, `PutRecordJob`,
`AddProviderJob`, `kad stop_providing`, `kad provider stop announcing`, `kad client mode routing table`,
`kad on_fully_negotiated_inbound`, `kad ProtocolConfirmed inbound`, `kademlia dial failure query on_failure
connected`, `kad late response failed peer reported`), and the list of every issue and PR updated since
2026-10-25. No report of any of these defects. Related items are cited in the drafts: #1473 (11); #1821, #3877,
#6649 (12); #4555, #4559, #4641, #5943, #5967, #6619 (13); #6196 (14).

**Open points.**
- 13 and rust-libp2p's security policy. `SECURITY.md` asks for vulnerabilities to be reported privately. The
  panic on a peer's request needs the local node to be configured with a value near `Duration::MAX`, which no
  default or documented example sets, so the draft is written as an ordinary bug report. Decide before posting
  whether to ask the maintainers first.
- 13 no longer covers `set_periodic_bootstrap_interval` and `set_substreams_timeout`. Both panicked with
  futures-timer 3.0.3 (seen in October); on 7105dc9, with 3.0.4, both run without a panic (run today). The
  draft says so, and its patch caps six setters instead of eight. Our port also caps the bootstrap interval.
- 12's priority depends on how wide the window is with identify on a real network, which we have not measured.
  In the in-memory test the client wins 15 of 15 runs when it looks up at once and 0 of 15 after 500 ms.
- 14 is the weakest of the four: only the local application's own call sequence triggers it, and stopping a
  few seconds later leaves the same records at the peers. It is drafted because the method's documentation
  says otherwise, the fix is one check, and part 1 left the provider job's case (KAD-04 B) to it.
