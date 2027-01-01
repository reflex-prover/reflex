# Verified systems and bugs found

This page lists every system verified with ReFlex in this repository and every bug the verification
found. To add a system you verified, see [Add your system](#add-your-system).

## Verified systems

These components share the ReFlex crate, except those whose case is in its own repository. Such a repository is mounted
under `cases/` and has the scripts that check it:
[kube-rs-ported](https://github.com/reflex-prover/kube-rs-ported),
[ureq-proto-ported](https://github.com/reflex-prover/ureq-proto-ported),
[actix-http-ported](https://github.com/reflex-prover/actix-http-ported),
[mongo-rust-driver-ported](https://github.com/reflex-prover/mongo-rust-driver-ported),
[snow-ported](https://github.com/reflex-prover/snow-ported),
[sdk-shared-core-ported](https://github.com/reflex-prover/sdk-shared-core-ported),
[lighthouse-ported](https://github.com/reflex-prover/lighthouse-ported),
[tough-ported](https://github.com/reflex-prover/tough-ported),
[gotatun-ported](https://github.com/reflex-prover/gotatun-ported),
[malachite-ported](https://github.com/reflex-prover/malachite-ported),
[pubgrub-ported](https://github.com/reflex-prover/pubgrub-ported) and
[firecracker-ported](https://github.com/reflex-prover/firecracker-ported).

| System | Component | Spec and properties | Bugs found | Docs | Verified by |
|---|---|---|---:|---|---|
| [raft-rs](https://github.com/tikv/raft-rs) | Raft core: elections, replication, membership, snapshots, restart | Raft; safety and read output | 8 | [summary](ghost-log/raftrs/verification-summary.md), [findings](ghost-log/raftrs/findings.md) | ReFlex team |
| [OpenRaft](https://github.com/databendlabs/openraft) | Engine and `RaftCore` | Raft (OpenRaft variant); safety and read output | 5 | [summary](ghost-log/openraft/verification-summary.md), [findings](ghost-log/openraft/findings.md) | ReFlex team |
| [TiKV](https://github.com/tikv/tikv) | Transaction layer: MVCC, commands, latches, scheduler | Percolator; atomicity and snapshot isolation | 5 | [summary](ghost-log/tikv/verification-summary.md), [findings](ghost-log/tikv/findings.md) | ReFlex team |
| [smoltcp](https://github.com/smoltcp-rs/smoltcp) | TCP socket | RFC 9293 endpoint; robustness to any peer, byte-stream safety | 14 | [summary](ghost-log/smoltcp/verification-summary.md), [findings](ghost-log/smoltcp/findings.md) | ReFlex team |
| [rust-libp2p](https://github.com/libp2p/rust-libp2p) | Kademlia: routing, lookups, records, providers | Kademlia; lookup and record properties | 15 | [summary](ghost-log/libp2p/verification-summary.md), [findings](ghost-log/libp2p/findings.md) | ReFlex team |
| [Timely Dataflow](https://github.com/TimelyDataflow/timely-dataflow) | Progress tracking | Combined progress model; frontier safety | 1 | [summary](ghost-log/timely/verification-summary.md), [findings](ghost-log/timely/findings.md) | ReFlex team |
| [quinn](https://github.com/quinn-rs/quinn) | `quinn-proto` stream layer and flow control | RFC 9000 streams; flow-control limits, final sizes, delivery of the bytes written | 8 | [summary](ghost-log/quinn/verification-summary.md), [findings](ghost-log/quinn/findings.md) | ReFlex team |
| [delta-rs](https://github.com/delta-io/delta-rs) | Commit loop and conflict checker | Delta Lake commit protocol; one history, reports that agree with it | 3 | [summary](ghost-log/delta-rs/verification-summary.md), [findings](ghost-log/delta-rs/findings.md) | ReFlex team |
| [Qdrant](https://github.com/qdrant/qdrant) | `ConsensusStateMachine` (cluster metadata) | Metadata operations and the crash rule; replay after a crash, shard invariants, agreement | 13 | [summary](ghost-log/qdrant/verification-summary.md), [findings](ghost-log/qdrant/findings.md) | ReFlex team |
| [PQSee](https://github.com/ncsa/pqsee) | Corrected pqsee-rs capture port | TCP chunk order and loss, TLS dispatch and suffixes, first-writer QUIC CRYPTO; connections on reused ports, DNS over TCP without a SYN, IKEv2 negotiation records | 1 | [summary](ghost-log/pqsee/verification-summary.md), [findings](ghost-log/pqsee/findings.md) | [Phuong M. Cao](https://github.com/pmcao) (NCSA), [#38](https://github.com/reflex-prover/reflex/pull/38) |
| [kube-rs](https://github.com/kube-rs/kube) | Corrected port of the kube-runtime 5.3.0 watcher (both initial list strategies) over kube-client's watch decoding, single-writer reflector; four fixes | Snapshot replacement, failed relist isolation, watch updates, deletion and readiness; the published map is what the server sent; 410 relists; a list follows the server's pages and a watch resumes where it stopped | 3 | [summary](https://github.com/reflex-prover/kube-rs-ported/blob/main/docs/ghost-log/kube/verification-summary.md), [findings](https://github.com/reflex-prover/kube-rs-ported/blob/main/docs/ghost-log/kube/findings.md), [demo](https://github.com/reflex-prover/kube-rs-ported/blob/main/docs/ghost-log/kube/README.md) | ReFlex team |
| [ureq-proto](https://github.com/algesten/ureq-proto) | Corrected port of the HTTP/1.1 client call (`Call<State>`) at `057355af`; nine fixes | HTTP/1.1 framing (RFC 9112); the exact response body, no 1xx as the final response, reuse only when framing and `Connection` allow it | 9 | [summary](https://github.com/reflex-prover/ureq-proto-ported/blob/main/docs/ghost-log/ureq/verification-summary.md), [findings](https://github.com/reflex-prover/ureq-proto-ported/blob/main/docs/ghost-log/ureq/findings.md) | ReFlex team |
| [actix-http](https://github.com/actix/actix-web/tree/main/actix-http) | Corrected port of the HTTP/1 codec at `8b0126c9`: the server's reading side, and both directions of the client; twelve fixes | HTTP/1.1 framing (RFC 9112); the requests and bodies delivered are the parse of the stream, no body where there is none, reuse only when framing allows it | 12 | [summary](https://github.com/reflex-prover/actix-http-ported/blob/main/docs/ghost-log/actix/verification-summary.md), [findings](https://github.com/reflex-prover/actix-http-ported/blob/main/docs/ghost-log/actix/findings.md) | ReFlex team |
| [MongoDB Rust driver](https://github.com/mongodb/mongo-rust-driver) | Corrected port of server discovery and selection at `fcbb705d`: the topology description, its updates, and one attempt of a selection; six fixes | MongoDB's published discovery and selection rules, and a replica set that elects primaries; the newest election never goes back, no stale primary, a write goes to the primary that was known when the operation looked | 7 | [summary](https://github.com/reflex-prover/mongo-rust-driver-ported/blob/main/docs/ghost-log/sdam/verification-summary.md), [findings](https://github.com/reflex-prover/mongo-rust-driver-ported/blob/main/docs/ghost-log/sdam/findings.md) | ReFlex team |
| [snow](https://github.com/mcginty/snow) | Corrected port of one party's session at `0d4eb159`: the builder, the handshake and both transport modes; one fix | Noise Protocol Framework, revision 34; no key and nonce used for two encryptions, tokens in the order of the pattern, a refused call changes nothing | 1 | [summary](https://github.com/reflex-prover/snow-ported/blob/main/docs/ghost-log/snow/verification-summary.md), [findings](https://github.com/reflex-prover/snow-ported/blob/main/docs/ghost-log/snow/findings.md) | ReFlex team |
| [Restate sdk-shared-core](https://github.com/restatedev/sdk-shared-core) | Corrected port of the state machine of one invocation (`CoreVM`) at `6037dc30`: journal, replay, notifications; seven fixes | Restate's service protocol; each result delivered once, a replay sees the order of the live run, a diverged replay writes nothing and ends with 570 | 7 | [summary](https://github.com/reflex-prover/sdk-shared-core-ported/blob/main/docs/ghost-log/restate/verification-summary.md), [findings](https://github.com/reflex-prover/sdk-shared-core-ported/blob/main/docs/ghost-log/restate/findings.md) | ReFlex team |
| [Lighthouse](https://github.com/sigp/lighthouse) | Corrected port of the fork choice at `e619d062` (`proto_array` and `fork_choice`), for the forks up to Fulu; six fixes | Ethereum's consensus specifications at Fulu; each head, latest message and refusal is the one that the specification gives for a node that may drop blocks which finality has excluded, through any crashes | 6 | [summary](https://github.com/reflex-prover/lighthouse-ported/blob/main/docs/ghost-log/forkchoice/verification-summary.md), [findings](https://github.com/reflex-prover/lighthouse-ported/blob/main/docs/ghost-log/forkchoice/findings.md) | ReFlex team |
| [tough](https://github.com/awslabs/tough) | Corrected port of the client at `a2728e85` (0.24.1), Bottlerocket's implementation of The Update Framework (TUF); nine fixes | TUF 1.0.37; whatever a repository or the network sends, a target is handed out only if the trusted metadata names it, and trusted versions do not go back, through any crashes | 10 | [summary](https://github.com/reflex-prover/tough-ported/blob/main/docs/ghost-log/tuf/verification-summary.md), [findings](https://github.com/reflex-prover/tough-ported/blob/main/docs/ghost-log/tuf/findings.md) | ReFlex team |
| [GotaTun](https://github.com/mullvad/gotatun) | Corrected port of the session layer `gotatun-noise` at `5cd41ce4` (0.11.0), Mullvad's WireGuard: handshakes, sessions, timers and the table of indices; one fix | WireGuard's paper; a received counter is accepted once, sent counters only grow, both stay below the limit, a responder sends data only after key confirmation, and live receiver indices are unique among the tunnels | 1 | [summary](https://github.com/reflex-prover/gotatun-ported/blob/main/docs/ghost-log/wg/verification-summary.md), [findings](https://github.com/reflex-prover/gotatun-ported/blob/main/docs/ghost-log/wg/findings.md) | ReFlex team |
| [Malachite](https://github.com/circlefin/malachite) | Corrected port of the consensus core at `0a7347f3`, Circle's Tendermint engine: the driver, the vote keeper and the round state machine; one fix | Tendermint's Algorithm 1 with weighted votes and Byzantine validators; correct validators decide the same value ID at a height, vote once per step of a round, and keep locks and decisions through errors | 3 | [summary](https://github.com/reflex-prover/malachite-ported/blob/main/docs/ghost-log/malachite/verification-summary.md), [findings](https://github.com/reflex-prover/malachite-ported/blob/main/docs/ghost-log/malachite/findings.md) | ReFlex team |
| [astral-pubgrub](https://github.com/astral-sh/pubgrub) | Port of the solver state at `6449055d` (0.7.1), the version solver that uv runs: propagation, conflict resolution, the partial solution, version ranges, and pubgrub's own loop; no fixes | The PubGrub algorithm; every stored rule follows from the facts given, `NoSolution` is given only if there is none, and a solution of pubgrub's own loop meets every requirement | 0 | [summary](https://github.com/reflex-prover/pubgrub-ported/blob/main/docs/ghost-log/pubgrub/verification-summary.md), [findings](https://github.com/reflex-prover/pubgrub-ported/blob/main/docs/ghost-log/pubgrub/findings.md) | ReFlex team |
| [Firecracker](https://github.com/firecracker-microvm/firecracker) | Corrected port of the virtio-vsock device at `102366d2`: the connections, the muxer, the packets, the queues' handlers and the snapshot; ten fixes | virtio 1.3 §5.10; one connection per pair of ports, the guest's credit, delivery in order without loss or doubling, no connection without a backend after a restore, at most 1023 connections | 11 | [summary](https://github.com/reflex-prover/firecracker-ported/blob/main/docs/ghost-log/vsock/verification-summary.md), [findings](https://github.com/reflex-prover/firecracker-ported/blob/main/docs/ghost-log/vsock/findings.md) | ReFlex team |

Each result is for the listed component at a pinned upstream revision
([`third_party/*.lock`](../third_party/)). The scope and the assumptions about the host are in each
case's documents, and the [case-study index](ghost-log/README.md#4-case-studies) lists what each
case trusts and excludes.

## Bugs found

The original nine projects account for 72 bugs, including the 48 reported in the paper, which were found in raft-rs, OpenRaft, TiKV,
rust-libp2p, smoltcp and Timely Dataflow, and 24 found since in quinn, delta-rs and Qdrant. Each
system's findings document (linked in the table above) has the details, the witness and the fix.
For quinn, delta-rs and Qdrant each bug listed was reproduced on the unmodified upstream code or is
tracked by the upstream issue cited, and the findings documents use their own names, given in
parentheses.

The three PQSee findings were reproduced on unmodified PQSee releases. PQ-02 and PQ-03 came from an audit after the first proof,
whose contract allowed them. The proof covers the corrected version, PQSee 0.3.13 and later, and now excludes all three.

The three kube-rs findings came from a study of the recovery paths after the first proof, which could not see
them. Each was reproduced on unmodified kube-rs 5.3.0 and `main` against scripted HTTP replies. The strengthened
proof rejects 5.3.0's behavior for each of them and covers the corrected port
([witnesses and fixes](https://github.com/reflex-prover/kube-rs-ported/blob/main/docs/ghost-log/kube/findings.md)). KUBE-03 needs a server that refuses a watch request with HTTP 410,
which the stock kube-apiserver does not do.

The nine ureq-proto findings were reproduced on unmodified upstream, and the proof covers the corrected port at `057355af`. Upstream has
fixed six of them in 0.7.3; F6, F7 and F8 are open. The
[findings](https://github.com/reflex-prover/ureq-proto-ported/blob/main/docs/ghost-log/ureq/findings.md) have each with its report. The specification has
not been reviewed by a person.

The twelve actix-http findings are in the pinned commit, and the proof covers the corrected port. Four of them, F1 to F3 and F12, were
already public and are fixed at upstream's head. The other eight are also in actix-http 3.24.0. We did not report them, because actix's
[`SECURITY.md`](https://github.com/actix/.github/blob/main/SECURITY.md) does not accept fully AI-generated reports; the
[findings](https://github.com/reflex-prover/actix-http-ported/blob/main/docs/ghost-log/actix/findings.md) describe them. The specification has not
been reviewed by a person.

The seven MongoDB driver findings were reproduced on the unmodified driver, at the pinned commit and at its head. The proof covers the corrected port, which fixes all but F5. F1 is a known issue
([RUST-1081](https://jira.mongodb.org/browse/RUST-1081)) that upstream closed without a change to the driver's code. All seven are reported and open. The specification has not been reviewed by a person.

The snow finding, F1, is in the newest release, 0.10.3, and is reported ([#230](https://github.com/mcginty/snow/issues/230)). We know of no way to use it ([details](https://github.com/reflex-prover/snow-ported/blob/main/docs/ghost-log/snow/findings.md)). The proof covers the corrected port. The specification has not been
reviewed by a person.

The seven sdk-shared-core findings were reproduced on unmodified upstream at the pinned commit, which is also its head. The proof covers the corrected port. F1 and F7 were already public, and the other five are reported and open.
F3 and F4 may look like security bugs. We treat them as ordinary, because only the runtime can cause them and the harm shown is that the attempt fails ([details](https://github.com/reflex-prover/sdk-shared-core-ported/blob/main/docs/ghost-log/restate/findings.md)). That a replay sees the order of the live run
is not proved for a program that does something else while an await is open. The specification has not been reviewed by a person.

The six Lighthouse findings were reproduced on unmodified upstream, at the pinned commit and at its head of 2026-12-25, by calling the two crates and not on a whole beacon node. The proof covers the corrected port. F1 was already public, and the other five are not reported.
F6 may look like a security bug, since a node without a head cannot follow the chain. We treat it as ordinary: it needs a finalized fork that the node had not seen, it ends with the slot, and no attack was shown ([details](https://github.com/reflex-prover/lighthouse-ported/blob/main/docs/ghost-log/forkchoice/findings.md)).
Once the node has pruned a block, it refuses an attestation that names it, where the specification takes it, so its latest messages and its head can differ from the specification's text. For that case the property is not proved, and it does not hold upstream either. The specification has not been reviewed by a person.

Of the ten tough findings, F1 is fixed in the pinned commit, which is also upstream's head of 2026-12-28. The other nine are in it and were reproduced on the unmodified library, not on Bottlerocket or another application. F2, F3 and F10 were already public, and the other six are not reported.
F4 and F9 may look like security bugs. We treat them as ordinary: to pass off a forged file, F4 needs stolen keys and control of the client's downloads, and F9 needs a publisher that the repository already trusts ([details](https://github.com/reflex-prover/tough-ported/blob/main/docs/ghost-log/tuf/findings.md)). The proof covers the corrected port.
Two clauses are not proved: that no version goes back when the root changes a role in a way that TUF does not describe, and that a file is as long as listed, not only no longer. The specification has not been reviewed by a person.

The GotaTun finding was reproduced on the unmodified library, in one process and not on a running VPN. F1 may look like a security bug, since someone outside the tunnel can bring it about. We treat it as ordinary: the harm we know is lost traffic, and we found no way to read or forge any ([details](https://github.com/reflex-prover/gotatun-ported/blob/main/docs/ghost-log/wg/findings.md)). It is not reported. Mullvad [requires a human behind every submission](https://github.com/mullvad/gotatun/blob/main/CONTRIBUTING.md#ai-assisted-contributions). The proof covers the corrected port.
One clause is not proved: that the timestamps of the handshakes a tunnel starts strictly increase. They never go back, but two are equal if the clock gives the same reading twice. The specification has not been reviewed by a person.

Of the three Malachite findings, F1 was in v0.6.0-rc.3 and is fixed in the pinned commit. F2 and F3 are in the pinned commit, which was still upstream's head on 2026-12-29, and were reproduced on the unmodified library. They are ordinary bugs: no attack is known that uses one of them to do serious harm ([details](https://github.com/reflex-prover/malachite-ported/blob/main/docs/ghost-log/malachite/findings.md)). They are not reported.
Two clauses are not proved as first written. A correct validator can precommit another value in a later round, as Algorithm 1 allows. The lock and the valid value follow a variant of Algorithm 1, not its text. That validators agree on whole values, not only on their IDs, needs IDs that are unique. The specification has not been reviewed by a person.

The pubgrub case found no new bug. Two bugs that were already public are in 0.6.1 and fixed in the pinned commit; both are shown on the published 0.6.1 ([details](https://github.com/reflex-prover/pubgrub-ported/blob/main/docs/ghost-log/pubgrub/findings.md)). Nothing was reported. Astral's [AI policy](https://github.com/astral-sh/.github/blob/main/AI_POLICY.md) bars autonomous contributions.
One property is not proved as first written, because it is false of the algorithm itself: that after a propagation without a conflict no stored rule is violated. Three narrower ones are proved instead ([details](https://github.com/reflex-prover/pubgrub-ported/blob/main/docs/ghost-log/pubgrub/property-map.md)). Nothing says that a run ends, or that a solution is found when there is one. uv's own loop was read, not verified. The specification has not been reviewed by a person.

The Firecracker case found 11 bugs, all shown on unmodified upstream. Nine are fixed in the port; two, both about timeouts, are kept as they are. A tenth fix (F7) is a precaution against a fault that no test could trigger ([details](https://github.com/reflex-prover/firecracker-ported/blob/main/docs/ghost-log/vsock/findings.md)). We have not reported them: Firecracker's [contribution rules](https://github.com/firecracker-microvm/firecracker/blob/main/CONTRIBUTING.md) ask for observed impact on a real workload for findings from code review or AI tools, and these tests do not show that.
The statement about restores holds in the order in which the device gives its packets; a driver that takes the reset event before older packets is not covered ([issue 6464](https://github.com/firecracker-microvm/firecracker/issues/6464)). Nothing says that a connection whose time is over is ever closed. The last of four wrong-port reviews still had 11 of 16 wrong versions accepted; eight of these gaps are closed, the three about timeouts stay as documented limits, and there was no fifth review ([details](https://github.com/reflex-prover/firecracker-ported/blob/main/docs/ghost-log/vsock/spec-changes.md)). The specification has not been reviewed by a person.

### Bugs in the verified components

| System | ID | Bug |
|---|---|---|
| PQSee | PQ-01 | A later CRYPTO write could forward unframed bytes after an oversized first handshake was rejected. [Witness and fix](ghost-log/pqsee/findings.md). |
| PQSee | PQ-02 | TCP reassembly dropped the extra bytes of a longer retransmission of a segment it already held, so a handshake could stay incomplete. [Witness and fix](ghost-log/pqsee/findings.md). |
| PQSee | PQ-03 | With the reassembly buffer nearly full, a repeated segment that was already held marked the TCP stream as lost and discarded all held bytes. [Witness and fix](ghost-log/pqsee/findings.md). |
| raft-rs | R-01 | After a leader loses leadership, delayed heartbeat responses for a reused read context can falsely confirm a pending read, causing the old leader to return stale data ([Issue #600](https://github.com/tikv/raft-rs/issues/600); in TiKV, [Issue #20507](https://github.com/tikv/tikv/issues/20507)). |
| raft-rs | R-02 | After a crash, the persisted commit index can lag behind the applied index. Although raft-rs accepts this state on restart, the first `advance` panics, leaving the node in a crash loop ([PR #492](https://github.com/tikv/raft-rs/pull/492)). |
| raft-rs | R-03 | The leader accesses the first entry of a ReadIndex request without checking whether it exists. A request with an empty entry list therefore crashes the leader ([Issue #595](https://github.com/tikv/raft-rs/issues/595)). |
| raft-rs | R-04 | A new node at term zero can panic when rejecting a pre-vote: it constructs a reply with term zero, which the message-sending code rejects ([Issue #511](https://github.com/tikv/raft-rs/issues/511)). |
| raft-rs | R-05 | After being removed from the cluster, a leader fails to step down. When it later persists or commits an entry, it may access its deleted progress record and panic ([PR #584](https://github.com/tikv/raft-rs/pull/584); [Issue #611](https://github.com/tikv/raft-rs/issues/611)). |
| raft-rs | R-07 | A removed node can still be asked to start an election. If it wins, it accesses its deleted progress record and panics ([Issue #609](https://github.com/tikv/raft-rs/issues/609)). |
| raft-rs | R-08 | After persisting a snapshot but before applying it, a node can start an election and scan log entries already removed by the snapshot, causing a panic ([Issue #610](https://github.com/tikv/raft-rs/issues/610)). |
| OpenRaft | OR-01 | A stale replication stream can combine old entries with a newer term's commit, causing a follower to commit and apply an entry that other replicas have overwritten ([Issue #2245](https://github.com/databendlabs/openraft/issues/2245)). |
| OpenRaft | OR-02 | A restored leader can reuse the ID of a lost entry, so replicas may apply different values; the restart obligation fails ([Issue #2167](https://github.com/databendlabs/openraft/issues/2167)). |
| OpenRaft | OR-03 | A leader can change membership before committing an entry in its term. Different leaders may then commit conflicting configurations, allowing replicas to commit different entries at the same position ([PR #2194](https://github.com/databendlabs/openraft/pull/2194)). |
| OpenRaft | OR-04 | Installing a snapshot beyond the local log can trigger an incorrect log-ID assertion and crash the node. |
| TiKV | TX-01 | A delayed pessimistic lock request can acquire a lock after its transaction has committed. A subsequent rollback of that lock causes TiKV to panic ([Issue #20498](https://github.com/tikv/tikv/issues/20498); [Issue #43540](https://github.com/pingcap/tidb/issues/43540)). |
| TiKV | TX-02 | A pessimistic async or one-phase commit can use a timestamp below a version the transaction observed after acquiring its lock, causing its update to be hidden by that version ([Issue #20499](https://github.com/tikv/tikv/issues/20499)). |
| TiKV | TX-03 | A pessimistic one-phase commit can overwrite another transaction's rollback record, allowing subsequent requests to commit the rolled-back transaction ([Issue #20501](https://github.com/tikv/tikv/issues/20501)). |
| Kademlia | KAD-01 | Kademlia does not check whether a peer's response matches the request, so a GET can return a record for another key and a PUT can succeed on an incorrect acknowledgement ([Issue #6877](https://github.com/libp2p/rust-libp2p/issues/6877)). |
| Kademlia | KAD-02 | During bootstrap, a delayed reply from an earlier phase can be counted as a successful response to a later phase's request ([Issue #6877](https://github.com/libp2p/rust-libp2p/issues/6877)). |
| Kademlia | KAD-03 | When a PUT specifies the same destination more than once, Kademlia counts the duplicates toward the quorum but contacts the peer only once, causing the PUT to fail even if every distinct destination acknowledges it ([Issue #6882](https://github.com/libp2p/rust-libp2p/issues/6882)). |
| Kademlia | KAD-04 | A background job can act on an outdated record, deleting its fresh replacement or republishing the old value ([Issue #6878](https://github.com/libp2p/rust-libp2p/issues/6878)). |
| Kademlia | KAD-05 | A record with less than one second of remaining lifetime is sent with a zero TTL, which the receiver interprets as no expiration ([Issue #6880](https://github.com/libp2p/rust-libp2p/issues/6880)). |
| Kademlia | KAD-06 | When the local TTL limit is disabled, Kademlia discards the expiration time supplied by the sender and stores the received record without expiration ([PR #6728](https://github.com/libp2p/rust-libp2p/pull/6728)). |
| Kademlia | KAD-07 | When the provider list is full, `start_providing` can return success without retaining the local provider record, preventing its later republication ([Issue #6881](https://github.com/libp2p/rust-libp2p/issues/6881)). |
| Kademlia | KAD-08 | When finding the closest peers, Kademlia can visit the same bucket twice and return a peer more than once. |
| Kademlia | KAD-09 | After a query path finishes, a peer's reply may leave its shared status as waiting. Later paths then wait for a reply that has already arrived, stalling the lookup until timeout ([Issue #6879](https://github.com/libp2p/rust-libp2p/issues/6879)). |
| Kademlia | KAD-10 | Setting a background job's interval to zero or an excessively large value can crash the node instead of being rejected as invalid configuration. |
| Kademlia | KAD-11 | An excessively large pending timeout is accepted by configuration but can overflow and crash the node when a peer connects to a full routing bucket. |
| Kademlia | KAD-12 | If the local record TTL is configured to an excessively large value, an ordinary request from a peer can overflow the expiration-time calculation and crash the node. |
| Kademlia | KAD-13 | After `stop_providing` removes a local provider record, an ongoing publication query can still announce the node as a provider ([Issue #6884](https://github.com/libp2p/rust-libp2p/issues/6884)). |
| Kademlia | KAD-14 | A failed connection can mark a peer as failed while a request to it is still in flight. Its later reply is reported to the application even though the query counts the peer as failed. |
| smoltcp | TCP-01 | A large RTT sample can overflow the estimator, crashing debug builds or causing release builds to use an excessive retransmission timeout. |
| smoltcp | TCP-02 | An excessively large keep-alive interval overflows the deadline calculation, crashing debug builds and producing an incorrect deadline in release builds ([Issue #1235](https://github.com/smoltcp-rs/smoltcp/issues/1235)). |
| smoltcp | TCP-03 | A transmit buffer larger than 2 GiB can hold more data than the sequence-number calculation supports, causing the node to panic when an acknowledgement arrives. |
| smoltcp | TCP-04 | Applying window scaling to the SYN window lets a peer send data beyond the receive buffer, causing the node to panic ([Issue #1227](https://github.com/smoltcp-rs/smoltcp/issues/1227)). |
| smoltcp | TCP-05 | During simultaneous open, receiving the peer's SYN before the first outgoing packet can make the receive-window calculation underflow and crash the node ([PR #1223](https://github.com/smoltcp-rs/smoltcp/pull/1223)). |
| smoltcp | TCP-06 | If a segment's payload extends beyond the receive window, smoltcp can discard the excess data but still accept its FIN, causing the application to see EOF before receiving all data ([Issue #1228](https://github.com/smoltcp-rs/smoltcp/issues/1228)). |
| smoltcp | TCP-07 | Closing a socket before its handshake completes can prevent the handshake from completing or leave the peer unaware that the connection was closed ([Issue #1233](https://github.com/smoltcp-rs/smoltcp/issues/1233)). |
| smoltcp | TCP-08 | Fast retransmission can send previously unsent data beyond the peer's receive window because it does not limit the retransmitted segment to data already in flight ([Issue #1234](https://github.com/smoltcp-rs/smoltcp/issues/1234)). |
| smoltcp | TCP-09 | After a failed fast retransmission, a keep-alive can send a zero byte at the sequence number of unacknowledged data, causing the peer to receive corrupted data ([PR #1216](https://github.com/smoltcp-rs/smoltcp/pull/1216)). |
| smoltcp | TCP-10 | An ACK for data that has not yet been sent is accepted, causing the data to be removed from the send buffer and never delivered ([Issue #1231](https://github.com/smoltcp-rs/smoltcp/issues/1231)). |
| smoltcp | TCP-11 | After receiving a peer's FIN, smoltcp still accepts and delivers subsequent data to the application, allowing it to read past the end of the stream ([Issue #1232](https://github.com/smoltcp-rs/smoltcp/issues/1232)). |
| smoltcp | TCP-12 | With a 1 GiB receive buffer, smoltcp advertises an invalid window scale, causing the peer to interpret its receive window as half its intended size and limiting throughput. |
| smoltcp | TCP-13 | A socket created with a nonempty receive buffer can return its contents as received data while still closed, even though no peer sent them. |
| Timely | TM-01 | Records sent with an empty capability set can remain buffered in an exchange and never be delivered because their flush is not forwarded ([Issue #824](https://github.com/TimelyDataflow/timely-dataflow/issues/824); fixed by [PR #825](https://github.com/TimelyDataflow/timely-dataflow/pull/825)). |
| quinn | QUIC-01 | A STREAM frame whose FIN lies below data already received is accepted, so the stream never finishes. A RESET_STREAM that repeats that final size then panics debug builds and switches off connection-level flow control in release builds (fixed upstream by [PR #3012](https://github.com/quinn-rs/quinn/pull/3012)) (Q4). |
| quinn | QUIC-02 | The connection-level credit check adds without saturation. A peer that resets streams with very large final sizes can overflow the received-bytes counter and crash a build with overflow checks (Q5). |
| quinn | QUIC-03 | The receiver checks the peer against its internal stream and data limits, not the ones it advertised. A peer that exceeds the advertised MAX_DATA or MAX_STREAMS is accepted where RFC 9000 requires the connection to be closed (Q7). |
| quinn | QUIC-04 | A retransmitted RESET_STREAM is charged against the connection's credit a second time, so a legal retransmission can close the connection with a flow-control error (fixed upstream by [PR #3012](https://github.com/quinn-rs/quinn/pull/3012)) (Q8). |
| quinn | QUIC-05 | Shrinking and then growing the receive window adds the growth to the advertised credit without first paying back the shrink. Repeated rounds let the peer make the receiver buffer unread data without bound ([Issue #3123](https://github.com/quinn-rs/quinn/issues/3123); fixed by [PR #3129](https://github.com/quinn-rs/quinn/pull/3129)) (Q9). |
| quinn | QUIC-07 | When the application stops a stream that the peer has already reset, the stream's unread bytes are returned to the connection's receive window a second time, so the window grows past what the peer used. Present in release 0.11.19 and fixed on `main` before the pinned revision ([commit 6c69f9f4](https://github.com/quinn-rs/quinn/commit/6c69f9f4ed23)) (Q1). |
| quinn | QUIC-08 | A STOP_SENDING frame that names a stream above the stream limit is ignored, where RFC 9000 requires a STREAM_LIMIT_ERROR ([Issue #2650](https://github.com/quinn-rs/quinn/issues/2650)) (Q3). |
| delta-rs | DL-01 | When a create-only PUT of a commit is applied but answered with an error, the object-store client's retry reports that the version exists, and delta-rs treats its own commit as another writer's. It then commits the same actions again at the next version, duplicating rows, or reports a conflict for a commit that is in the table ([Issue #5086](https://github.com/delta-io/delta-rs/issues/5086); fixed by [PR #5094](https://github.com/delta-io/delta-rs/pull/5094)) (D1). |
| delta-rs | DL-02 | A writer that creates a table and loses the race for version 0 retries without a conflict check and commits its own schema and protocol on top of the other writer's table. Both "create if not exists" and "error if exists" return success ([Issue #4982](https://github.com/delta-io/delta-rs/issues/4982); [PR #5140](https://github.com/delta-io/delta-rs/pull/5140)) (D2). |
| delta-rs | DL-03 | The remove-versus-remove conflict check ignores removals marked `dataChange = false`. A full overwrite or an unconditional DELETE that races with an OPTIMIZE therefore commits, and the old rows stay in the table (D3; [Issue #4851](https://github.com/delta-io/delta-rs/issues/4851); fixed by [PR #4943](https://github.com/delta-io/delta-rs/pull/4943)). |
| Qdrant | QD-01 | Deactivating the source replica of a shard transfer is validated again when a node replays the operation after a crash. If the crash fell after the transfer was aborted, the replay rejects the operation and it stays half applied on that node ([Issue #12177](https://github.com/qdrant/qdrant/issues/12177)) (E1b). |
| Qdrant | QD-02 | The same replay rejection occurs when the deactivated replica is a transfer's destination, and the transfer stays registered. The upstream fix at the pinned revision covered replica removal only; [PR #11569](https://github.com/qdrant/qdrant/pull/11569) has since fixed this path (E1c). |
| Qdrant | QD-03 | Removing or deactivating the source replica during a transfer to a destination that is already active leaves the shard with no active replica ([Issue #12177](https://github.com/qdrant/qdrant/issues/12177)) (K1). |
| Qdrant | QD-04 | Starting a transfer under a name that is already registered adds a second record with that name. Peers can then pick different records and diverge ([Issue #12177](https://github.com/qdrant/qdrant/issues/12177)) (L8). |
| Qdrant | QD-05 | Starting a transfer whose destination replica is already in a transfer state is accepted, but a node that crashes while applying it rejects it on replay ([Issue #12178](https://github.com/qdrant/qdrant/issues/12178); fixed by [PR #12181](https://github.com/qdrant/qdrant/pull/12181)) (L9). |
| Qdrant | QD-06 | A finished scale-up of a collection's shards can leave the new shard with only a replica still marked as resharding, so the shard has no replica that holds the truth ([Issue #12179](https://github.com/qdrant/qdrant/issues/12179); fixed by [PR #12182](https://github.com/qdrant/qdrant/pull/12182)) (K2). |
| Qdrant | QD-07 | After a scale-down finishes and drops a shard, a registered transfer can still name the dropped shard ([Issue #12176](https://github.com/qdrant/qdrant/issues/12176); fixed by [PR #12183](https://github.com/qdrant/qdrant/pull/12183)) (K3). |
| Qdrant | QD-08 | A scale-up can start onto a shard that already exists. Aborting it then drops that shard while a shard key still lists it (since fixed upstream by [PR #11623](https://github.com/qdrant/qdrant/pull/11623)) (L10). |
| Qdrant | QD-09 | A resharding transfer can start onto a replica of any shard, which turns that shard's only active replica into a resharding one ([Issue #12179](https://github.com/qdrant/qdrant/issues/12179); fixed by [PR #12182](https://github.com/qdrant/qdrant/pull/12182)) (K4). |
| Qdrant | QD-10 | A shard move that finishes after its resharding has ended marks the move's destination replica as dead ([Issue #12176](https://github.com/qdrant/qdrant/issues/12176); fixed by [PR #12183](https://github.com/qdrant/qdrant/pull/12183)) (K5). |
| Qdrant | QD-11 | Deactivating a replica of the shard that a scale-up is filling, while that replica is in a move, is rejected on replay once the shard has been dropped, so the operation stays half applied on a node that crashed midway ([comment on Issue #11696](https://github.com/qdrant/qdrant/issues/11696#issuecomment-7778013830)) (L14). |
| Qdrant | QD-12 | Removing a replica is validated again when a node replays the operation after a crash. If the crash fell after the plan aborted a transfer into another replica, the replay rejects the removal and it stays half applied ([Issue #10894](https://github.com/qdrant/qdrant/issues/10894)) (E1). |
| Qdrant | QD-13 | Removing a replica of the shard that a scale-up is filling aborts the scale-up and drops the shard. A node that crashes midway cannot find the shard on replay and rejects the operation ([Issue #11696](https://github.com/qdrant/qdrant/issues/11696)) (L13). |
| kube-rs | KUBE-01 | The watcher skips a watch event that the client cannot decode and keeps the watch open. A streaming initial sync then becomes ready without the object, a streaming relist drops an object that still exists, and a live watch resumes past a lost update or deletion (live case: [Issue #1280](https://github.com/kube-rs/kube/issues/1280), closed). |
| kube-rs | KUBE-02 | That decode failure is reported as an API error with an all-default `Status` (code 0), and the serde error is lost. Open [PR #2197](https://github.com/kube-rs/kube/pull/2197) names the cause for another code path. |
| kube-rs | KUBE-03 | A watch restart refused with HTTP 410 is retried at the same `resourceVersion` for as long as the server answers 410, with no relist ([Issue #2158](https://github.com/kube-rs/kube/issues/2158); [PR #2191](https://github.com/kube-rs/kube/pull/2191)). |
| ureq-proto | F1, F2 | A response with a transfer coding is framed by its Content-Length, and over HTTP/1.0 its connection is reused. [Reported](https://github.com/algesten/ureq-proto/issues/76), fixed in 0.7.3. |
| ureq-proto | F3 | A 102 or 103 ends the call before the final response. [Reported](https://github.com/algesten/ureq-proto/issues/77), fixed in 0.7.3. |
| ureq-proto | F4 | A chunk size may have a sign or other whitespace. [Reported by others](https://github.com/algesten/ureq-proto/issues/72), fixed in 0.7.3. |
| ureq-proto | F5 | A header line with a non-ASCII octet is skipped, `Connection: close` included. [Reported](https://github.com/algesten/ureq-proto/issues/78), fixed in 0.7.3. |
| ureq-proto | F6 | With exactly 5 octets of output left, the last chunk is written in the middle of a body, which the receiver takes as complete. [Reported](https://github.com/algesten/ureq-proto/issues/82), open. |
| ureq-proto | F7 | An HTTP/1.0 request is sent with a chunked body. [Reported](https://github.com/algesten/ureq-proto/issues/83), open. |
| ureq-proto | F8 | A CONNECT request whose URI has no authority panics in the first `write`. The caller chooses both, so a server cannot cause it. [Reported](https://github.com/algesten/ureq-proto/issues/84), open. |
| ureq-proto | F9 | A redirect that drops the body keeps the transfer coding that the caller set. [Fixed by others](https://github.com/algesten/ureq-proto/pull/69) in 0.7.3. |
| actix-http | F1 | An HTTP/1.1 response with neither Content-Length nor chunked coding is taken to have no body and the connection is kept, so the body is read as the next response ([PR #4601](https://github.com/actix/actix-web/pull/4601), merged). |
| actix-http | F2 | A 2xx response to CONNECT is given a body by its header fields (PR #4601). |
| actix-http | F3 | An HTTP/1.0 response that does not ask for it keeps the connection open (PR #4601). |
| actix-http | F12 | An empty chunk from the caller writes the last chunk, so the rest of the request body is lost ([PR #4636](https://github.com/actix/actix-web/pull/4636)). |
| actix-http | F4 | `Transfer-Encoding` in an HTTP/1.0 response is ignored: `Content-Length` decides the body, and the connection is kept. |
| actix-http | F5 | With `Transfer-Encoding: identity` and `Content-Length` in a response, the length decides and the connection is kept ([GHSA-h336](https://github.com/actix/actix-web/security/advisories/GHSA-h336-38jf-xhjx), whose fix left this out). |
| actix-http | F6 | A streamed body in an HTTP/1.0 request is sent with chunked coding, which such a server may not know. |
| actix-http | F7 | A 101 response with `Content-Length` is given a body, and the connection is kept. |
| actix-http | F8 | `Connection: close` is lost if its line has an octet that is not text, so the connection is kept. |
| actix-http | F9 | An `Upgrade: websocket` in an HTTP/1.0 request goes to the upgrade handler; it must be ignored. |
| actix-http | F10 | The connection is kept after a 101 response to HEAD. |
| actix-http | F11 | With `no_chunking`, a streamed request body goes out with no length, or past the length the caller gave. |
| MongoDB driver | F1 | The driver compares setVersion before electionId for primaries from MongoDB 6.0 on, where the standard asks for the reverse. After a failover to a primary with a lower setVersion it refuses the new primary and sends writes to the old one ([RUST-1081](https://jira.mongodb.org/browse/RUST-1081)). [Reported](https://github.com/mongodb/mongo-rust-driver/issues/1931), open. |
| MongoDB driver | F2 | When the only primary answers as a secondary, the topology still counts as having a primary, so members that only the other servers list are not found for a time. [Reported](https://github.com/mongodb/mongo-rust-driver/issues/1932), open. |
| MongoDB driver | F3 | A session timeout of more than 2^64/60 minutes in a server's reply overflows: a panic in a build with overflow checks, a much smaller timeout without. [Reported](https://github.com/mongodb/mongo-rust-driver/issues/1934), open. |
| MongoDB driver | F4 | A `lastWriteDate` near the ends of its range overflows the staleness of a secondary: a panic in a build with overflow checks; without them a stale secondary can count as fresh. [Reported](https://github.com/mongodb/mongo-rust-driver/issues/1934), open. |
| MongoDB driver | F5 | The logical session timeout of the topology is only ever lowered, while the standard asks for the least of the present servers (not fixed in the port). [Reported](https://github.com/mongodb/mongo-rust-driver/issues/1934), open. |
| MongoDB driver | F6 | A seed given as `ServerAddress::Tcp` with a capital letter is never matched to its replies and stays Unknown. Every operation then times out. [Reported](https://github.com/mongodb/mongo-rust-driver/issues/1933), open. |
| MongoDB driver | F7 | A reply with `isWritablePrimary: false` and `ismaster: true` counts as a primary's, against the standard. [Reported](https://github.com/mongodb/mongo-rust-driver/issues/1934), open. |
| snow | F1 | A handshake message that fails after its static key was encrypted encrypts that key again under the same key and nonce when it is written once more. The text is the same both times. |
| Restate sdk-shared-core | F1 | While a cancellation waits for the invocation ids of the child calls, an await for something else returns, so a replay can see the cancellation and a result in another order than the live run. [Reported by others](https://github.com/restatedev/sdk-shared-core/issues/132), a [fix](https://github.com/restatedev/sdk-shared-core/pull/134) is open. |
| Restate sdk-shared-core | F2 | A program that ends while the journal still has commands gets 571, not 570. [Reported](https://github.com/restatedev/sdk-shared-core/issues/138), open. |
| Restate sdk-shared-core | F3 | If the completion for a child call's invocation id carries another kind of result, the VM panics. Only the runtime, or someone in its place, can send it. [Reported](https://github.com/restatedev/sdk-shared-core/issues/139), open. |
| Restate sdk-shared-core | F4 | A second start message in one stream resets the attempt: results that had arrived are lost, and it ends with 570 or a panic. Only the runtime, or someone in its place, can send it. [Reported](https://github.com/restatedev/sdk-shared-core/issues/139), open. |
| Restate sdk-shared-core | F5 | A second completion with the same id replaces the first if that was not taken yet. The documented runtime sends none. [Reported](https://github.com/restatedev/sdk-shared-core/issues/139), open. |
| Restate sdk-shared-core | F6 | The list of state keys has keys that this invocation has cleared, if the state map was complete. [Reported](https://github.com/restatedev/sdk-shared-core/issues/137), open. |
| Restate sdk-shared-core | F7 | With the payload checks off, a replay still compares the value of a signal, so an invocation whose codec encrypts cannot get past it. Public upstream, a [fix](https://github.com/restatedev/sdk-shared-core/pull/136) is open. |
| Lighthouse | F1 | Before Gloas, a validator's latest message is replaced by one of a later slot, where the specification asks for a later target epoch. A second attestation in the same epoch, which is slashable, can move the head until the slashing is processed. [Public upstream](https://github.com/sigp/lighthouse/issues/10089). |
| Lighthouse | F2 | The latest message of a validator that has equivocated goes on changing. No head depends on it. Not reported. |
| Lighthouse | F3 | A new block is compared with the head that was computed last in the slot, not with the head after the votes since then. It can get the proposer boost, or miss it, against the specification, and the head can differ until the slot ends. Not reported. |
| Lighthouse | F4 | After a start from a checkpoint whose first slot was skipped, an attestation is taken that names the anchor as the target of an earlier epoch. No head depends on it. Not reported. |
| Lighthouse | F5 | A node that restarts after its justified balances have changed, and before the next `get_head`, has wrong weights. The head can be wrong, and a later `get_head` can fail once. Not reported. |
| Lighthouse | F6 | If finality excludes the boosted block and it or an ancestor of it is pruned in the same slot, `get_head` fails until the next slot. Not reported. |
| tough | F1 | `cache` fetched the metadata again and wrote it without a check. [Fixed upstream](https://github.com/awslabs/tough/pull/963) in 0.24.1. |
| tough | F2 | A delegated role that the snapshot does not list ends the loading of the roles after it, so their targets are reported as absent. [Public upstream](https://github.com/awslabs/tough/issues/960). |
| tough | F3 | Metadata that expires at the very moment of the update is accepted. [Discussed upstream](https://github.com/awslabs/tough/issues/287). |
| tough | F4 | Every load begins with the root that the application ships, not with the newer one that the client has stored. If the newer root is hidden from the client, it trusts keys again that were revoked. Not reported. |
| tough | F5 | A role that two delegations name is loaded under the first only, so a later role can answer for its targets. Not reported. |
| tough | F6 | Without consistent snapshots, the file of a delegated role with a reserved name overwrites a file that the client relies on. Not reported. |
| tough | F7 | A write to the datastore that stops in the middle leaves a part of a file, and an older timestamp is then accepted. Not reported. |
| tough | F8 | The targets of a delegated role that has expired since the load are still given. Not reported. |
| tough | F9 | A wildcard in the paths of a delegation matches `/`, against tough's documentation, so a publisher can give targets outside its directory. Not reported. |
| tough | F10 | With consistent snapshots, a target in a directory is asked for at the wrong address. [Public upstream](https://github.com/awslabs/tough/issues/969). |
| GotaTun | F1 | The responder puts a new session into the slot in use at the first handshake, and again when eight handshakes in a row are not completed. It then sends data before the initiator has shown that it has the keys, and the data can be lost. Not reported. |
| Malachite | F1 | `NewRound` with a proposer that is no validator loses the lock, the valid value and the decision, so the validator can vote for another value. [Fixed upstream](https://github.com/circlefin/malachite/pull/1552). |
| Malachite | F2 | When a round has two proposals and the first is given again with another verdict, the evidence against the proposer is that proposal twice, which proves nothing. Not reported. |
| Malachite | F3 | In builds with debug assertions, a certificate that replaces the votes of validators without voting power can panic the vote keeper. A release build gives the right result. Not reported. |

### Bugs in the code around them

These bugs are in external code that breaks a contract the verified component relies on.

| System | ID | Bug |
|---|---|---|
| raft-rs | R-09 | An uninitialized peer can grant a vote without persisting it. After a restart, it may vote again in the same term, allowing two leaders ([Issue #3572](https://github.com/tikv/tikv/issues/3572); [Issue #9579](https://github.com/tikv/tikv/issues/9579)). |
| TiKV | TX-04 | If a TiDB instance loses its GC lease while a transaction is active, GC can remove a conflicting delete record. The transaction can then commit and resurrect the deleted row ([Issue #69833](https://github.com/pingcap/tidb/issues/69833)). |
| TiKV | TX-05 | If a one-phase commit response is lost and a retry falls back to two-phase commit, the client can report an ordinary failure even though the transaction has committed. An application retry can then execute the transaction twice ([Issue #2062](https://github.com/tikv/client-go/issues/2062)). |
| OpenRaft | OR-05 | A reply to an earlier replication request can be mistaken for an acknowledgement of a later request, allowing a read to complete before a quorum confirms the leader and return stale data ([Issue #2246](https://github.com/databendlabs/openraft/issues/2246)). |
| Kademlia | KAD-15 | A client-mode peer can be mistaken for a server and added to the routing table, causing later lookups to contact a peer that cannot answer their requests ([Issue #6883](https://github.com/libp2p/rust-libp2p/issues/6883)). |
| smoltcp | TCP-14 | smoltcp's `Instant::now()` uses wall-clock time despite the socket's monotonic-clock requirement. A backward clock adjustment delays retransmissions and other TCP timers. |
| quinn | QUIC-06 | `Connection::send_stream` hands out a handle for a peer-opened stream that the application never accepted. Finishing it makes the count of open send streams underflow when the FIN is acknowledged, which panics debug builds and leaves the count wrong in release builds ([Issue #3124](https://github.com/quinn-rs/quinn/issues/3124)) (Q6). |

## Add your system

If you have verified a system with ReFlex, please send a pull request that adds it to this page:

1. Add a row to the [Verified systems](#verified-systems) table with the system, the component, the
   spec and properties, links to your documents, and your name in the last column.
2. Add the bugs you found to the tables in [Bugs found](#bugs-found), with a link to the upstream
   issue or fix if there is one.
3. Check that the case is complete. [CONTRIBUTING.md](../CONTRIBUTING.md#add-a-system-you-verified)
   says what a complete case needs.
