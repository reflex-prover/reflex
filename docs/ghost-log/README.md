# Ghost-log refinement

Ghost-log refinement connects Rust implementations to abstract, TLA+-style protocol specifications.
The implementation records its effects in a ghost history. The proof shows that the history faithfully
represents the code and that its certified parts form legal spec actions. Shared library theorems then
connect those actions to node executions and distributed safety properties.

The project develops this method in Verus, with case studies in raft-rs, Mako, Kademlia, Timely,
OpenRaft, smoltcp, TiKV's transaction layer, quinn-proto, delta-rs, Qdrant's consensus state machine, PQSee's capture streams, the kube-rs reflector, ureq-proto's HTTP/1.1 client, actix-http's HTTP/1 codec, the MongoDB Rust driver's server discovery, snow's Noise sessions, Restate's invocation state machine, Lighthouse's fork choice, tough's TUF client, GotaTun's WireGuard sessions, Malachite's consensus core, pubgrub's version solver and Firecracker's virtio-vsock device. Each result has a defined scope, a particular
specification, and explicit host assumptions.
The code and documentation on `main` include both established proofs and ongoing extensions.

**Start here:** the [verification guide](verification-guide.md) explains how to apply the method to a
new Rust system. It opens with the six obligations every finished case meets (protected ghost state, complete
IOMatch, a wrapped network, tickets with permissions, certification before a send, composition to the
distributed spec) and names the library interface and a case to copy from for each. The [shared-core toy](../../src/examples/ghost_log_toy/mod.rs) is a compact starting
example; [raft-rs's audit surface](raftrs/audit-surface.md) is the main engineering reference for review.

## 1. The idea

A spec describes complete atomic actions. An implementation organizes work around functions, loops,
buffers, storage, and I/O. Their boundaries need not coincide: one action may span several calls,
one call may perform several actions, and effects from different actions may interleave. Compaction
and recovery also change how protocol state is represented.

The proof must explain the implementation's state and observable effects through legal spec behavior.
Different implementation patterns need different evidence:

| Pattern | What needs to be explained | How the log helps |
|---|---|---|
| Batching and interleaving | Effects occur in an order or grouping different from atomic spec actions | Records identify the effects; segment and exchange proofs justify a legal grouping and order |
| Snapshot and compaction | The code retains a summary and a suffix, while the spec retains the logical history | Earlier records provide the history against which the compact representation is checked |
| Persistence and recovery | Restored state must be justified even when the storage contents are opaque to the verifier | Persistence certificates connect storage guarantees to an established log prefix |

Direct refinement can also use auxiliary state to establish these facts. Ghost logs organize the
reasoning around common records and proof interfaces. Developers supply the implementation-specific
coupling and action proofs, while reusing rules for histories, outputs, certificates, and composition.

The production entry log contains `Recv`, `Tick`, `Set`, `Send`, `Close`, and `Mark` records. Replay
applies the `Set` records to protocol state; the other records describe triggers, sends, certified
boundaries, and host events. Sends and actual I/O require their own bindings—equal replay states alone
do not establish equal observable behavior. Ghost instrumentation is erased from executable code.

## 2. Architecture

### The two main obligations

**Faithfulness.** A coupling predicate relates the concrete state to the log. It may include a state
view, a compacted representation, or a durable certificate; it need not be a single equality between
the current code state and replay. Input and output bindings connect real requests, messages, and
host-visible results to the records that justify them. Functions preserve these relations as they run.

**Action validity.** Closing a segment proves that its recorded effects satisfy a complete spec action:
its parameters, guard, updates, unchanged fields, and outputs. A label or a successful guard check alone
is insufficient. When effects interleave, exchange rules justify the rearrangement used to form the
segment. The developer still proves that each code path meets these contracts.

A helper may leave an action unfinished, and a function may close several actions. Replay of an open
tail can contain partial updates without yet being a reachable atomic spec state. The core refinement
theorem applies to a closed history; the implementation must also justify any I/O it exposes while work
remains open. The [contract framework](theory/contract-framework.md) develops these obligations and their
composition, including batching, compaction, recovery, and concurrency examples.

```text
Implementation state and actual I/O
    | coupling and input/output bindings
    v
Effect history
    | certified action segments
    v
Per-node spec execution
    | node certificates, causal delivery, and environment contracts
    v
Distributed spec execution
    | protocol safety theorem
    v
Claimed safety properties
```

Distributed composition is conditional on the schedule and environment satisfying its premises.
The transport and host must establish those premises or supply explicit trusted contracts. Local
segment validity alone does not prove distributed safety or liveness.

### Where the reusable code lives

| Responsibility | Source |
|---|---|
| Protocol interface, replay, boundaries, closure, and the local refinement theorem | [ghost_log_core.rs](../../src/protocol/ghost_log_core.rs) |
| Segment shape, labels, and routing | [ghost_log_local.rs](../../src/protocol/ghost_log_local.rs) |
| Protected ghost state: the log's handle (`GLog`: `open_with` / `certify_with`, `set_next`, `send`, `close_done`; a write or a message is recorded only as the permission's next one), grow-only records (`GHist`), guarded resources (`guarded_resource!`); a segment's permission | [ghost_log_handle.rs](../../src/protocol/ghost_log_handle.rs), [ghost_log_node.rs](../../src/protocol/ghost_log_node.rs) |
| Whole closed segments recorded event by event under a permission (`record_closed`, `record_to`) | [ghost_log_stepwise.rs](../../src/protocol/ghost_log_stepwise.rs) |
| Constructing a complete group of records | [ghost_log_group.rs](../../src/protocol/ghost_log_group.rs) |
| Binding actual outputs and wire messages to records | [ghost_log_bind.rs](../../src/protocol/ghost_log_bind.rs), [ghost_log_wire.rs](../../src/protocol/ghost_log_wire.rs), [ghost_log_outputs.rs](../../src/protocol/ghost_log_outputs.rs) |
| Persistence certificates | [ghost_log_certs.rs](../../src/protocol/ghost_log_certs.rs) |
| Deferred recording and interleaved actions | [ghost_log_defer.rs](../../src/protocol/ghost_log_defer.rs), [ghost_log_tickets.rs](../../src/protocol/ghost_log_tickets.rs), [ghost_log_tickets_env.rs](../../src/protocol/ghost_log_tickets_env.rs) (one open action with the environment's stutters between its effects), [ticket bridge](../../src/protocol/ghost_log_tickets_bridge.rs) |
| Distributed composition, including environment steps | [ghost_log_compose.rs](../../src/protocol/ghost_log_compose.rs) |
| The schedule built from a run, so that composition rests on per-call and per-packet contracts (A18) | [ghost_log_run.rs](../../src/protocol/ghost_log_run.rs) |
| The run model: those contracts from each node's per-call guarantees and its two I/O records (A20), and runs with restarts | [ghost_log_exec.rs](../../src/protocol/ghost_log_exec.rs), [ghost_log_crash.rs](../../src/protocol/ghost_log_crash.rs) |

Protocol instances live under [Raft](../../src/protocol/Raft/), [RaftOR](../../src/protocol/RaftOR/),
[Kademlia](../../src/protocol/Kademlia/), [Timely](../../src/protocol/Timely/), [TCP](../../src/protocol/Tcp/),
[TiKV](../../src/protocol/TiKV/) (Percolator transactions), [Quic](../../src/protocol/Quic/) (RFC 9000 streams and flow
control), [Delta](../../src/protocol/Delta/) (the Delta Lake commit protocol), and [Qdrant](../../src/protocol/Qdrant/). They supply event
semantics, action predicates, and the connection to the protocol's distributed model. Implementation
views, coupling, bindings, and path proofs live with each port.

Another implementation can reuse a protocol instance when its spec revision and interfaces agree.
Its representation and code paths still need proofs. The framework document describes the contracts
conceptually; the source defines the importable APIs. The
[library audit](theory/library-audit.md) records earlier measurements and the division of proof work.

### What humans review

The proof structure gives reviewers a common place to inspect what a theorem means. The review covers
the spec and claimed property, state and message views, coupling, action and exchange semantics, I/O
bindings, supported configurations, host assumptions, and trusted code. Changes made while porting
the upstream implementation are part of this review too.

The established case studies collect their definitions in `surface/` directories and publish
`audit-surface.md` indexes. Verus checks the derivations that use these definitions; reviewers need not
reconstruct every proof body. The definitions and trusted promises still need semantic review, and the
index must cover the theorem and entry points actually checked. This organization does not by itself
establish a fixed audit size. See [the guide's review procedure](verification-guide.md#10-give-reviewers-a-single-starting-point).

## 3. How the method is applied

The [verification guide](verification-guide.md) gives the full workflow:

1. **State the claim.** Pin the implementation, spec, and toolchain. Identify entry points, observations,
   supported features, failure conditions, and environmental assumptions.
2. **Choose the spec and reuse plan.** Reuse the shared library and compatible protocol instances.
   Report necessary spec changes with their rationale and proof impact before applying them.
3. **Port faithfully.** Preserve executable behavior, control flow, function boundaries, and update order.
   Keep Verus compatibility adaptations separate from instrumentation and intentional bug fixes.
4. **Prove coupling and action validity.** Keep the ghost state behind the library's handles, record effects
   through them, and maintain the implementation invariant. Give each segment its permission (one spec action,
   with its writes in order and its messages) before its first record; every write and message recorded is then
   the permission's next one, and the close needs only that none is left. Where actions
   interleave, tickets carry the permissions.
5. **Connect the system boundary.** Send every message through an interface that requires its record, keep
   both halves of IOMatch against the host's own records, and bind storage results to records. Then compose:
   the nodes' logs, under premises about single calls and packets only, form a behavior of the distributed
   spec (`theorem_exec_run`, `theorem_compose`), whose safety theorem gives the claim.
6. **Package the evidence.** Run the required verification and fidelity checks. Publish the review
   definitions, trusted assumptions, scope, commands, versions, and results together.

To begin with the shared-core toy, run this from the repository root using the latest stable Verus and
its matching Rust toolchain, installed as the [quick start](../quickstart.md) does:

```bash
VERUS_BIN=/absolute/path/to/verus
"$VERUS_BIN" --crate-type=lib --num-threads 4 src/lib.rs \
  --verify-only-module examples::ghost_log_toy::model \
  --verify-only-module examples::ghost_log_toy::image \
  --verify-only-module examples::ghost_log_toy::server \
  --verify-only-module examples::ghost_log_toy::path
```

This is a targeted check against the dependencies' contracts. The guide records a successful run at a
specific revision; full library and case-study verification require their own checks.

The proofs apply to the Verus ports under their contracts. Port ledgers, differential tests, and
instrumentation checks provide evidence about correspondence to upstream; they do not alone prove
semantic equivalence. Likewise, a failed proof needs diagnosis and an upstream witness before it is
reported as a confirmed upstream bug.

Shared-memory concurrency needs synchronization and interference contracts in addition to Rust's
memory-safety guarantees. The concurrency experiments demonstrate particular instances; they do not
establish support for arbitrary safe Rust programs. Liveness also requires a separate argument.

## 4. Case studies

See each case’s scope and revision-specific evidence for the claims proved in this checkout.

| Case | Proof and implementation | Scope and review entry points |
|---|---|---|
| **raft-rs** | [Port](../../src/ports/raftrs/) with Raft safety and read-output composition, membership, snapshots, and certificate-based restart | [Roadmap](raftrs/roadmap.md), [gate](raftrs/gate.md), [audit surface](raftrs/audit-surface.md), [verification summary](raftrs/verification-summary.md). Storage and host contracts constrain the result; features such as `batch_append` and `request_snapshot` remain excluded |
| **Mako** | [Rust Raft core](../../src/ports/mako/) in a separate crate, with node certificates and Raft safety composition | [Roadmap](mako/roadmap.md), [host contract](mako/host-contract.md), [audit surface](mako/audit-surface.md). Core scope, static membership, no snapshots; its exported spec is pinned separately |
| **libp2p-kad** | [Kademlia port](../../src/ports/kad/) covering routing, lookups, records, providers, and maintenance, with distributed property proofs | [Roadmap](libp2p/roadmap.md), [host assumptions](libp2p/gate.md), [audit surface](libp2p/audit-surface.md). The current port includes [documented fixes](libp2p/fixes.md); transport contracts and topology premises qualify the results |
| **Timely** | [Progress-core port](../../src/ports/timely/) connected to the Combined model and composed frontier safety | [Roadmap](timely/roadmap.md), [gate](timely/gate.md), [audit surface](timely/audit-surface.md). Root-scope execution, timestamp laws, and operator/transport contracts define the main result; nested-scope results retain additional interface assumptions |
| **OpenRaft** | [Engine/carrier port](../../src/ports/openraft/), RaftOR spec, and composition proofs. Every Engine entry point and `RaftCore` method keeps the coupling; I/O matching covers inbound requests, replication streams, heartbeats, and replies; follower AppendEntries is certified through tickets. The port carries verified fixes for F-O1, F-O3 and F-O5 (reported upstream) and upstream's own fixes for F-O2, F-O4 and #2169, so no finding row remains ([fixes](openraft/fixes.md)) | [Roadmap](openraft/roadmap.md), [coupling](openraft/coupling.md). Host contracts (K rows) are trusted, and so are 13 of the 27 O3 boundary rows (12 are proved and 2 are gone with fixes). Cross-node facts (B rows 37, 38, 40, 47) and two local rows (B 51, the snapshot cursor) also remain open, and F-O3's verified crediting is not yet connected to the read path (K row 49). The [contract audit](openraft/contract-audit.md) checks every trusted row against upstream |
| **smoltcp** | [TCP socket port](../../src/ports/smoltcp/) refined against an RFC 9293 [endpoint spec](../../src/protocol/Tcp/), with robustness against any peer (R1–R4) and two-endpoint byte-stream safety (S1–S3) | [Roadmap](smoltcp/roadmap.md), [coupling](smoltcp/coupling.md), [spec notes](smoltcp/spec.md). The interface, the wire codec, the clock and Cubic congestion control are trusted. The port carries eleven documented fixes, all proved ([fixes](smoltcp/fixes.md)): five reported upstream, and TCP-05 to TCP-09 and TCP-12, not reported. Premises exclude the other reproduced defects (TCP-01, TCP-03, TCP-15 and TCP-16, fixes deferred); TIME-WAIT's timer (P4) is kept as a deliberate deviation from RFC 9293. S1–S3 cover one incarnation of a connection; S4 (reusing a 4-tuple) and an audit surface remain open |
| **TiKV** | [Transaction-layer port](../../src/ports/tikv/) of TiKV v8.5.8 (MVCC, the command actions, the latches and the scheduler) refined against a [Percolator spec](../../src/protocol/TiKV/) with atomicity and snapshot isolation. The spec extends Shuai Mu's classic two-phase model with async commit, one-phase commit, pessimistic transactions and GC, with safety re-proved. A sequential host and a concurrent host run the commands; in the concurrent host, worker threads share the latches and the scheduler. Several stores are composed | [Roadmap](tikv/roadmap.md), [distributed spec](tikv/dist-spec.md), [coupling](tikv/coupling.md), [host contract](tikv/host-contract.md), [audit surface](tikv/audit-surface.md). The engine and raftstore, the codec, the concurrency manager, and the client and TSO are trusted contracts. In-memory pessimistic locks, lock waiting, scans and several write features are outside the gate, and the concurrent host admits no pessimistic acquire. The port carries verified fixes of T-4 and, in part, T-3 ([fixes](tikv/fixes.md)), not yet reported upstream; premises exclude the remaining reproduced defects |
| **quinn-proto** | [Stream-layer port](../../src/ports/quinn/) (streams, their states, credit-based flow control) refined against an RFC 9000 [stream spec](../../src/protocol/Quic/); two endpoints composed through the run model | [Roadmap](quinn/roadmap.md) (§9: the six obligations, point by point), [coupling](quinn/coupling.md), [spec](quinn/spec.md). Six send interfaces; the three BLOCKED frames are outside the spec |
| **delta-rs** | [Commit-loop and conflict-checker port](../../src/ports/deltars/) refined against a [Delta Lake commit spec](../../src/protocol/Delta/): writers and the object store as nodes of a distributed spec, the store a contract node | [Roadmap](delta-rs/roadmap.md) (§9.1: the six obligations), [coupling](delta-rs/coupling.md), [spec](delta-rs/spec.md). The conditional-put committer; the object store and its listing are host contracts |
| **Qdrant** | [`ConsensusStateMachine` port](../../src/ports/qdrant/) (cluster metadata operations applied through plan and actions) against a [spec](../../src/protocol/Qdrant/) of the operations and the module's crash rule | [Roadmap](qdrant/roadmap.md), [host](qdrant/host.md), [spec](qdrant/spec.md). Findings are against `dev`; no release ships the module yet |
| **PQSee** | [Corrected pqsee-rs capture port](../../src/ports/pqsee/) and [passive stream model](../../src/protocol/Pqsee/) | [Results](pqsee/verification-summary.md), [host contract](pqsee/host-contract.md) and [review index](pqsee/audit-surface.md). One TCP direction, one two-sided TLS interpreter or one QUIC direction per Retry epoch |
| **kube-rs** | [Watcher and reflector](https://github.com/reflex-prover/kube-rs-ported/blob/main/src/ports/kube/) and [snapshot model](https://github.com/reflex-prover/kube-rs-ported/blob/main/src/protocol/Kube/) | [Results](https://github.com/reflex-prover/kube-rs-ported/blob/main/docs/ghost-log/kube/verification-summary.md), [host contracts](https://github.com/reflex-prover/kube-rs-ported/blob/main/docs/ghost-log/kube/host-contract.md), [review index](https://github.com/reflex-prover/kube-rs-ported/blob/main/docs/ghost-log/kube/audit-surface.md). ListWatch and StreamingList, the client's watch-line decoding, one writer |
| **ureq-proto** | [Client port](https://github.com/reflex-prover/ureq-proto-ported/blob/main/src/ports/ureq/) and [HTTP/1.1 framing model](https://github.com/reflex-prover/ureq-proto-ported/blob/main/src/protocol/Http1/) | [Results](https://github.com/reflex-prover/ureq-proto-ported/blob/main/docs/ghost-log/ureq/verification-summary.md), [host contract](https://github.com/reflex-prover/ureq-proto-ported/blob/main/docs/ghost-log/ureq/host-contract.md), [review index](https://github.com/reflex-prover/ureq-proto-ported/blob/main/docs/ghost-log/ureq/audit-surface.md). One client connection against any server; parsing a head is the host's (`httparse`) |
| **actix-http** | [Codec port](https://github.com/reflex-prover/actix-http-ported/blob/main/src/ports/actix/) and [connection model](https://github.com/reflex-prover/actix-http-ported/blob/main/src/protocol/Http1Conn/), on the framing model of the ureq-proto case | [Results](https://github.com/reflex-prover/actix-http-ported/blob/main/docs/ghost-log/actix/verification-summary.md), [host contract](https://github.com/reflex-prover/actix-http-ported/blob/main/docs/ghost-log/actix/host-contract.md), [review index](https://github.com/reflex-prover/actix-http-ported/blob/main/docs/ghost-log/actix/audit-surface.md). One connection against any peer; parsing a head is the host's (`httparse`), and the responses the server sends are not covered |
| **MongoDB Rust driver** | [Port](https://github.com/reflex-prover/mongo-rust-driver-ported/blob/main/src/ports/sdam/) and [model](https://github.com/reflex-prover/mongo-rust-driver-ported/blob/main/src/protocol/Sdam/) | [Results](https://github.com/reflex-prover/mongo-rust-driver-ported/blob/main/docs/ghost-log/sdam/verification-summary.md), [host contract](https://github.com/reflex-prover/mongo-rust-driver-ported/blob/main/docs/ghost-log/sdam/host-contract.md), [review index](https://github.com/reflex-prover/mongo-rust-driver-ported/blob/main/docs/ghost-log/sdam/audit-surface.md). One client against any servers and any order of replies, with the operations' copies of the description. Monitors, pools and the loop around a selection are not ported |
| **snow** | [Port](https://github.com/reflex-prover/snow-ported/blob/main/src/ports/snow/) and [model](https://github.com/reflex-prover/snow-ported/blob/main/src/protocol/Noise/) | [Results](https://github.com/reflex-prover/snow-ported/blob/main/docs/ghost-log/snow/verification-summary.md), [host contract](https://github.com/reflex-prover/snow-ported/blob/main/docs/ghost-log/snow/host-contract.md), [review index](https://github.com/reflex-prover/snow-ported/blob/main/docs/ghost-log/snow/audit-surface.md). One party of a session, with any peer and any application. Keys are compared by their derivation; secrecy and authenticity are not claimed, and the parser of protocol names is the host's |
| **Restate sdk-shared-core** | [Port](https://github.com/reflex-prover/sdk-shared-core-ported/blob/main/src/ports/restate/) and [model](https://github.com/reflex-prover/sdk-shared-core-ported/blob/main/src/protocol/Restate/) | [Results](https://github.com/reflex-prover/sdk-shared-core-ported/blob/main/docs/ghost-log/restate/verification-summary.md), [host contract](https://github.com/reflex-prover/sdk-shared-core-ported/blob/main/docs/ghost-log/restate/host-contract.md), [review index](https://github.com/reflex-prover/sdk-shared-core-ported/blob/main/docs/ghost-log/restate/audit-surface.md). Any number of endpoints that run the attempts of one invocation; comparing two attempts assumes a runtime that follows the protocol document. The server, the codec and the SDKs on top are not ported |
| **Lighthouse** | [Port](https://github.com/reflex-prover/lighthouse-ported/blob/main/src/ports/forkchoice/) and [model](https://github.com/reflex-prover/lighthouse-ported/blob/main/src/protocol/ForkChoice/) | [Results](https://github.com/reflex-prover/lighthouse-ported/blob/main/docs/ghost-log/forkchoice/verification-summary.md), [host contract](https://github.com/reflex-prover/lighthouse-ported/blob/main/docs/ghost-log/forkchoice/host-contract.md), [review index](https://github.com/reflex-prover/lighthouse-ported/blob/main/docs/ghost-log/forkchoice/audit-surface.md). The fork choice of one node, with any calls in any order, copies to the disk and crashes. Gloas, payloads that the execution layer finds invalid, and the rest of the beacon node are not covered |
| **tough** | [Port](https://github.com/reflex-prover/tough-ported/blob/main/src/ports/tuf/) and [model](https://github.com/reflex-prover/tough-ported/blob/main/src/protocol/Tuf/) | [Results](https://github.com/reflex-prover/tough-ported/blob/main/docs/ghost-log/tuf/verification-summary.md), [host contract](https://github.com/reflex-prover/tough-ported/blob/main/docs/ghost-log/tuf/host-contract.md), [review index](https://github.com/reflex-prover/tough-ported/blob/main/docs/ghost-log/tuf/audit-surface.md). One client against any repository and any network, one call at a time, with restarts and crashes. Parsing, signatures and hashes are the host's |
| **GotaTun** | [Port](https://github.com/reflex-prover/gotatun-ported/blob/main/src/ports/wg/) and [model](https://github.com/reflex-prover/gotatun-ported/blob/main/src/protocol/WireGuard/) | [Results](https://github.com/reflex-prover/gotatun-ported/blob/main/docs/ghost-log/wg/verification-summary.md), [host contract](https://github.com/reflex-prover/gotatun-ported/blob/main/docs/ghost-log/wg/host-contract.md), [review index](https://github.com/reflex-prover/gotatun-ported/blob/main/docs/ghost-log/wg/audit-surface.md). Any number of tunnels that share one table of indices, with any peer, one call at a time. Cryptography, decoding, routing and clocks are the host's; secrecy and authenticity are not claimed |
| **Malachite** | [Port](https://github.com/reflex-prover/malachite-ported/blob/main/src/ports/malachite/) and [model](https://github.com/reflex-prover/malachite-ported/blob/main/src/protocol/Tendermint/) | [Results](https://github.com/reflex-prover/malachite-ported/blob/main/docs/ghost-log/malachite/verification-summary.md), [host contract](https://github.com/reflex-prover/malachite-ported/blob/main/docs/ghost-log/malachite/host-contract.md), [review index](https://github.com/reflex-prover/malachite-ported/blob/main/docs/ghost-log/malachite/audit-surface.md). Any number of correct validators at one height, their calls in any order, with less than a third of the voting power faulty. Safety only. Signatures, the engine and restarts are the host's |
| **pubgrub** | [Port](https://github.com/reflex-prover/pubgrub-ported/blob/main/src/ports/pubgrub/) and [model](https://github.com/reflex-prover/pubgrub-ported/blob/main/src/protocol/PubGrub/) | [Results](https://github.com/reflex-prover/pubgrub-ported/blob/main/docs/ghost-log/pubgrub/verification-summary.md), [host contract](https://github.com/reflex-prover/pubgrub-ported/blob/main/docs/ghost-log/pubgrub/host-contract.md), [review index](https://github.com/reflex-prover/pubgrub-ported/blob/main/docs/ghost-log/pubgrub/audit-surface.md). Any facts in any order, any decisions and any number of branches, one call at a time. Safety only. The host's version type must meet the host contract; priorities and uv's own loop are not covered |
| **Firecracker** | [Port](https://github.com/reflex-prover/firecracker-ported/blob/main/src/ports/vsock/) and [model](https://github.com/reflex-prover/firecracker-ported/blob/main/src/protocol/Vsock/) | [Results](https://github.com/reflex-prover/firecracker-ported/blob/main/docs/ghost-log/vsock/verification-summary.md), [host contract](https://github.com/reflex-prover/firecracker-ported/blob/main/docs/ghost-log/vsock/host-contract.md), [review index](https://github.com/reflex-prover/firecracker-ported/blob/main/docs/ghost-log/vsock/audit-surface.md). One virtio-vsock device with any guest, any host programs, snapshots and restarts. Safety only. That a timed-out connection is closed, and a driver that takes the reset event before older packets, are not covered |

For fidelity and defect evidence, consult the case's port audit and findings:
[raft-rs](raftrs/port-audit.md) / [findings](raftrs/findings.md),
[Mako](mako/roadmap.md) / [findings](mako/findings.md),
[Kad](libp2p/port-audit.md) / [findings](libp2p/findings.md),
[Timely](timely/port-audit.md) / [findings](timely/findings.md),
[OpenRaft](openraft/port-audit.md) / [findings](openraft/findings.md),
[smoltcp](smoltcp/port-audit.md) / [findings](smoltcp/findings.md),
[TiKV](tikv/port-audit.md) / [findings](tikv/findings.md),
[quinn](quinn/port-audit.md) / [findings](quinn/findings.md),
[PQSee](pqsee/port-audit.md) / [findings](pqsee/findings.md),
[kube-rs](https://github.com/reflex-prover/kube-rs-ported/blob/main/docs/ghost-log/kube/port-audit.md) / [findings](https://github.com/reflex-prover/kube-rs-ported/blob/main/docs/ghost-log/kube/findings.md),
[ureq-proto](https://github.com/reflex-prover/ureq-proto-ported/blob/main/docs/ghost-log/ureq/port-audit.md) / [findings](https://github.com/reflex-prover/ureq-proto-ported/blob/main/docs/ghost-log/ureq/findings.md),
[actix-http](https://github.com/reflex-prover/actix-http-ported/blob/main/docs/ghost-log/actix/port-audit.md) / [findings](https://github.com/reflex-prover/actix-http-ported/blob/main/docs/ghost-log/actix/findings.md),
[MongoDB Rust driver](https://github.com/reflex-prover/mongo-rust-driver-ported/blob/main/docs/ghost-log/sdam/port-audit.md) / [findings](https://github.com/reflex-prover/mongo-rust-driver-ported/blob/main/docs/ghost-log/sdam/findings.md),
[snow](https://github.com/reflex-prover/snow-ported/blob/main/docs/ghost-log/snow/port-audit.md) / [findings](https://github.com/reflex-prover/snow-ported/blob/main/docs/ghost-log/snow/findings.md),
[Restate sdk-shared-core](https://github.com/reflex-prover/sdk-shared-core-ported/blob/main/docs/ghost-log/restate/port-audit.md) / [findings](https://github.com/reflex-prover/sdk-shared-core-ported/blob/main/docs/ghost-log/restate/findings.md),
[Lighthouse](https://github.com/reflex-prover/lighthouse-ported/blob/main/docs/ghost-log/forkchoice/port-audit.md) / [findings](https://github.com/reflex-prover/lighthouse-ported/blob/main/docs/ghost-log/forkchoice/findings.md),
[tough](https://github.com/reflex-prover/tough-ported/blob/main/docs/ghost-log/tuf/port-audit.md) / [findings](https://github.com/reflex-prover/tough-ported/blob/main/docs/ghost-log/tuf/findings.md),
[GotaTun](https://github.com/reflex-prover/gotatun-ported/blob/main/docs/ghost-log/wg/port-audit.md) / [findings](https://github.com/reflex-prover/gotatun-ported/blob/main/docs/ghost-log/wg/findings.md),
[Malachite](https://github.com/reflex-prover/malachite-ported/blob/main/docs/ghost-log/malachite/port-audit.md) / [findings](https://github.com/reflex-prover/malachite-ported/blob/main/docs/ghost-log/malachite/findings.md),
[pubgrub](https://github.com/reflex-prover/pubgrub-ported/blob/main/docs/ghost-log/pubgrub/port-audit.md) / [findings](https://github.com/reflex-prover/pubgrub-ported/blob/main/docs/ghost-log/pubgrub/findings.md),
[Firecracker](https://github.com/reflex-prover/firecracker-ported/blob/main/docs/ghost-log/vsock/port-audit.md) / [findings](https://github.com/reflex-prover/firecracker-ported/blob/main/docs/ghost-log/vsock/findings.md),
[delta-rs](delta-rs/port-audit.md) / [findings](delta-rs/findings.md), and
[Qdrant](qdrant/port-audit.md) / [findings](qdrant/findings.md).
These records distinguish proof failures, reproduced defects, fixes, and other discovery methods.

Additional systems appear in the [case-study research](case-studies/selection.md). Those studies and
branch experiments are separate from the ports listed above. Neither raft-rs nor the TiKV case establishes
verification of TiKV as a whole: raftstore, the storage engine and TiDB are outside both.

## 5. Docs map

| What you want to do | Where to start |
|---|---|
| Verify a new Rust system | [Verification guide](verification-guide.md); to direct an AI agent through it, the [agent playbook](agent-playbook.md); to let an agent work through a queue of cases unattended, the [autonomous case prompt](autonomous-case-prompt.md) and the [round 9 queue](case-studies/survey/round9/queue.md) |
| Read the proof contracts | [Contract framework](theory/contract-framework.md), then the shared library source in §2 |
| Understand the abstraction and its limits | [Theory notes](theory/README.md), [log abstraction](theory/log-abstraction.md), [rule-based refactoring](theory/rule-based-refactoring.md) |
| Inspect protocol models | [Raft spec](spec/raft-spec.md), [RaftOR spec and changes](spec/openraft-spec.md), [Kademlia spec](libp2p/spec.md), [Timely spec](spec/timely-spec.md), [TCP endpoint spec](smoltcp/spec.md), [Percolator spec (TiKV)](../../src/protocol/TiKV/model.rs) with its [per-node distributed spec](tikv/dist-spec.md) and [coupling](tikv/coupling.md) |
| Review an implementation proof | The case's audit surface, gate, views, host contracts, and port audit linked in §4 |
| Check proof-size measurements | [Dated library and case-study audit](theory/library-audit.md) |
| Read earlier design discussions | [Method design](method/design.md), [implementation patterns](method/failure-patterns.md); use the current guide and framework for the proof interfaces |
| Compare related work | [Related work](method/related-work.md), [log abstraction](theory/log-abstraction.md) |
| Work on the paper | [Draft abstract and introduction](paper/abstract-intro.md), [story notes](paper/story.md), [naming notes](paper/naming.md) |
| Trace external evidence for the review motivation | [LLM testing and human review](theory/llm-testing-human-review-evidence.md), with original sources; this is separate from evidence for our proofs |
| Explore additional case studies | [Selection](case-studies/selection.md), [candidate slate](case-studies/slate.md), [spec sourcing](case-studies/spec-sourcing.md) |

**Examples with source in the repository:** start with the
[shared-core toy](../../src/examples/ghost_log_toy/mod.rs). The
[contract experiment](../../experiments/ghost-log/contract-example/README.md) explores exchange and
concurrency using its own framework implementation. The
[single-action-close experiment](../../experiments/ghost-log/single-action-close/README.md) develops
ticket and closure rules. Their READMEs explain the APIs and reproduction commands.

**Historical prototype records:**
[group commit](../../experiments/ghost-log/group-commit-comparison/README.md),
[storage variants](../../experiments/ghost-log/group-commit-variants/README.md),
[shared patterns](../../experiments/ghost-log/shared-pattern-framework/README.md), and
[deferred queries](../../experiments/ghost-log/deferred-query-comparison/README.md)
record comparisons and their limitations. Their prototype sources and scripts are not yet included
in the repository, as the individual READMEs state.

## 6. Phases and progress

Each case maintains its own progress history. The roadmaps are the source for phase definitions,
completion records, and outstanding work; this page does not duplicate their status tables.

| Work line | Progress record |
|---|---|
| raft-rs, including shared-library and audit-surface refactoring (`A`) | [raft-rs roadmap](raftrs/roadmap.md) |
| Kademlia (`K`) | [Kad roadmap](libp2p/roadmap.md) |
| Timely (`D`) | [Timely roadmap](timely/roadmap.md) |
| OpenRaft (`O`) | [OpenRaft roadmap](openraft/roadmap.md) |
| Mako | [Mako roadmap](mako/roadmap.md) |
| smoltcp (`N`) | [smoltcp roadmap](smoltcp/roadmap.md) |
| TiKV's transaction layer (`T`, with the `1PC`, `MS`, `GC`, `C` and `CS` steps) | [TiKV roadmap](tikv/roadmap.md) |
| quinn-proto's stream layer (`Q`) | [quinn roadmap](quinn/roadmap.md) |
| delta-rs (`DL`) | [delta-rs roadmap](delta-rs/roadmap.md) |
| Qdrant's consensus state machine (`QD`) | [Qdrant roadmap](qdrant/roadmap.md) |
| The shared handles and the run model across the cases (`A18` to `A21`) | [raft-rs roadmap](raftrs/roadmap.md) §3 |

Roadmaps retain earlier plans and results. Read later progress entries alongside the current code:
an old branch label, exclusion, or verification count may describe a superseded stage.

## 7. Reading the ledgers

| Term | Meaning and source |
|---|---|
| `diff-1` / `diff-2` | Compatibility port changes / proof instrumentation; see each port audit |
| Transformation labels such as `T` and `TO` | Case-specific categories of allowed port adaptations, defined in the corresponding port audit |
| Boundary labels such as `B`, `KG`, `G`, and OpenRaft's `K` | Scope restrictions and host/environment conditions; consult the case's gate and coupling documents |
| `surface/`, `gate.md`, `views.md`, `audit-surface.md` | Definitions and generated indexes used for human review; edit generated material through its source schema or generator |
| `Couple`, `Exchange`, `Segment`, `Close` | Responsibilities in the contract design; concrete APIs and instances are linked in §2 |
| `GLog`, `GHist`, `Perm`, IOMatch, send interface, P1 to P3 | The current framework's terms: the protected log and records, a segment's permission, the match of the log with the host's I/O records, the function a message must leave through, and the run model's trusted premises. Defined in the [verification guide](verification-guide.md) |

Identifiers belong to their case or document. A phase marked complete establishes the result recorded
there, with its stated revision, assumptions, and verification scope.
