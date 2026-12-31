# Round 9: popular Rust systems for the next cases (2026-12-21)

ReFlex has verified eleven systems ([list](../../../../verified-systems.md)). This round looks for the next ones and
orders them into a [queue](queue.md) for an autonomous worker, which follows
[`autonomous-case-prompt.md`](../../../autonomous-case-prompt.md). New cases go in their own repositories, mounted in
reflex at `cases/<sys>-ported`, as kube-rs is.

Nothing upstream was built or run. Every lead below was read in the code and still needs its witness on
unmodified upstream. Leads that may be security issues are not described in these files: they are held
privately, and a worker treats them under the prompt's security rule. Facts are tagged *(run)* when measured on 2026-12-21, *(read)* when taken from code, documents
or issues, and *(prior)* when carried over from rounds 7 and 8 without a new check.

## Criteria

The criteria of [selection.md](../../selection.md) §1, as amended on 2026-11-03 (lock-based concurrency and a little
rewritable `unsafe` are allowed), with these changes:

- **Impact ranks first.** The request was for popular systems.
- **New, required: a license that lets us publish the port.** The ports are now public repositories. HotShot ("all
  rights reserved") and aptos-core (a non-commercial source license) fail. MonadBFT (GPL-3.0), Linux's Rust Binder
  (GPL-2.0) and libsignal (AGPL-3.0) fail as written; publishing a copyleft port is a decision for the owner.
- **New, recorded: each upstream's policy on AI-written contributions.** Workers never report upstream, but a person
  who does must know the rules (below).
- **Dropped:** the three-week budget per case and the performance comparison in a real system (now a tie-break), both
  from the OSDI '27 schedule. A protocol family new to the case set is a tie-break, not a requirement.

## Method

Four domain slices ran in parallel: data systems, network and security protocols, coordination and
infrastructure, and decentralized systems. Each first re-checked its part of the round 7 and 8 backlog at today's
HEAD, then searched for new names, and measured the most promising at a pinned commit: stars and activity (`gh api`),
crates.io downloads over 90 days, the license files, the AI policy files, the core's line count with a stated
counter, its `unsafe`, locks, atomics and `async`, each bug link's state, and the first lead's line at the pin.

A second agent then re-measured every go and conditional claim of each slice from fresh clones and wrote the slice
report; the four checks made 140 corrections. A completeness critic searched for what all four missed (most
downloaded protocol crates, most-starred Rust repositories, Rust from large companies, 2025-2026 advisories), and a
further agent fact-checked its additions (28 corrections; IronRDP fell from go to conditional, because no fix
was shown to break the MS-RDPEDYC properties on legal input). About 270 names were considered in all; every one dropped is listed with
its reason in its slice report.

## Result

| Verdict | Count | Cases |
|---|---:|---|
| go | 15 | ureq-proto, actix-http, rustls (TLS 1.3 client), h2, Firecracker virtio-vsock, PubGrub (uv), Lighthouse fork choice, snow (Noise), GotaTun (WireGuard), MongoDB driver SDAM, Restate sdk-shared-core, tough (TUF), Malachite, Arroyo checkpoints, chitchat |
| conditional | 21 | hyper HTTP/1, IronRDP channels, quiche streams, Agave Votor, libp2p-gossipsub, Temporal sdk-core, SlateDB, tikv/raft-engine, Supabase ETL, ntpd-rs, arti flow control, sctp-proto, mdns-sd, finality-grandpa, Commonware Simplex, Reth transaction pool, LDK interactive transactions, BDK chain, iroh-gossip, tendermint-rs light client, OpenVMM VMBus |
| no (measured) | 15 | RisingWave barriers, Chroma wal3, tikv/client-rust, rustic, rumqttc, netstack3, Crucible, kube-leader-election, trust-quorum, Corrosion, foca, MonadBFT, omnipaxos, Sui Mysticeti, matrix-sdk-crypto |

The [queue](queue.md) takes the fifteen go cases and seven conditional ones, in this order: the HTTP/1.1 pair first
(the smallest clean core, then the server side of the same spec), then by impact, with cases that share a spec next
to each other. Each conditional row names the phase-1 check that decides it. Agave Votor has since left the
queue: an outside contributor is doing it ([#71](https://github.com/reflex-prover/reflex/issues/71)).

## Changes to the backlog since round 8

- **rumqttc**, round 8's first backup, has had no commit in 90 days *(run)*: no.
- **kube-leader-election**: the lead was fixed upstream on 2026-12-04 (PR #126) *(run)*: no.
- **foca** has had no commit in 90 days *(run)*: no. **Crucible** measures 7.4K lines with atomics shared with I/O
  tasks *(run)*: no.
- **Restate sdk-shared-core**: go, with an open replay-order bug (#132) at v9.0.0 *(run)*.
- **chitchat**: still go; bug #110 is still open in the commit Quickwit ships *(run)*.
- **Firecracker virtio-vsock**: go; the in-scope fix first shipped in v1.19.0 (2026-12-16), so v1.18.0 is the witness.
- **GotaTun / boringtun**: go. The network slice read the OwlC paper: OwlC verified its own generated routines, not
  this code, and leaves receive-once, the demultiplexer and rekey timers outside its theorem. The coordination
  slice's drop of boringtun on OwlC grounds rests on round 8's summary and is superseded.
- **snow** (Noise): go. Round 8 dropped it by citing verified Noise implementations; criterion 7 asks about this code.
- **h2** and **rustls**: go. **Temporal sdk-core**, **SlateDB** and **tikv/raft-engine**: conditional.
- **HotShot** and **AptosBFT**: their licenses now fail *(read)*.

## What a person reporting a finding must know

Most of these projects now have rules for AI-assisted contributions. Several published them in the last month:
hyper on 2026-12-09, Firecracker on 2026-12-09. Almost all require issues, PR descriptions and comments to be written
by a person. Firecracker's rules call findings from reading source, static analysis or AI "not actionable" without
impact on a real workload, and reject unit-test witnesses alone. Lighthouse, BDK, iroh and Astral (uv) are strict;
BDK forbids PRs "opened or driven by autonomous agents". Each queue row quotes the policy and links it. Outside
auditors are also sweeping several of these codebases (actix-http had 13 advisories in six weeks, hickory-dns 46 in two
batches in 2026), so leads close fast: a worker writes the witness first.

## Files

| File | Contents |
|---|---|
| [`queue.md`](queue.md) | The ordered queue, one entry per case, with the playbook's inputs |
| [`data.md`](data.md) | Databases, storage, table formats, streaming, durable execution |
| [`network.md`](network.md) | HTTP/1-3, QUIC, TLS, VPN, Tor, NTP, WebRTC, messaging |
| [`coord.md`](coord.md) | Membership and gossip, VMMs and virtio, update systems, package resolution, Oxide |
| [`decentral.md`](decentral.md) | Consensus, fork choice and finality, Lightning and wallets, P2P, CRDTs |
| [`critic.md`](critic.md) | The completeness check: what the four slices missed, and its fact-check |
