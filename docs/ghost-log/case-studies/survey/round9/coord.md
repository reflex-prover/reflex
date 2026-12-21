# Round 9, Coordination and infrastructure (2026-12-21)

**Scope.** Control planes and schedulers, membership and gossip, leader election and leases, service discovery,
distributed locks, VMMs and virtio, container runtimes, OS and embedded protocol cores, software-update and
supply-chain protocols, package resolution, observability pipelines, and the open-source Rust of Oxide, Cloudflare
and AWS. Excluded as already verified: raft-rs, OpenRaft, the TiKV transaction layer, the smoltcp TCP socket,
rust-libp2p Kademlia, Timely progress tracking, quinn-proto streams, delta-rs, the Qdrant `ConsensusStateMachine`,
PQSee and the kube-rs watcher and reflector. Excluded as in progress elsewhere: iceberg-rust, tungstenite,
Materialize persist, Mako and CausalMesh. Criteria are those of round 9: impact first; the shape, safety, spec, size,
bug-story and prior-work rules of `selection.md` §1–§2; and two new required items, a licence that allows publishing
the port (with its SPDX id) and the upstream's policy on AI-generated contributions.

This file is the fact-checked version of the slice. A first pass measured ten candidates. This pass re-measured every
go and conditional candidate independently, re-checked the verdict-bearing facts of the five "no" candidates, and
spot-checked five of the dropped names. §4 lists every change made to the first pass.

**Method.**
- Nothing upstream was built or run. No repro was re-run. Every bug lead below was read in the code, not reproduced,
  except where a fact is marked as reproduced in an earlier round. Nothing was posted, filed or starred anywhere.
- Repository data from `gh api repos/OWNER/REPO` (stars, `pushed_at`, licence field, default branch) and
  `repos/OWNER/REPO/commits?since=2026-09-22` (90-day commit counts), run 2026-12-21. Issue and PR states, dates and
  merge commits from `gh api`; ancestry from `gh api .../compare/A...B`; GitHub advisories from `gh api /advisories/ID`;
  release dates from the releases API and from crates.io `/versions`.
- crates.io `recent_downloads` (last 90 days) and reverse-dependency totals from `https://crates.io/api/v1/crates/NAME`,
  sent with User-Agent `reflex-survey` and nothing else.
- Code: each go or conditional repository was fetched afresh at its pin (`git init` + `git fetch --depth 1
  --filter=blob:none origin <sha>`, sparse for Firecracker and uv) into this pass's own scratch directory. The first
  pass's clones were reused only for the "no" and dropped names, after checking that `HEAD` equals the pin and that the
  working tree is clean. The published crates `astral-pubgrub` 0.6.1 and 0.7.1 were downloaded from crates.io into
  their own directory, unpacked and grepped; nothing in them was run.
- Line counts come from a new counter written for this pass (not published), not the first pass's tool. It
  lexes Rust (nested block comments, strings, raw strings, byte strings, char literals versus lifetimes), removes
  brace-matched `mod` blocks annotated `#[cfg(test)]`, `#[cfg(kani)]` or `#[cfg(all|any(test, ..))]`, and counts
  non-blank lines that keep a non-comment token. String contents count as code. Shape greps run on the same text with
  string contents blanked: `async fn`, `.await`, `unsafe`, `Atomic*`/`Ordering::*`, `Mutex|RwLock`, `spawn*`.
  Function-range slices (mdns-sd) are counted the same way over the stated line ranges.
- Spec sources were opened, not just reached: the PubGrub `solver.md`, OASIS virtio 1.3 §5.10, RFC 6762, and the TUF
  specification at master (dated 2026-10-08, VERSION 1.0.37) and at the 1.0.0 commit that tough cites.
- Prior verification by web search on 2026-12-21 for each go or conditional candidate. The result is stated as "no
  public code-level proof found", never "none exists".
- Tags: (run) measured by a command in this pass; (read) read in code, docs, issues or search results in this pass;
  (prior) carried over from round 7/8 or from the first pass without re-checking.

**Pinned commits.**

| Repository | Commit | Date |
|---|---|---|
| astral-sh/pubgrub (the fork uv ships) | `6449055dabbd4f0d6b8387c06746751dd47d1d8c` (src identical to the astral-pubgrub 0.7.1 release commit `5358eccd`) | 2026-10-21 |
| pubgrub-rs/pubgrub | `65355b4a1192c5a0fadb81f301e6dea713ae78d8` | 2026-10-29 (UTC) |
| astral-sh/uv (call sites only, sparse) | `cb34a65a28e3f44e3fc2f2f4df026345965c654e` | 2026-12-21 |
| firecracker-microvm/firecracker (sparse) | `102366d22f68a2005a5b48159d8199935070743f` | 2026-12-18 |
| awslabs/tough (default branch `develop`) | `a2728e8596b9498acbd8cfe0ad7bceefc717eccf` | 2026-12-04 |
| keepsimple1/mdns-sd | `d27f1d3e012ea49389eec2262adc6d2058db709c` | 2026-12-21 (UTC) |
| quickwit-oss/chitchat | `2e8aee1404abf1570fb9fe380fe54f592b06da17` (Quickwit pins `eaa921d3`) | 2026-11-09 |
| oxidecomputer/crucible | `a2ee3e71ac809a7ba4448fb4c4ee78faf5359b23` | 2026-12-15 |
| hendrikmaus/kube-leader-election | `dcf0f03f9398e351dc92fe10368c2a724d24c322` | 2026-12-04 |
| oxidecomputer/omicron (trust-quorum) | `686a45e0147a10a556922c8b4547e8aaf6dc7223` | 2026-12-20 |
| superfly/corrosion | `fd595023f46ff1d6a8d948a8f356ecf51a4dc4f1` | 2026-12-04 |
| caio/foca | `9b9963a28edbd412363b677d9958fe5846b82482` | 2026-08-02 |

## 1. Ranked candidates

Go candidates first, ranked by impact, then the conditional one, then the "no" verdicts.

| # | Candidate | Component | Impact | Core lines | Licence | AI policy | Bug evidence | Verdict |
|---|---|---|---|---|---|---|---|---|
| 1 | **PubGrub solver `State`** (astral fork, as driven by uv) | `internal/{core,partial_solution,incompatibility,arena,small_map,small_vec}`, `term`, `version_set`, `provider`, `version-ranges` | uv 93,558★; uv pins astral-pubgrub 0.7.1 (`Cargo.toml:232`). astral-version-ranges 1,110,984 and astral-pubgrub 521,483 recent; upstream pubgrub 488,065 recent, 33 reverse deps. Gleam (22,141★) pins upstream `pubgrub = "0.3"` (run) | 3,226 (2,233 solver + 993 ranges) (run) | MPL-2.0 (run) | Astral `AI_POLICY.md`: no AI-written comments or issue text; **no autonomous agents** (read). Upstream: none found (run) | [#455](https://github.com/pubgrub-rs/pubgrub/pull/455) (unsound: a required dependency dropped) and [#82](https://github.com/astral-sh/pubgrub/pull/82) (backtrack bookkeeping) are both in the published astral-pubgrub 0.6.1, which uv pinned through its 0.13.5 bump (2026-10-21); #455 is also unfixed in upstream's current release 0.4.0. No lead open at HEAD | **go** |
| 2 | **Firecracker virtio-vsock** | `devices/virtio/vsock/{csm,unix}/*`, `device.rs`, `packet.rs`, `event_handler.rs`, `persist.rs` | 38,637★; AWS Lambda and Fargate (README, read); 680 commits in 90 days | 2,243; 6 `unsafe` (run) | Apache-2.0, plus BSD-3-Clause portions in 3 files (read) | `CONTRIBUTING.md` (2026-12-09) and `AGENTS.md`: source-reading, static-analysis and AI findings "not actionable" without real-workload impact (read) | [#6315](https://github.com/firecracker-microvm/firecracker/pull/6315) (connection silently replaced) affects the latest unfixed release v1.18.0; 454a9e84, c298cedc; known open bug [#6464](https://github.com/firecracker-microvm/firecracker/issues/6464) (fix PR #6579 open) | **go** |
| 3 | **tough** (TUF client) | `lib.rs` load path, `schema/{mod,verify,key,decoded,de,iter}`, `target_name`, `datastore`, `cache` | tough 1,213,001 recent, 11 reverse deps (sigstore, tuftool); Bottlerocket (9,722★) updater and migrator (run) | 2,922 (run) | MIT OR Apache-2.0 (read) | None found; security issues must go privately to AWS (read) | 10 GHSAs for tough (run): 7 map to T1–T6 (2 in 2026), plus a cyclic-delegation stack exhaustion and two 2021 path-traversal ones; [#963](https://github.com/awslabs/tough/pull/963) (unverified bytes cached; fixed 0.24.1, 2026-12-08). No lead open at HEAD | **go** (criterion 1 only under the delta-rs precedent) |
| 4 | **chitchat** (Quickwit scuttlebutt) | `state, delta, digest, types, failure_detector, lib` | chitchat 386★, 147,428 recent; Quickwit 11,885★ pins `eaa921d3` (run) | 2,057 (run) | MIT (run) | `AI_POLICY.md`: humans write issues, PR text and review replies; agent PRs name the model (read) | Open [#110](https://github.com/quickwit-oss/chitchat/issues/110) (reproduced in round 7, prior) and [#127](https://github.com/quickwit-oss/chitchat/issues/127); [#195](https://github.com/quickwit-oss/chitchat/pull/195) | **go** |
| 5 | **mdns-sd** responder | probing, announcing, conflicts, answering, goodbyes in `service_daemon.rs`; `Probe`/`DnsRegistry` in `service_info.rs` | 237★ but 4,855,629 recent downloads, 279 reverse deps (Slint, rqbit, matter-transport, tauri-plugin-mdns) (run) | 1,768 for the first-pass slice; about 2,024 with the interface handlers that make transitions (run) | Apache-2.0 OR MIT (read) | None found (run) | 9 in-scope fixes Oct–Dec 2026 (#526 … #585); a reading-only lead open at the pin (probe expiry is time-only) | **conditional** (criterion 1 boundary) |
| 6 | Crucible Upstairs | `upstairs/src/*` (6 files) | 276★; Oxide racks (prior) | 7,374 (run) | MPL-2.0 | None found | Open #2103, #2092 | no (size) |
| 7 | kube-leader-election | `lease.rs` | 4,218,139 recent; 1 reverse dep | 294 (run) | MIT | None found | #125/#126 fixed 2026-12-04 | no |
| 8 | trust-quorum (node) | `trust-quorum/protocol/src` | omicron 639★ | 3,056 (run) | MPL-2.0 | None found | No bug in the node core | no |
| 9 | Corrosion | `bookie, sync, change, members`, Plumtree | 1,901★; Fly.io (prior) | 2,515 (run) | Apache-2.0 | None found | Open #569 | no (shape) |
| 10 | foca | `src/*` except `testing.rs` | 244★, 137,286 recent | 2,218 (run) | MPL-2.0 | None found | None since 2024 | no (stalled) |

## 2. Go and conditional candidates

### 2.1 PubGrub solver state (rank 1, go)

**Component and entry points.** The `State` that uv drives through the `unstable-state-api` feature, not upstream's
`resolve()` loop. At uv `cb34a65a`, `crates/uv-resolver/src/resolver/mod.rs` calls `State::init` (:380),
`take_incompatibility_arena` (:389), `unit_propagation` (:459), `extract_solution` (:503, :3463),
`pick_highest_priority_pkg` (:512), `add_unavailable` (:672, :761, :906), `add_no_versions` (:681),
`add_dependency` (:3208, :3402), `add_package_version_dependencies` (:3218), `backtrack_package` (:3352) and
`restore_incompatibility_arena` (:988) (run). In scope at the astral pin: `src/internal/{core, partial_solution,
incompatibility, arena, small_map, small_vec, mod}.rs`, `src/{term, version_set, provider, lib, package,
type_aliases}.rs`, `version-ranges/src/{lib, semver}.rs`. Host: uv's async resolver loop (version choice,
prefetching, forking) and the `VersionSet` implementation. Out of scope: `solver.rs` 273, `report.rs` 499,
`version.rs` 177, `error.rs` 58 code lines (run).

**Property and spec source.** On `State` alone: (S1) every stored incompatibility is entailed by the root and the
facts the host added; (S2) after conflict-free unit propagation no stored incompatibility is satisfied by the partial
solution; (S3) once every package is decided, `extract_solution` picks one version per package and satisfies every
added dependency; (S4) a root-level conflict is entailed by the added facts. All are finite-prefix safety properties;
completeness and termination are not claimed. Sources: Weizenbaum's PubGrub document
([solver.md](https://github.com/dart-lang/pub/blob/master/doc/solver.md); opened: Terms, Incompatibilities, Partial
Solution, Unit Propagation, Conflict Resolution, Decision Making, and "Differences From CDCL") (read); the
pubgrub-rs guide (HTTP 200, run); the abstract CDCL calculus of Nieuwenhuis, Oliveras and Tinelli (J. ACM 2006)
(prior, not re-checked). New this pass: Gibb et al., "Package Managers à la Carte" (arXiv 2602.18602, 2026) define a
Package Calculus (root inclusion, dependency closure, version uniqueness) and state that its definitions and theorems
are mechanised in Lean 4 (read, from the search abstract only). It is a candidate abstract statement of S3; it is
model-level and does not touch this code. No existing reflex spec carries over.

**Bugs and the first lead.**
- [pubgrub-rs#455](https://github.com/pubgrub-rs/pubgrub/pull/455), merged 2026-09-19 as `d9fd35e1`, 28 commits
  ahead of v0.4.0 (run). In v0.4.0 (annotated tag `4387f26c` → commit `4bfc7557`, 2026-04-10, the current crates.io
  release) `Incompatibility::from_dependency` at `src/internal/incompatibility.rs:142-154` builds a two-term
  incompatibility even when the dependency is the package itself (read). The fixed code is at
  `incompatibility.rs:154-174` on the upstream pin and `:127` on the astral pin (read). The regression test
  `self_dependency_after_backtracking` is `tests/tests.rs:61` at `65355b4a`: root → a; a 2 → b ==1 (no versions);
  a 1 → a >2; expected `NoSolution` (read). Violates S3.
- The same pre-fix `from_dependency` is in upstream v0.3.0 (`incompatibility.rs:142-154`, read), and Gleam's
  `compiler-core/Cargo.toml:33` pins `pubgrub = "0.3"` (run). Whether Hex metadata can express the triggering
  self-dependency was not checked, so Gleam is not claimed as affected.
- [astral#82](https://github.com/astral-sh/pubgrub/pull/82): `backtrack_package` accepted an undecided package whose
  index equalled the decision count, returned `Some(0)` and recorded a backtrack without removing a decision (PR
  text, read). Merged 2026-09-13; GitHub's merge commit `1b82ad83` is not an ancestor of the pin, because the fork's
  history was re-imported on 2026-10-17. On main the fix is `e399a885` (author date 2026-09-13, committer date
  2026-10-17), whose parent is `6e3745b9` (run). First released in 0.7.0 on 2026-10-21 (run). The fixed check is
  `partial_solution.rs:542-557` at the pin (read). The proof would exclude it through the coupling (a backjump
  action whose result disagrees with the partial solution), not through S1–S4.
- **The re-imported history is not the published code.** `6e3745b9` is titled "Release pubgrub 0.6.1" (author date
  2026-08-07), but upstream's #455 commit `d9fd35e1` (2026-09-19) is one of its ancestors (compare, run), so it is
  not the code published on 2026-08-07. The published crate `astral-pubgrub 0.6.1` (downloaded from crates.io,
  unpacked and grepped only) still has both bugs: `from_dependency` builds a two-term incompatibility for a
  self-dependency (`src/internal/incompatibility.rs:176-186` in the crate), and `backtrack_package` rejects only
  `decision_level > current_decision_level` (`src/internal/partial_solution.rs:511`) (read). The published 0.7.1
  crate has both fixes (`incompatibility.rs:127-137`, `partial_solution.rs:548`) (read). uv's `Cargo.toml` pinned
  `astral-pubgrub` 0.6.0 at `b358fb6fce` (2026-08-06), 0.6.1 at `70fe1196a5` (the 0.12.22 bump, 2026-10-01) and
  still 0.6.1 at `140db8caa8` (the 0.13.5 bump, 2026-10-21); it moved to 0.7.0 in `43001eb8bf` and to 0.7.1 in
  `d3524d245d`, both on 2026-10-21 (run). So the uv releases built while 0.6.1 was pinned, through 0.13.5, shipped
  solver code with both bugs; earlier uv releases were not checked. Whether uv's inputs reach #455's trigger was not checked; uv drops self-dependencies only when it builds the
  resolution graph (`resolver/mod.rs:3550`), after solving (read).
- [uv#13344](https://github.com/astral-sh/uv/issues/13344) (closed 2025-05-13): a resolver panic on a double
  self-dependency, fixed by [astral#44](https://github.com/astral-sh/pubgrub/pull/44) (merged 2025-05-09) (run).
  [pubgrub-rs#23](https://github.com/pubgrub-rs/pubgrub/pull/23) (merged 2020-10-09): wrong prior-cause computation
  (run). Not in scope: [#222](https://github.com/pubgrub-rs/pubgrub/issues/222) (host `Version::bump` broke a law;
  closed 2024-05-30) and [#467](https://github.com/pubgrub-rs/pubgrub/pull/467) (report formatting; merged
  2026-10-28) (run).
- **First lead.** No soundness lead is open at HEAD. Known-bug replays on unmodified released code: #455 and #82 on
  the published `astral-pubgrub 0.6.1` crate, the solver in the uv releases through 0.13.5; drive #455 through the
  `State` API the way uv does, since `resolve()` (`solver.rs`) is outside the component. #455 also replays on
  upstream pubgrub v0.4.0 through its own regression test. Not reproduced. The open question at HEAD is the arena
  checkpoint and restore contract of fork PR #91 (`core.rs:108-197`, "Siblings must run depth-first", read), which
  uv's scheduler must meet.

**Shape and risks.** Single-threaded library: 0 `async fn`, 0 `.await`, 0 `unsafe`, 0 atomics, 0 locks in all 15
core files (run). The caller owns `State` and mutates it through `&mut self`. The host contracts written in the code
but not checked by it are the `add_package_version_dependencies` precondition (`core.rs:207`, "the set of existing
versions must not grow", read), the depth-first restore order (`core.rs:183-184`, read), and the `VersionSet` laws.
Risks: (1) a resolver may be read as an algorithm rather than a protocol; unlike round 8's ruma-state-res (one pure
call), uv drives `State` through many decide, propagate, backtrack and fork calls, and the ghost log is that
derivation trace. (2) The `Ranges` algebra (about 1K lines) needs its own set-semantics proof. (3) uv itself stays
unverified, and its fork scheduler must honour the two contracts above. (4) The fork and upstream diverge: pin the
fork. (5) Astral's policy forbids autonomous agents and AI-written issue text, so a person must rewrite and file
anything; the bot must not post.

**Effort.** About 3–4 weeks (first-pass estimate, kept): the abstract CDCL-over-sets spec and its soundness proof
about a week, the refinement of `partial_solution`'s satisfier and backtrack bookkeeping about 1.5 weeks, the
`Ranges` algebra 0.5–1 week.

### 2.2 Firecracker virtio-vsock (rank 2, go)

**Component and entry points.** `src/vmm/src/devices/virtio/vsock/`: `csm/connection.rs` (per-connection state and
credit counters), `csm/txbuf.rs`, `csm/mod.rs`, `unix/muxer.rs` (`VsockMuxer`: `ConnMapKey` table,
`handle_peer_request_pkt` :765, `add_connection` :521, `allocate_local_port` :689, kill queue, RX queue),
`unix/muxer_rxq.rs`, `unix/muxer_killq.rs`, `unix/mod.rs`, `device.rs` (`process_rx`/`process_tx`, `prepare_save`
:488), `packet.rs`, `mod.rs`, `event_handler.rs`, `persist.rs` (read). Host: the epoll loop, Unix sockets, guest
memory and descriptor chains (`virtio/queue.rs`, `virtio/iovec.rs`) and metrics.

**Property and spec source.** (V1) A connection key (local port, peer port) names one connection for its life; a new
connection never silently replaces a live one. (V2) The device never sends more than the peer's advertised credit,
and `fwd_cnt` counts only bytes delivered to the host socket. (V3) Each connection's bytes reach the peer in order,
without loss or duplication, while it lives. (V4) After RST, shutdown, or restore with TRANSPORT_RESET, the guest
sees no connection without a host-side backend. (V5) Pending plus established connections never exceed the limit.
Sources, split by origin: V2, RST and TRANSPORT_RESET come from OASIS virtio 1.3 §5.10 (opened: §5.10.6.3 "Buffer
Space Management", `peer_free = peer_buf_alloc - (tx_cnt - peer_fwd_cnt)`, "data packets MUST only be transmitted
when the peer has sufficient free buffer space"; §5.10.6.7, TRANSPORT_RESET means "The driver shuts down established
connections") (read). V1's trigger and V5 are Firecracker's own rules, not virtio's: `docs/vsock.md:104-109` reserves
host ports `[2^30, 2^31)` for host-initiated connections and rejects guest requests to them, and `:71-72` limits
connections plus sockets awaiting CONNECT to 1023 (read). Spec reuse: the two-endpoint stream template of the smoltcp
spec and the credit spec planned with quinn-proto (prior); the virtio ops, port allocation and the snapshot action are
new.

**Bugs and the first lead.**
- [#6315](https://github.com/firecracker-microvm/firecracker/pull/6315), commit `af51a490` (merged 2026-10-20): a
  guest CONNECT to a host port in `[2^30, 2^31)` was keyed `ConnMapKey{local_port: dst_port, peer_port: src_port}`; a
  later host-initiated connection to the same guest port could get the same local port from `allocate_local_port`,
  whose `local_port_set` does not hold guest-chosen ports, and `conn_map.insert` replaced the guest's connection
  (read). Violates V1. `af51a490` is not an ancestor of v1.18.0 and is an ancestor of v1.19.0 (compare, run).
- **First lead (known bug, unmodified release).** v1.18.0 (annotated tag `07a7c2e2` → commit `eaf83bb7`, tagged
  2026-11-06, published 2026-11-09) is the latest release without the fix; there is no 1.18.x patch release (releases
  list, run). In `unix/muxer.rs` at that tag, `handle_peer_request_pkt` (:637) has no range check,
  `allocate_local_port` is at :612 and `conn_map.insert` at :532 (fetched at the tag, read). The fix is
  `muxer.rs:765-769` at the pin (read). Not reproduced.
- `454a9e84` (2026-11-24): host sockets accepted but never sending CONNECT were not counted toward the limit (V5).
  `c298cedc` (2026-11-02): the packet buffer bounds check accepted an out-of-range offset when `count == 0`, and the
  sum could overflow. Both are in v1.19.0 and not in v1.18.0 (compare, run).
- [#6464](https://github.com/firecracker-microvm/firecracker/issues/6464), open since 2026-11-22: a guest connection
  mid-handshake at snapshot time can come back connected with no backend (read). It was filed by an outside reporter
  with a unit-test repro, a project contributor (author association CONTRIBUTOR) reproduced it on 2026-12-02, and
  fix PR
  [#6579](https://github.com/firecracker-microvm/firecracker/pull/6579) is open and unmerged with 16 review comments
  (run). It is a known open bug, not our lead. The code is still at the pin: `prepare_save` only queues
  TRANSPORT_RESET (`device.rs:488-496`), and `restore` builds a fresh muxer (`persist.rs:76-83`) (read). Excluding it
  needs a model of the guest driver's ordering of the RX and event queues across restore.
- Not in scope: [#5475](https://github.com/firecracker-microvm/firecracker/issues/5475) (fixed in `iovec.rs`; closed
  2025-10-21) and [#6074](https://github.com/firecracker-microvm/firecracker/issues/6074) (livelock, a liveness
  failure; closed 2026-09-30) (run).

**Shape and risks.** One VMM event-loop thread; handlers take `&mut self`. 0 `async`, 0 locks and 0 atomics in the
12 core files; `metrics.rs` (excluded) has 3 atomic and 2 lock lines (run). Six non-test `unsafe` lines, all
mechanism: `packet.rs:182` (`unsafe impl ByteValued`), `:226` and `:324` (`load_descriptor_chain`), and
`unix/muxer.rs:713, 718, 746` (`libc::socket`, `from_raw_fd`, non-blocking connect) (read). Prior verification:
Firecracker runs Kani harnesses (`docs/formal-verification.md`, read); `gh search code 'cfg(kani)'` finds them in
`devices/virtio/{iovec,queue}.rs`, `dumbo/{tcp/connection,pdu/ethernet}.rs`, `rate_limiter`, `vstate/memory*` and
`arch` (run, on the default branch), and there is none under `devices/virtio/vsock` at the pin (grep, run). Web
search found no vsock proof; Google's lean-virtio formalises parts of virtio 1.4 (device status rules) in Lean 4,
not vsock and not this code (read, search result only). Risks: (1) the December 2026 contribution rules and
`AGENTS.md` make source-reading, static-analysis and AI findings "not actionable" without real-workload impact, and
reject unit-test witnesses as evidence by themselves; a person must reproduce on a real guest and write any report,
and security-relevant findings go through `SECURITY.md`. (2) #6464 widens the spec to the guest driver. (3) Port
allocation, the connection table, the kill queue and epoll registration are entangled in the muxer. (4) Reviewers may
read the Kani harnesses as covering this code; they cover queue and iovec bounds, not the vsock protocol. (5) 12
commits touched `vsock/` in 90 days (run), so keep the pin fixed.

**Licence.** Apache-2.0 (LICENSE, `src/vmm/Cargo.toml:6`), and `device.rs`, `mod.rs` and `event_handler.rs` also carry
"Portions Copyright 2017 The Chromium OS Authors", governed by the 3-clause BSD text in `THIRD-PARTY` (read). Both are
permissive; the port must keep both notices.

**Effort.** About 3–4 weeks (first-pass estimate, kept); most of it is the refinement of the muxer's RX-queue and
kill-queue bookkeeping.

### 2.3 tough (rank 3, go under the delta-rs precedent)

**Component and entry points.** `tough/src/lib.rs`: `RepositoryLoader::load` (:207), `Repository::load` (:339),
`load_root` (:701), `load_timestamp` (:878), `load_snapshot` (:1002), `load_targets` (:1197), `load_delegations`
(:1335), `read_target` (:469), `save_target` (:529); `schema/mod.rs` (`find_target` :522, `find_target_from_role`
:533); `schema/verify.rs` (`verify_role` :10 and :63); `schema/{key,decoded,de,iter}.rs`; `target_name.rs`;
`datastore.rs`; `cache.rs` (read). Host: transport and HTTP fetch, filesystem I/O, aws-lc-rs signatures, olpc-cjson
canonical JSON, the clock. Excluded: `editor/`, `sign.rs`, `error.rs`, `schema/error.rs`.

**Property and spec source.** T1–T6 at the attacker level (root chain thresholds; no rollback; no frozen metadata;
mix-and-match consistency; target choice by pre-order delegation search with terminating delegations and
distinct-keyid thresholds; cached bytes are verified bytes). Source: the TUF specification
([latest](https://theupdateframework.github.io/specification/latest/), HTTP 200; `tuf-spec.md` at master, "Date:
2026-10-08", VERSION 1.0.37, read) and the CCS 2010 paper (prior). The threshold clause reads "each KEY MUST only
contribute one SIGNATURE. That is, each SIGNATURE which is counted towards the THRESHOLD MUST have a unique KEYID"
(`tuf-spec.md:1336-1341`, read). The abstract spec must be a trusted-state machine with an adversarial repository,
not tough's step-numbered workflow.

**Bugs and the first lead.**
- [#963](https://github.com/awslabs/tough/pull/963), merged 2026-12-02 into `develop`, released in tough-v0.24.1 on
  2026-12-08 (run). At tough-v0.24.0 (annotated tag `a7338b21` → commit `98d8eb8b`, 2026-07-10),
  `cache_metadata_impl` (`cache.rs:93-118`) re-fetches snapshot, targets and timestamp through
  `cache_file_from_transport` (`cache.rs:188-228`), which checks only a maximum size and path containment, and writes
  those bytes; delegated metadata is written from the verified bytes (read). Violates T6 for three files. The PR text
  describes it as a cache fix, not a security fix (read).
- Advisories, all checked (run): [GHSA-8m7c](https://github.com/advisories/GHSA-8m7c-8m39-rv4x) (CVE-2026-6966,
  2026-05-05, delegated threshold met with duplicated signatures, fixed 0.22.0);
  [GHSA-4v58](https://github.com/advisories/GHSA-4v58-8p28-2rq3) (CVE-2026-6967, 2026-05-05, delegated metadata not
  checked for expiry, hash or length, fixed 0.22.0); [GHSA-5vmp](https://github.com/advisories/GHSA-5vmp-m5v2-hx47)
  (CVE-2025-2885, root versions not sequential); [GHSA-q6r9](https://github.com/advisories/GHSA-q6r9-r9pw-4cf7)
  (CVE-2025-2887, delegated rollback); [GHSA-76g3](https://github.com/advisories/GHSA-76g3-38jv-wxh4)
  (CVE-2025-2888, timestamp cached despite a failed rollback check);
  [GHSA-v4wr](https://github.com/advisories/GHSA-v4wr-j3w6-mxqc) (CVE-2025-2886, terminating delegations ignored);
  [GHSA-j8x2](https://github.com/advisories/GHSA-j8x2-777p-23fc) (cyclic delegations exhaust the stack; this is closer
  to termination than safety); all five 2025 ones published 2025-03-28 and fixed in 0.20.0;
  [GHSA-5q2r](https://github.com/advisories/GHSA-5q2r-92f9-4m49) (CVE-2020-15093, fixed 0.7.1). The advisory
  database lists two more for tough (`/advisories?ecosystem=rust&affects=tough`, run):
  [GHSA-x3r5](https://github.com/advisories/GHSA-x3r5-q6mj-m485) (CVE-2021-41149, target names not sanitised) and
  [GHSA-r56q](https://github.com/advisories/GHSA-r56q-vv3c-6g9c) (CVE-2021-41150, delegated role names not
  sanitised), both fixed in 0.12.0; they are path traversal in `target_name.rs` and fall in scope only if a
  path-containment property is added to T1–T6. So 10 advisories exist; 7 map to T1–T6 (8m7c, 4v58, 5vmp, q6r9,
  76g3, v4wr, 5q2r).
- **First lead.** Replay #963 on unmodified tough-v0.24.0 by serving different metadata on the second fetch; the
  alternative is CVE-2026-6966 on 0.21.x. Not reproduced. No lead is open at HEAD (see the demoted lead below).
- **Demoted lead (not a spec violation).** `schema/verify.rs:28-44` counts distinct key IDs; a key ID is the SHA-256
  of the key's serialized form (`key.rs:143`), and `Decoded` serializes the original string (`decoded.rs:171-177`),
  so the same key material can carry several key IDs: PEM versus hex ECDSA (`decoded.rs:139-147`), the two ECDSA
  keytype names (`key.rs:61, :72`), or extra fields kept in `_extra` (read). But the current TUF text defines "one
  signature per key" as "a unique KEYID" (above), which tough enforces, and the 1.0.0 text tough cites
  (`lib.rs:6-12`, spec commit `9f148556`) has no such clause (grep of that file, run). It also needs a trusted signer
  to list one key twice. It is a spec-level hardening question, not a refinement failure.

**Shape and risks.** The named core is async: 23 `async fn` and 82 `.await` across the ten files (lib.rs 9/45,
cache.rs 7/24, datastore.rs 6/11, schema/mod.rs 1/2 for `Target::from_path`), 0 `unsafe`, 0 atomics (run).
`datastore.rs` wraps the on-disk store in `tokio::sync::RwLock` and `Mutex` (5 lock lines); `lib.rs:618` uses
`spawn_blocking` for a temp file in `save_target`, not in the load path (read). The `Datastore` is created inside
`Repository::load` (:340) and the load is one future that awaits each fetch and datastore write in order (read).
After load the `Repository` keeps the datastore (`lib.rs:318`, `:413`), and `read_target(&self)` calls
`system_time()` (`lib.rs:478`), whose read-compare-write of `latest_known_time.json` runs inside the `time_lock`
critical section (`datastore.rs:88-117`) (read). So post-load calls share state only under one lock, which round 9
allows. Criterion 1 therefore holds under the delta-rs precedent of round 8 (sequential awaits, each a host call)
plus lock-guarded sharing, not as written ("async only in the layer around the core"). The datastore directory must be a host contract (exclusive to one
client) because it holds the trusted state across runs. Other risks: tough's comments number TUF workflow steps, so
a spec copied from them would be code-shaped; crypto and canonical JSON are trusted; findings are security issues
that must go privately to AWS (`CONTRIBUTING.md:9-10`, read) and be written by a person; impact is indirect; 6
commits in 90 days (run). Prior verification: web search found protocol-level models of Uptane and other OTA
schemes, not TUF client code (read).

**Effort.** About 3 weeks (first-pass estimate, kept).

### 2.4 chitchat (rank 4, go)

**Component and entry points.** `chitchat/src/{state, delta, digest, types, failure_detector, lib}.rs`:
`ClusterState::apply_delta` (`state.rs:599`), `NodeState::apply_delta`, `gc`, `reset_node`, `Chitchat::process_message`
and `compute_delta`. Host: `server.rs`, which wraps `Chitchat` in `Arc<tokio::sync::Mutex<_>>` (`server.rs:30, :144`,
read; 11 `async fn`, 25 `.await`, 6 lock lines, run), and the transports and serialisation.

**Property and spec source.** (C1) Per owner, `(last_gc_version, max_version)` never decreases, the code's own
`assert!` at `state.rs:608-611` (read). (C2) A key its owner deleted and garbage-collected is never resurrected
elsewhere. (C3) A node's view of owner X is some state X had, modulo GC. Sources: Scuttlebutt (van Renesse et al.,
LADIS 2008; PDF HTTP 200, run) and `ALGORITHM.md` (present at the pin, read); GC, reset and MTU truncation need their
own specification.

**Bugs and the first lead.** [#110](https://github.com/quickwit-oss/chitchat/issues/110) open since 2024-01-25 and
[#127](https://github.com/quickwit-oss/chitchat/issues/127) open since 2024-02-23 (run);
[#195](https://github.com/quickwit-oss/chitchat/pull/195) merged 2026-07-02 (assertion failure in production) (run).
First lead: #110 at `state.rs:223-227`, where `NodeState::apply_delta` skips an entry at or below `last_gc_version`
only if it is a tombstone (read). Quickwit pins `eaa921d3` (`quickwit/Cargo.toml:69`, run); from there to the pin
`state.rs` changed only in `stale_key_values` (+26/−13, plus tests; compare, run). The round-7 witness
`survey/round7/repro/chitchat-110/chitchat-issue110-repro.patch` exists in the reflex repository (read) and was not
re-run (prior).

**Shape and risks.** 0 `async`, 0 `unsafe`, 0 atomics, 0 locks in the six files (run); the one `spawn` hit is the
re-export of `spawn_chitchat` (`lib.rs:36`, read). `ClusterState::apply_delta` reads `Instant::now()` at
`state.rs:600` (read), so the clock becomes a host call. #110 has no upstream fix, so the proof must be done on our
fix, and #127 may need a protocol change. Single product. The AI policy (`AI_POLICY.md`, synced 2026-08-14 in
`b7de3742`, run) welcomes AI use but wants human-written issues, PR descriptions and replies, and agent-generated PRs
should name the model. Prior verification: web search (run) found only general gossip model checking, nothing on
chitchat or Scuttlebutt code.

**Effort.** About 3 weeks (prior estimate, round 8).

### 2.5 mdns-sd responder (rank 5, conditional)

**Component and entry points.** One daemon thread, `Zeroconf::run` (`service_daemon.rs:1939`), handles one command,
packet or timer at a time through `&mut self`. First-pass slice (all line numbers read at the pin): in
`service_daemon.rs`, `register_service` (:2710), `probing_handler` (:2838), `unregister_service` (:2953) in
2710-3018; `handle_response` (:3541) in 3541-3746; `conflict_handler` (:3834) in 3834-3862; `handle_query` (:3955)
and the response paths in 3955-4317; 4697-4781; 4808-4851; 4892-5359; `prepare_announce` (:5965), `name_change`
(:6147), `hostname_change` (:6192), `check_probing` (:6223) and `handle_expired_probes` (:6265) in 5965-6327. In
`service_info.rs`, `Probe` (:1091) and `DnsRegistry` (:1221) in 1088-1650. Host: sockets (`send_dns_outgoing`
:5750), the codec in `dns_parser.rs`, the clock and the API channels.

**Property and spec source.** RFC 6762 (opened, read): (M1) no unique record is announced or answered before it has
been probed (§8.1: a responder "MUST send" probe queries; the three-probe, 250 ms timing is a "should"; §8.2
tiebreak); (M2) on a conflict the record returns to probing and is renamed (§9: "MUST immediately reset its
conflicted unique record to probing state"); renaming all of an instance's records together is the implementation's
rule rather than RFC text; (M3) goodbyes only for records announced and still owned (§10.1, a "SHOULD"); (M4)
answers come only from registered, probed records, and never go to off-link unicast sources. The first half is
derived from §8 (unique records are used only after probing) and §10.1 (withdrawn records are retracted), not from a
single RFC sentence; the second half is §5.5 ("SHOULD check ... and silently ignore"). (M5) a known answer suppresses a
response only if its TTL is at least half the true TTL (§7.1, "MUST NOT answer"). The README keeps a per-section
compliance table (`README.md:33-41`, read). M3 and M4 rest on SHOULD clauses: the spec must adopt them as the
implementation's stated policy.

**Bugs and the first lead.** All merged into `main` (run): [#526](https://github.com/keepsimple1/mdns-sd/pull/526)
(2026-10-25, unprobed SRV announced, M1); [#539](https://github.com/keepsimple1/mdns-sd/pull/539) (2026-11-03, M5);
[#548](https://github.com/keepsimple1/mdns-sd/pull/548) (2026-11-15, rename loop, M2);
[#559](https://github.com/keepsimple1/mdns-sd/pull/559) (2026-11-30, off-link unicast, M4);
[#569](https://github.com/keepsimple1/mdns-sd/pull/569) (2026-12-06, M3);
[#566](https://github.com/keepsimple1/mdns-sd/pull/566) (2026-12-11, M4);
[#571](https://github.com/keepsimple1/mdns-sd/pull/571) (2026-12-15, M2);
[#585](https://github.com/keepsimple1/mdns-sd/pull/585) (2026-12-20, M2) and
[#570](https://github.com/keepsimple1/mdns-sd/pull/570) (2026-12-21 01:47 UTC, M3), both after 0.23.1 (2026-12-18,
crates.io, run). [#584](https://github.com/keepsimple1/mdns-sd/pull/584) (merged 2026-12-19, probe retry) is
liveness. Seven of the ten were authored by the owner (run).

First lead, open at the pin, from reading only. `Probe::expired` is time-only (`now >= start_time + 750 ms`,
`service_info.rs:1213-1217`), and `check_probing` (`service_daemon.rs:6223-6258`) tests `expired` before sending, so
a probe first examined after `start_time + 750 ms` moves its records to active with zero probes sent (read). Fault
assumption: the daemon thread is stalled for at least 750 ms between creating the probe and its first timer (for
example a host suspend or a long handler); no network fault is needed. This violates M1's §8.1 MUST. A weaker
variant: `DnsRegistry::is_probing_done` (`service_info.rs:1474-1525`) adds a record to a probe already in flight
without restarting it; the name is still probed with qtype ANY, so only §8.2's rule that the authority section carry
all records being probed is missed for the late record. Known-bug replays, by tag ancestry (compare of each merge
commit against `v0.22.1`, `v0.23.0`, `v0.23.1`, run): #569 and #566 on 0.22.1 (fixed in 0.23.0); #571 on 0.23.0
(fixed in 0.23.1); #585 and #570 on 0.23.1 (unreleased).

**Shape and risks.** `src/` has 0 `async`, 0 `unsafe`, 0 atomics and 0 locks (run). The boundary question is now
partly answered: `add_interface` (:2608) itself calls `announce_service_on_intf` (:2666) and sets each service to
Announced or Probing (read), so it is a transition, not an input. With `check_ip_changes`, `add_interface` and
`del_interface` (2362-2709, 256 lines) the slice is about 2,024 lines, or about 2,344 with the run loop (1939-2361,
320 lines) (run). The condition that remains: the callee closure into `dns_parser.rs` record types (2,092 lines; the
tiebreak and `matches` compare rdata), 11 inline `send_dns_outgoing` call sites and 28 `Instant::now()` sites in the
non-test part of `service_daemon.rs` (grep, run), all of which must become host calls without a logic change. Other
risks: fixes land several times a month, so witness first; impact is many small dependents with no large named
deployment confirmed; one maintainer merges most PRs. Prior verification: none found for this code; SYMNV (ICCCN
2011) symbolically executed an mDNS daemon against RFC-derived rules, a different implementation and a testing method
(read, search result only). Licence Apache-2.0 OR MIT (`Cargo.toml:7`, LICENSE files, read); no CONTRIBUTING, no AI
clause, no owner `.github` repository (run).

**Effort.** About 3–4 weeks if the closure stays near 2–2.5K lines (first-pass estimate, kept).

## 3. Examined and not promoted

- **Crucible Upstairs.** 7,374 code lines in six files, with 14 `async fn` and 15 atomic lines (run); over the 6K
  bound. Open in-scope #2103 (2026-12-18) and #2092 (2026-11-30) (run); a reconciliation-only slice is worth
  re-measuring later.
- **kube-leader-election.** 294 lines (run); the split-brain lead was fixed by PR #126 on 2026-12-04 (v0.45.2, run).
  A vignette on the Kube spec at most.
- **Oxide trust-quorum.** 3,056 lines, 0 async (run). The open issues #11050, #11201 and #9815 exist and are open
  (run); that they sit in Nexus, sled-agent or host code rather than the node core is the first pass's reading
  (prior). No bug in the node core.
- **Corrosion.** 2,515 lines (run), but protocol decisions sit in the async agent, interleaved with SQLite writes
  (prior); #569 open (run); #577 now returns 404 (run).
- **foca.** 2,218 lines, `no_std`, 0 async (run); 0 commits in 90 days and no in-scope bug since 2024 (run).
- **resolvo.** 8,979 lines, 31 `unsafe`, 19 `async fn` at `61215021` (spot-checked, run). Fails shape.
- **usb-device.** About 0.8K core with an `AtomicPtr` and transmute; interoperability bugs only (first pass, not
  re-checked).
- **embassy-usb.** Control state lives in async control flow (first pass, not re-checked).
- **Hubris kernel IPC.** 35 `unsafe` and 18 atomic lines in 2,072 lines; no IPC safety bug found (first pass, not
  re-checked).
- **Vector disk buffer v2.** 4,312 lines, 71 `async fn`, lock-free sharing in `ledger.rs` (first pass, not
  re-checked).
- **rust-vmm virtio-queue.** Prior code-level verification: `virtio-queue/src/queue/verification.rs` is 436 code
  lines (618 physical) under `#[cfg(kani)]` at `267d3eed` (spot-checked, run). 3,239,729 recent downloads (run).
- **rust-vmm virtio-vsock crate.** Packet and header library with no connection state machine (first pass, read).
- **vhost-device-vsock.** 2,313 lines with lock and atomic sharing (first pass, not re-checked); a possible second
  refinement of the vsock spec.
- **vhost / vhost-user-backend.** Not measured (3,423,740 / 618,426 recent, run); no clear protocol safety property.
- **libkrun.** Not measured; its devices derive from Firecracker's.
- **rust-tuf.** `tuf` crate 1,629 recent downloads (run); 0 commits in 90 days (first pass).
- **sigstore-rs.** 418,477 recent (run); a verification library whose TUF path is tough (`Cargo.toml:170`, run).
- **youki.** Container lifecycle state is 253 lines; too thin (first pass, not re-checked).
- **kata-containers agent, cloud-hypervisor, crosvm, hyperlight, propolis, kuasar, conmon-rs, mountpoint-s3.** Not
  measured; no protocol core identified (first pass).
- **Tock OS.** Prior code-level verification: TickTock (SOSP 2025) verified process isolation in a Tock fork with
  Flux (spot-checked by web search, read).
- **bottlerocket-update-operator.** 0 commits in 90 days (first pass).
- **kubert lease.** 420 lines (run); writes already carry `resourceVersion` at `kubert/src/lease.rs:332, 448, 494`
  (spot-checked, read); 0 commits in 90 days (run).
- **kube-lease-manager, kube-coordinate.** Small lease libraries with no bug evidence (first pass).
- **kube-rs leader election.** No lease module in kube-runtime (first pass).
- **memberlist / serf (al8n).** Few users, 0 commits in 90 days (first pass).
- **sozu.** AGPL-3.0 (spot-checked, run); outside the permissive list.
- **pingora, DataFusion Ballista, iroh-gossip, hickory-dns.** Belong to other slices.
- **quilkin (xDS).** Not measured; the only crates.io dependent of kube-leader-election (first pass).
- **maghemite.** Fails shape and size (prior).
- **d-engine, dynamodb-lock-rs.** Too little use (first pass).
- **rslock (Redlock).** No safety theorem without timing assumptions (first pass).
- **boringtun.** OwlC (USENIX Security 2025) verified the WireGuard handshake in Verus (prior).
- **cedar.** A policy evaluator, not a protocol (first pass).
- **libmdns, zeroconf-rs, async-dnssd, bonjour-sys, avahi-sys.** Inactive or FFI bindings (first pass).
- **microsandbox, smolvm, anclav, pkgx, soar, saorsa-gossip, smg-mesh, nostr-gossip.** No protocol core of their
  own, or no named infrastructure users (first pass).

## 4. Corrections to the first pass

| Candidate | Field | First pass | Now | How |
|---|---|---|---|---|
| Firecracker | license | Apache-2.0 | Apache-2.0 AND BSD-3-Clause: `device.rs`, `mod.rs`, `event_handler.rs` carry the Chromium OS notice governed by `THIRD-PARTY` (3-clause). Still permissive | Read file headers and `THIRD-PARTY` at the pin |
| Firecracker | ai_policy | CONTRIBUTING.md only | Also `AGENTS.md` (12 lines, root): CONTRIBUTING's pre-submission rules are binding on AI agents; do not report problems the user has not hit | Listing of the pin; `gh api commits?path=AGENTS.md` |
| Firecracker | property / spec_source | V1–V5 "From virtio 1.3 §5.10" | V2, RST and TRANSPORT_RESET from §5.10; V1's reserved range and V5's 1023 limit are Firecracker's rules (`docs/vsock.md:104-109, :71-72`) | Opened virtio 1.3 and `docs/vsock.md` |
| Firecracker | bugs (#6464), first_lead | "open lead at HEAD" | Known open bug by an outside reporter, reproduced by a project contributor 2026-12-02, fix PR #6579 open (16 review comments); not our lead; needs a guest-driver model | `gh api` issue, comments and PR |
| Firecracker | first_lead | v1.18.0 as the unmodified release | Confirmed as the latest release without the fix: no 1.18.x patch; tag `07a7c2e2` → `eaf83bb7`, tagged 2026-11-06, published 2026-11-09 | Releases API, tag deref, compare |
| Firecracker | users | Kata etc. "prior" | Kata Containers and Flintlock are named in `README.md:30-32` | Read README at the pin |
| tough | first_lead (second lead) | Open lead: one key under two encodings counts twice, "conflicts with" the spec | Demoted: the 2026-10-08 spec defines one signature per key as one per unique KEYID (`tuf-spec.md:1336-1341`), which tough enforces; the 1.0.0 text tough cites lacks the clause; needs a trusted signer to list a key twice. No lead open at HEAD | Fetched `tuf-spec.md` at master and at `9f148556` |
| tough | shape, verdict_reason | lib.rs 9/45 and cache.rs 7/24; "meets every required criterion" | 23 `async fn` / 82 `.await` in the core (adds datastore.rs 6/11 with tokio `RwLock`+`Mutex`, schema/mod.rs 1/2); `spawn_blocking` at `lib.rs:618` (save path). Load is one sequential future; post-load `read_target` shares the datastore only through the `time_lock` critical section. Criterion 1 holds under the delta-rs precedent plus lock-guarded sharing, not as written | New counter; read `datastore.rs:88-117`, `lib.rs:318, 340, 413, 478` |
| tough | bugs (#963) | Re-fetched metadata may differ | Refined: `cache_file_from_transport` (`cache.rs:188-228` at v0.24.0) checks only size and path; snapshot, targets, timestamp affected; delegated metadata not | Fetched `cache.rs` at the tag |
| tough | bugs, verdict_reason | "9 in-scope GHSAs" | 10 advisories exist for tough; 8 were listed; 7 map to T1–T6; GHSA-j8x2 is stack exhaustion (termination-like); two 2021 path-traversal advisories (CVE-2021-41149/41150) were missing and are in scope only with a path-containment property. The first pass's 9 counted #963 | `gh api /advisories?ecosystem=rust&affects=tough` and each advisory |
| tough | users | twoliter's pubsys uses tough | Not re-checked in this pass | Labelled |
| PubGrub | first_lead, bugs (#455) | #455 replay on upstream v0.4.0; "Already fixed in the astral fork at 6e3745b9 (0.6.1)" | The re-imported `6e3745b9` has upstream's fix `d9fd35e1` (2026-09-19) as an ancestor, so it is not the published 0.6.1. The published `astral-pubgrub 0.6.1` crate has both the pre-#455 `from_dependency` (`incompatibility.rs:176-186`) and the pre-#82 check (`partial_solution.rs:511`). uv pinned 0.6.1 at least from 2026-10-01 through its 0.13.5 bump (2026-10-21). First lead: replay both on the published 0.6.1 through the `State` API; #455 also on upstream v0.4.0 | `gh api compare d9fd35e1...6e3745b9`; crates.io download of 0.6.1 and 0.7.1 (unpacked, grepped only); uv `Cargo.toml` at `b358fb6fce`, `70fe1196a5`, `140db8caa8`, `43001eb8bf`, `d3524d245d` |
| PubGrub | users | "The Gleam compiler used pubgrub (#222 thread)" | Gleam (22,141★) pins `pubgrub = "0.3"` (`compiler-core/Cargo.toml:33`); v0.3.0 has the pre-#455 `from_dependency`; reachability not checked | `gh api` contents and repo |
| PubGrub | bugs (#82) | "Merged 2026-09-13 (e399a885)" | GitHub merge commit `1b82ad83` is not on main; `e399a885` is the re-imported commit (committer date 2026-10-17), parent `6e3745b9`; the bug is in the published 0.6.1 that uv pinned through its 0.13.5 bump | `gh api` PR, commit and compare; crate grep |
| PubGrub | spec_source | PubGrub doc + CDCL (J. ACM) | Adds the Lean 4 Package Calculus (arXiv 2602.18602) as a candidate abstract source for S3; the J. ACM citation is carried over unchecked | Web search |
| PubGrub | prior_verification | IsaSAT "from memory" | IsaSAT (Fleury, Blanchette, Lammich; Isabelle/HOL, JAR 2018) confirmed; it covers Boolean CDCL, not PubGrub | Web search |
| mdns-sd | core_lines, verdict_reason | 1,768; condition = whether interface handling is only an input | `add_interface` calls `announce_service_on_intf` (:2666) and sets Probing/Announced, so it joins the slice: about 2,024 (2,344 with the run loop). Remaining condition: closure into `dns_parser.rs`, 11 inline sends, 28 `Instant::now` sites | Caller map and counts at the pin |
| mdns-sd | property | M1–M5 "from RFC 6762" | M3 and M4's off-link half rest on SHOULD clauses; M4's registered-records half is derived from §8 and §10.1; M1's timing is a "should"; "rename all together" is the implementation's rule | Read RFC 6762 §5.5, §7.1, §8.1, §9, §10.1 |
| mdns-sd | first_lead | Late-join and wake-late variants together; replays "#569 and #585 on 0.23.0/0.23.1" | Leads with the wake-late variant (zero probes; fault assumption: daemon stalled at least 750 ms); the late-join variant misses only §8.2's authority-section rule. Replays by tag ancestry: #569 and #566 on 0.22.1; #571 on 0.23.0; #585 and #570 on 0.23.1. #569 is fixed in 0.23.0 | Compare of each merge commit against `v0.22.1`, `v0.23.0`, `v0.23.1` |
| mdns-sd | bugs (#584) | Closed 2026-12-19 | Merged 2026-12-19 | `gh api` PR |
| mdns-sd | prior_verification | None found | None for this code; SYMNV (ICCCN 2011) tested another mDNS daemon by symbolic execution | Web search |
| chitchat | prior_verification | "prior, not re-searched" | Re-searched; none found | Web search |
| Corrosion | bugs (#436) | Closed 2026-03-05 | Merged PR, 2026-03-05 | `gh api` |
| Corrosion | core_lines, shape | 2,521; plumtree 4 `async fn`, 6 spawns | 2,515 (bookie 758); 5 `async fn` (sync.rs 1, plumtree 4); 10 spawn-pattern lines in plumtree | New counter |
| Crucible | core_lines | 7,380 | 7,374 (upstairs.rs 1,636, client.rs 2,074) | New counter |
| trust-quorum | core_lines | 3,057 | 3,056 | New counter |
| uv | stars | 93,557 | 93,558 | `gh api` |
| Firecracker | stars | 38,636 | 38,637 | `gh api` |

All other first-pass numbers reproduced exactly: the PubGrub (3,226), Firecracker (2,243, 6 `unsafe`), tough (2,922),
mdns-sd slice (1,768) and chitchat (2,057) counts; all crates.io downloads; the 90-day commit counts (astral pubgrub
40, of which 35 carry committer date 2026-10-17 and 5 carry 2026-10-21; pubgrub-rs 4; uv 1,256; Firecracker 680, 12
under `vsock/`; tough 6; mdns-sd 53; chitchat 13; Quickwit 181; Crucible 89; kube-leader-election 6; Corrosion 20;
foca 0); every bug link's existence, state and date; and every cited file:line except where corrected above.

## 5. Limits

- Sizes are code lines of the named files or ranges, not proof closures. mdns-sd's closure is the open question.
- No lead was reproduced in this pass. The only reproduced bug in the slice is chitchat #110 (round 7).
- Production-user claims rest on project pages (Firecracker README, Quickwit, Bottlerocket manifests) and dependency
  manifests; deployments were not confirmed independently. The Quickwit/Binance figure is carried over (prior).
- Effort figures are the first pass's estimates, kept, not re-derived.
