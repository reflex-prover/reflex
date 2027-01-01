# Round 9, Data systems (2026-12-21)

**Scope.** Databases and storage engines, table formats with commit protocols, streaming and messaging, durable
execution, search, caches and object storage, written in Rust. Excluded by the task: the verified cases (raft-rs,
OpenRaft, TiKV transactions, smoltcp TCP, rust-libp2p Kademlia, Timely progress, quinn-proto streams, delta-rs,
Qdrant `ConsensusStateMachine`, PQSee, kube-rs watcher and reflector) and the cases in progress elsewhere
(iceberg-rust, tungstenite, Materialize persist, Mako, CausalMesh). This file is the independent fact-check of a
first pass for this slice. It re-measures every candidate the first pass rated go or conditional, spot-checks
three of its drop reasons, and records each correction (section 4). The criteria are the nine of round 9: shape,
crisp safety, spec source, size, impact (ranked first), bug story, no prior code-level verification, a licence
that allows a public port, and the upstream's AI-contribution policy.

**Method.**
- Nothing upstream was built or run. No test, script or reproduction from any repository was executed, and nothing
  was posted anywhere. Bug leads are read in code at the pin; none was reproduced in this round.
- Clones: fresh `git fetch --depth 1 --filter=blob:none` of each pinned commit into a scratch directory, sparse for
  Arroyo, Temporal and RisingWave (meta `barrier/` and the top-level policy files only). The first pass's clones were
  not used for counting.
- Repository facts from `gh api` on 2026-12-21 (run): stars, `pushed_at`, licence field, commit counts on the
  default branch since 2026-09-22 (90 days), per-path commit counts, issue and PR state with dates, PR file lists,
  `compare` between fix commits and release tags, and the files of each organisation's `.github` repository.
- Downloads (run): crates.io `recent_downloads` (last 90 days) with User-Agent `reflex-survey`; npm
  `downloads/point/last-month`; pypistats `recent` (last month); Homebrew formula analytics for rustic and restic.
  Downloads of different ecosystems are not added together.
- Line counts (run) with our own counter, not the first pass's: `.rs` files only; directories `tests`, `benches`,
  `examples`, `fuzz`, `test_utils`, `test-utils`, `testing` and files `tests.rs`, `test.rs`, `*_test(s).rs` skipped;
  comments removed by a small lexer that understands string, raw-string and char literals; every item carrying
  `#[cfg(test)]` removed (a `mod x;` declaration up to `;`, a braced item by brace matching); the count is the
  non-blank lines that remain. A file pulled in by `#[cfg(test)] mod x;` is still counted if it has an ordinary name,
  and this is noted where it matters. Calibration: the same counter gives 4,085 for Restate `src/vm` at round 8's pin
  `353e41f4`, where round 8 reported 4,090. Shape greps (`async fn`, `.await`, `unsafe`, `Atomic*` types,
  `Mutex|RwLock`, `spawn(`) run on the same cleaned text.
- Licences and AI policies were read in the cloned `LICENSE*`, `Cargo.toml`, `CONTRIBUTING.md`, `AGENTS.md`,
  `CLAUDE.md`, `GOVERNANCE.md` and `.github/**` files at the pin, plus the organisation `.github` repositories and the
  parent projects named below through `gh api`.
- Prior verification: the clones were searched for `kani::proof`, loom, shuttle, stateright, Prusti, Creusot, Verus,
  hax, Aeneas, madsim, proptest, failpoints and model files (`.tla`, `.fizz`, `.qnt`, `.als`, `.pml`); one web search
  per candidate (ETL and rustic shared one). The result is stated as "no public code-level proof found", never "none
  exists".
- Closure rule for size (criterion 4), applied to every cut below: a cut fails when the state that the safety
  property is about lives outside it. A sibling component may stay outside if the theorem can be scoped away from it
  (restricted to inputs that never create it) or if it can be trusted under a written contract. Imports of excluded
  files were checked by grep for the Temporal and RisingWave cuts.
- Spec sources were opened: Arroyo's protocol post and Temporal's documentation by fetching the pages, Restate's and
  SlateDB's in the clone, raft-engine's README and the TiKV and raft-rs trait files through `gh api`.
- Tags: (run) measured now; (read) read now in code, documents or issues; (prior) carried over from round 7 or 8, or
  from the first pass, without re-checking.

**Pinned commits (measured 2026-12-21).**

| Repository | Commit | Date |
|---|---|---|
| temporalio/sdk-rust | `2499b55fbbf8b31154a28392139d136750e2a12c` | 2026-12-18 |
| restatedev/sdk-shared-core (tag v9.0.0) | `6037dc30cc2aa3c581b28cd84cab153a8da124aa` | 2026-12-18 |
| slatedb/slatedb | `5c3c3031d2d61df5fb08569608aa4a8b7b9cf215` | 2026-12-18 |
| ArroyoSystems/arroyo | `fbf15e9d698b5267b652d37257bc24e8361a7a9c` | 2026-12-16 |
| supabase/etl | `d8ca5dffbdeea3c4e12d15832f4150cebbc927c2` | 2026-12-18 |
| risingwavelabs/risingwave (meta `barrier/` only) | `f7d23a7194fe6801bdf99e5bb067193778a66db4` | 2026-12-20 |
| tikv/raft-engine | `37bb8d8e72c47b94d9c893168e24a8b11614e1bf` | 2026-12-16 |
| rustic-rs/rustic_core | `7e6abbb99add82cdbcee38d3811b911729efeb97` | 2026-12-20 |
| tikv/client-rust (first pass; not re-cloned) | `2c72f21cc5b8a350788fac565d8380cf51ce6d18` | 2026-11-17 |
| chroma-core/chroma (first pass; not re-cloned) | `de23e66316caa9edbc571427c9d9e617a8abf458` | 2026-11-28 |
| temporalio/sdk-go (one file, for the Temporal lead) | `7b07c07f1f8936115e0aeeaa711588fae4e2c9fd` | HEAD on 2026-12-21 |

## 1. Ranked candidates

Ranked by impact among the candidates that pass, or may pass, the required criteria; the candidates rated no
follow, also by impact. Impact numbers are (run) unless tagged.

| # | Candidate | Component | Impact | Core lines (ours) | Licence | AI policy | Bug evidence | Verdict |
|---|---|---|---|---|---|---|---|---|
| 1 | Temporal Core SDK workflow machines | `crates/sdk-core/src/worker/workflow/machines` | temporalio-sdk-core 3,829,590 recent; PyPI `temporalio` 49.6M and npm `@temporalio/core-bridge` 28.2M last month; core of the TypeScript, Python, .NET and Ruby SDKs (read); 563 stars | 7,356 (7,307 without the test-only `transition_coverage.rs`); phase-1 cut 4,206 | MIT | explicit: AI use allowed, contributor must understand and explain the change, entirely AI-driven interactions may be closed; CLA | 7 fixes or reports in `machines/` in 2026, 4 inside the phase-1 cut (#1616, #1749/#1843, #1815, #1848) and 3 outside (#1231/#1645, #1789, open #1766); a lead at the pin that the Go SDK's matcher would reject | conditional |
| 2 | Restate `sdk-shared-core` CoreVM | `src/vm` | restate-sdk-shared-core 1,065,142 recent; npm `@restatedev/restate-sdk` 2.1M and PyPI `restate-sdk` 647K last month; core of 6 SDKs (read); Replit, KPMG, Maersk, Coralogix and others on restate.dev (read) | 4,155 | MIT | none found; CLA workflow | **open #132** (replay diverges, every replay fails with 570; fix PR #134 unmerged) at the pin; #99, #95, #92 fixed in 2026 | go |
| 3 | SlateDB WAL fencing and replay | `slatedb/src/wal/**`, `fence.rs`, `wal_replay.rs`, `wal_reader.rs`, `manifest/store.rs`, `slatedb-txn-obj` | slatedb 1,961,322 recent; 3,927 stars; 27 adopters in the README incl. Dropbox, Prisma, Rivet (run count, self-reported) | 4,234 for the named files (4,655 with `txn-obj/object_store.rs`) | Apache-2.0 | encourages AI with human line-by-line review and an AI table in the PR template; PRs only from vouched contributors; CLA | #2225 (four-writer replay race, fixed 2026-11-07, found by others' TLA+ work), #2282, #2341; no open safety lead | conditional |
| 4 | tikv/raft-engine (group commit and recovery) | `src/{engine,write_barrier,memtable,log_batch,pipe_log,purge}.rs`, `src/file_pipe_log/` | TiKV's default Raft log store (`enable = true` in TiKV's config template, git dependency; read); raft-engine 81,509 recent; 646 stars; last crates.io release 0.4.2 (2024-04-26) | 4,978 | Apache-2.0 | none found | #395 (`sync()` never reached disk, closed 2026-05-07), #315 (atomic group data loss, 2023), open #350 (recovery drops files before a sequence hole, 2024), #417 | conditional |
| 5 | Arroyo worker-leader checkpoint protocol | `crates/arroyo-state-protocol/src` | 5,108 stars; not on crates.io; Cloudflare Pipelines (owner) at "thousands of concurrent pipelines" (read) | 1,670 | MIT OR Apache-2.0 | none found | **open lead L3** at `gc.rs:56`, in the released v0.16.0, with a round-7 protocol-level witness (prior); open #1230/#1231 and PR #1242 in the same GC code by an outside contributor | go |
| 6 | Supabase ETL apply worker and table-sync hand-off | `crates/etl/src/replication/**` | 2,367 stars; no crate (`etl` on crates.io is unrelated); Supabase Pipelines (owner) only | 4,697 | Apache-2.0 | none found | #913, #909, #1027, #1158 (2026); no open lead | conditional |
| 7 | RisingWave meta barrier `CheckpointControl` | `src/meta/src/barrier/checkpoint` and neighbours | 9,470 stars; 24 named customers incl. Siemens, Toyota, PepsiCo, Tencent (read) | 8,296 in `checkpoint/`; the named base cut (6,025) is not closed; at least 6,872 with the state it holds | Apache-2.0 | none found; CLA | open #28351 (outside the base cut); #22384's fix is in `utils.rs`, outside the named cut | no (was conditional) |
| 8 | Chroma wal3 | `rust/wal3/src` | 29,921 stars | 10,987 (prior, first pass) | Apache-2.0 | none found | #7850 (2026-10) | no |
| 9 | tikv/client-rust | `src/transaction` | 436 stars; tikv-client 108,009 and surrealdb-tikv-client 106,959 recent | 3,978 (prior, first pass) | Apache-2.0 | none found | #561, #545; open #497 undiagnosed | no |
| 10 | rustic prune | `crates/core/src/commands/prune.rs` and index | rustic 3,546 stars; rustic_core 59,440 recent; 11 reverse dependencies; Homebrew 186 installs in 90 days | 2,487 incl. `index.rs` | Apache-2.0 OR MIT | none found | #1946 (fixed in 0.14.0), #662/#669 (fix not released) | no (was conditional) |

**Recommendation.** Restate (go) is the strongest pick: its SDKs have the second-largest npm and PyPI reach in the
slice after Temporal's (SlateDB has more crate downloads), it has an abstract normative protocol document, a 4.2K synchronous core with no async, locks, atomics or `unsafe`, and an open
in-scope replay bug at the pin, although that bug is someone else's report with a fix PR already open. Arroyo (go)
is the cheapest case and has the only open lead that is ours, but it has a single user and outside contributors
are auditing the same GC code now. Temporal has the largest reach and stays conditional on a phase-1 cut.

## 2. Go and conditional candidates

### 2.1 Temporal Core SDK workflow machines (conditional)

**Component and entry points.** `crates/sdk-core/src/worker/workflow/machines/` (21 files, 7,356 code lines; the
49-line `transition_coverage.rs` is `#[cfg(test)]`, `mod.rs:23-24`) (run). `WorkflowMachines::handle_command_event`
(`workflow_machines.rs:1155`) pops the next pending command and feeds the event to its machine through
`submachine_handle_event` (`:1300`) (read). The per-command machines are written in an `fsm!` macro DSL: 17 files use
it (run), and the port must expand it. Host: the workflow driver above `machines/`, history pagination, gRPC. The
whole `worker/workflow` directory is 12,723 lines (run). Phase-1 cut (run): `workflow_machines.rs` 1,690,
`workflow_machines/local_acts.rs` 97, activity 753, local activity 740, signal-external 271, timer 229,
workflow-task 233, cancel-external 193, total **4,206**; 4,446 with `mod.rs` (240). Left out: child workflow (865),
Nexus (724), update (383) and the small terminal machines. Closure (read): the cut's own state does hold the excluded
types, since `WorkflowMachines.all_machines` is a `SlotMap<MachineKey, Machines>` (`workflow_machines.rs:165`) and the
`Machines` enum (`mod.rs:68-85`) has `ChildWorkflowMachine`, `UpdateMachine` and `NexusOperationMachine` variants,
which `workflow_machines.rs` creates only for their own command types (`:1327`, `:1694-1716`, `:1782-1798`). Under
the closure rule they can be scoped away (a theorem for workflows that use no child workflows, updates or Nexus
operations), which is a phase-1 question, not a failure; but the theorem is then narrower than the directory.

**Property and spec source.** On replay, each command-producing history event is matched with the next pending
command of the same machine, and a mismatch in the fields the machine treats as identity (activity type and ID,
timer ID, Nexus service and operation since #1645) raises nondeterminism instead of being accepted; each recorded
result is delivered once, to the handle of the call that produced it. Spec source (read, fetched 2026-12-21):
Temporal's [Workflow Definition page](https://docs.temporal.io/workflow-definition) states that "the Commands that
are emitted are compared with the existing Event History", that "Replay matches a scheduled Activity by its Activity
Type and Activity ID" and does not compare arguments or options, and lists which changes are non-deterministic and
which are safe; plus the API protos. The first pass's URL (`/workflows#deterministic-constraints`) has no such
section (read). The source is prose and incomplete: it lists changing the arguments of external Signals as safe and
says nothing about the signal name.

**Bugs and the first lead.** All in `machines/`, states and dates (run). Inside the phase-1 cut:
[#1616](https://github.com/temporalio/sdk-rust/pull/1616) (merged 2026-09-30, local-activity results recorded per
activation); [#1749](https://github.com/temporalio/sdk-rust/issues/1749) (closed 2026-12-14 by #1843, merged
2026-11-25, which changed `local_activity_state_machine.rs`);
[#1815](https://github.com/temporalio/sdk-rust/pull/1815) (merged 2026-11-20, SDK flags treated as recorded before
they were persisted; touches `workflow_machines.rs`); [#1848](https://github.com/temporalio/sdk-rust/pull/1848)
(merged 2026-12-04, the signal-external machine rejected a cancel after `Failed` with `InvalidTransition`). Outside
the cut: [#1231](https://github.com/temporalio/sdk-rust/issues/1231) (Nexus operation or service mismatch raised no
NDE; closed 2026-10-12 by #1645); [#1789](https://github.com/temporalio/sdk-rust/pull/1789) (double resolution of
cancelled and abandoned Nexus operations, merged 2026-11-13); open
[#1766](https://github.com/temporalio/sdk-rust/issues/1766) (2026-11-06, false NDE in the update machine). First
lead, on unmodified upstream at the pin (read): `signal_external_state_machine.rs:183-190` maps
`SignalExternalWorkflowExecutionInitiated` to an event without its attributes, the transition at `:142-146`
compares nothing, and `handle_command_event` only pops and dispatches. A replay whose code changed the signal name or
target is therefore accepted. Temporal's Go SDK rejects it: `isCommandMatchEvent` compares namespace, signal name
and target workflow ID (`internal/internal_task_handlers.go:1860-1870` at sdk-go `7b07c07f`) (read). The docs do not
decide the question. Under the property as stated above (each machine's own identity fields), the lead is not a
violation; the proof excludes it only if the spec adopts the Go matcher's identity fields for signal-external. It is
a divergence from the reference SDK, a sibling of #1231. Not run.

**Shape and risks.** `machines/`: 0 `async fn`, 0 `unsafe`, 0 atomics; every `Mutex`, `spawn` and `thread::` hit is
in the test-only `transition_coverage.rs` (run). Risks: size (7.3K, over the 6K high end) and the macro DSL; the spec
is prose; part of the history semantics lives in the server; churn of 29 commits on `machines/` in 90 days (run).
Same family as Restate, so at most one of the two should be taken. Customer names from press (Netflix, NVIDIA, Snap,
Stripe, Datadog) are (prior) from the first pass, and which SDK each uses is unknown. Licence MIT (`LICENSE.txt`,
standard text; `license-file` in Cargo.toml) (run). AI policy: `CONTRIBUTING.md` "AI-Generated Contributions"
(lines 159-175 at the pin) (read).

**Effort.** 8 to 10 weeks for the full directory; the cut above is the phase-1 bound. **Why conditional and not
no.** The first pass used "two uncertain criteria" to reject client-rust. Here criterion 3 is met in a weak form: a
spec source exists (docs, protos, and a reference implementation), and the uncertainty is in the status of one lead,
not in whether a spec can be written. The single open condition is size: phase 1 must show that the 4,206-line cut,
with `fsm!` expanded, closes with the child-workflow, update and Nexus variants scoped away, and that the narrower
theorem is still worth the case.

### 2.2 Restate `sdk-shared-core` CoreVM (go)

**Component and entry points.** `src/vm` (12 files, 4,155 code lines) (run): `mod.rs` (1,422; `do_await` at `:482`,
its implicit-cancellation branch at `:495-553`), `async_results_state.rs` (492; `push_ready` at `:137-152`),
`transitions/journal.rs` (895), `errors.rs`, `context.rs` and the other transitions. Entry points: `notify_input`,
the `sys_*` calls, `do_await`, `take_output`. Host: the service-protocol codec and the language SDKs.
`ExplicitRecoveryVM` (`src/explicit_recovery`, 2,341 lines, run; added by #118 on 2026-11-16) is a separate machine
and a stretch. The crate is 21,015 lines with the async state, SQL and tunnel modules (run).

**Property and spec source.** Under the default `VMOptions`: every completion and signal is delivered exactly once to
the handle it belongs to, in journal order, live and on replay; a replay observes the same relative order of
notifications as the live run; a replay whose code path diverges from the journal emits no further command and ends
with `570 JOURNAL_MISMATCH`. The qualifier matters: `SignalDelivery::Overwrite` is still a selectable option at the
pin and is documented as "earlier values can be lost" (`src/lib.rs:360-368`; the default is `Queued`) (read). Spec
source: `docs/service-invocation-protocol.md`, 442 lines (run), normative for "the latest stable version" (line 8);
the replay-order rule "on replay the SDK MUST observe the same relative order" at line 157; 570 and 571 at lines
362-364 (read).

**Bugs and the first lead.** Open in scope at the pin (run, read):
[#132](https://github.com/restatedev/sdk-shared-core/issues/132) (opened 2026-12-12). When a cancel arrives before a
call's invocation id, the live run and the replay take different paths and every replay fails with 570. The reporter
reproduced it end to end on the TypeScript SDK 1.18.4 (shared core 8.3.0) and again on 1.19.0, and points at the
implicit-cancellation branch of `do_await`. Fix PR [#134](https://github.com/restatedev/sdk-shared-core/pull/134)
(opened 2026-12-15, touching `src/vm/mod.rs`) is unmerged. Its description: while waiting for the invocation id the
core "can mark another queued notification as ready" and return `WaitingExternalProgress`. Fixed in 2026 (run):
[#99](https://github.com/restatedev/sdk-shared-core/issues/99) (a second delivery of a named signal overwrote the
first; closed 2026-10-27 by #101, `2d250428`, which is in v8.2.0 and not in v8.1.0 by `compare`);
[#95](https://github.com/restatedev/sdk-shared-core/pull/95) (merged 2026-08-14, "cancellation may cancel also
compensation calls in sagas"; the diff makes `is_handle_completed` stop treating an unknown handle as completed);
[#92](https://github.com/restatedev/sdk-shared-core/pull/92) (merged 2026-07-10, panics on out-of-bounds durations).
Out of scope: [#129](https://github.com/restatedev/sdk-shared-core/pull/129) (merged 2026-12-07,
`ExplicitRecoveryVM`). **First lead:** #132 on unmodified v9.0.0 (the pin). Drive CoreVM with the issue's
journal (Sleep command, Sleep notification, cancel Signal, Sleep notification, Call, CallInvocationId, ...) live and
then on replay, and check the replay-order obligation at `do_await` (`src/vm/mod.rs:495-553`). It is not our finding,
and #134 may merge any day, so the witness must stay pinned to v9.0.0. Second witness: #99 on v8.1.0, unmodified.

**Shape and risks.** `src/vm`: 0 `async fn`, 0 locks, 0 atomic types, 0 `unsafe`, 0 `Arc` (run); a synchronous VM fed
bytes and SDK calls one at a time. Risks: protocol churn (V9 on 2026-12-18 by #135; a journal-replay option added by
#100 and removed by #128; `ExplicitRecoveryVM` new in #118) (run). The theorem is SDK-side only; the Restate server is
BUSL-1.1 (`LICENSE` head, read; `gh api` reports NOASSERTION, run) and is not part of the case. Licence of this crate:
MIT (`LICENSE`, `Cargo.toml`) (run). AI policy: none found; the repository has no CONTRIBUTING, AGENTS, CLAUDE or
templates, runs `cla.yml` and an agent workflow `pullfrog.yml`; restatedev/restate's `AGENTS.md`/`CLAUDE.md` are agent
guidance; the org `.github` holds only a profile README (run). Activity: 49 commits since 2026-09-22, 10 on `src/vm`
(run). 7 stars on this repository; restatedev/restate has 4,850 (run).

**Effort.** 4 to 5 weeks: about 1.5 weeks for the protocol spec (journal, notifications, futures tree, end states);
the port is near-verbatim.

### 2.3 SlateDB WAL fencing, replay and manifest fencing (conditional)

**Component and entry points.** The WAL code lives under `slatedb/src/wal/slatedb/` (`writer.rs` 544, `store.rs`
517, `iterator.rs` 416, `reader.rs` 229, `sst_iterator.rs` 218, `gc.rs` 162, `sst_builder.rs` 162, `admin.rs` 139,
`writer_init.rs` 134, `resource_limiter.rs` 59) plus `wal/mod.rs` 221; `fence.rs` 114, `wal_replay.rs` 115,
`wal_reader.rs` 116, `manifest/store.rs` 565 (`FenceableManifest::init_writer` `:36`, `init_compactor` `:53`),
`slatedb-txn-obj/src/lib.rs` 437 (`init` at `:292`) (run). Total for these named files: **4,234**, of which 58 are
`wal/test_utils.rs`, declared `#[cfg(test)]` (`wal/mod.rs:14-15`); 4,655 with `slatedb-txn-obj/src/object_store.rs`
(421) (run). `DbInner::replay_wal` is `db.rs:450` (read). Host: object store, flatbuffers codec, SST builder and
iterators.

**Property and spec source.** A writer that does not hold the latest epoch never makes a write durable and visible
after a newer writer's fence; every writer that finishes initialization has observed a prefix of the committed
history; GC never deletes WAL above the replay boundary. Spec sources (run): the authors' FizzBee models
`specs/fizzbee/WalProtocol.fizz` (490 lines), `SequencedMetadataBoundary.fizz` (430) and `KeyValueStore.fizz` (193),
the RFCs in `rfcs/`, and the outside TLA+ model `SlateDBWAL.tla` (linked from #2225, read).

**Bugs and the first lead.** [#2225](https://github.com/slatedb/slatedb/issues/2225) (opened 2026-11-05 by the
TLA+ model's author, closed 2026-11-07): with four writers, a writer replays a fence written into a GC'd slot and
reaches READY having observed `<<v2>>`, not a prefix of `<<v1, v2>>`. Fixed by #2231 (`617dacbb`), which is in
v0.18.1 and not in v0.18.0 (`compare`, run). Found by the TLAPS-Bench authors on that model (read), so it is
not our finding. [#2282](https://github.com/slatedb/slatedb/pull/2282) (merged 2026-11-20; the PR says the issue was
"detected by AI") and [#2341](https://github.com/slatedb/slatedb/pull/2341) (merged 2026-12-16) are reader-side
truncation fixes (run, read). [#1622](https://github.com/slatedb/slatedb/issues/1622) (lost flushed writes, closed
2026-05-19) (run). Open [#2307](https://github.com/slatedb/slatedb/issues/2307) (2026-11-30) is availability only:
"nothing is lost or corrupted" (read). **First lead:** run 617dacb's four-writer regression schedule against
unmodified v0.18.0; at the pin the post-replay check is `db.rs:531-532` ("Reject a writer that lost its epoch during
replay (#2225)") (read). No open safety lead at the pin.

**Shape and risks.** `wal/`: 72 `async fn`, 85 `.await`, 0 `unsafe`, 3 atomic types (run). The `Mutex` in `wal/` is
the fetch budget in `resource_limiter.rs`, and the two spawns are prefetch tasks in the replay iterators
(`iterator.rs:326`, `sst_iterator.rs:164`) (read). The WAL flush runs as a dispatcher `MessageHandler`
(`WalFlushHandler`, `writer.rs:577-588`) that takes one message at a time (read), so the writer may decompose like
delta-rs's commit loop: steps between object-store calls. The fencing and replay decisions are still inside async
functions with awaits between check and use. Risks: bugs are found and fixed within days by the authors' FizzBee
models, outside TLA+ modellers, AI audits and a deterministic-simulation crate (`slatedb-dst`, hourly workflow); the
WAL code was restructured this quarter; pre-1.0 (v0.18.1). Activity: 133 commits since 2026-09-22; by path 12 on
`wal/`, 12 on `manifest/`, 4 on `fence.rs`, 1 on `wal_replay.rs`, 3 on `slatedb-txn-obj` (run). Licence Apache-2.0
(`LICENSE`, workspace `Cargo.toml`) (run). AI policy (read): `CONTRIBUTING.md` says "SlateDB encourages AI usage for
pull requests" with line-by-line human review of non-test code and hand-written PR descriptions; the PR template has
an "AI Assistance" model and effort table; `GOVERNANCE.md` asks for "constructive AI usage and avoiding slop bombs".
The same file says "We no longer welcome pull requests from the general public": a workflow closes PRs from authors
not listed in `.github/VOUCHED.td`. A CLA applies.

**Effort.** 5 to 7 weeks. **Condition (criterion 1).** Phase 1 must cut `writer_init`, the fence and the replay into
step functions between object-store calls, with the WAL flush handler as one more step. If the replay prefetch or the
flush handler's interleaving with fencing needs reasoning about shared state beyond one writer, the verdict becomes
no.

### 2.4 tikv/raft-engine group commit and recovery (conditional)

**Component and entry points.** `src/engine.rs` 596 (`Engine::write` `:147`, `Engine::sync` `:256`),
`write_barrier.rs` 161, `memtable.rs` 1,126, `log_batch.rs` 897, `pipe_log.rs` 129, `purge.rs` 468, and
`file_pipe_log/` (`pipe_builder.rs` 543, `pipe.rs` 456, `log_file.rs` 163, `format.rs` 154, `reader.rs` 144, `mod.rs`
141): **4,978** (run). The crate is 7,516 (run). Host: the file-system environment (`src/env`), codec, allocator.

**Property and spec source.** After any crash, recovery yields the state after a prefix of the write sequence that
contains every write acknowledged with `sync = true` or followed by a successful `sync()`; a log batch is applied all
or nothing; purge and compaction never drop entries above a group's compacted index. Spec source, weak (read): the
authors' README states that "Raft Engine provides atomic writes" through log batches and that when a write is marked
synchronous "the batch leader will call `fdatasync()` after writing" (README lines 27 and 37), and `Engine::write`'s
and `Engine::sync`'s doc comments repeat the durability guarantee. PingCAP's design write-ups found by web search
(an InfoQ article and a PingCAP blog post) describe the same mechanism and the purge of holes but state no recovery
or purge guarantee. The first pass's settle test is negative: TiKV's `engine_traits` `RaftEngine` docs are one-liners
("Synchronize the Raft engine", "Consume the write batch by moving the content into the engine itself"), and
raft-rs's `Storage` docs say nothing about durability (read). We would write the log-store spec ourselves from the
two README guarantees and POSIX `fdatasync`; recovery and purge clauses have no source statement.

**Bugs and the first lead.** States and dates (run): [#395](https://github.com/tikv/raft-engine/issues/395)
(`Engine::sync()` never reached disk; closed 2026-05-07); [#315](https://github.com/tikv/raft-engine/issues/315)
(atomic group causes data loss; closed 2023-06-16); open [#350](https://github.com/tikv/raft-engine/issues/350)
(opened 2024-01-10: a discontinuous append-file sequence makes recovery drop every file before the hole); open
[#407](https://github.com/tikv/raft-engine/issues/407) (2026-08-25, leaked recycled files, not safety);
[#417](https://github.com/tikv/raft-engine/pull/417) (merged 2026-12-16, panic on sync error in `SinglePipe::drop`).
**First lead:** #350 at the pin, `file_pipe_log/pipe_builder.rs:171-179` (read): recovery drains every file before
the last sequence gap. The open question is whether a gap can arise with live, synced data below it (for example
through recycled-file reuse); if so, "recovery keeps every synced write" fails. Not run.

**Shape and risks.** No async (run). Group commit is a lock-based leader/follower `WriteBarrier` built as an
intrusive raw-pointer list; the core has 7 `unsafe` (5 in `write_barrier.rs`: `:50`, `:117`, `unsafe impl Send` at
`:136`, `:171`, `:174`; 2 `mem::transmute` at `log_batch.rs:61,176`) (read). Memtables sit behind `RwLock`s (33
`Mutex|RwLock` hits in the core files); 9 atomic types, mostly counters (run). Recovery replays the append and rewrite
queues in parallel on a rayon pool (`pipe_builder.rs:322`, `pool.join`) and merges the per-file replay machines, and
a metrics thread runs beside the engine (`engine.rs:107-117`) (read). Risks: the barrier's `unsafe` must be rewritten
as a safe structure, which is more than a syntax change; the parallel recovery must be modelled as a sequential fold;
the spec source is thin; low churn (4 commits in 90 days, run) and modest direct impact (one consuming project, the
owner's own TiKV). Users: TiKV's `etc/config-template.toml` has `# enable = true` under `[raft-engine]`, and TiKV
depends on raft-engine by git (read); the last crates.io release is 0.4.2 of 2024-04-26 (run). It extends the raft-rs
and TiKV story (the raft-rs proof assumes durable entries and hard state before send). Licence Apache-2.0 (`LICENSE`,
`Cargo.toml`) (run). AI policy: none found; no CONTRIBUTING or templates in the repository; tikv/tikv's
`CONTRIBUTING.md` has no AI wording and its `AGENTS.md` is agent guidance; no org `.github` repository (run).

**Effort.** 5 to 7 weeks. **Condition (criterion 1).** Phase 1 must show that the write barrier can be replaced by a
safe structure without changing which writer leads a group or when it syncs, and that the parallel recovery is a
sequential replay followed by an ordered merge. The thin spec source is a recorded risk, not a second open criterion:
the README states the two guarantees the main property rests on. If the barrier rewrite changes behaviour, the
verdict becomes no.

### 2.5 Arroyo worker-leader checkpoint protocol (go)

**Component and entry points.** `crates/arroyo-state-protocol/src` (run): `workflow.rs` 767 (`initialize_generation`
`:223`, `prepare_commit` `:428`, `publish_checkpoint` `:527`, `claim_epoch_record` `:829`, called at `:579` and
`:729`), `types.rs` 301, `gc.rs` 207, `store.rs` 188 (the `ProtocolStore` trait, the host boundary), `resolve.rs` 88,
`state.rs` 60, `lib.rs` 59: **1,670**. Host: `crates/arroyo-worker/src/job_controller` (2,647 lines, 9 lock sites, 2
spawns; run), which calls `publish_checkpoint` at `model.rs:402` and `prepare_commit` at `model.rs:473` and spawns
the GC as a tokio task at `controller.rs:865` with `CHECKPOINTS_TO_KEEP = 10` and `CLEAN_AT_LEAST = 3` (read).

**Property and spec source.** At most one checkpoint per epoch becomes canonical; only a canonical checkpoint on the
lineage is authorized for the external two-phase commit, across generations and stale leaders; GC never deletes an
object that a live generation's claim or recovery path depends on. Spec source (read, fetched 2026-12-21): the
authors' post [Worker leader mode](https://www.arroyo.dev/blog/worker-leader-mode/) (2026-09-08). It names
generations, the `current-generation` file, generation and checkpoint manifests, and epoch records written with
`If-None-Match: *`, and states that the protocol "ensures that for each epoch, at most one checkpoint becomes
canonical and eligible for committing externally". It calls the current-generation file advisory (a leader reads it
and shuts itself down on a mismatch) and does not mention GC, so the GC clause of the property has no statement in
the source and must be justified by the canonicity property itself. The design document linked from #1051 is a
Google Doc; its access was not checked.

**Bugs and the first lead.** **L3 (ours, round 7):** `gc.rs:56` pushes `paths.epoch_record(checkpoint.epoch)`, the
global epoch record, into the delete list (read). The current-generation check in `publish_checkpoint`
(`workflow.rs:541-549`) is a read that is not atomic with the create-if-absent claim at `:579` (`:829-844`) (read). A
generation-1 leader stalled between them can, after generation 2's GC, re-claim the epoch and be authorized to commit
a second checkpoint of it. Round 7 reproduced this at the protocol API over `MemoryProtocolStore` at `1546c10e`
(prior; `round7/streaming.md` section 5.1). Since then the crate changed only in `gc.rs` (blob files) and `lib.rs`
tests (`compare 1546c10e...fbf15e9`, run). The same `gc.rs:56`, `publish_checkpoint :527` and
`claim_epoch_record :829` are in the released tag v0.16.0 (`34e04bda`) (run), where worker-leader mode is opt-in. No
upstream issue reports L3 itself (run, issue search). An outside contributor is auditing the same GC now
(run, read): open [#1230](https://github.com/ArroyoSystems/arroyo/issues/1230) (2026-11-20: GC deletes the
generation's `base_checkpoint_ref`, so recovery can return `NoCheckpoint`; a 2026-12-05 comment adds that a slow
leader's `initialize_generation` can overwrite the generation manifest), open
[#1231](https://github.com/ArroyoSystems/arroyo/issues/1231) (2026-11-20: GC with `new_min_epoch == head.epoch`
deletes the parent, after which initialization fails; not reachable with the worker's constant), open PR
[#1242](https://github.com/ArroyoSystems/arroyo/pull/1242) (2026-12-04, fixes #1231). Context:
[#1124](https://github.com/ArroyoSystems/arroyo/pull/1124) (merged 2026-08-07) changed only the host's
`job_controller/controller.rs`, so it is out of the verified scope; [#1035](https://github.com/ArroyoSystems/arroyo/pull/1035)
(merged 2026-04-01) listed "Fencing at commit for split-brain" as unimplemented before the protocol existed;
[#1051](https://github.com/ArroyoSystems/arroyo/pull/1051) (merged 2026-05-05) introduced the protocol and listed GC
among its todos, not fencing. **First lead:** re-run round 7's `ghostlog_repro.rs` at the pin (or at v0.16.0) over
`MemoryProtocolStore`. Secondary lead: `initialize_generation` reads, then writes `current-generation`
unconditionally (`workflow.rs:233-253`), which now overlaps the #1230 comment.

**Shape and risks.** 30 `async fn` and 53 `.await`, all store calls through `ProtocolStore`; 0 locks, 0 `Arc`, 0
atomics, 0 `unsafe`, 0 spawns (run). GC deletes with `try_for_each_concurrent(32)` inside one task (read), a
mechanism. Concurrency is between leader processes over one object store, as in delta-rs. Risks: one named user,
and it is the owner; the mode is opt-in in 0.16.0 (release notes, read) and the post says it becomes the only mode in
0.17, unreleased. The L3 schedule needs a leader stalled for about 13 checkpoint intervals. An outside contributor
with protocol-level reproductions is working in the same GC code, so witness L3 first. Activity: 54 commits since
2026-09-22, 1 on the crate; `pushed_at` 2026-12-19; v0.16.0 on 2026-11-17 (run). Licence: `license = "MIT OR
Apache-2.0"` in the crate's `Cargo.toml`, `LICENSE-APACHE` and `LICENSE-MIT` at the root, README badge "dual-licensed"
(read). Only 3 crates set the field, `LICENSE-MIT` carries a copied "Copyright (c) 2014 The Rust Project Developers"
line, and `gh api` reports Apache-2.0 only (run); neither blocks a public port. AI policy: none found;
`CONTRIBUTING.md` has no AI wording, `.github` has only workflows, and there is no org `.github` repository (run).

**Effort.** 2 to 3 weeks: a 1.7K-line, nearly sans-IO port; about one week for the spec (generations, epoch records,
manifests, GC) and its proof.

### 2.6 Supabase ETL apply worker and table-sync hand-off (conditional)

**Component and entry points.** `crates/etl/src/replication/**`, 4,697 code lines (run): `apply/mod.rs` 2,354
(`ReplicationProgress` at `:323-361`, `process_syncing_tables_after_flush` at `:3288`, the empty `RequireDurable`
dispatch near `:3405-3416`), `table_sync/copy.rs` 582, `apply/handoff.rs` 421, `table_sync/mod.rs` 316,
`state/lifecycle.rs` 295, `lag.rs` 247, `durability.rs` 112 and small files (read). Host: the Postgres replication
stream, destinations, the state store (`store/`, 1,193 lines) and the runtime workers (`runtime/`, 2,163) (run).

**Property and spec source.** The flush LSN reported to Postgres never exceeds the destination's durable frontier;
every change committed after slot creation is delivered at least once; no table reaches `SyncDone` or `Ready` before
its catch-up batch is durable. Sources (read, fetched 2026-12-21): PostgreSQL's
[streaming-replication protocol](https://www.postgresql.org/docs/current/protocol-replication.html) defines the
Standby Status Update's second position as "the location of the last WAL byte + 1 flushed to disk in the standby"
and says a named slot "will be updated as replication progresses"; the
[logical-replication architecture](https://www.postgresql.org/docs/current/logical-replication-architecture.html)
page describes table sync in prose (copy, then "synchronization mode" until the table is in a synchronized state,
then control "is given back to the main apply process") without naming states or the hand-off LSN. The flush-LSN
clause has a precise source; the hand-off clause has only prose, and the per-table states would come from the
`pg_subscription_rel` catalog documentation (not opened).

**Bugs and the first lead.** [#913](https://github.com/supabase/etl/pull/913) (merged 2026-07-20; body read: an idle
table-sync worker could enter `SyncDone` at a keepalive target T > A without proving batch A durable),
[#909](https://github.com/supabase/etl/pull/909) (2026-07-16), [#1027](https://github.com/supabase/etl/pull/1027)
(2026-09-09), [#1158](https://github.com/supabase/etl/pull/1158) (2026-10-23) (states run; the last three from titles
only). The repository has no tags or releases (run), so the unmodified witness for #913 is the parent of its merge
commit `cc41b8aa`. No open in-scope lead found.

**Shape and risks.** `replication/`: 66 `async fn`, 165 `.await`, 14 `Mutex|RwLock` sites, 5 spawns, 3 atomic types,
0 `unsafe` (run). Table-sync workers run beside the apply worker and hand off through the state store. Prior
verification (run): bounded Kani harnesses run weekly (`kani.yml`, cron Monday 04:17) on codecs, time and
`event/verification.rs` (6 harness files, none under `replication/`); fuzz and property-test workflows. Risks: young
product with 305 commits in 90 days, 40 on `replication/` (run); the README says "under active development" (read);
impact rests on Supabase's own service. Licence Apache-2.0 (run). AI policy: none found; `AGENTS.md`/`CLAUDE.md` are
agent guidance; supabase/.github's `CONTRIBUTING.md`, PR template and issue templates have no AI wording (run).

**Effort.** 6 to 8 weeks. **Condition (criterion 1).** Phase 1 must show that the apply worker and each table-sync
worker are separate sequential cores whose only shared state is the state store under one lock, with one writer per
table state at a time.

## 3. Examined and not promoted

Candidates re-measured this round:
- **RisingWave meta barrier (no; was conditional).** `checkpoint/` is 8,296 lines and the named base cut
  (`control.rs` 1,348, `state.rs` 1,839, `recovery.rs` 512, `mod.rs` 17, `partial_graph.rs` 803, `command.rs` 1,506)
  is 6,025 (run). Under the closure rule the cut fails: the state the property is about (which actors and fragments
  must collect each barrier) is `InflightDatabaseInfo` in `info.rs`, held as `DatabaseCheckpointControl.database_info`
  (`control.rs:808`); its struct and impl are 847 code lines (`info.rs:452-1370`, run), so a closed core is at least
  6,872 before independent jobs. `DatabaseCheckpointControl` also holds the independent-job map (`control.rs:809`,
  `independent_job` is 4,580) and a `BarrierItemCollector<_, TrackingJob>` from `utils.rs` and `progress.rs`
  (`control.rs:798`) (read). Counting the whole imported files (`info.rs` 1,275, `progress.rs` 811, `utils.rs` 416)
  gives an upper bound above 8.5K before independent jobs. #22384's fix is in `utils.rs`; #28351 (open) is in
  `independent_job` (`creating_job/mod.rs:1039`, read). An `AtomicU32` actor-ID counter is passed into `control.rs`
  and `state.rs`, and `SharedActorInfos` is an `Arc<parking_lot::RwLock<_>>` (`info.rs:146`) (read). Fails
  criterion 4.
- **rustic prune (no; was conditional).** The first pass's settle test for criterion 5 is negative: 11 crates.io
  reverse dependencies (k8sbackup-rs, kesto, restoric, rustic-exporter, rustic-prometheus-exporter, rustic-rs,
  rustic_backend, rustic_scheduler, rustic_testing, salvajocs, salvajocs-core; owners not checked); the
  `rustic-rs` crate has 503 recent downloads; Homebrew `rustic` had 186 installs in 90 days against `restic`'s 18,372
  (run). No named user. Shape note: `SharedIndexer` is an `Arc<RwLock<Indexer>>` (`index/indexer.rs:25`) and the
  repack runs as a rayon fan-out (`prune.rs:1284`) (read). #1946's fix (#639) is in rustic_core 0.14.0; #669 (delete
  marks) is not in any release (run).
- **tikv/client-rust (no, unchanged).** 436 stars, 7 commits in 90 days, tikv-client 108,009 recent (run); 70 async
  functions with parallel commit fan-out (prior); open #497 undiagnosed, #528 open (run). Reuses the TiKV case's spec.
- **Chroma wal3 (no, unchanged).** 29,921 stars, 34 commits since 2026-09-22 and 1 on `rust/wal3` (run); 10,987 lines
  and 344 async functions (prior, first pass); #7850 merged 2026-10-06 (run).

The first pass's drops. Three were spot-checked (run): **graft** (the default branch's last commit is 2026-06-17
although `pushed_at` is 2026-12-19: confirmed), **Fluvio** (`fluvio-community/fluvio`, last master commit 2026-05-14,
0 commits since 2026-09-22: confirmed), **hydra-db** (`LICENSE` is Elastic License 2.0; 13,165 stars, created
2026-07-03: confirmed). A fourth check changed a reason: **Meilisearch**'s licence is not unclear (see below). The
rest are carried over as the first pass stated them.
- Lance commit path: restructured into lance-table `transaction/` (about 15K lines) plus commit I/O; 195 commits on
  commit paths in 90 days; over size and moving (first pass, run then).
- Turso / limbo WAL and MVCC: shared-memory multi-connection WAL with heavy atomics and `unsafe`; fails shape (first
  pass).
- arrow-rs-object-store conditional writes: a retry mechanism, not a protocol core; evidence for the host contract
  (open #912) (first pass).
- mountpoint-s3: concurrent FUSE handlers over a shared inode table; no single-writer core (first pass).
- Lakekeeper: the commit decision is SQL in Postgres (first pass).
- icechunk: commit logic inside very large `session.rs`/`repository.rs`; over size (first pass).
- graft: not maintained on the default branch (spot-checked, run).
- delta-kernel-rs: same Delta spec as the verified delta-rs case; large transaction module (first pass).
- fjall / lsm-tree: multi-threaded journal and workers; no spec beyond code (first pass).
- sled: no push since 2026-04-04 (first pass).
- redb: page store with many atomics and `unsafe` (prior).
- hudi-rs, paimon-rust: low impact; paimon over size (first pass).
- Fluvio: dormant on the default branch (spot-checked, run).
- Apache Iggy: VSR belongs to the consensus slice; io_uring `unsafe` in the partition plane (prior).
- Vector buffers: mmap ledger with atomics and `unsafe`; "no acknowledged record lost" is false by design (prior).
- Garage: AGPL-3.0 (prior, not re-read).
- RustFS: very large async erasure-coded store (prior).
- Meilisearch index-scheduler: the licence is `MIT AND OpenLDAP AND BUSL-1.1` per `LICENSE`; BUSL-1.1 applies only to
  files in `enterprise_edition` folders, which in `index-scheduler` are the scheduler's `network.rs` and `s3.rs`
  (and `dynamic_search_rules/enterprise_edition.rs`); the rest is MIT (read, run). The drop stands on the prior
  reasons (autobatcher semantics in the host, thin safety record), not on the licence.
- Quickwit metastore: replication removed in 2026-08; remaining bugs are liveness (prior).
- tantivy commit: lock-based, no spec source, old commit bugs (prior).
- GreptimeDB, Databend: async procedure chains or openraft hosts, no spec (prior).
- InfluxDB 3: catalog 35.7K lines; multi-node is closed source (prior).
- Neon safekeeper and pageserver: public repository frozen; the proposer is C (prior).
- SurrealDB (BUSL-1.1), ReadySet (BUSL-1.1), SpacetimeDB (BSL), Convex (FSL-1.1): licence fails criterion 8 (first
  pass, read).
- surrealkv: not measured (first pass).
- libSQL: maintenance mode (prior).
- TiKV raftstore, CDC, backup-stream, resolved-ts: 4-20K lines each, async or cross-thread (prior).
- Cube (cubestore), redis-rs caching, moka, foyer, cachey: not measured or no spec-backed protocol (first pass).
- Golem, obelisk, rivet gasoline, pg_durable, duroxide, dex, aws-durable-execution-sdk-rust, resonate: large async,
  young, unclear licence or no users (first pass).
- hydra-db: Elastic License 2.0 (spot-checked, run).
- xerj, dbx, openlake, HelixDB, LakeSoul, powersync-sqlite-core, GlareDB, cr-sqlite: young, low impact, dormant, no
  spec, or not measured (first pass).
- skytable, Parseable, OpenObserve, cnosdb: AGPL-3.0 (first pass, `gh api` licence field).
- horaedb: archived (prior).
- rocketmq-rust: no named production users; not measured (first pass).
- nisshi: Apache-2.0, active; not re-measured; worth a phase 0 next round (first pass, prior).
- curvine, PgDog, nativelink: young host, AGPL, or a mutex-based scheduler with a weak property (prior).
- gitoxide ref transactions: belongs to a developer-tools slice (first pass).
- OpenDAL, Sail, sonic: no commit or replication protocol (first pass).
- mini-lsm, okaywal, wickdb, photondb, ekv, nomt, candystore: teaching, dormant or under 400 stars (first pass).
- mayastor: not measured (first pass).
- Qdrant, Materialize persist, iceberg-rust, Mako, CausalMesh, tungstenite: excluded by the task.

## 4. Corrections to the first pass

1. **Restate, bugs and first lead.** "No open in-scope lead at HEAD" is wrong: issue #132 (opened 2026-12-12) is an
   open replay divergence in `do_await`'s implicit-cancellation branch (`src/vm/mod.rs:495-553` at the pin), with an
   unmerged fix PR #134 (2026-12-15) (run, read). The first lead is now #132 on v9.0.0; #99 on v8.1.0 is the second.
2. **Restate, property.** #99's behaviour is still selectable as `SignalDelivery::Overwrite` (`src/lib.rs:360-368`);
   the exactly-once property holds only under the default `Queued` (read).
3. **Restate, size and one bug summary.** `src/vm` is 4,155 lines by our counter (first pass 4,179) and the crate
   21,015 (21,674); our counter reproduces round 8's figure within 5 lines (run). #95's effect, per its title, is
   that cancellation could also cancel saga compensation calls (run).
4. **Arroyo, bugs.** #1124 changed only `arroyo-worker/src/job_controller/controller.rs`, the host: out of scope
   (run). Added open #1230, #1231 and PR #1242 in the crate's GC, by an outside contributor (run, read). "No upstream
   issue" now applies to L3 only, and a new risk is recorded: the same code is being audited.
5. **Arroyo, risks and spec source.** #1035's "fencing at commit" note predates the protocol (#1051); the protocol
   post claims at most one canonical checkpoint per epoch, so L3 contradicts a published claim rather than a listed
   gap (read). The post calls the current-generation file advisory and never mentions GC (read). L3's code is in the
   released v0.16.0 tag (run).
6. **SlateDB, AI policy.** Add that PRs are accepted only from contributors listed in `.github/VOUCHED.td` (a
   workflow closes the rest) and that a CLA applies (read).
7. **SlateDB, component and size.** The WAL files are under `wal/slatedb/`, not `wal/`. The 858 lines given for
   `slatedb-txn-obj` are `lib.rs` (437) plus `object_store.rs` (421), but `core_files` names only `lib.rs`; the named
   files total 4,234 (4,655 with `object_store.rs`), not 4,705; `wal_replay.rs` is 115, not 139 (run).
8. **SlateDB, shape and prior work.** The `wal/` `Mutex` is a resource limiter and the spawns are replay prefetch
   tasks; the WAL flush is a dispatcher `MessageHandler` (read). Add `slatedb-dst` deterministic simulation (hourly
   workflow), proptest and failpoints as testing (run).
9. **Temporal, shape.** All 5 `Mutex` hits, the spawn and the thread use are in `transition_coverage.rs`, which is
   `#[cfg(test)]` (run; was "prior, not re-checked").
10. **Temporal, size.** 7,356 lines (7,307 without the test-only file), not 7,372; the phase-1 cut is 4,206 measured
    (4,446 with `mod.rs`), not "about 4.2K (prior)" (run).
11. **Temporal, spec source and property.** The cited docs anchor has no determinism section; the matching rule is on
    `/workflow-definition` (activity type and ID; arguments not compared; argument changes of external Signals listed
    as safe) (read). The property is restated as matching on each machine's identity fields.
12. **Temporal, first lead.** The Go SDK compares namespace, signal name and workflow ID for signal-external
    (`internal_task_handlers.go:1860-1870` at sdk-go `7b07c07f`); the Rust core compares none; the docs do not decide
    (read).
13. **Temporal, bugs and scope.** Added #1815 (merged 2026-11-20) and #1848 (merged 2026-12-04), both in `machines/`,
    and #1843 as #1749's fix (run). "In scope" is now judged against `machines/`: #1231/#1645, #1789 and #1766 are in
    the directory but outside the phase-1 cut. The cut's own `Machines` enum holds the excluded machines, which the
    closure rule allows only by scoping the theorem to workflows without them (read).
14. **raft-engine, condition.** The first pass's settle test for criterion 3 (TiKV's `engine_traits` docs) is
    negative, and raft-rs's `Storage` docs are silent too (read). The verdict stays conditional because the
    raft-engine README states the two guarantees the main property rests on (atomic log batches; `fdatasync` for sync
    writes) (read); the open condition moves to criterion 1 (the `unsafe` write barrier and the parallel recovery).
15. **raft-engine, shape and size.** `unsafe` in the core is 7, not 6 (2 `transmute` in `log_batch.rs`, `unsafe impl
    Send` in `write_barrier.rs`); recovery is parallel on a rayon pool; a metrics thread runs beside the engine
    (read). Core 4,978 lines, not 5,025; `memtable.rs` 1,126, not 1,153 (run). The TiKV default is now (read) from
    `etc/config-template.toml`, not (prior).
16. **rustic, verdict.** Conditional to no: the stated settle test for criterion 5 is negative (run).
17. **rustic, shape and files.** "3 Mutex hits in index" is wrong: an `Arc<RwLock<Indexer>>` and a rayon fan-out in
    repack (read). The 2,487 figure includes `crates/core/src/index.rs` (135), which `core_files` omits (run). #669's
    fix is not in rustic_core 0.14.0 (run).
18. **RisingWave, verdict.** Conditional to no: the state the property is about (`InflightDatabaseInfo`, 847 code
    lines in `info.rs`) and the independent-job map are held by `DatabaseCheckpointControl` but live outside the
    6,025-line cut, so a closed core is at least 6,872 before independent jobs; counting whole imported files gives
    an upper bound above 8.5K (run, read).
19. **RisingWave, details.** "0 atomics" is wrong (`AtomicU32` actor-ID counter); #22384's fix is in `utils.rs`, outside
    the named cut; `independent_job` is 4,580, not about 4.4K; `checkpoint/` 8,296 (run, read).
20. **Supabase ETL, spec source.** Opened both PostgreSQL pages: the flush position is defined precisely; the
    table-sync hand-off is prose without states or an LSN (read; was (prior)).
21. **Supabase ETL, lines.** `ReplicationProgress` is at `apply/mod.rs:323`, not `:327`; `replication/` 4,697 (first
    pass 4,702), `runtime/` 2,163 (2,214), lock sites 14 (16) (run). The repository has no tags, so the #913 witness
    is the parent of `cc41b8aa` (run).
22. **Meilisearch drop reason.** The licence is `MIT AND OpenLDAP AND BUSL-1.1`, with BUSL-1.1 limited to
    `enterprise_edition` folders; it is not unclear (read).
23. **Ranking.** The table is ordered by impact as the task asks; the first pass listed Arroyo first.
24. **Rustic reverse dependencies.** Listed by name only; their owners were not checked.

Facts the first pass reported that re-measured the same (run): every star count and `pushed_at` listed above
except SlateDB (3,926 then, 3,927 now) and Chroma (29,919 then, 29,921 now),
crates.io recent downloads for all nine crates, the npm and PyPI monthly figures, Arroyo's 1,670 lines and 54/1
commits, Restate's 49/10 commits, SlateDB's 133 commits, Temporal's 197/29 commits, ETL's 305/40 (first pass
304), RisingWave's 422/16 (419/15; HEAD moved), every bug state and date in the first pass's lists, and the backlog
flags (Arroyo, Restate, SlateDB, Temporal, raft-engine, RisingWave and client-rust appear in rounds 7 or 8; ETL,
rustic and Chroma do not).

## 5. Limits

- Line counts are code lines of the named files, not proof closures. The closure rule was checked by grep for the
  RisingWave and Temporal cuts only; SlateDB's, raft-engine's and ETL's cuts were not checked.
- No lead was reproduced this round. Arroyo's L3 witness is round 7's; Restate #132 and SlateDB #2225 were
  reproduced by their reporters.
- User and customer claims come from the projects' own pages (restate.dev, risingwave.com/customers, SlateDB's
  README, Arroyo's release notes) and were not independently confirmed. Temporal's press-named customers are carried
  over from the first pass.
- The client-rust and Chroma rows were not re-cloned; their sizes are the first pass's.
