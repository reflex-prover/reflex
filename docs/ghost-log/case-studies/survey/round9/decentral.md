# Round 9, Decentralized systems and consensus (2026-12-21)

**Scope.** This slice covers consensus engines, fork choice and finality gadgets, gossip and peer-to-peer routers,
Bitcoin and Lightning wallet and channel cores, and transaction pools. Already verified, and excluded: raft-rs, OpenRaft,
TiKV transactions, smoltcp TCP, libp2p Kademlia, Timely progress tracking, quinn-proto streams, delta-rs commit,
Qdrant `ConsensusStateMachine`, PQSee, kube-rs watcher and reflector. In progress elsewhere, and excluded: iceberg-rust,
tungstenite, Materialize persist, Mako, CausalMesh. The criteria are round 9's: impact ranks first, plus the license (8)
and AI-policy (9) checks. Round 8 recorded a user rule that blockchain projects are out (`round8/coordination.md` §2.5).
Round 9's brief does not restate it, so no candidate here is downgraded for being a blockchain. Most candidates in this
slice are blockchain components, so the user should decide whether that rule still holds.

**Method.**
- A first-pass agent produced the candidate list. This file is the independent fact-check: every number in it was
  re-measured or re-read, and the corrections are listed in the last section.
- Nothing upstream was built or run, and no witness was reproduced. Every bug lead was read in code at the pin.
- Repository facts come from `gh api` on 2026-12-21: stars, `pushed_at`, branch heads and pin dates; 90-day commit
  counts per core path (`since=2026-09-22`, paginated); and the state and dates of every issue, PR, commit and advisory
  cited. Download counts come from the crates.io API (`recent_downloads` is the last 90 days; User-Agent
  `reflex-survey`), as do reverse dependencies.
- The code is in my own shallow sparse clones at the pins. Sizes come from my own counter, which counts code lines
  (non-blank, non-comment). It reports two rules:
  - **R8**: round 8's rule. Column-0 `#[cfg(test)] mod` blocks are removed, as in
    `selection-evidence/strip_test_modules.py`. It reproduces round 8's 2,560 for iroh-gossip at `a16f016c` exactly
    (run). R8 misses test modules gated as `#[cfg(all(test, …))]` (tendermint-rs, iroh-gossip, bdk).
  - **test code removed**: every `#[cfg(test)]`- or `cfg(all(test …))`-gated item is removed at any indentation, and
    `*_tests.rs` files are skipped. The tables below use this figure unless they say otherwise.
- Shape greps (`async fn`, `.await`, `unsafe`, `Atomic*`, `Mutex|RwLock`, `spawn`, `thread::`, `debug_assert`) run on the
  stripped text.
- Prior verification was checked three ways: file names in every clone (`git ls-tree`), content grep of my checkouts
  for Kani, Verus, Creusot, Prusti, Aeneas and hax markers, and web search per project. GitHub code search hit its
  rate limit and is not part of the evidence.
- Tags: (run) is measured now; (read) is read in code, docs, issues or web pages now; (prior) is carried from rounds 7
  and 8 without re-checking; (first pass) is the other agent's claim, which I did not re-check; (search summary) is a
  fact taken from a web-search summary of the named page, not from the page itself.

**Pinned commits (measured 2026-12-21).**

| Repository | Commit | Date | Note |
|---|---|---|---|
| sigp/lighthouse | `e619d062b8e1350419e45b9011b5584539edea26` (`unstable`) | 2026-12-19 | default branch `stable` = `57c2abc13078` (v8.3.3, 2026-11-09); lead line identical on both (run) |
| ethereum/consensus-specs | `518f3954360f78c6f9842d5d16169720aa3490fd` (`master`) | 2026-12-18 | spec for Lighthouse; CC0-1.0 |
| circlefin/malachite | `0a7347f3a73202336459626563dfef1bdf9546d1` (`main`) | 2026-12-08 | still `main` HEAD today; witness tag `v0.6.0-rc.3` = `b205f4252f` (2025-10-17) |
| anza-xyz/agave | `48ec29526f6c83a4c0018b0aa213b5a041895eac` (`master`) | 2026-12-21 | |
| paritytech/finality-grandpa | `409034d4b254eaf6b48184cf696d50f02e0f4da1` (`master`) | 2026-12-16 | |
| commonwarexyz/monorepo | `c93445a34b71a8ceb6fa932b1236828fac4ee43e` (`main`) | 2026-12-21 | |
| paradigmxyz/reth | `6b21efe6d2e5a23a95aae6c9beed5b25779574d0` (`main`) | 2026-12-19 | |
| libp2p/rust-libp2p | `acee2c467aabaf1d39d7180b5c2c5ba06cc6997a` (`master`) | 2026-12-21 | Lighthouse pins `9eb8691cd760` (2026-11-16), 59 commits behind |
| lightningdevkit/rust-lightning | `6606532e80b0564d7738c5139ece989ea2b25331` (`main`) | 2026-12-19 | |
| bitcoindevkit/bdk | `bf6090853b0e90b3c002ddb6e31177e54eb57a28` (`master`) | 2026-12-16 | |
| n0-computer/iroh-gossip | `2e5afa9d87178889945866dd8fdd319dd8746be6` (`main`) | 2026-12-15 | calibration at `a16f016c` (round 8 pin) |
| cometbft/tendermint-rs | `7d4a5859c0ef8555788bded1e8fe93a828237b12` (`main`) | 2026-10-26 | |
| category-labs/monad-bft | `50fa9b49bccb5a8612db8e42bd8bb52f1919353b` (`master`) | 2026-12-16 | |
| haraldng/omnipaxos | `9c772dcce5a9652192f45f67d9d2208b306f3bc9` (`master`) | 2026-10-24 | |
| MystenLabs/sui | `3670a97eef7cb5eb5462c8fc397235de22c87a13` (`main`) | 2026-12-18 | not re-counted |

## 1. Ranked candidates

The table puts "go" first, then "conditional", each by impact.

| # | Candidate | Component | Impact | Core lines | License | AI policy | Bug evidence | Verdict |
|---|---|---|---|---|---|---|---|---|
| 1 | **Lighthouse fork choice** | `consensus/proto_array` + `consensus/fork_choice` | 3,503★ (run). Largest Ethereum consensus client: 42.71% in ethereum.org's October 2025 snapshot (search summary). Not on crates.io | 4,605 (run) | Apache-2.0 (read) | Disclose significant AI use; descriptions and comments must be the author's own (read) | Under the Fulu spec: #9471 (unrealized checkpoints with slashings, merged 2026-06-17) and #9524 (queued vote never applied, merged 2026-06-25). Under Gloas: #10729 (2026-12-19). #10089 won't-fix. Slot-vs-epoch lead at HEAD (run) | **go** |
| 2 | **Malachite core** | `core-driver`, `core-state-machine`, `core-votekeeper`, `core-types` | 472★; about 25K recent each for `arc-malachitebft-core-*` (run). Circle's Arc, mainnet 2026-09-16 (search summary of press reports) | 4,306 (run) | Apache-2.0 (read) | None found. PRs only from core contributors or assigned contributors (read) | `e19d266a` lost-lock fix (2026-04-30), pre-fix code at `v0.6.0-rc.3` (run). #1610 fixed in v0.9.0 (run) | **go** |
| 3 | **Agave Votor** (Alpenglow) | `votor/src` handlers, vote history, pools | 2,024★; `agave-votor` 14,961 (run). Solana mainnet consensus since epoch 1064, 2026-10-21 (search summary of solana.com) | 2,632 + 1,615 message types (run) | Apache-2.0 (read) | None found (read) | #14358 (bug bounty, merged 2026-08-06), `ea84ae3a` (2026-06-01) (run) | **conditional** |
| 4 | **finality-grandpa** | `round`, `vote_graph`, `voter_set`, `lib.rs` validate_commit, `voter/*` | 139★; 1,005,937 recent (run). Polkadot, Kusama and Substrate finality through `sc-consensus-grandpa` (22 reverse deps, run) | 3,285 (run) | Apache-2.0 (read) | None found (read) | #177 (merged 2026-12-16), #152 (2022), open #178. All over-reject or drop input; none breaks agreement (run, read) | **conditional** (was go) |
| 5 | **Commonware Simplex** | `simplex/actors/voter/{state,round,slot}`, `batcher/{round,votes,verifier}`, `types`, `elector` | 642★; `commonware-consensus` 355,191 (run). Tempo mainnet since 2026-03-18 (search summary of press reports) on `2026.11.0` (run) | 5,129; about 4.3K without the ~854 codec lines in `types.rs` (run) | MIT OR Apache-2.0 (read) | CONTRIBUTING rejects metric-farming trivial changes "especially when aided by an LLM" (read) | #5294 (merged 2026-10-19); open #6227, #4409, #2797 (run) | **conditional** |
| 6 | **Reth transaction pool** | `transaction-pool/src/pool/{txpool,pending,parked,blob,best,state,update,size}` | 5,889★ (run). crates.io names are 0.0.0 placeholders (run). Tempo pins reth `68bff693` (run) | 3,203 (run) | MIT OR Apache-2.0 (read) | None found; AGENTS.md is agent guidance (read) | #22308, #26981, #28356, #23012, all merged 2026 (run) | **conditional** |
| 7 | **libp2p-gossipsub** | `protocols/gossipsub/src` router, handler, queue, caches | 5,680★; 1,710,366 recent (run). Lighthouse (pins `9eb8691c`), Malachite network, fuel-core-p2p (run) | 4,848; +1,015 with scoring (run) | MIT (read) | PR template requires an AI-assistance disclosure; AI-assisted PRs accepted (read) | 4 gossipsub GHSAs in 2026 (run); #6840 merged 2026-12-03; open #6716 (run) | **conditional** |
| 8 | **LDK interactive tx construction** | `lightning/src/ln/interactivetxs.rs` | 1,379★; `lightning` 370,979 (run). ldk-node, cdk, fedimint, bark, boltz (run) | 1,813 (run) | MIT OR Apache-2.0 (read) | AGENTS.md: disclose AI use with a `Co-Authored-By` line (read) | `972a25c1` (fee underpayment, Bitcoin Red Team, 2026-08-19) and three earlier fixes (run) | **conditional** |
| 9 | **bdk_chain** | `crates/chain/src` canonicalization, tx graph, local chain | 1,086★; `bdk_chain` 362,544, `bdk_wallet` 397,158 (run) | 3,453 for seven files; 4,162 whole crate without SQLite (run) | MIT OR Apache-2.0 (read) | AI_POLICY.md: no AI-written comments; no PRs opened or driven by autonomous agents (read) | #2372, #2380 (merged Oct 2026), `2a8512b1` (run) | **conditional** |
| 10 | **iroh-gossip** proto | `src/proto` (HyParView + Plumtree) | 162★, iroh 13,396★; iroh-gossip 563,226 (run); 44 reverse deps (run); Delta Chat (prior) | 2,217 (run) | MIT OR Apache-2.0 (read) | iroh's AI_POLICY.md (iroh repository, not iroh-gossip) (read) | open PR #262 is liveness (run, read) | **conditional** |
| 11 | **tendermint-rs light-client verifier** | `light-client-verifier/src` | 669★; 134,022 recent (run). Hermes, ibc-rs, Penumbra (run) | 1,107 (run) | Apache-2.0 (read) | None found (read) | GHSA-6jrf (2025-04, high, vote spoofing), GHSA-xqqc (2022, chain ID) (run) | **conditional** |
| 12 | MonadBFT | `monad-consensus`, `-state`, `monad-blocktree` | 685★; Monad mainnet (first pass) | 4,935 (run) | **GPL-3.0** (read) | None found (first pass) | `d1a16807`, `c3cefa65`, `8caee38e` (run) | **no** (was conditional) |
| 13 | omnipaxos | Sequence Paxos | 228★; 5,520 recent (run) | 3,709 (first pass) | Apache-2.0 (first pass) | None found (first pass) | #172 fixed in 0.2.4 (run) | no |
| 14 | Sui Mysticeti | `consensus/core` | 7,790★ (run) | 7,176 (first pass) | Apache-2.0 (run, gh) | Agents must prefix PR messages with a robot emoji (pin commit message, run) | none selected | no |

## 2. Go and conditional candidates

### 2.1 Lighthouse fork choice (go)

- **Component and entry points.**
  - `ForkChoice::{on_block (fork_choice.rs:791), get_head (:568), on_attestation (:1325), on_attester_slashing (:1486)}`.
  - `ProtoArrayForkChoice::{process_attestation (proto_array_fork_choice.rs:693), find_head (:769)}` and
    `compute_deltas (:1387)`.
  - `proto_array.rs`, `justified_balances.rs`, `ssz_container.rs` and `error.rs` (run).
  - Sizes: proto_array 1,752, proto_array_fork_choice 1,135, fork_choice 1,452, ssz_container 102, error 73,
    justified_balances 57, fork_choice_store 34 (run).
  - `fork_choice_test_definition` (3,620 lines, a `pub mod` used by tests) is excluded (run).
- **Property and spec source.** The latest-message store and the head refine consensus-specs fork choice:
  `update_latest_messages`, `get_head`, `filter_block_tree`, `on_block` and `on_attester_slashing`.
  - Through Fulu, `phase0/fork-choice.md:872-882` orders latest messages by target epoch (run).
  - Gloas (`gloas/fork-choice.md:992-1008`) orders them by slot (run).
  - The spec is executable Python under CC0-1.0, on the `master` branch (run).
  - The target is the Fulu fork-choice spec that mainnet runs. Gloas (ePBS) is an extension to add once its spec
    settles; until then its code paths are host or out of scope.
- **Bugs.**
  - [#9471](https://github.com/sigp/lighthouse/pull/9471) (merged 2026-06-17, `fork_choice.rs`): a block's unrealized
    justified and finalized checkpoints were carried over from its parent in the same epoch even when the block
    contained slashings. The PR calls the result a "fleeting divergence" and not sensitive (run, read). In scope under
    Fulu.
  - [#9524](https://github.com/sigp/lighthouse/pull/9524) (merged 2026-06-25, `fork_choice.rs`): `dequeue_attestations`
    assumed the queue was sorted by slot. A due vote stuck behind a future-slot vote was never applied (run, read). In
    scope: the spec's head is a function of the delivered votes.
  - [#10133](https://github.com/sigp/lighthouse/pull/10133) (merged 2026-09-28) is a refactor: it reuses
    `compute_deltas` instead of hand-written weight propagation. It is not bug evidence (read).
  - [#10729](https://github.com/sigp/lighthouse/pull/10729) (merged 2026-12-19): EL verdicts were applied to the wrong
    blocks when a Gloas block claimed an unrevealed `block_hash`. It is in `proto_array.rs`, in scope if Gloas is (run,
    read).
  - [#10089](https://github.com/sigp/lighthouse/issues/10089) (closed won't-fix 2026-09-22): the V28→V29 migration
    zeroes vote slots. It is documented at `proto_array_fork_choice.rs:69-75` and is in scope only if the persisted-state
    conversion is (run, read). The maintainers merged [#10108](https://github.com/sigp/lighthouse/pull/10108) to
    document it (body: "shut up LLMs about it") and closed the outside fix #10095 unmerged (run).
  - [#9090](https://github.com/sigp/lighthouse/pull/9090) (O(n²) `find_head`, stack overflow) and
    [#10644](https://github.com/sigp/lighthouse/pull/10644) (open PR: ignore vs reject in gossip attestation
    verification, in `beacon_chain` and `network`) are out of scope (run).
- **First lead.** `proto_array_fork_choice.rs:702` at `e619d062`, the same line on v8.3.3, reads
  `if attestation_slot > vote.next_slot || *vote == VoteTracker::default()` (run). `fork_choice.rs:1366` passes
  `attestation.data().slot` for every fork (run). The line diverges from the Fulu rule and matches the Gloas rule.
  - Two attestations from one validator with the same target epoch and different slots differ between the two: the spec
    keeps the first, Lighthouse the later slot. The input is a slashable double vote, which is legal Byzantine input
    until `on_attester_slashing` marks the validator equivocating.
  - #10089's text calls this an "already-filed finding" (read). So it is a reproduction witness for the refinement gap,
    not a new report.
- **Shape and risks.**
  - The core has no `async`, `unsafe`, atomics or locks; there is one `debug_assert` (run).
  - The host holds `ForkChoice` in a `RwLock` inside `CanonicalHead` (`canonical_head.rs:9-25`, read). It is acquired
    for writing at 11 non-test sites in `beacon_node/beacon_chain/src` (run). The accessors are `pub`; other crates
    (`http_api`, `network`) were not in my checkout:
    - nine `fork_choice_write_lock`: `beacon_chain.rs:2413, 2657, 3022, 6643, 7335`, `block_verification.rs:1765`,
      `canonical_head.rs:874, 1757`, `execution_proof_verification/mod.rs:118`;
    - two upgradable-then-upgraded: `beacon_chain.rs:4590` and `payload_envelope_verification/import.rs:264`.
  - Some acquisitions run several operations. At `:4590`, `on_block` is followed by `get_head`, which mutates the
    store; `:2413` runs `should_build_on_full`, `on_payload_attestation`, `should_build_on_full` (read). The lock
    serialises them, so it is a single-writer lock.
  - `block_verification.rs:1765` applies a block's attester slashings and attestations before `on_block` runs at
    `:4590`, in a separate acquisition (read). If import then fails, attestations from an unimported block stay applied.
    The spec applies them only after `on_block`. The environment contract must cover this order.
  - Gloas fork choice is still moving. Its Sepolia date (2026-10-06) is first pass, not re-checked.
  - The maintainers are openly tired of LLM reports, so reports should be human-written and backed by a proof.
- **Prior verification.** The ConsenSys Dafny work verified the spec's reference implementation, not Lighthouse
  (read, search). SpecTrum (ASE 2026) is differential fuzzing; round 7 recorded 7 of its 27 divergences in Lighthouse
  (prior). No public code-level proof was found, and no tool files or markers are in the tree (run).
- **Effort.** 3–4 weeks. The spec translates directly, but `proto_array`'s index arithmetic (`best_child`,
  `best_descendant`, weight deltas) is proof-heavy.

### 2.2 Malachite core (go)

- **Component and entry points.**
  - `Driver::process` (`driver.rs:344`), `apply_input` (`:770`) and `with_round_state` (`:804-812`); the state machine
    `apply`; `VoteKeeper` with evidence; `core-types` thresholds (run).
  - Sizes: driver 1,283, state machine 718, votekeeper 751, types 1,554, all with `*_tests.rs` excluded (run).
  - `core-types` includes 215 lines of borsh codec behind a feature flag; it is host (run).
  - `core-consensus` (coroutine effects, WAL) is host.
- **Property and spec source.** Tendermint agreement and locking: a correct process never precommits or decides two
  values at one height, and `locked`/`valid` follow Algorithm 1. Thresholds are computed exactly; at the pin,
  `threshold.rs:71-77` computes `is_met` in u128 (run). Sources:
  - [arXiv 1807.04938](https://arxiv.org/abs/1807.04938);
  - the authors' Quint specs `specs/consensus/quint/{consensus,driver,votekeeper}.qnt` (run).
- **Bugs.**
  - `e19d266a` (authored 2026-04-21, committed 2026-04-30) touches `core-driver/src/driver.rs` (run). Before it,
    `apply_input` did `mem::take(&mut self.round_state)` and then `self.get_proposer()?`. On error, `locked`, `valid` and
    `decision` were lost.
    - The pre-fix code is at `v0.6.0-rc.3` (`b205f425`, 2025-10-17), lines 599 and 603 (run).
    - The first tag containing the fix is v0.7.0, released 2026-08-31 (run).
    - Reachability: the fix's regression test (`core-driver/tests/it/basic.rs`) triggers it with `Input::NewRound`
      carrying a proposer outside the validator set (run). The host computes the proposer (`select_proposer`), so on a
      correct host the state loss needs a host or `Context` fault. The driver accepts that input and returns
      `ProposerNotFound`, so a proof of `process` over every input excludes the loss without assuming the host contract.
    - Rule used for criterion 6 in this slice: a bug counts when a refinement against an abstract spec excludes it. A
      lost lock leaves a state no spec action of a correct process explains, so it counts. GRANDPA's over-rejections
      (§2.4) are explained by a spec that may ignore messages, so they do not.
  - [#1610](https://github.com/circlefin/malachite/issues/1610): a side effect inside `debug_assert!`. It is present in
    v0.8.2 and fixed in v0.9.0, released 2026-12-02 (`state_machine.rs:296-297`, run); the issue closed on 2026-12-08.
    It affects timeout bookkeeping, not agreement.
  - [#864](https://github.com/circlefin/malachite/pull/864) (merged 2025-02-19, `core-consensus`) and open
    [#1625](https://github.com/circlefin/malachite/issues/1625) (WAL replay) are host.
- **First lead.** Reproduce the lost lock on unmodified `v0.6.0-rc.3`. Then prove at the pin that `locked`, `valid`
  and `decision` survive every input. There is no open in-scope issue at HEAD. Seven `debug_assert`s remain in the core
  (run), and the port must give each one release semantics.
- **Shape and risks.**
  - All four crates are `#![forbid(unsafe_code)]`, with no async, locks or atomics, and take one `Input` at a time
    (run).
  - The public repository is updated at releases: 5 commits in 90 days (run). Fixes may land in bulk before our
    reports.
  - Quint and model-based tests already cover the protocol (`mbt.yml`, `quint.yml`, run), so the new contribution is
    the code-level refinement.
  - Downloads are moderate.
- **Prior verification.** Quint specs and model-based testing, both model-level (run). No public code-level proof
  found (run, search).
- **Effort.** 2–3 weeks.

### 2.3 Agave Votor (conditional)

- **Component and entry points.** `event_handler.rs` (`try_notar :811`, `try_final :902`, `try_skip_window :933`),
  `voting_utils.rs`, `vote_history.rs` (`add_vote :184`), `consensus_pool.rs`, `consensus_pool/{vote_pool,
  parent_ready_tracker, slot_stake_counters}.rs` and `aggregate_accumulator.rs` (run).
  - With test code removed the core is 2,632 lines (R8 2,733), plus `common.rs` 45 (run).
  - `votor-messages` adds 1,615 lines with 7 `unsafe` in the wire codec; it is host (run).
- **Property and spec source.** Alpenglow safety:
  - a correct node never casts a finalization vote in a slot where it voted skip or notar-fallback (`try_final`
    checks `its_over` and `bad_window`, `event_handler.rs:908-910`);
  - no two blocks are finalized in one slot.
  - Thresholds are in `common.rs:12-17` (run).
  - The source is the white paper "Solana Alpenglow Consensus" v1.1 (Kniep, Sliwinski, Wattenhofer, 2025-07-22). I
    read the PDF in the authors' repository `rogerANZA/Alpenglow-White-Paper`; it has `tryNotar`, `tryFinal` and
    `trySkipWindow` and a safety theorem (Theorem 1) (run, read). The anza.xyz URL the first pass gave now serves a
    generic page (run).
- **Bugs.** [#14358](https://github.com/anza-xyz/agave/pull/14358) (merged 2026-08-06): a bug-bounty report showed
  the node could vote skip on the genesis block (run). `ea84ae3a` (2026-06-01): safe-to-notar ignored the snapshot
  root, in `consensus_pool.rs` and `parent_ready_tracker.rs` (run). Open #15505 is a liveness question about
  recovery; open #16359 is in hard-fork replay (run).
- **First lead.** Check `try_final`'s guard against every path that records skip or notar-fallback, including restart
  from persisted vote history through `add_vote`, whose asserts guard against equivocation
  (`vote_history.rs:184-206`). The first witness is #14358 at its parent.
- **Shape and risks.**
  - `event_handler.rs` itself spawns the event thread (`:116`). It holds `Arc<AtomicBool>` exit flags,
    `Arc<RwLock<TimerManager>>` (written at `:271`) and a `highest_parent_ready` RwLock (`:281`), and reads `BankForks`
    under its lock (run).
  - `VoteHistory` is owned by the handler thread; the consensus-pool service is a second thread joined by channels.
  - The cut must separate the run loop from the handler functions and state contracts for the three locks.
  - 45 commits in 90 days (run).
- **Prior verification.** Community TLA+ models from a hackathon (read, search). No public code-level proof found
  (run, search).
- **Why conditional.** The impact is the highest in the slice, but the shape criterion holds only if the two-thread,
  three-lock environment reduces to a single writer per protocol state.
- **Effort.** About 3 weeks.

### 2.4 finality-grandpa (conditional; first pass said go)

- **Component and entry points.** `round.rs` (with `round/context.rs`), `vote_graph.rs`, `voter_set.rs`, `weights.rs`,
  `bitfield.rs`, `bridge_state.rs`, `lib.rs` (`validate_commit :449`) and `voter/{voting_round,mod,past_rounds}.rs`,
  totalling 3,285 lines (R8 3,321) (run). `testing.rs` and `fuzz_helpers.rs` are excluded.
  - `voter/mod.rs` (685) holds protocol decisions: `process_incoming :644`, `validate_catch_up :956`,
    `completed_best_round :809`.
  - Only `Future::poll` and the `Buffered` sink are host.
- **Property and spec source.** No two conflicting blocks are finalized, and each round's estimate and completability
  follow the paper. Sources: Stewart and Kokoris-Kogia, [arXiv 2007.01560](https://arxiv.org/abs/2007.01560), and the
  Polkadot spec.
  - `voter_set.rs:176-179` uses the threshold n − ⌊(n−1)/3⌋ (run). For n = 3f+1 this equals the paper's; for other n it
    is at least as large, which is safe. Open [#23](https://github.com/paritytech/finality-grandpa/issues/23) (2018)
    tracks the difference (run).
- **Bugs.** All three bugs over-reject or drop input; none breaks agreement:
  - [#177](https://github.com/paritytech/finality-grandpa/pull/177) (merged 2026-12-16, closes #113 from 2020):
    `validate_commit` rejected valid commits that carried an equivocator's precommit on another fork (run).
  - [#152](https://github.com/paritytech/finality-grandpa/pull/152) (merged 2022-06-13): commits with precommits below
    the target were rejected (run).
  - Open [#178](https://github.com/paritytech/finality-grandpa/pull/178) (2026-12-17): it stores off-base votes because
    they can still be equivocations (run).
  - A refinement proof against a spec whose receive actions may ignore messages excludes none of them. They fall in
    scope only if the theorem includes `validate_commit`'s functional spec (accept exactly the paper-valid commits) and
    requires every received vote to be recorded. That is the downgrade condition.
- **First lead.** `voter/voting_round.rs:386-402` at `409034d4`: `handle_vote` drops a vote that does not descend from
  the round base before the equivocation check (run).
  - The commit path (`:323-345`) already passes every vote of an equivocating voter and skips only single off-base votes
    (run). That part was fixed by #177.
  - Witness: a voter's on-base vote followed by an off-base vote is never reported as an equivocation. This affects
    accountability and completability, not agreement. #178 proposes the fix, so a report would be a confirmation.
- **Shape and risks.** No `async fn`; the voter is a hand-written `Future::poll`. Shared state, each with one writer
  (run):
  - `Arc<Mutex<InnerVoterState>>` (`voter/mod.rs:485`, `:586`), read by the `VoterState` reporting handle (`:917-930`);
  - `bridge_state.rs`, a `RwLock` plus `AtomicWaker` from the prior round to the next.
  - One `unsafe`, `NonZeroUsize::new_unchecked`, at `voter_set.rs:113`; it can be rewritten (run).
  - Before December the repository was dormant: 2 commits from 2023-03 to 2026-10, both dependency or codec
    maintenance (run). All 6 commits in the last 90 days are by one maintainer or dependabot (run).
  - `sc-consensus-grandpa` (GPL-3.0 with Classpath) must not be ported (first pass).
- **Prior verification.** The W3F RFP "Formal Guarantees for GRANDPA" was closed on 2024-10-15 (`2906828e`, run).
  Proposals #2176 and #2422 were closed unmerged (run). No public code-level proof found (run, search).
- **Effort.** 2–3 weeks; the hardest invariant is `vote_graph`'s ancestry cache.

### 2.5 Commonware Simplex (conditional)

- **Component and entry points.** Voter `state.rs` (`add_nullification :641`), `round.rs` and `slot.rs`
  (`record_verified`); batcher `round.rs`, `votes.rs` and `verifier.rs`; `types.rs`; `elector.rs`. Total 5,129 (R8
  5,143) (run).
  - About 854 of `types.rs`'s lines are `Read`/`Write`/`EncodeSize`/`Arbitrary` impls, which are codec and host
    (run, rough).
- **Property and spec source.** No two conflicting finalizations, plus Same-Term Vote Safety: a finalization at view v
  rules out a nullification at any u ≤ v in the same term (`simplex/mod.rs:191-200`, run).
  - The Simplex paper ([eprint 2023/463](https://eprint.iacr.org/2023/463)) covers the base protocol.
  - The term, stable-leader and finalize-gate extensions are specified only in the authors' module docs, which include
    a proof sketch (`mod.rs:180-205`, read).
- **Bugs.**
  - [#5294](https://github.com/commonwarexyz/monorepo/pull/5294) (merged 2026-10-19): vote admission, skipped-view
    memory and floor durability (run).
  - Open: [#6227](https://github.com/commonwarexyz/monorepo/issues/6227) (2026-12-14, replay of two own notarizes),
    [#4409](https://github.com/commonwarexyz/monorepo/issues/4409) (2026-08-04, a panic at `verifier.rs:220`; a
    robustness issue) and [#2797](https://github.com/commonwarexyz/monorepo/issues/2797) (2026-01-12, "[Low]",
    equivocation detection across restart) (run).
- **First lead.** `state.rs:641-652`: `add_nullification` jumps to the next term with no finalization guard, and its
  comment cites the Same-Term Vote Safety invariant as the reason (run). The witness to look for is a schedule with
  `term_length > 1` that gets past the finalize gate.
- **Shape and risks.** The voter state is synchronous and owned by one actor (run). The batcher files in the core have
  5 `async fn`s and a CPU-worker spawn for certificate assembly (`verifier.rs:23-33, 134, 536-626`; `round.rs:388`),
  so the cut must keep the quorum counting and await only the crypto (run). There is no `unsafe` (run). 71 commits in
  90 days (run).
- **Prior verification.** Fuzzing, twins and an Asymmetric Research audit (first pass); `loom.yml` and `quint.yml`
  workflows exist (run). The 12 `.qnt` files are all under `pipeline/minimmit/quint` (run), so Quint covers
  minimmit, not simplex. No public code-level proof found (run, search).
- **Why conditional.** We must write the spec for the extensions from the authors' docs, and the core is near the size
  ceiling until the codec is excluded.
- **Effort.** About 4 weeks.

### 2.6 Reth transaction pool (conditional)

- **Component.** `TxPool` and the subpools, 3,203 lines (R8 3,367) (run). `PoolInner` holds `pool: RwLock<TxPool<T>>`
  (`pool/mod.rs:163`), written at 8 sites (`:226, 593, 615, 752, 1172, 1188, 1205, 1224`) (run). Seven apply one operation. The batch
    insert at `:752` applies several `add_transaction` calls, then `discard_worst`, and runs an `on_inserted` callback
    inside the lock (read). It is still a single-writer lock.
  - Validation runs outside the lock against a snapshot (`txpool.rs:807-809`, read).
  - Live `BestTransactions` iterators receive pending transactions through a `tokio::sync::broadcast` receiver
    (`best.rs:17, 111`), so the iterator is a second state machine with its own contract (run).
- **Property and spec source.**
  - The pending subpool is gap-free per sender from the on-chain nonce.
  - `BestTransactions` yields each sender's transactions in nonce order.
  - Replacements respect the price bump and the blob overdraft check.
  - The spec is the authors' subpool model plus EIP-1559, EIP-4844 and EIP-7702. There is no external abstract spec,
    so criterion 3 is weak.
- **Bugs.** All merged (run):
  - [#22308](https://github.com/paradigmxyz/reth/pull/22308) (2026-02-18), nonce order to live iterators;
  - [#26981](https://github.com/paradigmxyz/reth/pull/26981) (2026-09-14), stale validation, fix opt-in;
  - [#28356](https://github.com/paradigmxyz/reth/pull/28356) (2026-11-10), blob replacement overdraft;
  - [#23012](https://github.com/paradigmxyz/reth/pull/23012) (2026-03-14), price-bump rounding.
- **First lead.**
  - `txpool.rs:810`: the tracked-nonce guard runs only if `enforce_tracked_nonce` is set, and the default is false
    (`config.rs:146`). With the default, `:839` lets a stale validation move the sender's recorded nonce backwards. The
    code documents this as by design (run).
  - The witness to prove is the `partition_point` split at `:851` (#22308).
- **Risks.** The spec must be distilled from docs. A violation costs block-building quality, not consensus. 26 commits
  in 90 days (run).
- **Prior verification.** No public code-level proof found (run: tree; search). An Immunefi report on a pending-pool
  subtraction overflow (reth v1.1.4) turned up in the search; it is a bug report, not a proof (read, search).
- **Effort.** About 3 weeks.

### 2.7 libp2p-gossipsub (conditional)

- **Component.** 4,848 lines (R8 4,871) for `behaviour.rs` (3,014), `handler.rs`, `queue.rs`, `mcache.rs`,
  `backoff.rs`, `gossip_promises.rs`, `time_cache.rs`, `types.rs`, `topic.rs` and `subscription_filter.rs`. Scoring
  adds 1,015 (run).
- **Property and spec source.** The v1.1/v1.2 mesh invariants:
  - explicit peers are never in the mesh;
  - no GRAFT is accepted during backoff;
  - forwarding at most once per seen-cache window;
  - IDONTWANT'd messages are not sent.
  - Source: the libp2p specs.
- **Bugs.**
  - 4 gossipsub GHSAs in 2026: gc42 (03-18), xqmp (03-27), g3g5 (09-05), vrx6 (10-19). They are overflow panics and
    unbounded state. Overflow and a bounded-state invariant are both provable (run).
  - [#6840](https://github.com/libp2p/rust-libp2p/pull/6840) (merged 2026-12-03): GRAFT from an explicit peer without
    a PRUNE (run). It is still present at Lighthouse's `9eb8691c`, `behaviour.rs:1532-1536` (run).
  - Open [#6716](https://github.com/libp2p/rust-libp2p/issues/6716) with open fix #6761 (run).
- **First lead.** The fixed-upstream witness is #6840 at `9eb8691c`. The HEAD lead `behaviour.rs:658` with
  `time_cache.rs:164-166` (#6716) is an over-rejection of a publish, outside a safety theorem (run).
- **Shape and risks.** `queue.rs` shares `Arc<Mutex<SharedInner>>` and `Arc<AtomicUsize>` between behaviour and
  handler, so there are two writers (run). The IDONTWANT decision moved into the handler (#6760, merged 2026-11-15,
  run). The issue tracker is saturated with outside reports.
- **Prior verification.** An ACL2s model of GossipSub scoring (arXiv 2212.05197, S&P 2024) is model-level (read,
  prior). No public code-level proof found (run, search).
- **Effort.** About 4 weeks.

### 2.8 LDK interactive transaction construction (conditional)

- **Component.** `NegotiationContext::received_tx_add_input` (`:1064`) and its output and removal handlers, and
  `ConstructedTransaction::new` (`:293-294`, fee check `:350-353`). 1,813 lines, synchronous, with 12 `debug_assert`s
  (run).
- **Property and spec source.** Each party's inputs and outputs are exactly those it added. The shared funding input is
  never counted as one party's own. Contributions pay the agreed feerate, and the BOLT limits hold. Source: BOLT #2,
  interactive transaction construction.
- **Bugs.** All in `interactivetxs.rs` (run):
  - `972a25c1` (2026-08-19, "Reported-By: Bitcoin Red Team"): a shared input presented through `prevtx` was counted
    as initiator-owned, so the transaction paid less than the negotiated fee;
  - `b4803c7e` (2025-11-11);
  - `33079be7` (2025-09-08);
  - `cd2ffafd` (2025-07-14).
- **First lead.** `interactivetxs.rs:1114-1124`, the `prevtx` shared-outpoint rejection. Reproduce at `972a25c1`'s
  parent.
- **Risks.** Fee policy is split with `channel.rs` splice code. `lightning/src/ln` had 352 commits in 90 days, but
  this file only 3 (run).
- **Prior verification.** No public code-level proof found (run: tree; search). A 2025 Why3 proof covers a subset of
  the Lightning protocol, not LDK code (search summary).
- **Effort.** 2–3 weeks.

### 2.9 bdk_chain (conditional)

- **Component.** The seven named files total 3,453: `canonical_task.rs`, `canonical.rs`, `canonical_view_task.rs`,
  `tx_graph.rs`, `local_chain.rs`, `indexed_tx_graph.rs` and `indexer/keychain_txout.rs` (run). The whole crate is
  4,710, or 4,162 without `rusqlite_impl.rs`. There is no async, lock or `unsafe`, and 15 `debug_assert`s (run).
- **Property.** No two canonical transactions spend one outpoint, a coinbase is never canonical as unconfirmed, and
  changesets cannot alter genesis. The spec source is the authors' docs plus Bitcoin's rules, so criterion 3 is weak.
- **Bugs.**
  - [#2372](https://github.com/bitcoindevkit/bdk/pull/2372) (merged 2026-10-16; fix commit `a921c78d`).
  - [#2380](https://github.com/bitcoindevkit/bdk/pull/2380) (merged 2026-10-19).
  - `2a8512b1` (2026-07-22).
  - All are in `crates/chain/src` (run).
- **First lead.** `canonical_task.rs:103-125`, the coinbase and eviction filters (run).
- **Risks.** AI_POLICY.md was added by the pin commit itself (2026-12-16). It forbids PRs "opened or driven by
  autonomous agents" and AI-written comments (read).
- **Activity.** 21 commits to `crates/chain/src` in 90 days, 29 to `crates/chain` (run).
- **Prior verification.** No public code-level proof found (run: tree; search).
- **Effort.** About 3 weeks.

### 2.10 iroh-gossip (conditional)

- **Component.** `src/proto` without the simulator: 2,217 lines with test code removed (run).
  - The first pass's counter gives 2,412; it keeps the `#[cfg(test)]` `check_invariants` functions (run).
  - R8 gives 2,573, because `proto.rs`'s tests sit under `#[cfg(all(test, feature = "test-utils"))]` (run).
  - The authors' `check_invariants` are at `hyparview.rs:480`, `plumtree.rs:544` and `topic.rs:302` (run).
- **Lead.** `plumtree.rs:646-677`: a duplicate neighbor-scope message makes `on_gossip` send `Prune` to its sender (open
  PR #262, run). The effect is lost broadcasts, which is liveness, so it is outside a safety theorem.
- **Risks.** The v2 canary series #231–#239 (2026-11-05) is open and changes the wire format and the trees (run). The
  AI policy sits in the iroh repository, and n0-computer has no organization `.github` repository (run). 21 commits to
  `src/proto` in 90 days (run).
- **Why conditional.** The shape and size are ideal, but there is no safety-class bug at HEAD and a rewrite is coming.
- **Prior verification.** None beyond the authors' test-only invariant checks and simulator. No public code-level
  proof found (run: tree; search).
- **Effort.** 2 weeks.

### 2.11 tendermint-rs light-client verifier (conditional)

- **Component.** `verifier.rs` (`verify_commit_against_trusted :229`), `predicates.rs` and
  `operations/voting_power.rs` (`check_enough_trust_and_signers :97`, `voting_power_in_impl :422`). 1,107 lines (run).
  - It has 2 `unsafe impl Send/Sync` (`voting_power.rs:194-195`), which fail criterion 1 as written until removed
    (`selection.md` §2).
- **Bugs.** Both in this crate (run):
  - [GHSA-6jrf-4jv4-r9mw](https://github.com/cometbft/tendermint-rs/security/advisories/GHSA-6jrf-4jv4-r9mw)
    (2025-04-08, high): a malicious validator could spoof votes from other validators;
  - [GHSA-xqqc-c5gw-c5r5](https://github.com/cometbft/tendermint-rs/security/advisories/GHSA-xqqc-c5gw-c5r5)
    (2022-12-14): chain ID not checked.
- **Risks.** 3 commits in 90 days, all CI or dependency updates. The verifier's logic last changed on 2025-11-21 (run).
  TLA+ specs and model-based tests exist in the repository (`docs/spec/lightclient`, 87 `.tla`/`.qnt` files, run).
- **Prior verification.** The light-client protocol was specified in TLA+ and checked with Apalache (arXiv 2010.07031),
  model-level. The model-based tests cover only the core verification (search summary). No public code-level proof
  found (run: tree; search).
- **Effort.** 1–2 weeks.

## 3. Examined and not promoted

- **MonadBFT**: GPL-3.0 (`LICENSE`, read). It fails criterion 8 as Grandine and `sc-consensus-grandpa` do. The core is
  4,935 lines, pure and synchronous (run). The consensus crates have had 0 commits in 90 days (run). The verdict
  reverses only if the user accepts a GPL-3.0 public port.
- **omnipaxos**: 5,520 recent downloads (run). Lead `internal_storage.rs:319-324` is a `debug_assert` guarding
  decided entries (run). Open #152 concerns Unicache, which is excluded from the core (run).
- **Sui Mysticeti**: 7,176 lines and several `DagState` writers (first pass, not re-counted).
- **HotShot (espresso-network)**: the README says no license has been selected and "all rights are reserved"
  (`7aca8cc7`, read). Spot-checked; the reason holds.
- **AptosBFT safety-rules and quorum store**: `LICENSE` is the "Innovation-Enabling Source Code License",
  non-production and non-commercial use only (since `54418cb4`, 2025-11-21; `license = "LicenseRef-Aptos"`, read).
  Spot-checked; the reason holds.
- **Lighthouse `slashing_protection`**: `slashing_database.rs` makes its decisions in 23 SQL statements, and the crate
  had 1 commit in 90 days (run). Spot-checked; the reason holds.
- **Agave Tower BFT**: at the pin `core/src/consensus.rs` is a 3-line module list. Tower was removed by #16595 and
  #16766, both merged 2026-11-05 (run).
- The rest are one line each, with the first pass's reason, not re-checked (first pass):
  - mainline DHT: idle since 2026-09-30, with a rewrite in flight.
  - Xline CURP: no commits since 2024-12-03.
  - Reth engine tree: the crate is 12.4K lines with 34 atomics and 50 spawns; there is no crisp safety spec.
  - Alpenglow reference repository: a bounty and reference repository; Votor in Agave is the production code.
  - `sc-consensus-grandpa`: GPL-3.0-or-later with Classpath, and an async host around finality-grandpa.
  - BABE: GPL-3.0 with Classpath, an async import pipeline.
  - Zebra `zebra-state`: a large async tower service, with 10K downloads.
  - rust-bitcoin: primitives and encoding, not a protocol state machine.
  - libp2p identify: no crisp safety property.
  - libp2p autonat: probabilistic or liveness properties.
  - libp2p relay: reservation limits are resource policy.
  - iroh core: an async networking host with no protocol state machine.
  - automerge sync: it closes over a 44K-line document, and convergence is liveness-flavoured.
  - yrs: about 70 `unsafe`, and the core is over 6K.
  - loro: `loro-internal` is about 56K lines, with `unsafe`.
  - diamond-types: idle, has `unsafe`, 23K downloads.
  - grandine fork choice: GPL-3.0; kept as a cross-check for Lighthouse.
  - tmkms: idle, 359 recent downloads.
  - AlephBFT: idle since 2025-04, 8.7K downloads.
  - fedimint: a huge async federation; its consensus wraps AlephBFT.
  - rusty-kaspa GHOSTDAG: a large consensus crate with 1.2K downloads.
  - payjoin: the MITNFA license is not on the pass list.
  - kyoto / bip157: an async light-client node with no state-machine core.
  - Floresta: a large async full node.
  - kona: archived.
  - discv5: rejected on shape in earlier rounds.
  - freenet-core: async, with no abstract spec.
  - stateright: a tool, not a system.
  - tempo: covered by commonware-consensus and the reth txpool.
  - ckb: NC-Max is embedded in a large node.
  - Malachite `core-consensus`: 39 async fns; it is the host of the Malachite core candidate.

## 4. Corrections to the first pass

1. **finality-grandpa**, verdict: go → conditional. #177, #152 and #178 over-reject commits or drop votes. A safety
   refinement excludes them only if the theorem includes `validate_commit`'s functional spec and requires every
   received vote to be recorded (run, read).
2. **finality-grandpa**, #152: the first pass called it an issue about "unknown voters counted in the base". It is a
   PR merged on 2022-06-13 that allows precommits lower than the commit target (run).
3. **finality-grandpa**, component: `voter/mod.rs` and `bridge_state` were labelled host but counted. They hold
   protocol decisions, so they are core, and their Mutex, RwLock and AtomicWaker need single-writer contracts. The
   count is 3,285 with test code removed, R8 3,321 (run).
4. **finality-grandpa**, lead: the commit-import path `:330-339` already passes an equivocator's votes (since #177).
   Only `handle_vote :386-402` remains (run).
5. **MonadBFT**, verdict: conditional → no. It fails criterion 8, the same treatment as the other GPL candidates (read).
6. **Lighthouse**, lock sites: "9 non-test write sites" listed 11. There are 9 write and 2 upgradable acquisitions, and
   some acquisitions run several operations (`:4590` does `on_block` then `get_head`) (run, read).
7. **Lighthouse**, spec link: the cited `dev` branch does not exist. The default branch is `master`; lines verified at
   `518f3954` (run).
8. **Lighthouse**, bugs: #9090 is performance and recursion depth, and #10644 is a gossip verdict in `beacon_chain` and
   `network`. Both are out of scope (run).
9. **Lighthouse**, `fork_choice_test_definition`: about 2,880 → 3,620 (run).
10. **Lighthouse**, prior work: SpecTrum differential fuzzing added (prior; read).
11. **Malachite**, #864: the first pass called it a closed issue about "own equivocation after restart". It is a PR
    merged on 2025-02-19 in `core-consensus` (run).
12. **Commonware**, shape: the batcher files counted in the core contain 5 `async fn`s and a worker spawn. About 854
    lines of `types.rs` are codec (run).
13. **Agave Votor**, shape: the thread spawn and three shared locks are inside `event_handler.rs` itself, not only in
    the host (run). The core is 2,632 with test code removed, 2,733 under R8 (run).
14. **Agave Tower** (dropped): the first pass said Tower was removed by #16766. It was removed by #16595 and #16766
    (run).
15. **Reth**, lead: the nonce update is at `:839`, not `:838` (run).
16. **gossipsub**, size: about 4,940 / 5,955 → 4,848 / 5,863 (R8 4,871 / 5,888) (run).
17. **gossipsub**, prior verification: the ACL2s model (S&P 2024, model-level) added (read).
18. **gossipsub**, #6716: in scope → out of a safety theorem (over-rejection).
19. **iroh-gossip**, bugs: #262 is liveness, and #229 is a refactor, not a bug (run).
20. **iroh-gossip**, AI policy: the policy is in the iroh repository only; n0-computer has no org `.github` (run).
21. **LDK**, lead: `ConstructedTransaction::new` starts at `:293`, not `:358` (run).
22. **tendermint-rs**, bug link: the generic advisories page → GHSA-6jrf-4jv4-r9mw and GHSA-xqqc-c5gw-c5r5 (run).
23. **tendermint-rs**, activity: 3 repository commits, 2 of them touching the verifier (run).
24. **bdk_chain**, activity: the first pass's 21 is for `crates/chain/src`; `crates/chain` has 29 (run).
25. **bdk_chain**, size: the seven named files are 3,453 (run).
26. **omnipaxos**, #152: it is about Unicache, which is outside the counted core (run).
27. **Lighthouse `slashing_protection`** (dropped): 20 → 23 SQL statements (run).
28. **Lighthouse**, bugs: the first pass cited #10133 as a fix. It is a refactor. The Fulu-scope fixed bugs are #9471
    and #9524 (run, read).
29. **Lighthouse**, property: no fork was named. The target is now the Fulu spec, with Gloas as an extension. The lead
    diverges from Fulu only, and #10729 is Gloas-only (run).
30. **Lighthouse**, won't-fix comment: `:64-82` → `:69-75` (run).
31. **Agave Votor**, spec source: the first pass cited `anza.xyz/alpenglow-1-1`, which now serves a generic page. The
    white paper v1.1 PDF is in `rogerANZA/Alpenglow-White-Paper` (run, read).
32. **Agave Votor**, message types: about 427 → 1,615 for the whole `votor-messages` crate, which has 7 `unsafe`
    (run). The first pass counted a subset.
33. **Reth**, shape: the first pass said one operation per lock acquisition. The batch insert at `pool/mod.rs:752`
    applies several `add_transaction` calls and `discard_worst` under one acquisition (read).
34. **Malachite**, lead: the reachability of the lost lock is now stated. It needs a host-supplied proposer outside the
    validator set, which the driver API accepts (run, read).
35. **iroh-gossip**, size: 2,412 is the first pass's counter. With test code removed it is 2,217; under R8 it is 2,573
    (run).
36. **Tags**: mainnet dates and Lighthouse's 42.71% are search summaries of the named pages, not primary reads.
