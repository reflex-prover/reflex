# Qdrant (the consensus state machine): verification summary

What is verified, how large it is, and what it rests on: the sizes, the trusted computing base and the
external contracts of the Qdrant case, in one place. The other documents hold the detail and stay the
authority for it: [`roadmap.md`](roadmap.md) (the properties P1 to P4, the node's log, the distributed
specification, resharding), [`host.md`](host.md) (the driver, the contracts C1 to C4, the I/O boundary),
[`spec.md`](spec.md) (the model), [`port-audit.md`](port-audit.md) (the port boundary and the T ledger),
[`findings.md`](findings.md), [`perf.md`](perf.md) (the fork).

Everything here is read from the code at `a40d2347` (2026-12-16): the trusted items by the detection of
`scripts/locality/trust_loc.py`, each item read and placed; the premises from the `requires` of
`theorem_exec_qdrant`, of the entry points and of the retry functions; the sizes from
`scripts/locality/paper_table.py`. §5 says how to reproduce each, and what was not done.

## Sizes

| | Lines |
|---|---:|
| Specification | 941 |
| Verified implementation | 3,859 |
| Proof | 13,869 |
| Trusted code (§2, "Size in lines") | 260 |
| To audit for I/O (message readings and wrapper clauses) | 171 |

Non-blank, non-comment lines, counted by `python3 scripts/locality/paper_table.py`. *Specification*: the
non-proof lines of the cluster-metadata model and of the apply layer's distributed specification (`dist.rs`);
the model's safety proof (967 lines, `safety.rs` and `p2.rs`) is in no row. *Verified implementation*: the
executable lines inside `verus!`, outside the unverified functions. *Proof*: the protocol-side log instance
(493: `dist_log.rs` and `dist_compose.rs`, which also holds the apply layer's safety theorem) and the
implementation side (13,376): every verification line in the ported code and the port's proof modules. The
script's own "trusted" and "ported, unverified" columns (1,241 and 177) are counted by file and are not the
"Trusted code" row, which is counted by item (§2).

*To audit for I/O*: what a reader checks by hand to know that the records are the real messages. It is the
message readings of §2 (T3, 162 lines) and, for each of the 2 registered I/O wrappers (`notify_operation`,
`apply_normal_entry`), its signature and the clauses that say what a send or receive record gains (9 lines).
Not in this figure: the top theorem, the instance's interface, and whether an entrance or exit exists that no
wrapper covers (one is known: the configuration change's own answer, §4).

## 1. The claim and the three things under it

The component is Qdrant's `ConsensusStateMachine` (the CSM, which turns a committed cluster-metadata
operation into storage actions) and the part of the consensus manager that drives it (`apply_entries`,
`apply_normal_entry`, `apply_with_state_machine`). The properties (`roadmap.md` §3): P1, a replay after a
crash converges; P2, the metadata invariants; P3, agreement; P4, a client is answered after the apply.

One theorem carries the four properties since QD18 (2026-12-14, `roadmap.md` §18): `theorem_exec_qdrant`
(`host/dist_bridge.rs`). The statements under it, and the two that stand beside it:

| Statement | Covers | Conclusion |
|---|---|---|
| **`theorem_exec_qdrant`** (`host/dist_bridge.rs`), with `theorem_apply_safety` (`src/protocol/Qdrant/dist_compose.rs`) | a committed log (node 0) and `n` peers, each the manager as the host builds it and then driven by calls of `apply_entries` (a call that fails in the middle of an entry's plan included), restarts, and the host's bookkeeping between calls | **refinement**: the logs have a schedule that is a behavior of `dist.rs` and ends in a state satisfying its invariant; **P3**: a settled peer's compared part is the machine's run over the first committed operations, as many as it applied, so two settled peers that applied the same number agree; **P1**: a peer that waits for an entry's replay holds storage where failed attempts leave it, and once the replay completes it is settled, with one application of the operation; **P2**: at every point of a peer's run where it is settled and the operations it applied meet the refinement's premises, the model's view of its storage satisfies `inv`; **P4**: the answers handed out are the results of the applications the log closed, the `j`-th that is not a service error answers the `j`-th committed operation and is in the spec's network, and an answer is in the network only once its sender applied the operation |
| used by it: `theorem_p2_step` (`src/protocol/Qdrant/p2.rs`; `theorem_p2`, `theorem_p2_init` beside it) | every operation of the abstract model | **P2** of the model |
| used by it: the postconditions of `apply_with_state_machine`, `apply_normal_entry` and `apply_entries` (`host/state_machine.rs`, `host/entry.rs`) | one attempt at a committed operation; one committed entry; one call of the driver | a success takes the model's step on storage (`applied_one`); **P4** for one entry (`responded_one`); the compared part afterwards is a function of the compared part, the shared context and the operation (`p3_one`); the replay's goal satisfies P2's invariant (`p2_one`); the driver's step contract (`applied_entries`) |
| used by it: `lemma_retry_step`, `lemma_agree_step` (`host/agreement.rs`), with `replay.rs` | one more attempt at an operation whose earlier attempts failed | **P1** at the agreement log's reading: the attempt completes where one application leads, or leaves storage where failed attempts leave it |
| beside it: `apply_until_done`, `apply_until_done_w` (`host/retry.rs`), with `replay_*` (`replay.rs`, `replay_rs.rs`) | one operation attempted any number of times by a loop over one manager, each failed attempt stopping after a prefix of its plan | **P1**: storage ends where one successful attempt leaves it; `apply_until_done_w` for resharding and moves (`roadmap.md` §17) |
| beside it: `keys::keys_refines` (the postcondition of `ConsensusStateMachine::plan`, `csm/mod.rs`) and `keys::theorem_keys_p2` (`keys.rs`), since QD19 (`roadmap.md` §19) | one accepted plan of `CreateShardKey`, `DropShardKey`, `AddPeer` or `RemovePeer`, under the operation's premises (`keys_pre`) | the plan's actions lead where the model's step does (**refinement** of one plan), and from a state that satisfies the invariant to one that does (**P2** for one plan); not in the run theorem, and no P1, P3 or P4 |
| beside it: `theorem_events_refine` (`host/events.rs`) | one peer's event log while it reads as the model | the log's certified states form a behavior of the model-level protocol and end at the log's replay |

The compared part (`hview`, `couple.rs`) is the model's view of the cluster state, the aliases and the peers'
addresses and metadata; configurations, payload schemas, cluster metadata and the quota are not compared. A peer
is *settled* when its agreement log's reading is alive and waits for no replay (`dist_bridge::settled`).

What the theorem does not say:

- **The run's steps are contracts, not code.** A step is what `apply_entries` ensures (`entry::applied_entries`), a
  restart as `restarted` describes one, or the host's bookkeeping (`hosted`). That every step of a peer's real run is
  one of these, from a manager as `p_init` describes it, is the host's (D3); the port has no constructor and no
  start-up code.
- **The theorem has no premise about operations.** The refinement's premises (§4) enter through the machine's
  scope and, for P2, through a condition in the conclusion (`m_scoped`: the operations a peer applied meet the
  premises where they were applied). A peer's reading is alive until the first application that was out of scope,
  or that failed where no replay is covered; P3 and P2 are concluded for settled peers only.
- **P1 is in the run for the first slice only.** A failed attempt is replayed in the reading where P1's first
  statement covers the operation (`replay.rs`: `p1_scope` and `p1_premises` at the state where the first attempt
  began), except a deletion. A failed attempt of a deletion, of a resharding operation, or of an operation with
  moves registered (`apply_until_done_w`'s scope) ends the peer's reading. Nothing calls `apply_until_done` or
  `apply_until_done_w`; the run uses the first one's lemmas.
- **A service error's answer is outside P4.** Qdrant tells the waiting client of a service error before any
  application of the entry completed; the theorem reads such an answer as no message of the specification (T3).
- **The event log's refinement stands beside the theorem**: `theorem_events_refine` is about a log that reads as
  the model, and a failed attempt ends that reading.
- **A crash that is not a failed call is not a step**: a process that dies between two actions of a plan returns
  nothing and records no close; the run's points are the returns of calls.
- **The verified driver is not code a Qdrant build runs.** The trusted bodies of `host/` are `unimplemented!`
  stand-ins, and the fork mounts only the CSM (`perf.md` §1).

The claim is refinement of two specifications of our own; Qdrant has none upstream
(`third_party/qdrant.lock`). "Safety" means P2 (`inv`, `safety.rs`) and the apply layer's invariant (`dinv_s`,
`dist.rs`). Safety only: nothing says a committed operation is ever applied or answered. The claim is about
the port; that the port behaves as upstream is separate evidence (`port-audit.md`; 122 CSM tests and
224 storage library tests on the fork).

| | What it is | Who answers for it | If it is wrong |
|---|---|---|---|
| **Trusted computing base** (§2) | statements nobody checks mechanically: the tools, the library, the message readings, the contracts written for unverified code | us | a theorem may be false of the running code, and nothing reports it |
| **External contracts** (§3) | premises about components outside the verified code | whoever owns the component | the theorems do not apply to that deployment; the verified code is not at fault |
| **Scope** (§4) | executions the theorems do not speak about | nobody: it is a limit, not an assumption | nothing is claimed there |

## 2. Trusted computing base

| # | Item | Size | How it is checked |
|---|---|---|---|
| T1 | The tools: Verus, Z3, rustc, and the axioms of Verus's standard library | not ours | not by us |
| T2 | The common library's visible definitions | 102 / 483 (the count of the raft-rs index) | read once, shared by the cases |
| T3 | The message readings: a committed entry as the apply layer's `Entry`, an answer as its `Reply` | 37 definitions / 162 lines | read per case; the bridge from real I/O to the model |
| T4 | Platform contracts: table well-formedness, std operations Verus has no contract for, the external APIs particular to this case | 7 shared axioms; 45 items | by group below |
| T5 | Functions of the port whose body is not verified and holds logic | 25 items (21 functions) | read; by group below |

`trust_loc.py` finds 153 items in the port: 93 `external_body` functions, 9 `assume_specification`, 15
uninterpreted spec functions, 6 admitted axioms, 30 opaque type shells (`Ex*`, which state nothing); T4 and
T5 are 70 of the others, and 53 build a value and are listed after T5's table. Every item is placed by name
in `scripts/locality/trust_manifest_qdrant.py`, which fails when the scan and the placement differ. In the
VIR dump the port has 340 executable functions, 93 of them with an `external_body`.

**T3.** The run theorem compares two records with the specification's messages (`p_run`,
`host/dist_bridge.rs`).

- *Out.* The send record `responses` holds what `notify_operation` handed the notifier; the `j`-th answer that
  is not a service error reads as `Reply { from: me, idx: j, o, r }` (`replies_sent`, `cans`, `reply_msg`). A
  service error reads as no message: it answers an attempt that did not complete (since QD18; until then the
  record's `j`-th answer was read, and a service error ended the reading).
- *In.* The receive record `recvd` holds each entry handed to `apply_normal_entry` with its reading. The
  reading is not a function of the entry: it is fixed when the application returns (`rx_reading`),
  `Some(Entry { to: me, idx: j, o })` when the peer's agreement log took the operation as its `j`-th, `None`
  otherwise. The index is the peer's count of applications in scope, not the raft index; `o` is the entry's
  decoded data (`spec_entry_op`, uninterpreted, T4).

The count includes the agreement reading of the node's log (`ard`, `aread` and what they use, in
`host/agreement.rs` and `dist_log.rs`), because the indices are taken from it. It does not include the
machine's scope and step (`p3_scope`, `p3_next`), which are the specification's parameter and §4. Not in the
TCB: the state views (`view`, `hview`); a wrong view makes a proof fail.

**T4 by group** (name in the placement script; statement lines, body lines).

| Group | Items | What it says |
|---|---|---|
| table well-formedness (`src/ports/hash_wf.rs`, `group_tables_wf`; `docs/dev/verus-2026-12.md`) | 7 shared axioms, not among the port's items | the port's hash and B-tree tables are well formed and a clone's elements equal the originals; enabled in `deps.rs`, `csm/mod.rs`, `csm/state/mod.rs`, `csm/state/apply.rs`, `csm/state/plan.rs` |
| `T4 std` | 10 (21, 1) | `Box::as_ref`, `Result::clone`, `&str` lookup of a `String` key, the key model of four types, `String`'s order obeys the comparison laws (four admitted axioms), `debug_assert!` and `log::error!` as no-ops |
| `T4 host` | 13 (51, 9) | the contracts C1, C3, C4 of `host.md` on storage (`apply_action`, `read_cluster_state`), the WAL, the state file, the decoder, the configuration-change entry; the notifier has no contract |
| `T4 config` | 7 (18, 6) | stand-ins for configuration code of Qdrant's other crates: updates keep the sharding method; a new collection's configuration is a function of the shared context and the operation |
| `T4 opaque types` | 9 (10, 0) | `Clone` of six library types returns an equal value; `Version::new` is a function of its numbers |
| `T4 ids` | 6 (8, 0) | `ShardKey` and `Uuid` each inject into the integers (two admitted axioms) |

In the host group a trusted statement is also an external contract (D5 to D7).

**T5 by group** (body lines).

| Group | Size | What it is |
|---|---|---|
| `T5 plans and configuration` | 5 items: 4 functions, 98 lines | `plan_change_aliases`, the two alias and configuration-diff appliers, `shard_distribution`: each behind a clause the proofs use |
| `T5 small helpers` | 11 functions, 46 lines | `ReshardState`'s methods, derived comparisons, two shard-number computations, the unchecked sum of shard ids, the parse of a peer's URI |
| `T5 versions` | 6 items: 3 functions, 7 lines | `all_peers_at_version` and the two version constants |
| `T5 driver` | 3 functions, 7 lines | `should_check_state_machine` without its 1% sample, a panic, an error builder |

The 25 items are the 21 functions and four uninterpreted names their contracts use. Unverified too, and
placed apart as `value builders`: `StorageError`'s constructors and message builders (44 functions, 138
lines; the contract is the variant) and the written-out `Clone` of `Action`, `ClusterState` and others (9
functions, 77 lines; the contract is an equal value). Qdrant's iterator chains over std collections (the
filters of a replica's transfers, which decide what a deactivation aborts, among them) are not in this table:
they are loops with the same result, verified against their contracts (`iter_chains.rs`, `plan.rs`;
`port-audit.md`, QD18, QD19). The five plans of the shard-key and peer operations, unverified until QD19, are
verified and no longer in the table.

Not in the count: the code outside the `verus!` blocks (177 lines by `paper_table.py`).

**Size in lines: 260.** The bodies of the port's own unverified functions that hold logic are 158 lines in 21
functions: the groups of T5 (98, 46, 7, 7). The external APIs particular to this case are 102 lines in
35 items (87 statement lines, 15 lines of stand-in and forwarding bodies): the host 60, the configuration
code 24, the opaque types 10, the identifiers 8. Not counted: the error constructors (138 lines in 44
functions) and the written-out `Clone` impls (77 lines in 9 functions), whose contract is the value they
build; the std specifications every case needs, here 22 lines in 10 items (`T4 std`); the seven shared table
axioms; and the statements of the port's own unverified functions (172 lines, 106 of them the value
builders'). With everything counted, the 153 items come to 280 statement lines and 389 body lines. The split
is by item, not by file: `support_specs.rs` holds all three kinds.

## 3. External contracts

An external contract is something the verified code cannot check and somebody else must keep. There are nine.

| # | Duty | Owed by | Formal statement |
|---|---|---|---|
| D1 | One committed sequence: the committed log commits operations in one order and serves the operation at an index as committed; its calls do not overlap and its records match its log | consensus: raft-rs, Qdrant's Ready loop and `Storage`, the WAL | `committed_ok`: node 0's log certified as the specification's committed log (`node_cert_from`), `node_ok`, `timing_ok` |
| D2 | Every entry a peer's applier took, read as the peer's `j`-th operation, was served by the committed log to that peer for index `j`, by a call that had returned before | consensus, and the host's apply queue | `net_ok` over `rx_msgs(recvd)` and node 0's sends |
| D3 | The host builds the manager with an empty log and records and a coupled cache; from there every step is a call of `apply_entries` in scope, a restart that keeps what is on disk and loses the cache, or its own bookkeeping of the WAL and the apply queue; one step at a time | Qdrant's consensus thread | `p_driven`: `p_init` at the start, `p_step` at every step (`entries_pre` and `applied_entries`; `restarted`; `hosted`), `timing_ok` |
| D4 | One cluster: every peer starts from the same compared part, in its log and in its storage, has its own index, and has the same node configuration but for `peer_id` | the deployment, the operator (finding L5) | `events.h0 == cfg.s0`, `hview(storage) == cfg.s0`, `events.me == i`, `ctx_shared(node_context) == cfg.c` in `p_init` |
| D5 | Storage: an action that succeeds changes the stored cluster state as `ClusterState::apply_action` changes the cache; one that fails took effect whole or not at all and is reported as a service error; a read returns the stored state; nothing else writes the compared part | Qdrant's table of contents, collection and persistent-state code; the API threads | C1: the `ensures` of `apply_action` (`host/action_applier.rs`) and of `read_cluster_state`; C4 (`env_ops`) |
| D6 | The WAL returns the entry stored at a raft index; writing the state file changes nothing the driver reads | Qdrant's WAL and state-file code | C3: `ConsensusOpWal::entry` (`spec_wal_entry`), `Persistent::save`, `save_if_dirty` |
| D7 | An entry's bytes decode to one operation, or fail with a service error | serde_cbor and the operations' serialization | `operation_of_entry` (`spec_entry_op`) |
| D8 | Raft indices in the apply queue stay below `u64::MAX` | consensus | the `requires` of `apply_entries` and of `Persistent::entry_applied` |
| D9 | An operation is well formed as the proposer builds it: a transfer names two different peers; a new collection lists at least one peer per shard; a new scale-up names a shard that does not exist, a new scale-down a shard on the ring it shrinks | the proposer (Qdrant's API layer and drivers) | `op_wf`, `start_wf` in `premises_w`, read through `p3_scope` |

The list was made from the premise of `theorem_exec_qdrant` (`q_exec_pre`: four clauses), the `requires` of
the public functions of `ConsensusManager`, `Persistent` and `ConsensusStateMachine` (the machine's six carry
none), the `requires` of the two retry functions, the `CollectionContainer` trait, and the trusted items that
state something about code outside the port. Not contracts: the node's own invariants (`host_inv`,
`node_inv`, `events_inv`, `agree_inv`, `io_inv`, `rx_inv`), which every entry point keeps (since QD18 the
theorem derives `agree_inv`, `io_inv` and `rx_inv` at every point of a run from `p_init` and the steps:
`lemma_p_driven`); and the send rule on `notify_operation`, discharged by `apply_normal_entry`, its only caller.

The theorem's premise in full (`q_exec_pre`), clause by clause: the number of peers is the configuration's; the
committed log's contract (`committed_ok`, D1); every peer's run is driven (`p_driven`, D3 and D4; its `timing_ok`
says a peer's steps do not overlap); every entry a peer took was served before by the committed log to that peer
(`net_ok`, D2).

**Premises that exclude witnessed bugs are owed by nobody.** The refinement's premises include `k1_free`,
`l8_free` and the clauses for K2 to K5 and L10; the retry adds `l9_free`, `e1_free`, `e1b_free`, `e1c_free`.
Qdrant accepts the operations they exclude (`findings.md`, with witnesses on the pin), so they are not a duty
of the proposer. They are scope (§4): the theorems do not cover a peer from the point it applies such an
operation. In the run theorem none of them is a premise: the refinement's are in the machine's scope
(`p3_scope`) and in P2's condition (`m_pre`); the retry's are in `retriable`, where a failed attempt may be
replayed in the reading.

**D1 and D2 stand where a theorem about consensus would.** The Ready loop, `Storage`, the snapshot path and
the WAL are not ported, and no statement in the tree connects node 0's contract to the raft-rs case. D2 is
stated on readings: the operations a peer applies, in the order it applies them, are the committed sequence
from its start.

**D3: no constructor.** The port has no constructor of `ConsensusManager`; that the records start matching
the log and the cache starts coupled with storage is the host's.

**D5 is the largest assumption of the case.** Upstream's comment says a failed action "may have persisted
only part of its work"; C1 says the part is the whole action or none of it. "Nothing else writes the compared
part" has no clause of its own: storage is modelled as a function of the manager's fields, and C4 says what
the one known outside writer leaves alone (`host.md`).

**Which statement needs which.** P2 of the model needs none. The per-operation statements and the retry need
D5, D6 (for `apply_entries`), D7, D9 and the invariants of D3. The run theorem needs D1 to D4, and D5 to D9
through the contract of the entry point its steps are calls of.

## 4. Scope

Not assumptions: places the theorems do not reach.

- A changing peer set: no configuration-change entry in an applied range (`no_conf_changes`); its handler is
  trusted and answers an `AddPeer` past the send wrapper. Qdrant applies `AddPeer` and `RemovePeer` through such
  entries only, so the two plans, verified since QD19, are reached by no step of the run; what is proved of them
  is about one plan (§1).
- Restart, snapshot installation and start: not in the port. The run theorem has a restart as a step of its own
  description (`restarted`: what is on disk stays, the cache is rebuilt). After a service error in the middle of
  an operation's plan the theorem follows the peer through the replay where the first slice's P1 covers the
  operation and it is not a deletion; after any other service error it says nothing more of that peer.
- Operations outside `p3_scope` (`agree.rs`), among them shard keys and a transfer's restart and recovery
  step. The first one a peer applies ends its reading. For the two shard-key operations the plans refine the
  model under premises (§1, `keys.rs`), but the run does not take them: the model's reading of a
  `CreateShardKey` needs the node's `is_distributed` (the replicas' default state), which the run's scope and
  reading (`m_pre`, `op_view_w`) do not carry, and P3's next-state function (`p3_next`) and P1's replay are not
  extended to them.
- `DropShardKey` with a resharding of the key's ring in progress, and `RemovePeer` of a peer that drives a
  resharding or takes part in a transfer or a move: the plans are verified to run (no panic, the actions keep the
  collections), but their refinement is not proved; `plan_abort_resharding` has no contract for a forced abort.
- Runs that trigger a known defect (K1, L8, K2 to K5, L10; for P1 also L9, E1, E1b, E1c, L13, L14): excluded
  by the premises (§3). For the plans of QD19: K6, K7, L15 to L17, excluded by `keys_pre`.
- P1 with moves registered holds under further premises (`w_pre`, `roadmap.md` §17), as a statement about one
  manager (`apply_until_done_w`); it is not in the run theorem.
- Mixed-version clusters: removals and deactivations in a move are covered only where every peer reports the
  cancellation fix (`cancellation_fixed`).
- What the compared part leaves out (§1), and effects outside `ClusterState`: transfer drivers, proxies,
  shard data.
- The data plane, the Raft layer and its host, proposals and the API.
- No liveness.

## 5. Where the numbers come from

All from the tree at `a40d2347` (QD19).

- The sizes: `python3 scripts/locality/paper_table.py`, the `qdrant` row.
- The trusted items: `python3 scripts/locality/trust_loc.py qdrant` (153 items; `--items` lists them).
- T4, T5 and the split: `scripts/locality/trust_manifest_qdrant.py`.
- "Size in lines" and the "Trusted code" row: `python3 scripts/locality/trust_loc.py qdrant --own -v` (158 in
  21 functions; 102 in 35 items; 22 in 10 items not counted; the error constructors and the `Clone` impls are
  placed apart as `value builders`) and `python3 scripts/locality/trust_loc.py qdrant --groups` (the lines of
  each group).
- The I/O wrappers: `python3 scripts/locality/trust_loc.py qdrant --io` (2 wrappers, 9 lines).
- T3 (37 / 162): `python3 scripts/locality/message_views.py funcs.json qdrant`, over the VIR dump; roots
  `p_run`, `rx_reading`, `replies_sent` and the others listed there, inside `host/dist_bridge.rs`,
  `host/agreement.rs`, `host/entry.rs`, `host/mod.rs` and `src/protocol/Qdrant/dist_log.rs`. 162 + 9 = 171.
- 340 / 93: the port's executable functions in the VIR dump, and those with an `external_body`. The dump was not
  redone for QD19: 325 / 90 as dumped before it, plus the fifteen executable functions QD19 adds (seven loops in
  `iter_chains.rs`, eight trusted helpers in `support_specs.rs`); 93 is 90, less the five plans now verified, plus
  the eight helpers, and agrees with `trust_loc.py`.
- T2: the raft-rs index's count of the library. The table axioms: `docs/dev/verus-2026-12.md`.

From reading, not from a tool: the statements of §1, the nine duties, the group descriptions, the scope.

Not done:

- Of the negative controls only the eight `qd19-*` were rerun after the iterator chains were verified and after
  QD19 (all fail). (The whole crate at `a40d2347`, on Verus 0.2026.12.11: 13,482 verified, 0 errors.)
- The unverified bodies were not compared with their contracts one by one.
- Whether Qdrant's host as it is can meet D1 and D2 was not examined.
- The witnesses of `findings.md` are at the CSM level; none was run on a cluster.
