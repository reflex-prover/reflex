# Qdrant (the consensus state machine): verification summary

What is verified, how large it is, and what it rests on: the sizes, the trusted computing base and the
external contracts of the Qdrant case, in one place. The other documents hold the detail and stay the
authority for it: [`roadmap.md`](roadmap.md) (§3 the properties P1 to P4, §10 to §12 the node's log and the
distributed specification, §13 to §17 resharding and its transfers), [`host.md`](host.md) (the driver, the
contracts C1 to C4, §8 the I/O boundary), [`spec.md`](spec.md) (the model and the decisions S1 to S4, R1 to
R4), [`port-audit.md`](port-audit.md) (the port boundary and the T ledger), [`findings.md`](findings.md),
[`perf.md`](perf.md) (the fork).

Everything here is read from the code at `2e7ee9f9` (2026-12-14): the trusted items by the detection of
`scripts/locality/trust_loc.py` over `src/ports/qdrant/`, each item read and placed; the premises from the
`requires` of `theorem_exec_qdrant`, of the entry points and of the retry functions, and from the scope
predicates the theorems read; the sizes from `scripts/locality/paper_table.py` on that tree. Earlier counts in
other documents were not used. §5 says how to reproduce each, and what was not done.

## Sizes

| | Lines |
|---|---:|
| Specification | 794 |
| Verified implementation | 3,112 |
| Proof | 11,343 |
| Trusted code (§2, "Size in lines") | 755 |
| To audit for I/O (message readings and wrapper clauses) | 156 |

Non-blank, non-comment lines of this tree, counted by `python3 scripts/locality/paper_table.py`.
*Specification*: the non-proof lines of the cluster-metadata model (`types.rs`, `model.rs`, `actions.rs`) and
of the apply layer's distributed specification (`dist.rs`); the model's safety proof (744 lines, `safety.rs`
and `p2.rs`: P2) is in no row. *Verified implementation*: the executable lines inside `verus!`, outside the
unverified functions. *Proof*: the protocol-side log instance (461: `dist_log.rs` and `dist_compose.rs`, which
also holds the apply layer's safety theorem) and the implementation side (10,882): every verification line in
the ported code (contracts, proof blocks, assertions, ghost variables, the records added to the ghost log,
spec and proof functions) and the port's proof modules (`couple.rs`, `replay.rs`, `agree.rs`,
`host/events.rs`, `host/p3.rs`, `host/retry.rs`). A line that mixes executable code with an inline ghost
argument counts as implementation. The script's own "trusted" and "ported, unverified" columns (1,696 and 197)
are counted by file and are not the "Trusted code" row, which is counted by item (§2).

*To audit for I/O*: what a reader checks by hand to know that the records are the real messages. It is the
message readings of §2 (T3, 147 lines; `python3 scripts/locality/message_views.py funcs.json qdrant`,
over the VIR dump of the tree) and, for each of the 2 registered I/O wrappers, its signature and the clauses
of its contract that say what a send or receive record gains (9 lines; `python3 scripts/locality/trust_loc.py
qdrant --io`, over the wrappers `scripts/io_boundary_lint.py` lists: `notify_operation` and
`apply_normal_entry`). The forms those clauses use (`sent_gains`, `recvd_gains` and the others of
`ghost_log_io.rs`) are the common library's and are read once. Not in this figure: the top theorem, whose
conclusion is the specification and whose premises are the external contracts of §3; the instance's
interface, one-line definitions that name the specification; and whether an entrance or exit exists that no
wrapper covers, which a count does not answer (one is known: the configuration change's own answer, §4).

## 1. The claim and the three things under it

The component is Qdrant's `ConsensusStateMachine` (the CSM: `plan` turns a committed cluster-metadata
operation into ordered storage actions, `apply_action` advances the cached `ClusterState`) and the part of
the consensus manager that drives it (`apply_entries`, `apply_normal_entry`, `apply_with_state_machine`). The
roadmap names four properties: P1 (a replay after a crash converges), P2 (the metadata invariants), P3
(agreement), P4 (a client is answered after the operation was applied, with the plan's result).

Five statements, not joined in one theorem:

| Statement | Runs it covers | Conclusion |
|---|---|---|
| the model: `theorem_p2`, `theorem_p2_step`, `theorem_p2_init` (`src/protocol/Qdrant/p2.rs`, `safety.rs`) | every operation of the abstract model, accepted or rejected, from a state that satisfies the invariant | **P2**: every shard has a source of truth (but the shard a running scale-up fills); transfers and moves name existing shards, one transfer per name; shard keys and the resharding in progress are consistent |
| one operation at the driver: the postconditions of `apply_with_state_machine` and `apply_normal_entry` (`src/ports/qdrant/host/state_machine.rs`, `host/entry.rs`; the predicates in `host/mod.rs`) | one committed entry, from a state where the driver's invariant `host_inv` holds, the operation in the scope of the clause | `applied_one`: a success takes the model's step on storage; `stuttered_one`: an operation the model does not see leaves the view; `responded_one` (**P4** for one entry): a success means storage took the operation, an error that is not a service error means the plan rejected it and storage is unchanged, a service error claims nothing; `p3_one`: the compared part after a completed application is a function of the compared part, the shared context and the operation |
| the retry: `apply_until_done`, `apply_until_done_w` (`host/retry.rs`), over `retried_one` and `retried_w`; the authors' property test as verified functions, `replay_*` (`replay.rs`, `replay_rs.rs`) | one operation attempted any number of times, each failed attempt stopping after some prefix of its plan | **P1**: attempts that crash, then one that succeeds or is rejected, leave storage's view where one successful attempt from the first state leaves it; if every attempt crashed, storage is at a crash point of the first plan |
| the node's log: `theorem_events_refine` (`host/events.rs`), with `node_inv` and `events_inv` kept by the entry points | one peer's event log (the consensus thread's writes, the partial snapshot recoveries observed, the closes), while it reads as the model (`ev_ok`) | the certified states of the log, read as a ticket history of the common library, form a behavior of the model-level protocol and end at the log's replay; while every segment has a reading, storage's view is the model's run of the history |
| the run: `theorem_exec_qdrant` (`host/dist_bridge.rs`), with `theorem_apply_safety` (`src/protocol/Qdrant/dist_compose.rs`) | a committed log that keeps its contract (node 0) and `n` peers whose boundaries satisfy the driver's coupling, each node's calls not overlapping, every entry a peer took served by the committed log before | the peers' agreement logs and the committed log's have a schedule that is a behavior of the apply layer's specification (`dist.rs`) and ends in a state that satisfies its invariant; a peer whose reading is alive holds the machine's run over the first operations of the committed sequence, as many as it applied; two such peers that applied the same number hold the same compared part (**P3**) |

The compared part (`hview`, `couple.rs`) is the model's view of the cluster state (collections with their
shards, replica states, transfers, moves, shard-key lists, the resharding in progress, the sharding method;
the peers), the aliases, and the peers' addresses and metadata. P3 is about that part of storage, not about
the whole `ClusterState`: configurations, payload schemas, cluster metadata and the quota are not compared.

What the statements do not say together:

- **The run theorem takes the peers' boundaries as a premise.** `p_run_ok` asks that `agree_inv`, `io_inv`
  and `rx_inv` hold at every boundary and that each call only extends the log. `apply_entries` and
  `apply_normal_entry` are proved to keep them (`old(self).agree_inv() ==> final(self).agree_inv()`, and so
  on; `io_inv` inside `node_inv`). No statement in the tree starts from a manager driven by calls of
  `apply_entries` and ends at the theorem's conclusion; smoltcp and libp2p-kad have such a statement
  (`tcp_call`, `kad_call`), Qdrant does not. The step is made by hand.
- **The run theorem has no premise about operations.** The premises under which a plan refines the model
  (§4) enter through the scope of the machine (`QM::scope` is `agree::p3_scope`): a peer's reading is alive
  until the first application that did not complete or was outside the scope, and the theorem's two P3
  conclusions are stated for alive peers only.
- **P1 and the run are apart.** The run has no restart: after a service error the reading is not alive
  again. The retry statements are per node, about one operation; nothing composes them with the apply
  layer's specification. Nothing in the tree calls `apply_until_done` or `apply_until_done_w`; they exist to
  be verified.
- **P2 is not stated of a peer's storage along a run.** It is proved of the model, and at the code for one
  accepted plan (`theorem_plan_keeps_p2`, `couple.rs`, in the scope without moves). `node_inv` ties
  storage's view to the model's run of the history. The induction that puts the two together is not written.
- **P4 has two parts.** Per entry it is `responded_one`. Across nodes, the specification's invariant
  (`dinv_s`, ensured by the run theorem) says an answer in the network for an index comes from a peer that
  applied the committed operation there; this covers the answers the agreement log records, which are all
  of a peer's answers only while its reading is alive.

The claim is refinement of two specifications of our own: Qdrant has no upstream specification
(`third_party/qdrant.lock`: `spec=none upstream`). What "safety" means is the statement of P2 (`inv`,
`safety.rs`) and of the apply layer's invariant (`dinv_s`, `dist.rs`); those are to be read as the claim.
Safety only: nothing says a committed operation is ever applied or answered.

The claim is about the port: the code in `src/ports/qdrant/`. That the port behaves as upstream Qdrant is
not part of the claim; the evidence is separate (`port-audit.md`; Qdrant's 122 CSM tests and 224 storage
library tests on the fork, `perf.md` §1). The fork mounts the CSM (`csm/`); `perf.md` lists no file of the
driver (`host/`) among the mounted ones, and the driver's trusted bodies are `unimplemented!` stand-ins, so
the verified driver is not code a Qdrant build runs.

| | What it is | Who answers for it | If it is wrong |
|---|---|---|---|
| **Trusted computing base** (§2) | statements nobody checks mechanically: the tools, the library, how an entry and an answer are read as the specification's messages, the contracts written for unverified code | us | a theorem may be false of the running code, and nothing reports it |
| **External contracts** (§3) | premises about components outside the verified code: consensus, the host's thread, storage, the WAL, the proposer, the deployment | whoever owns the component | the theorems do not apply to that deployment; the verified code is not at fault |
| **Scope** (§4) | executions the theorems do not speak about | nobody: it is a limit, not an assumption | nothing is claimed there |

## 2. Trusted computing base

| # | Item | Size | How it is checked |
|---|---|---|---|
| T1 | The tools: Verus, Z3, rustc, and the axioms of Verus's standard library | not ours | not by us |
| T2 | The common library's visible definitions (contracts, log rules, tickets, the composition and run statements) | 102 / 483 (the count of the raft-rs index) | read once, shared by the cases |
| T3 | The message readings: a committed entry as the apply layer's `Entry`, an answer as its `Reply` | 33 / 147 | read per case; this is the bridge from real I/O to the model |
| T4 | Platform contracts: table well-formedness, std operations Verus has no contract for, and the external APIs particular to this case | 7 shared axioms; 44 items | each states library or host behaviour; by group below |
| T5 | Functions of the port whose body is not verified | 94 items (91 functions) | read; by group below |
| T6 | Facts assumed inside verified code | 0 | no `assume` in `src/ports/qdrant/` or `src/protocol/Qdrant/`; the five admitted axioms are in T4 |

`trust_loc.py` finds 168 items in the port: 110 `external_body` functions, 9 `assume_specification`, 14
uninterpreted spec functions, 5 admitted axioms, 30 opaque type shells. T4 and T5 are 138 of them; the 30
type shells (`Ex*` in `support_specs.rs`) state nothing. `src/protocol/Qdrant/` has no trusted item. Every
item is placed by name in `scripts/locality/trust_manifest_qdrant.py`, which fails when the scan and the
placement differ. In the VIR dump the port has 321 executable functions, 110 of them with an `external_body`.

**T3.** The run theorem compares two records with the specification's messages (`p_run`,
`host/dist_bridge.rs`).

- *Out.* The send record `responses` holds what `notify_operation` handed the notifier: the operation and
  its result. The `j`-th answer reads as `Reply { from: me, idx: j, o, r }` (`replies_sent`, `reply_msg`),
  for the answers the agreement log records. Nothing is translated but the index.
- *In.* The receive record `recvd` holds, for each entry handed to `apply_normal_entry`, the entry and its
  reading (`QIo`). The reading is not a function of the entry: it is fixed when the application returns
  (`rx_reading`), `Some(Entry { to: me, idx: j, o })` when the peer's agreement log took the operation as
  its `j`-th, `None` otherwise. `rx_msgs` drops the `None`s. The index `j` is the peer's count of
  applications in scope, not the entry's raft index; the operation `o` is the entry's decoded data
  (`operation_of_entry`, trusted: `spec_entry_op` is uninterpreted). What ties the entries to the WAL the
  driver read is `apply_entries`' clause (`io_entries(..) == wal_handed(..)`, and `entry_ops`).
- *The bridge* (`ApplyWire`): `reads` and `recorded` compare a record's message with the log's `Recv` and
  `Send` entries (`recv_of`, `sent_of`, `dist_log.rs`); `wire_dst` sends an entry to the peer it names and
  an answer to no node.

The count of T3 (33 definitions, 147 lines) is the closure of these roots inside `host/dist_bridge.rs`,
`host/agreement.rs`, `host/entry.rs`, `host/mod.rs` and `src/protocol/Qdrant/dist_log.rs`. It includes the
agreement reading of the node's log, because an entry's and an answer's index are taken from it: `ard`,
`aread`, `adones`, `adone`, `completed`, `aconsts` (`host/agreement.rs`) and `aread`, `apply_seg`
(`dist_log.rs`). The closure stops at the uninterpreted `spec_entry_op` and `spec_wal_entry` (T4) and does
not enter `agree.rs`, `couple.rs` or `host/events.rs`: the machine's scope and step (`p3_scope`, `p3_next`)
and the premises under them are not in the count; they are the specification's parameter and §4.

Not in the TCB: how the code's state reads as the model's (`view`, `coll_view`, `hview`, and `act_view`,
`op_view`), and the reading of the node's log as a ticket history (`hist`, `tick`). The claims are stated
over storage's compared part and over the replay of the log; a wrong view makes a proof fail. What `hview`
leaves out is a matter of what the claim says (§1), not of trust.

**T4 by group.**

| Group (name in the placement script) | Items | What it says |
|---|---|---|
| table well-formedness (`src/ports/hash_wf.rs`, `group_tables_wf`; shared, `docs/dev/verus-2026-12.md`) | 7 axioms, not among the port's items | every `HashMap`, `HashSet`, `BTreeMap`, `BTreeSet` the port holds is well formed; a key type that obeys the key model has `==` by value; a cloned table's elements equal the originals. Enabled in five modules: `deps.rs`, `csm/mod.rs`, `csm/state/mod.rs`, `csm/state/apply.rs`, `csm/state/plan.rs` |
| std and vstd gaps (`T4 std`) | 9 (19 statement lines, 1 body line) | `Box::as_ref`; `Result::clone` on the one type the driver clones (`clone_result`); a `&str` finds the `String` with its characters (`str_key`, two admitted axioms; the lookup lemmas are proved from them); the key model of `String`, `ShardTransfer`, `ShardKey`, `JsonPath` (their derived `Hash` and `Eq` agree with equality; one admitted axiom); `debug_assert!` and `log::error!` as calls with no effect (3) |
| the host: storage, the WAL, the state file, the decoder, the notifier (`host/`; `T4 host`) | 13 (51, 9) | C1: `apply_action` changes storage's compared part as `hstep` says, a failed action took effect whole or not at all, every failure is a service error; `read_cluster_state` returns storage (`applied`, with `applied_rest` uninterpreted). C3: `ConsensusOpWal::entry` returns the entry at a raft index (`spec_wal_entry`); `save`, `save_if_dirty` change nothing the manager holds. `operation_of_entry`: decoding is a function of the bytes (`spec_entry_op`), and a failure is a service error. `apply_conf_change_entry` keeps the node's log, the WAL, the apply queue, the context and the receive record. `host_notify` and `validation::compare` have no contract. `env_ops` (C4) names the recoveries observed at a lock boundary |
| configuration code of Qdrant's other crates (`T4 config`) | 7 (18, 6) | stand-ins for `CollectionConfigDiff::apply`, `add_vector_to_config`, `remove_vector_from_config`, `Value::is_null`, `NodeContext::collection_config`: the three configuration updates keep the sharding method; a new collection's configuration is a function of the context without `peer_id`, the operation and the shard count (`spec_collection_config`), and its sharding method is the operation's (R4, QS6) |
| opaque library types (`T4 opaque types`) | 9 (10, 0) | `Clone` of `Uri`, `JsonValue`, `JsonPath`, `PayloadFieldSchema`, `ShardKey`, `QuotaConfig` returns an equal value; `Version::new` is a function of its three numbers; `OptimizersConfig::update` can be called |
| opaque identifiers as the model's integers (`T4 ids`) | 6 (8, 0) | `ShardKey` and `Uuid` each have an injection into the integers (two admitted axioms, R5) |

The host group is where a trusted statement and an external contract are the same text: the `ensures` of a
function whose body stays with Qdrant. §3 lists who owes each (D5 to D7).

**T5 by group.**

| Group (name in the placement script) | Size | What it is |
|---|---|---|
| plans and configuration code not verified (`T5 plans and configuration`) | 10 items: 9 functions, 273 lines | `plan_create_shard_key`, `plan_drop_shard_key`, `plan_add_peer`, `plan_remove_peer`, `plan_remove_peer_from_collection` (175 lines): operations outside every theorem's scope, no contract. `plan_change_aliases` with `apply_alias_actions`, `apply_collection_config_diffs`, `NodeContext::shard_distribution` (98 lines): inside the scope, each behind a clause the proofs use (an alias plan is none or one `UpdateAliases` and a function of what it reads, QT19; an update naming no configuration field yields no diff; a proposer's distribution is returned as it is) |
| iterator chains and loops over std collections, verbatim (`T5 iterator chains`) | 20 functions, 125 lines | the QT8 wrappers: the transfers of a replica and of a removed replica (the two filters), `related_transfers`, `transfer_set_find`, `conflicting_transfer`, `shard_key_of`, `active_replica_peers`, `initializing_shards`, `retain_other_transfers`, `update_aliases`, `aliases_of`, `sort_transfer_keys` (a permutation; the order is not stated), `plan_restore_resharding_replicas` (behind the listing contract `restore_listing`), `shard_ids_for_key` (its count), and six without a contract. The body is Qdrant's expression; the `ensures` says what std's `filter`, `find`, `collect`, `retain`, `sort_by_key` compute |
| error constructors and message builders (`T5 error constructors`) | 39 functions, 123 lines | `StorageError`'s five constructors and 34 functions that build a message with `format!` (QT17); the contract is the variant. The driver tells a plan's rejection from a failure by it |
| derived `Clone`, written out or wrapped (`T5 derived Clone`) | 9 functions, 77 lines | `Action`, `ClusterState`, `State`, `ShardTransfer`, `StorageError` (QT18) and four wrappers: an equal value |
| small helpers (`T5 small helpers`) | 8 functions, 41 lines | `ReshardState::new`, `matches`, `key`; `ReshardingStage`'s derived order (`stage_ge`); `!=` on shard keys and on `NonZeroU32`; the two shard-number computations that panic on a shard id the API does not produce (QT21, finding L11) |
| versions (`T5 versions`) | 5 items: 3 functions, 7 lines | `all_peers_at_version` (a function of the two peer maps, uninterpreted), the two version constants as Qdrant writes them (QT13) |
| the driver's small functions (`T5 driver`) | 3 functions, 7 lines | `should_check_state_machine` (without the 1% sample, QT-H6), the debug-build panic, one error builder |

The lines are body lines. The 94 items are the 91 functions and three uninterpreted names the contracts of
two groups use (`spec_plan_change_aliases` in the first, `spec_all_peers_at_version` and
`spec_abort_fix_version` in the versions).

Two of these carry weight. The filters of a replica's transfers decide which transfers a deactivation or a
removal aborts; K1, E1, E1b and the moves' cases are proved against their `ensures`, not against their
bodies. And two functions and two constants of this kind were written from memory and were wrong until a
comparison and Qdrant's own tests on the fork found them (`is_partial_or_recovery`, the two version
constants; `port-audit.md`, batch 3 and QD7): an unverified body is checked only by such means.

Also not verified and not in the count: the code outside the `verus!` blocks (197 lines by
`paper_table.py`: the `opaque!` shims and the methods of the copied types in `deps.rs`, the stand-ins
`defaults_shard_number` and `node_collection_config`). Two functions verify above Verus's default resource
limit by their own annotation: `apply_entries_impl` (`rlimit(60)`) and `plan_set_shard_replica_state`
(`rlimit(80)`).

**Size in lines: 755.** The bodies of the port's own unverified functions, the code that runs and that Verus
does not check, are 653 lines in 91 functions: the groups of T5 (273, 125, 123, 77, 41, 7, 7). The external
APIs particular to this case are 102 lines in 35 items (87 statement lines, 15 lines of stand-in and
forwarding bodies): the host 60, the configuration code of the other crates 24, the opaque library types 10,
the opaque identifiers 8. Not counted: the specifications of std operations that every case needs, here 20
lines in 9 items (the std and vstd gaps of T4), which state library behaviour and nothing about this system;
the seven shared table axioms; and the statements of the port's own unverified functions (signatures,
`requires`, `ensures`; 279 lines). With everything counted, the 168 items come to 385 statement lines and
669 body lines. The split is by item, not by file: `support_specs.rs` holds std specifications, external
APIs and Qdrant's own expressions side by side. Blank lines, comment lines and lines holding only a brace
are not counted; code outside the `verus!` blocks is not in the count.

## 3. External contracts

An external contract is something the verified code cannot check and somebody else must keep. There are
nine.

| # | Duty | Owed by | Formal statement |
|---|---|---|---|
| D1 | One committed sequence: the committed log commits operations in one order and serves the operation at an index as committed; its calls do not overlap and its records match its log | consensus: raft-rs, Qdrant's Ready loop and `Storage`, the WAL (the roadmap's layers L1 to L3) | `committed_ok`: node 0's log certified as the specification's committed log (`node_cert_from`), `node_ok`, `timing_ok` |
| D2 | Every entry a peer's operation applier took, read as the peer's `j`-th operation, was served by the committed log to that peer for index `j`, by a call that had returned before | consensus, and the host's apply queue (which entries reach the applier, in which order) | `net_ok` (P2, P3 of the run model) over `rx_msgs(recvd)` and node 0's sends |
| D3 | The host builds the manager with an empty log and records and a coupled cache over storage in the scope, and changes it only through the entry points, one call at a time | Qdrant's consensus thread | `p_run_ok`: the first log empty, `p_bound` at every boundary (`agree_inv`, `io_inv`, `rx_inv`), `p_call`, `timing_ok` (P1) |
| D4 | One cluster: every peer starts from the same compared part, has its own index, and has the same node configuration but for `peer_id` | the deployment, the operator (finding L5) | `events.h0 == cfg.s0`, `events.me == i`, `ctx_shared(node_context) == cfg.c` in `p_bound`; `node_context` returns a fixed value (`CollectionContainer`) |
| D5 | Storage: an action that succeeds changes the stored cluster state as `ClusterState::apply_action` changes the cache; one that fails took effect whole or not at all and is reported as a service error; a read returns the stored state; nothing else writes the compared part | Qdrant's table of contents, collection and persistent-state code; the API threads | C1: the `ensures` of `apply_action` (`host/action_applier.rs`) and of `read_cluster_state`; `collection_state` in `CollectionContainer`; C4 (`env_ops`): a partial snapshot recovery changes nothing the compared part keeps |
| D6 | The WAL returns the entry stored at a raft index; writing the state file changes nothing the driver reads | Qdrant's WAL and state-file code | C3: `ConsensusOpWal::entry` (`spec_wal_entry`), `Persistent::save`, `save_if_dirty` |
| D7 | An entry's bytes decode to one operation, or fail with a service error | serde_cbor and the operations' serialization | `operation_of_entry` (`spec_entry_op`) |
| D8 | Raft indices in the apply queue stay below `u64::MAX` | consensus | the `requires` of `apply_entries` and of `Persistent::entry_applied` |
| D9 | An operation is well formed as the proposer builds it: a transfer names two different peers; a new collection lists at least one peer per shard; a new scale-up names a shard that does not exist, a new scale-down a shard on the ring it shrinks | the proposer (Qdrant's API layer and drivers) | `op_wf`, `start_wf` (R3) in `premises_w`, read through `p3_scope` |

The list was made from the premise of `theorem_exec_qdrant` (`q_exec_pre`: four clauses), the `requires` of
the public functions of `ConsensusManager`, `Persistent` and `ConsensusStateMachine`, the `requires` of the
two retry functions, the methods of the `CollectionContainer` trait, and the trusted items that state
something about code outside the port. The six public functions of `ConsensusStateMachine`
(`csm/mod.rs`) carry no `requires`. Not contracts:

- **`host_inv`, `node_inv`, `events_inv`, `agree_inv`, `io_inv`, `rx_inv`** are the node's own invariants:
  every entry point keeps them (the implication form), as long as D3 holds and no configuration change is in
  range (§4).
- **The send rule on `notify_operation`** (the log's last record is this application's close, with this
  operation and result) is discharged by `apply_normal_entry`, its only caller; the function is
  `pub(crate)`.
- **The premises that exclude known defects** (`k1_free`, `l8_free`, `finish_wf`, `abort_wf`, the moves'
  clauses of `rs_free`, `touch_free`; for the retry `l9_free`, `e1_free`, `e1b_free`, `e1c_free` and the
  premises of `w_pre`) are owed by nobody: Qdrant accepts the operations they exclude. They are scope (§4).
- **`cancellation_fixed`** (every peer reports version 1.16.3-dev or later) is a condition on the cluster's
  state, read from the peers' metadata; it is scope (§4).

**D1 and D2 stand where a theorem about consensus would.** The roadmap's plan was to obtain agreement on the
committed entries from the raft-rs port's theorem and a verified raft host. That side was not built: the
Ready loop, `Storage`, the snapshot path and the WAL are not ported, and no statement in the tree connects
node 0's contract to the raft-rs case. D1 is what a correct Raft and Ready loop provide (state-machine
safety, entries persisted before they are queued); Qdrant's host is outside two rows of the raft-rs gate (it
sends before it persists, B45; `batch_append` is on, B30), which is recorded in `host.md` §3 and is not part
of this case's theorem.

**D2 is stated on readings.** The receive record keeps the entry and the message the peer read it as; the
index of that message is the peer's count of applications in scope. D2 therefore says: the operations a peer
applies, in the order it applies them, are the committed sequence from its start. Empty entries (Raft's
no-ops) and configuration changes do not cross this boundary.

**D3: no constructor.** The port has no constructor of `ConsensusManager`; the host builds it. That the
records start matching the log, and that the cache starts coupled with storage (`host_inv`), is the host's.
The manager's fields are `pub(crate)`, so a host in another crate reaches it only through the entry points;
code inside the crate is not constrained.

**D5 is the largest assumption of the case.** Upstream's comment says a failed action "may have persisted
only part of its work"; C1 says that on what `read_cluster_state` returns, the part is the whole action or
none of it. Qdrant's own validation module compares the cache with storage after every entry in debug builds
and on 1% of entries in release builds; the port keeps the call and trusts nothing of its result
(`validation::compare`, QT-H6). "Nothing else writes the compared part" has no clause of its own: storage is
a function of the manager's fields (QT-H1: the locks as the consensus thread's exclusive access), and C4
says what the one known outside writer leaves alone.

**Which statement needs which.** P2 of the model needs none. The per-operation statements and the retry need
D5, D6 (for `apply_entries`), D7, D9 and the invariants of D3. The run theorem needs D1 to D4, and D5 to D9
through the entry points that keep its boundaries.

## 4. Scope

Not assumptions: places the theorems do not reach.

- **A fixed peer set.** No configuration-change entry in an applied range (`no_conf_changes`):
  `apply_entries` keeps the invariants and states its I/O clauses only then. `apply_conf_change_entry` is
  trusted and keeps the log; upstream's configuration change answers an `AddPeer`'s submitter itself, a path
  past the send wrapper. `AddPeer` and `RemovePeer` as normal entries stop consensus with a service error.
- **No restart, no snapshot installation, no start.** They are not in the port. After a service error a
  peer's reading is not alive again, and the run theorem says nothing more of that peer.
- **Operations outside the scope of P3** (`p3_scope`): shard keys (`CreateShardKey`, `DropShardKey`), a
  transfer's restart and recovery step, a creation without a proposer's distribution, an `UpdateCollection`
  with configuration changes together with removals or with several removals, a deactivation of a replica
  that takes part in a move not of the resharding it aborts (`dead_plain`; finding L12). The first such
  operation a peer applies ends its reading.
- **Runs that trigger a known defect.** An operation is in scope only under the refinement's premises, each
  of which excludes a finding: no shard loses its source of truth by an abort, a deactivation or a removal
  (K1); a started transfer's name is not registered (L8); a finished scale-up's shard has a source of truth
  and a dropped shard is named by no transfer (K2, K3); a scale-up starts onto a new shard (L10); a move's
  start and finish leave every shard its source of truth (K4, K5). Qdrant accepts these operations; the
  theorems do not cover a peer from the point it applies one.
- **P1's own premises.** For the first slice: no move registered and, for a deactivation, no resharding in
  progress (`calm`, `quiet_for`), and `l9_free`, `e1_free`, `e1b_free`, `e1c_free` (findings L9, E1, E1b,
  E1c). With moves registered (`w_pre`): no ordinary transfer in the collection, a replica in at most one
  move, not a replica of the shard a scale-up fills where a move is aborted (L13, L14), the key of the
  resharding fits the sharding method, a shard under one key.
- **Mixed-version clusters.** A removal, and a deactivation of a replica in a move, are covered only where
  every peer reports the cancellation fix (`cancellation_fixed`).
- **What the compared part leaves out**: collection configurations beyond the sharding method, payload index
  schemas, cluster metadata, the quota. A partial snapshot recovery, the one writer outside consensus,
  changes only such state and shard data.
- **Effects outside `ClusterState`**: the transfer drivers, proxies, local shards and shard data. The actions
  that start or stop them are local to the model.
- **The data plane** (point writes, search, the transfers' copying), the Raft layer and its host, proposals
  and the API.
- No liveness.

## 5. Where the numbers come from

All from the tree at `2e7ee9f9`.

- The sizes: `python3 scripts/locality/paper_table.py`, the `qdrant` row.
- The trusted items: `python3 scripts/locality/trust_loc.py qdrant` (168 items, 385 statement and 669 body
  lines) and `--items` (one line per item).
- T4, T5 and the split of the 168 items: `scripts/locality/trust_manifest_qdrant.py`, each item read in the
  source and placed by name. It fails when the scan holds an item that is not placed, a placed item is gone,
  or a count differs.
- The line counts of §2 ("Size in lines") and the "Trusted code" row: `python3 scripts/locality/trust_loc.py
  qdrant --own -v` for the port's own unverified bodies (653 lines in 91 functions), the case-specific
  external APIs (102 lines: 87 statement, 15 body, in 35 items) and the common std specifications (20 lines
  in 9 items, not counted); `python3 scripts/locality/trust_loc.py qdrant --groups` for the statement and
  body lines of each group. The split is by item (`OWN_GROUPS`, `COMMON` in `trust_loc.py`), not by file,
  because `support_specs.rs` mixes the three kinds.
- The I/O wrappers: `python3 scripts/locality/trust_loc.py qdrant --io` (2 wrappers, 9 lines).
- T3 (33 definitions, 147 lines): `python3 scripts/locality/message_views.py funcs.json qdrant`, over the VIR
  dump of the tree (`-v` lists the definitions). The roots are `p_run`, `replies_sent`, `reply_msg`,
  `rx_msgs`, `rx_reading`, `op_entries`, `rx_reads`, `rx_step`, `io_entries`, `wal_handed`, `entry_ops`,
  `resp_id`, `answers_since`, `wire_dst`, `sent_rec`, `recv_rec` and the bridge's `reads`, `recorded`, `dst`;
  the closure stays inside `host/dist_bridge.rs`, `host/agreement.rs`, `host/entry.rs`, `host/mod.rs` and
  `src/protocol/Qdrant/dist_log.rs` and passes through `spec_entry_op` and `spec_wal_entry`. "To audit for
  I/O" is 147 + 9 = 156.
- 321 / 110: the executable functions of the port in the VIR dump, and those with an `external_body`.
- T2 is the raft-rs index's count of the library.
- The table axioms: `docs/dev/verus-2026-12.md` and `grep -rn group_tables_wf src/ports/qdrant`.
- The tests on the fork and the mounted files: `perf.md` §1.

From reading, not from a tool: the five statements and what they do not say together, the nine duties and
their sources, the descriptions of T4 and T5, the scope.

There is no trusted manifest file (`surface/trusted.txt`) and no generated audit index for Qdrant on this
tree; the placement script reads the source.

Not done:

- No Verus run was made for this document; the verification status is the gate's, recorded in `roadmap.md`
  and `host.md`.
- The VIR figures (T3's 33 / 147, the 321 / 110 functions) were computed apart from the writing of this
  document and are taken as reported; the dump was not regenerated here.
- The bodies of the unverified functions were not compared with their contracts one by one. The scripted
  comparison of copied methods against the pin (`port-audit.md`) was not rerun.
- The `requires` of the functions inside the CSM (`plan.rs`, `apply.rs`) were not listed: they are
  discharged by their verified callers, and the six public functions of the machine have none.
- The negative controls (`scripts/qdrant/negative_controls.py`, `negative_controls_step.py`) were not rerun.
- Whether the committed log's contract (D1, D2) can be met by Qdrant's host as it is was not examined; the
  two gate rows it breaks (B45, B30) are recorded in `host.md` §3 as read, with no witness in this case.
- The witnesses of `findings.md` are at the CSM level; none was run on a cluster.
