# raft-rs: verification summary

What is verified, how large it is, and what it rests on: the sizes, the trusted computing base and the
external contracts of the raft-rs case, in one place. The other documents hold the detail and stay the
authority for it: [`audit-surface.md`](audit-surface.md) (generated: every definition, with its lines),
[`coupling.md`](coupling.md) §5 and §7 (the gate rows and the usage conventions in prose),
[`gate.md`](gate.md) (the scope, one row per clause), [`composition.md`](composition.md) §3 (the assumptions
of the composition).

Counts are items / lines of definition, from the index generated from the tree at `c6641b57` (2026-12-05). The
sizes of the trusted computing base come from `scripts/locality/audit_surface.py`; the list of external contracts
comes from reading. §5 says which is which and how to reproduce the numbers.

## Sizes

| | Lines |
|---|---:|
| Specification | 1,318 |
| Verified implementation | 6,563 |
| Proof | 21,793 |
| Trusted code (§2, "Size in lines") | 270 |
| To audit for I/O (message readings and wrapper clauses) | 242 |

Non-blank, non-comment lines of this tree, counted by `python3 scripts/locality/paper_table.py` on the tree
of 2026-12-14. *Specification*: the non-proof lines of the specification's files; its safety proof (15,414
lines) is in no row. *Verified implementation*: the executable lines inside `verus!`, outside the unverified
functions. *Proof*: the protocol-side log instance (2,327) and the implementation side (19,466): every
verification line in the ported code (contracts, proof blocks, assertions, ghost variables, the records added
to the ghost log, spec and proof functions) and the port's proof modules. A line that mixes executable code
with an inline ghost argument counts as implementation.

*To audit for I/O*: what a reader checks by hand to know that the records are the real messages. It is the
message readings of §2 (T3, 217 lines; `python3 scripts/locality/message_views.py funcs.json raft-rs`, over
the VIR dump of the tree) and, for each of the 6 registered I/O wrappers, its signature and the clauses of its
contract that say what a send or receive record gains (25 lines; `python3 scripts/locality/trust_loc.py
raft-rs --io`, over the wrappers `scripts/io_boundary_lint.py` lists). The forms those clauses use
(`sent_gains`, `recvd_gains` and the others of `ghost_log_io.rs`) are the common library's and are read once.
Not in this figure: the top theorem, whose conclusion is the specification and whose premises are the external
contracts of §3; the instance's interface, one-line definitions that name the specification; and whether an
entrance or exit exists that no wrapper covers, which a count does not answer.

## 1. The claim and the three things under it

Three theorems, all under `src/ports/raftrs/`:

| Theorem | Runs it covers | Conclusion |
|---|---|---|
| `theorem_exec_raftrs` (`exec_bridge.rs`) | fresh nodes of one cluster, each call one of the entry points | the closed segments of the nodes' ghost logs have a schedule along which the Raft safety invariant holds after every step |
| `theorem_exec_raftrs_compact` (`compact.rs`) | the same, the hosts compacting their stores between calls | as `theorem_exec_raftrs` |
| `theorem_crash_run` (`crash_induct.rs`) | histories of nodes that crash and restart | the same schedule exists, and the safety invariant of the spec with restarts (`RaftOR`) holds at a lift of every state |

The claim is refinement: every run of the nodes has a legal run of the spec, the one the ghost logs replay,
with the same messages sent and received, and the Raft safety invariant holds at every state of that spec run.
The invariant is a statement about the spec run that corresponds to the real one, not about the real nodes'
fields. Read that way, it needs no trust in how the real state maps to the spec's (§2, T3). Safety only: nothing
here says a step that started will finish, or that a leader is elected.

What "safety" means is the definition of `RaftSafetyInvariant` (`src/protocol/Raft/refinement_proof/invariants.rs`),
among whose conjuncts are election safety (at most one leader per term) and the agreement of committed entries.
That definition is the statement of the claim and is to be read as such. The rest of the specification, its
initial states and actions, is not trusted: its safety is proved, and the code is proved to follow it, so an
action written wrongly fails one proof or the other.

The claim is about the port: the code in `src/ports/raftrs/`, which is what is verified and what the experiments
run. That the port behaves as upstream raft-rs is not part of the claim and nothing here trusts it. The evidence
for it is separate: the ledger of every change made to get raft-rs through Verus (`port-audit.md`), upstream's
tests on the port, and the conformance and performance runs.

Three different things stand under that claim, and they are not the same kind of risk:

| | What it is | Who answers for it | If it is wrong |
|---|---|---|---|
| **Trusted computing base** (§2) | statements nobody checks mechanically: the tools, the library, the message view, the contracts written for unverified code | us | the theorem may be false of the running code, and nothing reports it |
| **External contracts** (§3) | premises about components outside the verified code: the host, its storage, the network | whoever owns the component | the theorem does not apply to that deployment; the verified code is not at fault |
| **Scope** (§4) | executions the theorem does not speak about | nobody: it is a limit, not an assumption | nothing is claimed there |

## 2. Trusted computing base

| # | Item | Size | How it is checked |
|---|---|---|---|
| T1 | The tools: Verus, Z3, rustc, and the axioms of Verus's standard library | not ours | not by us |
| T2 | The common library's visible definitions (contracts, log rules, the composition statement) | 102 / 483 | read once, shared by the cases |
| T3 | The message view: how a message the node sends or receives reads as the spec's | 27 / 217, of which `msg_view` (91 lines) is generated from a table | read per case; this is the bridge from real I/O to the model |
| T4 | Platform contracts: std operations and generated protobuf accessors Verus has no contract for, and the codec's readings | 61 / 146 | each is one or two lines stating library behaviour; listed, read once |
| T5 | Functions of raft-rs whose body is not verified | 8 / 25 | read; none is reachable inside the scope with an effect on protocol state (below) |

T4 and T5 are the 69 / 171 "trusted" items of the index: every function with an `external_body` and every axiom.

**T3.** The theorem compares the messages the node really sends and receives with the spec's. Only the
definitions that comparison goes through are trusted:

| Part | Definitions / lines | What is in it |
|---|---|---|
| `msg_view` | 1 / 91 | a wire message as the spec's message, one arm per message type. Generated from `surface/view_schema.json`; read as the table of `views.md` §2 (one row per message type), not as code |
| helpers of `msg_view` | 26 / 126 | an append carrying several entries read as single-entry messages (`msg_view_at`, `msg_view_count`: 32 lines); a payload read as a command or a configuration change (`payload_cc`, `last_change`, `change_view`, the shapes: about 70 lines); raft id to server index (`rank`), commit info, read contexts |

The index's `views` category holds 61 more definitions (and `state_view`) that are not in the TCB:

- **The state view**: `state_view` (18 lines) and the 33 / 113 definitions only it uses (`log_view`,
  `config_view`, `reads_view`, the ghost fields, the role). It reads the node's state as the spec's, and the
  proof uses it to tie the real state to the replay of the ghost log. The claim is about the spec run and the
  messages, which it reads through the message view; `state_view` does not occur in it. A wrong state view makes
  the proof fail, or leaves a proof whose conclusion still holds. Only a reading of the invariant as a statement
  about a real node's fields ("at most one real node has `state == Leader` in a term") would need the state
  view.
- **The Ready's other outputs**, 10 / 16 (`spec_entries`, `spec_hs`, `spec_snapshot`, `spec_read_states`,
  `entry_view`, ...): what a Ready hands the host to persist and to deliver. The contracts of D4 are written in
  them; the refinement claim does not compare them with anything.
- **The storage's content model**, 3 / 9 (`spec_conf_state`, `spec_hard_state`, `same_as`): part of the storage
  contract, D3.
- **Names used only inside the invariant and in lemmas**, 15 / 46 (`match_view`, `votes_view`, `unrank`,
  `rank_key`, `id_bytes`, ...).

The split is by which roots reach a definition in the VIR dump's references (`msg_view`, `msg_view_at`,
`msg_view_count`; the `Ready` and `LightReady` accessors and `delivered_at`; `state_view`; the `Storage` trait).

**T4 by kind.**

| Kind | Items / lines | Examples |
|---|---|---|
| generated protobuf accessors (`eraftpb.rs`) | 36 / 81 | `take_entries`, `mut_voters`, `get_snapshot`, `compute_size` |
| std operations without a Verus contract (`shims.rs`, and four reached elsewhere) | 19 / 55 | `vec_drain_front`, `take_vec`, the two sorts, `clone_id_set`, `random_range`, `abort` |
| error text built with `format!` | 2 / 2 | `cc_error`, `config_error` |
| codec readings (`surface/views.rs`) | 4 / 8 | `value_view`, `spec_cc_v1`, `spec_cc_v2` (uninterpreted), `axiom_spec_cc_v2_empty` |

The codec functions are uninterpreted: the proof holds for any one reading of a payload, used at both ends. The one
axiom says an empty payload decodes to the default message.

**T5, one by one.**

| Function | Lines | What it is | Why it does not carry the proof |
|---|---|---|---|
| `try_batching` | 9 | merges a new append into a queued one | called only under `batch_append`, which the gate excludes |
| `request_snapshot`, `send_request_snapshot` | 3, 3 | a follower asks its leader for a snapshot | outside the scope (§4); their contracts promise only `wf`, so no verified caller can continue from them |
| `mut_store`, `mut_prs` | 3, 2 | hand out mutable access to the store and the progress table | same: a caller that uses them leaves the proof |
| `campaign` | 3 | maps raft-rs's byte-string tag to `CampaignType` and calls the verified `campaign_kind` | a three-way dispatch on a constant |
| `campaign_transfer_context` | 1 | the constant `CAMPAIGN_TRANSFER` as bytes | a constant |
| `inflight_buffers_size` | 1 | sums buffer capacities for metrics | reads only, no contract |

The reasons in the last column are from reading the code and `coupling.md` §7.6, not from the verifier.

**Size in lines: 270.** The bodies of the port's own unverified functions, the code that runs and that Verus
does not check, are 110 lines in 15 functions: `raft.rs` 73 (nine functions, `request_snapshot` 34),
`confchange/changer.rs` 17, `config.rs` 10, four other files 10. The external APIs particular to this case are
160 lines in 36 items (81 statement lines, 79 lines of forwarding bodies): the generated protobuf accessors
(`eraftpb.rs`). Not counted: the specifications of std operations that every case needs (collections, time,
shared cells), here 100 lines in 23 items (`shims.rs`), which state library behaviour and nothing about this
system; and the statements of the port's own unverified functions (signatures, `requires`, `ensures`). With
everything counted, all 78 trusted items of the port come to 207 statement lines and 216 body lines. The split
is by file: `shims.rs` is the common part, `eraftpb.rs` the external APIs, the rest the port's own; the items
were not placed one by one for this count. Blank lines, comment lines and lines holding only a brace are not
counted; code outside the `verus!` blocks is not in the count.

## 3. External contracts

An external contract is something the verified node cannot check and somebody else must keep: the host, its
storage, the network. There are fourteen.

| # | Duty | Owed by | §7.4 item | Formal statement |
|---|---|---|---|---|
| D1 | Build the node with a gated constructor and change it only by calling entry points, one call at a time; never through `mut_store`, `mut_prs` or the public fields | host | 9 (end) | `rn_run_ok`: `rn_fresh`, `rn_call`, `timing_ok` (P1); `stamps_ok` |
| D2 | One cluster: every node gets the same set of node ids and the same initial configuration; proposals and configuration changes name only those ids | deployment, host | 4, 5 | `cfg0_ok`, `universe() == u`; `propose_in_universe` |
| D3 | The storage returns what it was given, synchronously, and its window is well shaped | host's storage | 2 | the `Storage` trait (7 methods); `store.wf`, `synchronous`, `persist_storage_ok`; the store-shape clause of `new_from_store` |
| D4 | Before handing a Ready back, persist exactly what it carried: snapshot first, then entries, then hard state | host | 1, 9 | `ready_matches`, `persist_contract`, `snap_records_ok` |
| D5 | Persist before sending: a Ready's `persisted_messages` and a LightReady's messages leave only after it is persisted (a leader's early messages excepted) | host | 1, 11 | `cut_ok` (crash theorem); `singleton_persisted`; the fresh-leader clause of `ready` |
| D6 | Apply every committed configuration entry, in log order, before advancing; apply only changes that can be applied | host | 3, 4 | `apply_ok`, `apply_pre` |
| D7 | `advance_apply_to(idx)`: `applied <= idx <=` the last committed entry handed out | host | 7 | inline clause of `advance_apply_to` |
| D8 | A read request's context is not empty | host | 6 | inline clause of `read_index` |
| D9 | A snapshot message handed in carries the snapshot its sender built | host, network | 10 | `snapshot_ok_ghost` |
| D10 | Compact the store only up to the applied index and the persisted commit index | host | 9 | `compact_host_ok` (compaction theorem) |
| D11 | Restart from the store as it was persisted, with the applied index and configuration the host stored | host, storage | 11 | `restart_cert_ok`; `crash_ok` after `cut_ok` (crash theorem) |
| D12 | Arithmetic room: terms, indexes and read ids stay below the machine bounds | host | none | `headroom`, `index_headroom`; `next_id < u64::MAX` in `read_index` |
| D13 | The network hands a node only messages addressed to it that some node handed out before; loss, duplication, reordering allowed | network | none | `net_ok` (P2, P3); the causal clause of `crash_run_ok` |
| D14 | Serve a read at an index only once the application has applied up to it | host | 12 | none: no theorem here speaks about the application's state |

The list is complete in the following sense, checked on 2026-12-05 by reading: every clause of every `requires`
of a public `RawNode` entry point, every contract of the `Storage` trait, every premise of the three end-to-end
theorems (`theorem_exec_raftrs`, `theorem_crash_run`, `theorem_exec_raftrs_compact`), and every item of the host
contract in prose (`coupling.md` §7.4, twelve items) falls under exactly one row, with these exceptions, which
are not contracts:

- **`wf`**, required by every entry point, is the node's own invariant: the constructor establishes it and every
  entry point restores it. It holds as long as D1 does.
- **What the checked entry points decide at run time.** The host is assumed to call `new_gated`, `step_checked`
  and `advance_checked` (`coupling.md` §7.2). `step_checked` decides `step_pre` (what a message may ask of a
  node) and refuses the message; the spec reads that as a packet the network dropped. `new_gated` decides every
  clause of `new` (the id is not 0, the bounds on `Config`, the shape of the store) and returns an error.
  `advance_checked` decides the checkable half of `persist_contract` and `snap_records_ok`.
- **`outside_gate`** marks three entry points the proof does not cover (§4).
- §7.4 item 8 (group ids greater than 0) is a `requires` of `Raft::assign_commit_groups`, which is not a `RawNode`
  entry point: a host reaches it only through the public field `raft`, which D1 excludes.

Which theorem needs which: D5 and D11 matter only for runs with crashes (`theorem_crash_run`), D10 only for
hosts that compact (`theorem_exec_raftrs_compact`), D14 for no theorem. The rest are needed by every run.

The rest of this section says, for each duty, what it asks and where the code states it.

**D1. Drive the node only through the entry points.** The node is built by `new_gated` or `new_from_store`;
after that every change of it is one call of an entry point, and the calls of one node do not overlap. The host
does not write through `mut_store`, `mut_prs` or the public fields. Two public methods of `RawNode` are plain
Rust outside the verified block and are not entry points in this sense: `propose_conf_change` and
`apply_conf_change`. A host proposes a configuration change by handing a `MsgPropose` to `step_checked` and
applies one with `apply_conf_change_v2`. (`status`, also outside, only reads.) Stated as `rn_run_ok` in the
theorems:
`rn_fresh` (the first state is a freshly built node), `rn_call` (each next state is the result of one call),
`timing_ok` (P1: no overlap); for runs with crashes, `stamps_ok`. raft-rs keeps `RawNode::raft` and `Raft::msgs`
public, so the compiler does not enforce this.

**D2. One cluster.** Every node is built with the same set of node ids and the same non-empty initial
configuration (`cfg0_ok`, `universe() == u` in the theorems). A configuration-change proposal handed to
`step_checked` names only nodes of that set (`propose_in_universe`); so does a change passed to
`apply_conf_change_v2` (part of `apply_pre`, D6). The set is ghost state, so no run-time check can see it. The
limit to the initial set comes from the scope of the proof; raft-rs allows any node.

**D3. The storage is reliable.** The `Storage` trait is implemented by the host (in TiKV, on RocksDB). The node
calls it through seven contracts; their `ensures` are assumed of every implementation. `MemStorage`, in this
tree, is verified against them.

| Method | Lines | Promises |
|---|---|---|
| `entries` | 27 | the entries of a range inside the window, as stored, synchronously |
| `snapshot` | 17 | a snapshot at or above the requested index, with its position, term and configuration |
| `term` | 16 | the term of an index in the window or just before it |
| `first_index`, `last_index` | 7, 3 | the window's bounds |
| `initial_state` | 4 | the stored hard state and configuration |
| `lemma_index_facts` | 6 | the bounds of a well-formed store, for proofs |

Beside the trait: the store answers reads of entries it holds at once, never "temporarily unavailable"
(`synchronous`, asked by `new_gated` and `new_from_store`; raft-rs aborts on that answer); the store is well
shaped when the node is built (`store.wf`; for `new_from_store` also `first_index - 1 == snapshot_index`); and
after the host persisted a Ready the store holds what the Ready carried
(`persist_storage_ok`, asked by `advance_checked`: entries read back as handed out, a carried snapshot applied,
the hard state the one handed out).

**D4. Persist a Ready before handing it back.** The host took a Ready, wrote what it carried (snapshot first,
then entries, then hard state), and reports it done. Three preconditions of the `advance` family:

- `ready_matches`: the Ready handed back is the last one this node gave out, and no message was stepped in
  between (`advance_checked`, `advance_append`, `advance_append_async`).
- `persist_contract`: the store ends where the Ready's entries end, with the same term, a pending snapshot is
  the recorded one, and D3's `persist_storage_ok` holds (`advance_append`, `advance_append_async`;
  `advance_checked` checks the checkable half itself).
- `snap_records_ok`: every snapshot the node handed out and has not yet been told is persisted lies at or below
  the commit index and below the unstable entries (`advance_append`, `on_persist_ready`). True in every run in
  which the host reports each Ready.

**D5. Persist before sending.** The host writes a Ready before it sends the Ready's `persisted_messages`, and
stores a LightReady's commit before it sends the LightReady's messages. A leader's messages in `Ready.messages`
(`is_persisted_msg == false`) are the exception: they may leave as soon as `ready()` returns them. The send and
the write both happen in the host, between `ready()` and `advance`, so no entry point can require the order
itself. It is stated in three places:

- `cut_ok`, a premise of `theorem_crash_run`: a crashed node's history is cut at the last Ready whose messages
  left; the cut is the last persisted Ready, or a later Ready of a node that was leader there and from which only
  early messages left. A host that sends a follower's vote or acknowledgement before persisting gives a history
  for which `cut_ok` is false, and the theorem says nothing about that run.
- the inline clause of `ready`: a node that has just become leader has no Ready with entries or a snapshot still
  unpersisted (raft-rs's own assertion on a fresh leader, B23).
- `singleton_persisted` (`tick`, `campaign`): in a cluster whose only voter is this node, the log is persisted
  before the node can elect itself, since no Ready lies between its vote and its leadership.

**D6. Apply configuration changes in order.** When the host moves the applied index forward it has already
applied every configuration entry up to that index, in log order, through `apply_conf_change_v2` (`apply_ok`,
asked by `advance_checked`, `advance_apply`, `advance_apply_to`). The change passed to `apply_conf_change_v2` is
the next committed configuration entry not yet applied, has a shape inside the scope (a voter change, a joint
entry, a leave) and names nodes of the initial set (`apply_pre`). raft-rs's own contract, narrowed by the scope.

**D7. The range of `advance_apply_to`.** `applied <= idx <= commit_since_index`: a monotone apply, at most up to
what the node handed out. An inline clause of `advance_apply_to`; raft-rs's `applied_to` contract.

**D8. A read's context is not empty.** An inline clause of `read_index`; raft-rs's requirement.

**D9. Snapshots handed in.** A snapshot message handed to `step_checked` carries the snapshot its sender built:
beyond what the wire shows (position, term, a configuration), the log prefix it stands for and its configuration
are the sender's (`snapshot_ok_ghost`). The node cannot check the sender's state; when the sender is a verified
node and D13 holds, the sender's proof supplies it.

**D10. Compact only what is applied.** If a compaction moves the start of the stored window, the new start is at
or below the applied index and at or below the commit index of the persisted hard state (`compact_host_ok`, a
premise of `theorem_exec_raftrs_compact`, with `node_compacted`: the compaction changes nothing else). A
compaction is the host's write to its own store, so no entry point can require it. raft-rs states the first half
as the application's responsibility. Under it a compaction keeps the node's invariant and view
(`theorem_compact_keeps_wf`). There is no theorem yet for a run with both compaction and crashes.

**D11. Restart from what was persisted.** The store a node restarts from is what its previous life persisted:
the hard state, entries and configuration are those of a Ready that node handed out, and the configured applied
index is not past a configuration entry the host has not applied (`restart_cert_ok`, asked by
`new_from_store`; the host meets it by persisting each Ready in order and storing the configuration it applied,
`lemma_restart_cert_of_store`). In `theorem_crash_run` the same duty is the rest of `crash_ok`: the next life's
log begins with the restart log of the last persisted Ready. No theorem derives the second form from the first
and D3; and `theorem_crash_run` is stated over logs, so that a real run with restarts gives such logs rests on
`Raft::lemma_inc_ok` per life plus D5 and D11, not on a theorem of its own.

**D12. Arithmetic room.** The last log index is at least two below 2^64 (`index_headroom`: `propose`, the
`advance` family); also the term (`headroom`: `tick`, `campaign`); `next_id < u64::MAX` in `read_index`. All
hold in any real run; raft-rs would wrap silently.

**D13. The network.** Every message handed to a node is addressed to it, and some call of some node had handed
it out and returned before (`net_ok`, P2 and P3; for runs with crashes the second conjunct of `crash_run_ok`).
Loss, duplication and reordering are allowed.

**D14. Serve a read only once it is applied.** A `ReadState { index, .. }` means the read may be served at
`index`; the host answers it from its state machine only after applying up to `index`. raft-rs's documented
usage. No formal statement: the application's state is not in the model and no theorem here depends on it.

## 4. Scope

Not assumptions: places the theorem does not reach. 13 / 75 hand-written and 4 / 86 generated definitions;
[`gate.md`](gate.md) has one row per clause and `coupling.md` §7.5 the list with reasons. In short: configuration
within `new_gated`'s range (`Safe` reads, no `batch_append`, voters only at the start); membership changes within
the initial universe; no `request_snapshot`, asynchronous log reads or lease-based reads; no liveness.

## 5. Where the numbers come from

The line counts of §2 ("Size in lines"): `python3 scripts/locality/trust_loc.py raftrs --own -v` for the
port's own unverified bodies, `python3 scripts/locality/trust_loc.py raftrs` for the statement and body lines;
both read the source, with the manifest lint's detection of trusted items.

T3, the message readings: `python3 scripts/locality/message_views.py funcs.json raft-rs -v` lists the
definitions and their lines; the roots and the files it stays in are in the script. `funcs.json` is
`scripts/locality/parse_vir.py` on a VIR log of the tree.

Generated, from `docs/ghost-log/raftrs/audit-surface.md` (regenerate with the two commands of
`theory/library-audit.md` §5):

- T2, T4, T5's total, the scope: the category table and "The trusted items by kind".
- D3's table of storage methods: the "Host contracts" table; lines are the declarations' spans in the VIR.

Computed for this document from the same VIR dump, not yet part of the generated index:

- T4's split of the platform items into protobuf, std and error text (by file).
- T3's split of the index's `views` category (87 / 310, and the two generated views) by the roots that reach each
  definition.

From reading, not from a tool: the fourteen duties of §3 and the check that they are complete (the entry points'
`requires` in `raw_node.rs`, the `Storage` trait, the three theorems' premises and their unfoldings,
`coupling.md` §7.4), and T5's last column.

Not covered here: functions outside the `verus!` blocks do not appear in the VIR dump, so T5 does not count
them. In `raw_node.rs` these are four public methods: the three named under D1 and `RawNode::mut_store`
(which D1 forbids). `raft.rs` has none; the other files were not swept for this.
