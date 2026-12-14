# Timely (the progress core): verification summary

What is verified, how large it is, and what it rests on: the sizes, the trusted computing base and the
external contracts of the Timely case, in one place. The other documents hold the detail and stay the
authority for it: [`roadmap.md`](roadmap.md) (§2 the correspondence, §3.2 the boundary rows G1 to G18, §13 to
§15 the I/O boundary), [`gate.md`](gate.md) (the timestamp laws, generated),
[`audit-surface.md`](audit-surface.md) (the index), [`port-audit.md`](port-audit.md),
[`findings.md`](findings.md).

Everything here is read from the code at `c6641b57` (2026-12-05): the trusted items from the manifest
`src/ports/timely/surface/trusted.txt` as it stands, each item read and placed; the premises from the
`requires` of the theorems, of `Subgraph::step` and of the certificate lemma; the sizes from the VIR dump of
that tree. Earlier counts in other documents were not used. §5 says how
to reproduce each.

## Sizes

| | Lines |
|---|---:|
| Specification | 1,136 |
| Verified implementation | 2,692 |
| Proof | 10,299 |
| Trusted code (§2, "Size in lines") | 200 |
| To audit for I/O (message readings and wrapper clauses) | 52 |

Non-blank, non-comment lines of this tree, counted by `python3 scripts/locality/paper_table.py` on the tree
of 2026-12-14. *Specification*: the non-proof lines of the specification's files; its safety proof (5,746
lines) is in no row, and neither are the lemmas about the algorithm (3,598 lines: `refine.rs`, what a
propagation pass computes; `outputs.rs`, what the output summary must be; `acyclic.rs`, what the cycle check
decides). Those three modules hold no executable line and reason about the algorithm, not about a line of
code, so they are counted on the specification's side. *Verified implementation*: the executable lines inside
`verus!`, outside the unverified functions. *Proof*: the protocol-side log instance (1,752) and the
implementation side (8,547): every verification line in the ported code (contracts, proof blocks, assertions,
ghost variables, the records added to the ghost log, spec and proof functions) and the port's proof modules.
A line that mixes executable code with an inline ghost argument counts as implementation.

*To audit for I/O*: what a reader checks by hand to know that the records are the real messages. It is the
message readings of §2 (T3, 48 lines; `python3 scripts/locality/message_views.py funcs.json timely`, over the
VIR dump of the tree) and, for each of the 3 registered I/O wrappers, its signature and the clauses of its
contract that say what a send or receive record gains (4 lines; `python3 scripts/locality/trust_loc.py timely
--io`, over the wrappers `scripts/io_boundary_lint.py` lists). The forms those clauses use (`sent_gains`,
`recvd_gains` and the others of `ghost_log_io.rs`) are the common library's and are read once. Not in this
figure: the top theorem, whose conclusion is the specification and whose premises are the external contracts
of §3; the instance's interface, one-line definitions that name the specification; and whether an entrance or
exit exists that no wrapper covers, which a count does not answer.

## 1. The claim and the three things under it

Two statements, not joined in one theorem:

| Statement | Runs it covers | Conclusion |
|---|---|---|
| per worker: `Subgraph::step` and `lemma_worker_cert_e` (`src/ports/timely/progress/subgraph.rs`) | one worker's scope, changed by `step` only | `step` keeps `wf` and `logs` and only extends the ghost log; for a lawful timestamp type, inside the gate and while the view is exact, the log is certified from the initial view, closed, replays to the worker's view, and the send and receive records are the log's `Send`s and received updates |
| the run: `theorem_exec_timely` (`src/protocol/Timely/exec.rs`) | `n` workers with certified logs, each worker's calls not overlapping, the progress channels in order, the operators' and the parent's contracts holding along the run | the events, in the order their calls began, are a behavior of the Combined model, and frontier safety holds after every event |

Frontier safety (`safe_combined_ext`): no worker's frontier for a location passes a timestamp while a
capability or a message that could still produce it exists anywhere. Safety only.

The run theorem takes the workers' certificates as a premise (`certs_ok_env`). No statement in the tree
starts from `n` scopes driven by `step` and ends at the run theorem's conclusion; libp2p-kad and smoltcp have
such a statement (`theorem_exec_kad`, `theorem_exec_smoltcp`), Timely does not. The gap is the argument "the
last boundary's certificate is `lemma_worker_cert_e`'s", made by hand.

| | What it is | Who answers for it | If it is wrong |
|---|---|---|---|
| **Trusted computing base** (§2) | statements nobody checks mechanically | us | a theorem may be false on a run it claims to cover |
| **External contracts** (§3) | what the verified code needs from the worker, the operators, the parent scope, the channels, the timestamp type | whoever builds and runs the dataflow | the theorems do not apply to that run |
| **Scope** (§4) | what the theorems do not reach | nobody: it is a limit | nothing false is claimed |

## 2. The trusted computing base

| # | Item | Size | How it is checked |
|---|---|---|---|
| T1 | The tools: Verus, Z3, rustc, and the axioms of Verus's standard library | not ours | not by us |
| T2 | The common library's visible definitions | 102 / 483 (the count of the raft-rs index) | read once, shared by the cases |
| T3 | The message readings: what a worker sent and received | 9 definitions / 48 lines | read; the reading is the identity (below) |
| T4 | Platform contracts: std operations Verus has no contract for, and `Rc<RefCell>` cells | 81 items | each states library behaviour; listed in the manifest |
| T5 | Code of the crate that is not verified, and what is assumed of it | 23 items of the manifest | read (below) |
| T6 | Facts assumed inside verified code | 1 | read (below) |

The manifest has 95 lines and 128 items. T4, T5 and T6 are 105 of them. The rest: 2 belong to an external
contract (the timestamp type, D3), and 21 carry no claim (17 opaque type shells, 4 accessors and debug helpers
nothing reads). Every item is placed by name in `scripts/locality/trust_manifest_timely.py`, which fails when
the manifest and the placement differ. In the VIR dump the port has 416 executable functions, 87 of them with
an `external_body`.

**T3.** A progress update is a batch of pointstamp changes; the specification's message is the same batch
(`ZMset<(int, T)>`), so nothing is translated. What is trusted is where the two records come from:
`spec_sent()` is the channel's `sent()` (the batches handed to the pusher, in order) and `spec_received()`
the messages pulled; `step` states their gains against the log's new `Send` and `RecvUpd` entries
(`io_step`, read as they are). The run theorem itself reads sends and receipts off the log (`sent_upds`,
`recvd_from`, `ev_action`), not off the records; `lemma_worker_cert_e` states the two agree.

Not in the TCB: the worker's view and the invariant that ties it to the replay of the log (`lview`, `logs`).

**T4 by group.**

| Group | Items | What it says |
|---|---|---|
| std and vstd gaps | 65 | `BinaryHeap`, `VecDeque`, `SmallVec` and iterator operations by their sequence view; sorts as permutations, `retain` as a subsequence; `checked_add` of the integer timestamps (12); `i64` wrapping addition and negation; a clone is the value (G10) |
| shared cells | 16 | `Rc<RefCell<_>>` as a cell with an invariant: `borrow_mut`, the guard's `Deref`, `release`, `Rc::clone` |

**T5 by group.**

| Group | Size | What it is |
|---|---|---|
| the I/O wrappers | 5 items | `Progcaster`'s `push` and `pull` around the channel's pusher and puller, with the channel's `shape`, and the pulled `batch` and `pending` as spec values. That the record `sent()` is what was pushed, and that a pulled message is exact (G12), is stated here |
| construction | 4 items | `Tracker::allocate_with` (G11: the tables as the builder's views, the initial configuration), `Subgraph::assemble` (G13: an empty log at the initial view), `refuse_zero_cycle` (G1: construction stops; it does not return), a builder's `debug_assert` |
| scheduling and logging | 9 items | the two `schedule` entries that drive the children and then call `step`; the worker's `Activations` (3); the three logging closures, which compact a batch and keep its keys (G7) |
| other functions | 5 items | a capability's order, delegated to its timestamp's (2); three helpers of the tracker's sorted runs (`insert_batch`, `into_sorted`, `position`) |

Two of these carry weight. The initial state: `wf` and `logs` hold of a new scope because `assemble` and
`allocate_with` say so; the construction code in front of them is plain Rust and calls the verified
`build_tracker` without its preconditions being checked (G14). And the capability API: the operators'
contract D5 is discharged for operators built through `builder_rc` only as far as `capability.rs` and the
counters are verified; part of `capability.rs` is outside the `verus!` blocks.

**T6.** One `assume`, in `pushers::Counter::push`: a message that carries records carries a non-empty stamp
(G18). Upstream PR #813 allows an empty `CapabilitySet` session, under which this is false and the counter's
accounting cannot be restored: finding D6-1 (`findings.md`). The assumption excludes those sessions.

**Size in lines: 200.** The bodies of the port's own unverified functions, the code that runs and that Verus
does not check, are 200 lines in 18 functions: construction 101 (`allocate_with` 71, `assemble` 26),
scheduling and logging 74, other functions 20, the I/O wrappers 5. Not counted: the specifications of std operations that every case needs (collections, time, shared
cells), here 257 lines in 81 items (the std gaps 217, the shared cells 40), which state library behaviour and
nothing about this system; and the statements of the port's own unverified functions (signatures, `requires`,
`ensures`). With everything counted, the 105 items of T4, T5 and T6 come to 279 statement lines and 270 body
lines. The split is by item: the port's own functions are the groups of T5. Blank lines, comment lines and
lines holding only a brace are not counted; code outside the `verus!` blocks is not in the count.

## 3. External contracts

There are eight.

| # | Duty | Owed by | Formal statement |
|---|---|---|---|
| D1 | A worker's scope is changed only by `step`, one call at a time | the worker | `wrun_ok` (P1); `step`'s `requires` (`wf`, `logs`) holds between calls |
| D2 | Every child of the scope is local | the dataflow's builder | `Subgraph::gate`, a premise of `lemma_worker_cert_e` and of `io_step` |
| D3 | The timestamp type and its summary are lawful | the timestamp's author | `laws_hold`: 22 clauses (`gate.md`); a clone is the value and the default summary is zero (G10) |
| D4 | Headroom: no `results_in` and no accumulation the view reads overflows | the application | `view_exact`, a premise of `lemma_worker_cert_e` and of `io_step` |
| D5 | An operator's progress report is a legal `PerformOp`: what it consumed it had received, what it holds or produces is under a capability it held; nothing is minted at a scope input or dropped at a scope output | the operators | `iface_t` at the `PerformOp` and `RecvCap` events (G5, G17) |
| D6 | The parent scope's frontier changes only advance and dominate what the worker has not seen consumed; a delivered record lies at a scope input | the parent scope | `iface_t` at the environment events (G16) |
| D7 | Every worker injects the same initial capabilities and its first logged action is the initial propagation | the worker's initialization | `cfg_ok` and `certs_ok` in `certs_ok_env` (G15); the theorem's premise that segment 0 is `Propagate` |
| D8 | A progress channel delivers one worker's updates to another in order, each once, after the call that sent it returned | the channel (`timely_communication`) | `net_fifo` (P2, P3 for a FIFO channel; G2) |

The list was made from every premise of `theorem_exec_timely`, of `lemma_worker_cert_e` and of `step`, the
trait methods the index lists under "Host contracts", and the manifest items that state something about code
outside the crate. Not contracts:

- **`wf` and `logs`** are the scope's own invariant; they hold as long as D1 does and the construction is as
  T5 says.
- **No zero-summary cycle** (G1) is checked: the gated constructor refuses a graph that fails the verified
  `is_acyclic`. Upstream prints a warning and goes on.

**D2, D3 and D4 are conditions of the certificate, read at the last boundary.** `step` is verified without
them; the certificate (`lemma_worker_cert_e`) holds when they do. D3 is proved for `u32`, `u64`, `usize`,
`Root` and `Product`, so it is empty for those; for any other timestamp type the 22 clauses are assumed, with
the derived impls of G9. D4 is not checked at run time: `exact` is a ghost flag that turns false when a
checked addition returns `None`, and the theorem says nothing about a run after that.

**D5 and D6 are stated over the whole schedule, not per call.** `iface_t` asks that every event other than a
progress receipt be admitted by the state the schedule reaches before it. Neither an operator nor a parent
can check that locally; it is the interface contract of the Combined model's steps. D5 is the largest
assumption of the case: user operators outside the capability API are trusted for it.

**D8** is the only duty about the network. Data messages are not in it: the pool of capabilities a `RecvCap`
draws from is part of D5.

**Which statement needs which.** The per-worker certificate needs D1 to D4. The run theorem needs D1 and D5
to D8, and the certificates.

## 4. Scope

- The progress core (`timely/src/progress`) with the capability discipline and the counters; not the
  operators' own logic, not the data plane, not the worker's communication layer.
- Nested scopes whose children are not local (D2).
- `drop_dataflow`, logging, `validate_progress`, `Drop for Tracker` (G7); the scheduler's policy (G8) is not
  constrained.
- Sessions with an empty `CapabilitySet` (T6).
- Runs after an overflow (D4).
- No liveness: nothing says a frontier ever advances.

## 5. Where the numbers come from

The line counts of §2 ("Size in lines"): `python3 scripts/locality/trust_loc.py timely --own -v` for the
port's own unverified bodies, `python3 scripts/locality/trust_loc.py timely --groups` for the statement and
body lines; both read the source, with the manifest lint's detection of trusted items.

T3, the message readings: `python3 scripts/locality/message_views.py funcs.json timely -v` lists the
definitions and their lines; the roots and the files it stays in are in the script. `funcs.json` is
`scripts/locality/parse_vir.py` on a VIR log of the tree.

Generated:

- T4, T5, T6 and the split of the manifest's 128 items: `scripts/locality/trust_manifest_timely.py`.
- The entry point and the trait contracts: `docs/ghost-log/timely/audit-surface.md`. Its roots are
  `theorem_compose_timely_t`, `theorem_frontier_output_t` and `lemma_worker_cert_e`, not the run theorem.
- D3's clauses: `docs/ghost-log/timely/gate.md`.

Computed for this document, not part of a checked-in tool:

- T3: the spec functions under `src/ports/timely/` and `src/protocol/Timely/` reachable in the VIR dump from
  `spec_sent`, `spec_received`, `sends_of`, `recv_msgs_of`, `sent_upds`, `recvd_from`, `ev_action`.
- 416 / 87: the executable functions of the port in the VIR dump, and those with an `external_body`.

From reading, not from a tool: the eight duties and their sources, T5's descriptions, the scope.

Not done: the bodies of the unverified functions were not compared with their contracts one by one; the
preconditions of `build_tracker` (G14) were not traced through the unverified builder.
