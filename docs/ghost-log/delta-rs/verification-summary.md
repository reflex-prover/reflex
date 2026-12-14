# delta-rs (the commit path): verification summary

What is verified, how large it is, and what it rests on: the sizes, the trusted computing base and the
external contracts of the delta-rs case, in one place. The other documents hold the detail and stay the
authority for it: [`roadmap.md`](roadmap.md) (§2 the scope, §9 to §12 the case on the current framework and
its I/O boundary), [`coupling.md`](coupling.md) (the correspondence and the store's contract),
[`spec.md`](spec.md) (the specification and its properties), [`port-audit.md`](port-audit.md) (§4 the trusted
surface, §5 the gate), [`findings.md`](findings.md) and [`fixes.md`](fixes.md).

Everything here is read from the code as of 2026-12-14 (`2e7ee9f9`, with the identities of
`coupling/checker.rs` proved since): the trusted items by the search of `scripts/locality/trust_loc.py
deltars --items` over `src/ports/deltars/`, each item read and placed; the premises from the `requires` of
the theorem and of the entry; the sizes from `paper_table.py` and the VIR dump of that tree. Earlier counts
in other documents were not used. §5 says how to reproduce each.

## Sizes

| | Lines |
|---|---:|
| Specification | 449 |
| Verified implementation | 1,541 |
| Proof | 4,281 |
| Trusted code (§2, "Size in lines") | 246 |
| To audit for I/O (message readings and wrapper clauses) | 190 |

Non-blank, non-comment lines of this tree, counted by `python3 scripts/locality/paper_table.py`.
*Specification*: the non-proof lines of the specification's files (the commit model and the distributed
specification); its safety proof (742 lines) is in no row. *Verified implementation*: the executable lines
inside `verus!`, outside the unverified functions. *Proof*: the protocol-side log instance (1,098) and the
implementation side (3,183): every verification line in the ported code (contracts, proof blocks, assertions,
ghost variables, the records added to the ghost log, spec and proof functions) and the port's proof modules. A
line that mixes executable code with an inline ghost argument counts as implementation.

*To audit for I/O*: what a reader checks by hand to know that the records are the real requests and answers.
It is the message readings of §2 (T3, 176 lines; `python3 scripts/locality/message_views.py funcs.json
delta-rs`, over the VIR dump of the tree) and, for each of the 7 registered I/O wrappers, its signature and the
clauses of its contract that say what a send or receive record gains (14 lines; `python3
scripts/locality/trust_loc.py deltars --io`, over the wrappers `scripts/io_boundary_lint.py` lists). The forms
those clauses use (`sent_gains`, `recvd_gains` and the others of `ghost_log_io.rs`) are the common library's
and are read once. Not in this figure: the top theorem, whose conclusion is the specification and whose
premises are the external contracts of §3; the instance's interface, one-line definitions that name the
specification; and whether an entrance or exit exists that no wrapper covers, which a count does not answer.

## 1. The claim and the three things under it

Two statements, not joined in one theorem:

| Statement | Runs it covers | Conclusion |
|---|---|---|
| per commit: `PreparedCommit::into_future_entry` (`src/ports/deltars/kernel/transaction/mod.rs`) | one prepared commit, started under `entry_ok(h0)`, against a store whose calls answer as their contracts say (§2, T4) | the writer's ghost log is certified and closed; every PUT was certified (`lands`) and recorded before it reached the store; `Ok(v)` means version `v` is this transaction's and no other is; after a conflict verdict it is in no version and no PUT of it can still land (`writer_ok`, `wl_done`); the records are the log's sends and receipts (`io_step`) |
| the run: `theorem_exec_delta` (`src/ports/deltars/coupling/dist_bridge.rs`) | a store certified as the specification's store and `n` writers, one transaction each, every boundary as the commit loop leaves it, the calls timed and the messages delivered as the run model asks (D1 to D3), with fresh ids and data files (D4) | the logs have a schedule that is a behavior of the distributed specification; in its last state the store's log is the log of a run of the commit model, the model's invariant holds, the table's ghost log refines the model (`table_refines`), and `Committed(v)` told by a writer names its version, `Conflict` means it is in no version |

The invariant (`inv`, `src/protocol/Delta/safety.rs`) gives P1, P2, P4, P5 and P5b of `spec.md` §4. A writer
that tells `Unknown` (any error that is not a conflict verdict) is promised nothing beyond P1. Safety only.

No statement in the tree starts from `n` calls of `into_future_entry` and ends at the run theorem's conclusion.
The run theorem takes each writer's sequence of boundary points as a premise (`w_run_ok`);
`lemma_coupled_bound` and `lemma_put_bound` show that the points the loop passes are such boundaries, no
theorem calls them, and the sequence is assembled by hand.

P3 (serializable writes) is in neither conclusion. It is a theorem of the specification over row content
(`theorem_p3`, `theorem_p3_si`, `src/protocol/Delta/content.rs`) from `inv` and the hypotheses D10; no theorem
of the port restates it, and the port has no notion of a row.

The claim is about the port, which carries three fixes (`fixes.md`; by its negative controls the pin's code
does not verify). That the port behaves as upstream delta-rs with the three patches is not part of the claim;
the evidence is separate (`port-audit.md`, the witnesses as regression tests, `perf.md`).

| | What it is | Who answers for it | If it is wrong |
|---|---|---|---|
| **Trusted computing base** (§2) | statements nobody checks mechanically | us | a theorem may be false of the running code, and nothing reports it |
| **External contracts** (§3) | what the commit path needs from the store, the other writers, the preparation, the application | whoever owns the component | the theorems do not apply to that run |
| **Scope** (§4) | what the theorems do not reach | nobody: it is a limit | nothing false is claimed |

## 2. The trusted computing base

| # | Item | Size | How it is checked |
|---|---|---|---|
| T1 | The tools: Verus, Z3, rustc, vstd's axioms | not ours | not by us |
| T2 | The common library's visible definitions (contracts, log rules, the composition and run statements) | 102 / 483 (the count of the raft-rs index) | read once, shared by the cases |
| T3 | The message readings: how a PUT, an answer of the store and the commit's result read as the specification's messages | 36 definitions / 176 lines | read per case; this is the bridge from real I/O to the model |
| T4 | Platform contracts: std gaps, the trusted table axioms, and the code outside the port that the commit path calls | 61 items, and 7 shared axioms | each states the behaviour of code outside the port; read (below) |
| T5 | Code of the port that is not verified | 18 functions, and the code outside `verus!` | read (below) |

The search finds 114 items in the port. T4 and T5 are 79 of them (61 and 18). The other 35 carry no claim: 30
opaque type shells, 4 `assume_specification`s with no `ensures`, and the uninterpreted `proto_id`, of which
nothing is stated. Every item is placed by name in `scripts/locality/trust_manifest_deltars.py`, which fails
when the scan and the placement differ. The specification's files hold no trust annotation but the
uninterpreted `row_of` of `content.rs`. In the VIR dump the port has 194 executable functions, 48 of them
with an `external_body`.

**T3.** A recorded PUT (the history below its version, and its bytes) reads as the request `Put` (`put_msg`):
the version is that history's length and the commit is the bytes read by `abs_commit`, through the
uninterpreted `decode` and `owner`, with a path read as an integer by `file_id`. An answer of the store,
whatever its kind, reads as `Hist` (`ans_msg`): the history the writer knows after it. The commit's result
reads as the outcome told (`report_of`): a success is `Committed` at its version, a conflict or
exhausted-retries error is `Conflict`, any other error is `Unknown`.

Not in the TCB: the writer's view of its node, the replay of the log (`coupling.md` §6).

**T4 by group** (statement and body lines together).

| Group | Items / lines | What it says |
|---|---|---|
| std and vstd gaps | 12 / 37 | four std functions by their result; `String` and `TableFeature` obey the hash-table key model; a `String` is its characters (`axiom_string_view_injective`); a clone of four opaque types is the value |
| table well-formedness | 7 axioms of `src/ports/hash_wf.rs`, shared | every table is well formed and keys compare by value (`docs/dev/verus-2026-12.md`); `group_tables_wf` is enabled in `kernel/protocol_ext.rs` and `kernel/transaction/conflict_checker.rs` |
| object store and log store | 11 / 41 | what a conditional PUT, a read and a listing answer, and how the known history grows (D6); the version a commit path names |
| snapshot replay (delta-kernel) | 24 / 70 | the snapshot at `v` replays versions 0..=`v`; its files are the model's live files (`axiom_table_files`); its protocol and properties are the replay's (D7) |
| DataFusion | 7 / 17 | a parsed predicate is a function of its string; pruning leaves out no file the predicate matches (D8) |
| JSON codec | 7 / 27 | decoding is a function of the bytes; `own_entry` compares the `txnId`s; the retry-count rewrite keeps the `txnId` and the actions (D9) |

Every function of the last four groups is a stand-in: its body in the port is `unimplemented!`, and in a build
of delta-rs with the ported files the upstream function runs in its place. What is trusted is the contract
written for it. The calls that cross the store are verified wrappers around these stand-ins (`roadmap.md` §10,
§12).

**T5 by group.**

| Group | Functions / body lines | What it is |
|---|---|---|
| derived `Clone`, written out | 11 / 56 | the action types, `TableFeature`, `Protocol`, `PutOptions`, `CommitOrBytes`; each trusted for `r == *self` |
| the checker's helpers | 5 / 22 | `newly_enabled_features` (12 lines), trusted for "empty exactly when the winning commit's features are among the current ones", which the protocol rule reads; a sort; three formatters |
| the committer's helpers | 2 / 13 | `put_options`, trusted for `mode is Create`; an error message |

Unverified and outside the `verus!` blocks, so not in the search:

- **The protocol checker** (`kernel/transaction/protocol.rs`, a file of 356 lines). No verified function calls
  it: upstream calls it in the preparation step, which is not in the port (§4).
- **The glue** `IntoFuture::into_future`, compiled in ordinary builds only. It calls `into_future_entry` with
  two `Ghost::assume_new()` arguments; nothing checks `entry_ok` there (D5).

A file's identity and an application's (`file_id`, `app_int`, `coupling/checker.rs`) are the characters of the
path or id written as one integer, and `lemma_seq_id_injective` proves that different character sequences give
different integers. What stays trusted there is the std statement above: vstd does not say that two `String`s
with the same characters are equal, and the checker's `HashSet<String>` is specified over `String` values.

**Size in lines: 246.** By item, over the placement. The bodies of the port's own unverified functions are 91
lines in 18 functions: the groups of T5 (56, 22, 13). The external APIs particular to this case are 155 lines
in 49 items (125 statement lines, 30 lines of stand-in bodies): the store 41, the snapshot replay 70,
DataFusion 17, the JSON codec 27. Not counted: the specifications of std operations that every case needs,
here 37 lines in 12 items; the seven shared table axioms; the statements of the port's own unverified
functions (49 lines); and the five items of which nothing is stated (5 lines). With everything counted, the
114 items come to 216 statement lines and 121 body lines. Code outside the `verus!` blocks is not in the
count.

## 3. External contracts

An external contract is something the verified code cannot check and somebody else must keep. There are ten.
D1 to D4 are the premises of `theorem_exec_delta` (`d_exec_pre`); D5 is the entry contract `entry_ok`; D6 to
D9 are the `ensures` of the stand-ins of T4, against which the loop is verified; D10 is the hypothesis of P3.
(`findings.md` numbers the bugs D1 to D3; here D1 to D10 are duties.)

| # | Duty | Owed by | Formal statement |
|---|---|---|---|
| D1 | The store is a put-if-absent register per version: a request lands when it is for the next version and is refused otherwise; a read is served a prefix of the log; one request at a time | the object store | `store_ok`: the log certified as the specification's store, `node_ok`, `timing_ok` |
| D2 | Every request the store handles was issued by a writer of the run, and every answer a writer is handed was served by the store, by a call that had returned before | whoever operates the table; the network | `net_ok` over the PUTs read by `put_msg` and the answers read by `ans_msg` |
| D3 | A writer is one transaction, committed once; its calls do not overlap; its log starts empty and every boundary is one the loop leaves | the application; by hand (§1) | `w_run_ok` |
| D4 | Transaction ids are distinct, and so are the data files of distinct writers | the code that prepares a commit | `dcfg_ok`; at the entry, `absent(h0, txn_owner)` |
| D5 | How a commit is started. The configuration: `max_retries < usize::MAX - 1`, the conditional-put committer, the commit handed over as bytes. The preparation against the history `h0`: the read snapshot replays `h0` up to the read version; the transaction removes only files live there, and the files it names as read are live there; one action per file; a creator writes Metadata and Protocol; the table is not set to snapshot isolation; an `isBlindAppend` claim is true; the bytes are the actions' JSON | the application and the log store; the operation that builds the commit | `entry_ok`: `gate_ok`, `prepared(h0)` |
| D6 | What the store answers. A conditional PUT: `Ok` means this payload is that version; `AlreadyExists` means the version is taken, possibly by this request; on any answer the transaction's bytes appear only at the version put. A listing returns a version at or above the one asked from, below `u64::MAX`, and fewer than 2^31 versions ahead. A read returns that version's bytes; a version the writer knows to exist is never missing; a read error is not a conflict verdict | the object store and its client; the log store | `host_put_opts`, `host_get_latest_version`, `host_read_commit_entry` |
| D7 | The snapshot at `v` is the replay of versions 0..=`v`: its files are the live files, its protocol and properties those of the last Protocol and Metadata actions | delta-kernel's replay | `host_snapshot_try_new`, `host_snapshot_update`, `axiom_table_files`, the accessors of `kernel/snapshot.rs` |
| D8 | Parsing is a function of the predicate string; pruning leaves out no file the predicate matches | DataFusion | `parse_expr`, `axiom_matching_files`, `predicate_matches` |
| D9 | Decoding is a function of the bytes; a commit carries its transaction's `txnId`, and the retry-count rewrite keeps it and the actions | delta-rs's JSON code | `decode`, `owner`, `own_entry`, `update_retry_count_in_bytes` |
| D10 | For P3 only: a commit's actions without `dataChange` move rows and do not change them; a predicate's files include every file holding a row it selects | every writer; DataFusion | `reorg_ok`, `covers` |

The list was made from `d_exec_pre`, from `entry_ok` and what it unfolds to, and from every `ensures` of the
stand-ins. Not contracts: the rely on other writers' versions, which the distributed invariant proves by
induction over versions (in the per-commit statement it is the hypothesis of `lands`); `wl_coupled`, the
writer's own invariant; and `put_recorded`, the send rule, which the loop discharges at both PUTs.

**The store is in the proof twice.** D1 and D2 state it as a node of the specification, for the composition;
D6 and D7 state what each call tells the writer, for the loop, and no statement in the tree derives one from
the other. What connects them is D2's second half: every answer the wrappers recorded, read as the history the
writer then knows, is a prefix the store served.

**D2 closes the world.** Every version of the table is the request of a writer of the run, and every writer of
the run is the verified loop, so a table that another client writes to is outside the run theorem. The
per-commit statement does not need D2: it holds against any other writers, with the rely as a hypothesis of
what it guarantees.

**D5 and `isBlindAppend`.** delta-rs copies the flag from the application's commit metadata and never computes
it (`findings.md` O1). The model admits only true claims, so a commit marked blind that read data is outside
both statements.

**D6 and log cleanup.** delta-rs's log cleanup and VACUUM delete old commit files. The proof uses "never
missing" only for the read-back of the version just put; a missing version elsewhere stops the loop with an
error that is not a verdict (`coupling.md` §4).

**Which statement needs which.** The per-commit statement needs D5 to D9 and the second half of D4. The run
theorem needs D1 to D4 and the writers' boundaries, which the per-commit proof supplies by hand. P3 needs D10
on top of the run theorem.

## 4. Scope

Not assumptions: places the theorems do not reach.

- The commit path only: not the operations, the preparation step, the post-commit hooks, VACUUM, or
  catalog-managed commits.
- The conditional-put strategy with the commit as bytes (D5); the `TmpCommit` arms are not reachable.
- The `datafusion` feature on, `nanosecond-timestamps` off; the other `cfg` branches are not verified.
- P4: the model's transaction supports the protocol at its read version by construction; whether this
  build does is the unported protocol checker's answer (T5).
- A file's identity is its path (`file_id`); the deletion vector is opaque and not part of it.
- `PostCommit`'s fields other than the version are not tied to the specification.
- A writer that tells `Unknown`: its commit may or may not be in the log.
- Nothing about what a reader of the table sees.
- No liveness: nothing says a commit succeeds.

## 5. Where the numbers come from

All from the tree this document is committed with.

- The sizes: `python3 scripts/locality/paper_table.py`, the `delta-rs` entry.
- The trusted items: `python3 scripts/locality/trust_loc.py deltars --items` (one line per item) and
  `python3 scripts/locality/trust_loc.py deltars` (114 items, 216 statement lines, 121 body lines, by kind).
- "Size in lines": `python3 scripts/locality/trust_loc.py deltars --own -v` (own bodies 91 lines in 18
  functions, case-specific external APIs 155 lines in 49 items, together 246; common specifications 37 lines
  in 12 items). The groups of §2 and their lines: `scripts/locality/trust_manifest_deltars.py` and `python3
  scripts/locality/trust_loc.py deltars --groups`.
- The I/O wrappers: `python3 scripts/locality/trust_loc.py deltars --io` (7 wrappers, 14 lines), over the
  `deltars` entry of `scripts/io_boundary_lint.py`.
- T3: `python3 scripts/locality/message_views.py funcs.json delta-rs -v`, over a VIR dump of the tree
  (`scripts/locality/parse_vir.py`); the roots are in the script (36 definitions, 176 lines).
- 194 / 48: the executable functions of the port in the VIR dump, and those with an `external_body`.
- T2: the raft-rs index's count.
- `group_tables_wf`: `grep -rn group_tables_wf src/ports/deltars`.

From reading, not from a tool: the ten duties, the
placement of the 114 items, the scope.

Not done:

- The bodies of the 18 unverified functions were not compared with their contracts one by one.
- The contracts of D6 to D9 were not compared with the upstream functions they stand for.
- The assembly of a writer's boundary points into `w_run_ok` (§1) is not a theorem.
- The negative controls were not rerun.
