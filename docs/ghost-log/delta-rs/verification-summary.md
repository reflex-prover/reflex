# delta-rs (the commit path): verification summary

What is verified, how large it is, and what it rests on: the sizes, the trusted computing base and the
external contracts of the delta-rs case, in one place. The other documents hold the detail and stay the
authority for it: [`roadmap.md`](roadmap.md) (§2 the scope, §9 to §12 the case on the current framework and
its I/O boundary), [`coupling.md`](coupling.md) (the correspondence and the store's contract),
[`spec.md`](spec.md) (the specification and its properties), [`port-audit.md`](port-audit.md) (§4 the trusted
surface, §5 the gate), [`findings.md`](findings.md) and [`fixes.md`](fixes.md).

Everything here is read from the code at `2e7ee9f9` (2026-12-14): the trusted items by the search of
`scripts/locality/trust_loc.py deltars --items` over `src/ports/deltars/`, each item read and placed; the
premises from the `requires` of the theorem and of the entry; the sizes from `paper_table.py` on that tree.
Earlier counts in other documents were not used. §5 says how to reproduce each.

## Sizes

| | Lines |
|---|---:|
| Specification | 449 |
| Verified implementation | 1,541 |
| Proof | 4,233 |
| Trusted code (§2, "Size in lines") | 240 |
| To audit for I/O (message readings and wrapper clauses) | 181 |

Non-blank, non-comment lines of this tree, counted by `python3 scripts/locality/paper_table.py`.
*Specification*: the non-proof lines of the specification's files (the commit model `model.rs` and the
distributed specification `dist.rs`); its safety proof (742 lines: `safety.rs`, `content.rs`, `live.rs`) is in
no row. *Verified implementation*: the executable lines inside `verus!`, outside the unverified functions.
*Proof*: the protocol-side log instance (1,098: `ghost_log.rs`, `compose.rs`, `dist_log.rs`,
`dist_compose.rs`) and the implementation side (3,135): every verification line in the ported code (contracts,
proof blocks, assertions, ghost variables, the records added to the ghost log, spec and proof functions) and
the port's proof modules (`coupling/`). A line that mixes executable code with an inline ghost argument counts
as implementation.

*To audit for I/O*: what a reader checks by hand to know that the records are the real requests and answers.
It is the message readings of §2 (T3, 167 lines; `python3 scripts/locality/message_views.py funcs.json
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
| per commit: `PreparedCommit::into_future_entry` (`src/ports/deltars/kernel/transaction/mod.rs`) | one prepared commit, started under the entry contract `entry_ok(h0)`, against a store whose calls answer as their contracts say (§2, T4) | the writer's ghost log is certified, closed, and replays to a node that told `report_of(result)`; every PUT was certified (`lands`) and recorded in the log before it was handed to the store; `Ok(v)` means version `v` is this transaction's and no other is; after a conflict verdict the transaction is in no version and no PUT of it can still land (`writer_ok`, `wl_done`); the PUT record is the log's sends, every receipt of the log reads an answer of the store, and the outcome returned is the one the log says was told (`io_step`, `told`) |
| the run: `theorem_exec_delta` (`src/ports/deltars/coupling/dist_bridge.rs`) | one store whose log is certified as the specification's store, and `n` writers, one transaction each, every boundary of a writer as the commit loop leaves it, under P1 to P3 and with fresh transaction ids and data files | the logs have a schedule that is a behavior of the distributed specification (`protocol/Delta/dist.rs`); it ends in a state that satisfies the distributed invariant and whose writers are the writers' logs replayed; the store's log there is the log of a run of the commit model, the model's invariant holds of it, the table's ghost log refines the model (`table_refines`), and `Committed(v)` told by a writer names its version, `Conflict` means it is in no version |

The model's invariant (`inv`, `src/protocol/Delta/safety.rs`) gives P1, P2, P4, P5 and P5b of `spec.md` §4: one
history, each transaction in at most one version; reports agree with the history; a writer commits only above a
protocol it supports; no version adds and removes the same file; every Remove names a live file. A writer that
tells `Unknown` (any error that is not a conflict verdict) is promised nothing beyond P1. Safety only: nothing
says a commit ever succeeds.

No statement in the tree starts from `n` calls of `into_future_entry` and ends at the run theorem's conclusion.
The run theorem takes each writer's sequence of boundary points as a premise (`w_run_ok`: a fresh log, `w_bound`
at every point, growth between them). `lemma_coupled_bound` and `lemma_put_bound` show that the points the
loop passes (its coupling, and the point between a record and its PUT) are such boundaries; no theorem calls
them, and the sequence is assembled by hand.

P3 (serializable writes) is not in either conclusion. It is a theorem of the specification over row content
(`theorem_p3`, `theorem_p3_si`, `src/protocol/Delta/content.rs`), from `inv` and two hypotheses about content
(D13). It applies to the final state of the run theorem through `inv`; no theorem of the port restates it, and
the port has no notion of a row.

The claim is about the port: the code in `src/ports/deltars/`, which carries three fixes (`fixes.md`, marked
`[fix D1]` to `[fix D3]`). By `fixes.md` the pin's code does not verify: `scripts/deltars/negative_controls.py` undoes
each fix and Verus rejects a named obligation (not rerun for this document). That the port behaves as upstream
delta-rs with the three patches is not part of the claim; the evidence is separate (`port-audit.md`, the witnesses
rerun as regression tests on the patched upstream tree, `perf.md`).

| | What it is | Who answers for it | If it is wrong |
|---|---|---|---|
| **Trusted computing base** (§2) | statements nobody checks mechanically: the tools, the library, how a PUT and an answer are read, the contracts written for the store, the snapshot replay, DataFusion and the JSON codec, the port's unverified functions | us | a theorem may be false of the running code, and nothing reports it |
| **External contracts** (§3) | what the verified commit path needs from the object store, the other writers, the code that prepares a commit, and the application | whoever owns the component | the theorems do not apply to that run; the verified code is not at fault |
| **Scope** (§4) | what the theorems do not reach | nobody: it is a limit | nothing false is claimed |

## 2. The trusted computing base

| # | Item | Size | How it is checked |
|---|---|---|---|
| T1 | The tools: Verus, Z3, rustc, and the axioms of Verus's standard library | not ours | not by us |
| T2 | The common library's visible definitions (contracts, log rules, the composition and run statements) | 102 / 483 (the count of the raft-rs index) | read once, shared by the cases |
| T3 | The message readings: how a PUT handed to the store, an answer of the store and the commit's result read as the specification's messages | 35 definitions / 167 lines | read per case; this is the bridge from real I/O to the model |
| T4 | Platform contracts: std operations Verus has no contract for, the trusted table axioms, and the code outside the port that the commit path calls (object store, log store, snapshot replay, DataFusion, JSON codec) | 60 items, and 7 shared axioms | each states the behaviour of code outside the port; read (below) |
| T5 | Code of the port that is not verified | 18 functions, and the code outside `verus!` | read (below) |
| T6 | Facts assumed inside verified code | 2 | read (below) |

The search finds 117 items in the port. T4, T5 and T6 are 84 of them (60, 18 and 6: the two facts of T6 and
the four uninterpreted functions they are about). The other 33 carry no claim: 30 opaque type shells
(`external_type_specification`), and three `assume_specification`s with no `ensures` (`DynError::new`,
`SessionContext::new`, `SessionContext::state`). The specification's files hold no trust annotation but the
uninterpreted `row_of` of `content.rs` (which rows a file holds; no axiom).

**T3.** The specification's messages are `Put { from, v, d }` (a writer asks the store to make commit `d`
version `v`) and `Hist { to, h }` (the store hands a writer a prefix of its log). What the code hands the store
is a path and bytes; what it gets back is an answer and, by the store's contract, a longer known history of
bytes. The readings:

- `put_msg`, `puts_sent`, `put_view`: a recorded PUT (the history below its version, and its bytes) as the
  request `Put`: the version is that history's length, the commit is the bytes read by `dc`.
- `ans_msg`, `ans_msgs`, `rx_reads`: an answer of the store (`SAns`: a read, a replay, a listing, a PUT's
  answer, or the snapshot the commit was prepared against) as `Hist`: the history the writer knows after it,
  read by `dh`. The kind of the answer is not read.
- `dc`, `dh` and what they reach: `abs_commit` (`coupling/history.rs`) reads a commit's bytes as the model's
  commit, through the uninterpreted `decode` (the actions of the bytes) and `owner` (the `txnId`), the action
  views of `coupling/views.rs`, and the identities `file_id`, `app_int`, `proto_id`, `meta_id`.
- `report_of`: the commit's result as the outcome told: a success is `Committed` at its version, a
  commit-conflict or exhausted-retries error is `Conflict`, any other error is `Unknown`.
- `sent_rec`, `recv_rec` (`protocol/Delta/dist_log.rs`): the sends and receipts the log names, which the
  records are compared with.

Not in the TCB: the writer's view of its node. The writer keeps none of the node's state (`wview` is the
replay, every tie is `true`; `coupling.md` §6); the claim reads the real system through the PUTs, the answers
and the result only.

**T4 by group.**

| Group | Items / lines | What it says |
|---|---|---|
| std and vstd gaps | 11 / 32 | `<[T]>::to_vec`, `Option::as_deref` (with the uninterpreted `spec_as_deref`); `slice::from_ref` and `Arc::as_ref`, compiled only in the stand-alone build (`cfg(deltars_standalone)`); `String` and `TableFeature` obey vstd's hash-table key model (2 axioms); a clone of `Bytes`, `Expr`, `Metadata`, `EagerSnapshot` is the value |
| table well-formedness | 7 axioms of `src/ports/hash_wf.rs`, shared | every hash table is well formed, a key type that obeys the key model has `==` by value, a cloned table's elements equal the originals (`docs/dev/verus-2026-12.md`). The group `group_tables_wf` is enabled in two modules of this port: `kernel/protocol_ext.rs` and `kernel/transaction/conflict_checker.rs` |
| object store and log store | 11 / 41 | `host_put_opts` (the conditional PUT: D7), `host_read_commit_entry` (D9), `host_get_latest_version` (D8); the bytes of a payload and the version a commit path names (`payload_bytes`, `uri_version`, `PutPayload::from`, `commit_uri_from_version`); four functions with no contract (`object_store`, `committer`, and the `TmpCommit` strategy's rename and delete, not reachable under the gate) |
| snapshot replay (delta-kernel) | 24 / 70 | `host_snapshot_try_new`, `host_snapshot_update`: the snapshot at `v` replays versions 0..=`v` of the history the writer then knows (D10); eight uninterpreted functions (a snapshot's version, the history prefix each snapshot object replays, the replay's files, the properties a Metadata action configures, the protocol of an empty table); twelve accessors, seven with a contract (the object's prefix, or the replay's files, protocol and table properties) and five with none; `Metadata::partition_columns`, no contract; `axiom_table_files`: the replay's files are the model's live files, each an Add of some version |
| DataFusion | 7 / 17 | a parsed predicate is a function of its string (`parse_expr`); the files a predicate may match include every file it matches (`axiom_matching_files`, `files_matching_predicate`); an empty answer of `predicate_matches` means no file matches (D11) |
| JSON codec | 7 / 27 | `get_actions` returns `decode(bytes)`; `own_entry` compares the `txnId` of two commits (`owner`; the host part of finding D1's fix); rewriting the retry count keeps the `txnId` and the action views; `CommitData::new` and `get_bytes` have no contract (D12) |

Every function of the last four groups is a stand-in: its body in the port is `unimplemented!`, and in a build of
delta-rs with the ported files the upstream function runs in its place. What is trusted is the contract written for
it, and that upstream's function meets it. Since DL8 and DL10 (`roadmap.md` §10, §12) the calls that cross the store
are verified wrappers around these stand-ins (`put_opts`, `read_commit_entry`, `get_latest_version`,
`EagerSnapshot::try_new` and `update`): the wrapper extends the I/O record, the stand-in states the answer and how
the known history grows (`view_grows`, `grows_except`).

**T5 by group.**

| Group | Functions / body lines | What it is |
|---|---|---|
| derived `Clone`, written out | 11 / 56 | `Action` and six action types (`kernel/models.rs`; six forward to field-wise helpers outside `verus!`), `TableFeature` (32 lines) and `Protocol` in the delta-kernel shim, `PutOptions`, `CommitOrBytes`. Each is trusted for `r == *self` |
| the checker's helpers | 5 / 22 | `newly_enabled_features` (12: a `HashSet` difference; trusted for "empty exactly when the winning commit's features are among the current ones", which the protocol rule reads); `sort_strings` (keeps the length); three message formatters with no contract |
| the committer's helpers | 2 / 13 | `put_options` (a `static OnceLock`; trusted for `mode is Create`), `payload_mismatch` (an error message) |

Unverified code that the search does not list, because it is outside the `verus!` blocks:

- **The protocol checker** (`kernel/transaction/protocol.rs`, carried from upstream, a file of 356 lines). No verified
  function calls it: upstream calls it in the preparation step, which is not in the port (§4).
- **The glue** `IntoFuture::into_future`, compiled in ordinary builds only. It calls `into_future_entry` with
  two `Ghost::assume_new()` arguments: the history the commit was prepared against and the writer's index.
  Nothing checks `entry_ok` there; it is the host's contract (D5, D6).
- The `Display` impls, the `Committer` trait declaration, `TableReference`, `DynError`, the tracing shim.

**T6.** There is no `assume` in the port. Of the six `admit`s, each the body of a named axiom, four are in T4.
The other two: `axiom_file_id_injective` and `axiom_app_int_injective` (`coupling/checker.rs`): distinct paths
are distinct files of the model, distinct application ids distinct ids. `file_id`, `app_int`, `proto_id` and
`meta_id` are uninterpreted; the last two carry no axiom. `file_id` reads a file's path only (§4).

**Size in lines: 240.** By `trust_loc.py deltars --own`, which splits by file. The bodies of the unverified
functions in the port's own files, the code that runs and that Verus does not check, are 54 lines in 18
functions. The external APIs particular to this case, the items of the six files that stand for delta-kernel,
the object store, the log store, the snapshot replay and DataFusion (`shims/delta_kernel.rs`,
`shims/object_store.rs`, `kernel/snapshot.rs`, `delta_datafusion.rs`, `kernel/transaction/state.rs`,
`logstore/mod.rs`), are 186 lines in 46 items (119 statement lines, 67 body lines). Not counted: the
specifications of std operations that every case needs (`shims/glue.rs`, `shims/mod.rs`), here 26 lines in 11
items; the seven shared table axioms; and the statements of the port's own unverified functions (signatures,
`requires`, `ensures`). With everything counted, the 117 items come to 219 statement lines and 121 body
lines. Blank lines, comment lines and lines holding only a brace are not counted; code outside the `verus!`
blocks is not in the count. In the VIR dump the port has 194 executable functions, 48 of them with an
`external_body`.

The groups of the two tables above place the same items one by one, and their sums differ a little from the
split by file: 91 body lines of own functions and 155 lines of external APIs, 246 together. Three kinds of
item account for the difference. The written-out clones in the stand-in files (`TableFeature`, `Protocol`,
`PutOptions`, `CommitOrBytes`) are own code that the split by file counts as API, with their statements. The
four JSON stand-ins of `kernel/transaction/mod.rs` are API that it counts as own bodies. And the statements
in `coupling/` (`decode`, `owner`, `axiom_table_files` and the like) are in files of the port, so the split
by file leaves them out. The row of the table is the script's figure.

## 3. External contracts

An external contract is something the verified commit path cannot check and somebody else must keep. There are
thirteen. D1 to D4 are the premises of `theorem_exec_delta` (`d_exec_pre`); D5 and D6 are the entry contract
`entry_ok`; D7 to D12 are the `ensures` of the stand-ins of T4, against which the loop is verified; D13 is the
hypothesis of P3. (`findings.md` and `fixes.md` number the bugs D1 to D3; here those are "finding D1" to
"finding D3", and D1 to D13 are the duties.)

| # | Duty | Owed by | Formal statement |
|---|---|---|---|
| D1 | The store is a put-if-absent register per version: a request lands when it is for the next version and is refused otherwise; a read is served a prefix of the log; one request at a time | the object store | `store_ok`: the store's log certified as the specification's store (`Land`, `Refuse`, `Serve`), `node_ok`, `timing_ok` |
| D2 | Every request the store handles was issued by one of the run's writers, and every answer a writer is handed was served by the store, in both cases by a call that had returned before (P2, P3) | whoever operates the table; the network | `net_ok` over the PUT record read by `put_msg` and the answers read by `ans_msg` |
| D3 | A writer is one transaction, committed once; its calls do not overlap (P1); its log starts empty and every boundary is one the loop leaves | the application; by hand (§1) | `w_run_ok`: `timing_ok`, `w_bound`, `w_call` |
| D4 | Transaction ids are distinct, and so are the data files of distinct writers | the code that prepares a commit | `dcfg_ok`; at the entry, `absent(h0, txn_owner)` |
| D5 | The configuration: `max_retries < usize::MAX - 1`, the conditional-put committer, the commit handed over as bytes | the application, the log store | `gate_ok` in `entry_ok` |
| D6 | The preparation against the history `h0`: the read snapshot replays `h0` up to the read version; the transaction removes only files live there, and the files it names as read are live there; one action per file; a creator writes Metadata and Protocol; the table is not set to snapshot isolation; an `isBlindAppend` claim is true; the bytes are the actions' JSON | the operation that builds the commit; the application for `isBlindAppend` | `prepared(h0)` in `entry_ok`: the snapshot clause, `prepared_ok`, `views_eq` |
| D7 | A conditional PUT's answer: `Ok` means this payload is that version; `AlreadyExists` means the version is taken, possibly by this request; on any answer the transaction's bytes appear only at the version put | the object store and its client | `host_put_opts`: `view_grows` and the two answer clauses |
| D8 | A listing returns a version at or above the one asked from, below `u64::MAX`, and fewer than 2^31 versions ahead | the log store | `host_get_latest_version` |
| D9 | A read returns that version's bytes; a version the writer knows to exist is never missing; a read error is not a conflict verdict | the log store | `host_read_commit_entry` |
| D10 | The snapshot at `v` is the replay of versions 0..=`v`: its files are the live files, its protocol and properties those of the last Protocol and Metadata actions | delta-kernel's replay | `host_snapshot_try_new`, `host_snapshot_update`, `axiom_table_files`, the accessors of `kernel/snapshot.rs` |
| D11 | Predicate evaluation: parsing is a function of the predicate string; pruning leaves out no file the predicate matches | DataFusion | `parse_expr`, `axiom_matching_files`, `predicate_matches` |
| D12 | The codec: decoding is a function of the bytes; a commit carries its transaction's `txnId`, and the retry-count rewrite keeps it and the actions | delta-rs's JSON code (`get_actions`, `CommitData`) | `decode`, `owner`, `own_entry`, `update_retry_count_in_bytes` |
| D13 | Content, for P3 only: a commit's actions without `dataChange` move rows and do not change them; a predicate's files include every file holding a row it selects | every writer; DataFusion | `reorg_ok`, `covers`, hypotheses of `theorem_p3` |

The list was made from `d_exec_pre`, from `entry_ok` and what it unfolds to, and from every `ensures` of the 49
items of T4's last four groups. Not contracts:

- **The rely on other writers' versions** (each removes live files, adds new ones, one Add per file) is not
  assumed of the run: the distributed invariant proves it by induction over versions, every version being a
  verified writer's request (D2). In the per-commit statement it is the hypothesis of `lands`.
- **`wl_coupled`** in the contract of `into_future_body` is the writer's own invariant; `into_future_entry`
  establishes it (`lemma_wl_fresh`).
- **`put_recorded`**, required by `put_opts` and `FileSystemCommitter::commit`, is the send rule; the loop
  discharges it at both PUTs.

**The store is in the proof twice.** D1 and D2 state it as a node of the specification, for the composition;
D7 to D10 state what each call tells the writer, for the loop. No statement in the tree derives one from the
other. What connects them is D2's second half: every answer the wrappers recorded, read as the history the
writer then knows, is a prefix the store served. A store call whose contract (D7 to D10) let the known history
grow by a version the store never held would break D2, not the loop's proof.

**D2 closes the world.** Every version of the table is the request of a writer of the run, and every writer of
the run is the verified loop. A table that another client writes to (Spark, an earlier delta-rs, the
`TmpCommit` strategy) is outside the run theorem. The per-commit statement does not need D2: it holds against
any other writers, with the rely as a hypothesis of what it guarantees.

**D4 and D12 carry the fix of finding D1.** The read-back on `AlreadyExists` compares `txnId`s. That each
transaction's commitInfo carries a fresh one is the host part of the fix (`CommitData::new`, `fixes.md`); the port states it
as `absent(h0, txn_owner)` and `owner`, and verifies neither.

**D6 and `isBlindAppend`.** delta-rs copies the flag from the application's commit metadata and never computes
it (`findings.md` O1). The model admits only true claims, so a commit marked blind that read data is outside
both statements.

**D8 as stated.** `coupling.md` §1 and `roadmap.md` §2 describe the listing's contract as "a version between
the one asked from and the true latest". The contract in the code has no upper bound by the history: the loop
learns that the listed versions exist by reading them.

**D9 and log cleanup.** delta-rs's log cleanup and VACUUM delete old commit files. The proof uses "never
missing" only for the read-back of the version just put; where the loop reads a version it missed, a missing
one stops it with an error that is not a verdict (`coupling.md` §4, scope 3a).

**Which statement needs which.** The per-commit statement needs D5 to D12 and the second half of D4. The run
theorem needs D1 to D4 and the writers' boundaries, which the per-commit proof supplies by hand. P3 needs D13
on top of the run theorem.

## 4. Scope

Not assumptions: places the theorems do not reach.

- The commit path only: the retry loop, the conflict checker, the committer. Not the operations that build a
  commit (write, merge, delete, optimize), not `PreCommit` and the preparation step with its protocol check,
  not the post-commit hooks (checkpoint, log cleanup), not VACUUM, not catalog-managed commits.
- The conditional-put strategy with the commit as bytes (D5). The `TmpCommit` strategy's arms are in the port
  and not reachable under the gate.
- The `datafusion` feature on, `nanosecond-timestamps` off; the other `cfg` branches are carried and not
  verified (`port-audit.md` §2, DT0).
- P4 says less than its name. The model's transaction supports, by construction, the protocol at its read
  version (`abs_supports`). Whether this build of delta-rs supports the table's protocol is the protocol
  checker's answer in the preparation step, outside the port (T5).
- A file's identity is its path (`file_id`). `spec.md` and `coupling.md` §2 give the key as path and deletion
  vector; the deletion vector is opaque in the port and not part of the identity.
- `PostCommit`'s other fields (the data, the metrics, the snapshot handed back) are not tied to the
  specification; the outcome told is the version or the verdict.
- A writer that tells `Unknown`: its commit may or may not be in the log (P1 still holds).
- No statement about what a reader of the table sees. The claim is about the log's versions and the reports.
- No liveness: nothing says a commit succeeds, or that the loop's retries suffice.

## 5. Where the numbers come from

All from the tree at `2e7ee9f9`.

- The sizes: `python3 scripts/locality/paper_table.py`, the `delta-rs` entry (specification `model.rs`,
  `dist.rs`, `mod.rs`; safety `safety.rs`, `content.rs`, `live.rs`; instance `ghost_log.rs`, `compose.rs`,
  `dist_log.rs`, `dist_compose.rs`; proof modules `coupling/**`). The script's own "trusted" and "ported,
  unverified" columns are other quantities and were not used.
- The trusted items: `python3 scripts/locality/trust_loc.py deltars --items` (one line per item with its
  statement and body lines) and `python3 scripts/locality/trust_loc.py deltars` (117 items, 219 statement
  lines, 121 body lines, by kind). "Size in lines" is `python3 scripts/locality/trust_loc.py deltars --own -v` (own bodies 54 lines in 18
  functions, case-specific external APIs 186 lines in 46 items, together 240; common specifications 26 lines
  in 11 items). The groups of §2 and their sums were computed for this document from the item list; there is
  no placement script or manifest for this port.
- The I/O wrappers: `python3 scripts/locality/trust_loc.py deltars --io` (7 wrappers, 14 lines), over the
  `deltars` entry of `scripts/io_boundary_lint.py`: `put_opts`, `read_commit_entry`, `get_latest_version`,
  `try_new`, `update`, `into_future_entry`, `wl_finish`.
- T3: `python3 scripts/locality/message_views.py funcs.json delta-rs -v`, over a VIR dump of the tree
  (`scripts/locality/parse_vir.py`). The roots are `puts_sent`, `ans_msgs`, `put_msg`, `ans_msg`, `put_view`,
  `rx_reads`, `report_of`, `sent_rec`, `recv_rec`, kept inside `src/ports/deltars/` and
  `src/protocol/Delta/dist_log.rs`; the closure has 35 definitions and 167 lines. The theorem's comparison
  predicates (`io_le`, `recvs_answered`, `answered`, `wire_dst`) are not readings and are not roots.
- 194 / 48: the executable functions of the port in the VIR dump, and those with an `external_body`.
- T2 is the raft-rs index's count of the library.
- The two modules that enable `group_tables_wf`: `grep -rn group_tables_wf src/ports/deltars`.

There is no generated audit index for delta-rs on this tree (`scripts/locality/audit_deltars.py` predates the
I/O records and was not run). From reading, not from a tool: the thirteen duties and their sources, the
placement of the 117 items, what T5's functions are trusted for, the scope.

Not done:

- The bodies of the 18 unverified functions were not compared with their contracts one by one.
- The contracts of D7 to D12 were not compared with the upstream functions they stand for (`object_store`
  0.13.2, delta-kernel's replay, DataFusion's pruning, the JSON code). `findings.md`, finding D1, records the one
  comparison that was made: what `AlreadyExists` can mean under `object_store`'s retries.
- The assembly of a writer's boundary points into `w_run_ok` (§1) is not a theorem.
- The verbatim share of the port was not recomputed after DL7 to DL10 (82.4% at DL2, `port-audit.md` §3).
- The fork used in `perf.md` was not regenerated after DL7; `roadmap.md` §9.1 (d) says what its generator
  lacks.
- Nothing was re-verified for this document: the last whole-crate result is the gate's, not this summary's.
