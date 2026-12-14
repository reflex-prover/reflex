# delta-rs: the coupling (DL2)

The plan for DL2 (`roadmap.md` §7), written before the work and updated as it lands. It covers how the ported
commit path (`src/ports/deltars`) refines the Delta commit spec (`src/protocol/Delta`, `spec.md`).

## 1. Shape

Writers never talk to each other; they share only the object store, which is the environment. The proof therefore
has three layers:

1. **The store's history** (host contract, gate class 2). The store holds a ghost history: a sequence of entries,
   each the transaction that put it and its commit. Each store call relates its answer to the history:
   - `put_opts(v, p)` with `Create`:
     - `Ok` means this call appended `p` at `v`, and `v` was the length of the history.
     - `AlreadyExists` means the history is longer than `v`. Each call also returns a ghost `landed` bit that the
       code cannot observe: if set, this call appended `p` at `v`. This is D1's ambiguity, stated as the contract
       allows.
     - Any other error means the same as `AlreadyExists` without the length fact.
   - `read_commit_entry(k)` returns the encoding of entry k (`get_actions` decodes it, trusted).
   - `get_latest_version(c)` returns a version between `c` and the true latest.
   - `EagerSnapshot` at version v exposes the replay of entries 0..v: `live(log, v+1)`, `meta_at` and `proto_at`.
2. **The writer** (verified code). A transaction's ghost record holds:
   - its spec transaction `abs(t)`: read version, predicate extension, actions as file sets, isolation, supported
     protocols;
   - what the writer has done so far.

   The obligations are the spec's guards, at the code points where the effects happen:
   - **At every put of t's commit:** t is in no entry of the history. This is `commit`'s `phase = Prepared`, the
     at-most-once rule.
   - **When a put lands:** no entry after `abs(t).read` conflicts with `abs(t)`: `no_conflict(history, abs(t))`.
     The loop discharges it from the checks it ran on the entries it read, and from the store contract for the rest:
     a landing put found `v == len`, and every entry below v that the loop did not read lies at or below the
     snapshot it checked from.
   - **At every report:** `Ok(v)` means entry v is t; `CommitConflict` means t is in no entry. This is P2.
3. **The composition** (spec lemma, LogRefines). A history whose every entry k is `commit_of(t, abs(t))` for a
   transaction prepared with `txn_ok`, with `no_conflict(history[..k], abs(t))` and each transaction at most once,
   is the log of a run of the spec (`next*` from `init`). Together with the writers' reports, the reports are that
   run's `respond` steps.

## 2. Abstraction (StateMatch)

| Concrete | Spec | How |
|---|---|---|
| `Add.path`, `Remove.path` (+ deletion vector) | file id `int` | `file_id`: the path's characters as one integer (`seq_id`), injective by `lemma_seq_id_injective` |
| `Vec<Action>` of a commit | `Commit` | `adds = {file_id(a.path) ↦ a.data_change}`, likewise `removes`; `meta`/`proto` from the Metadata/Protocol actions; `app` from the `Txn` app ids; `blind` from `commitInfo.isBlindAppend` |
| `TransactionInfo` | `Txn` | `read` = the snapshot's version; `pred` = the predicate's extension (DataFusion contract: `predicate_matches` and `files_matching_predicate` return at least the matching files); `whole` = `read_whole_table`; `iso` = the checker's isolation level; `supports` = the protocols no stronger than the one at `read` (versions and features), which is what `check_protocol_compatibility` compares |
| `EagerSnapshot` at v | the table after v+1 entries | the replay contract |

## 3. Where the bugs appear

| Bug | Obligation that fails on the unfixed port |
|---|---|
| D1 | The put of the retry: after `AlreadyExists` with an unknown `landed`, "t is in no entry" is not provable. W4: the report `CommitConflict` needs "t in no entry" as well |
| D2 | A landing put of a creator: `no_conflict` over entries 0..v, but the loop checked none of them |
| D3 | The checker's soundness: `Ok` must imply `!conflict(log, abs(t), abs(w))`, but the remove-vs-remove check skips Removes with `dataChange = false`, which the spec rule counts |

The fixes of DL4 are what make these obligations provable:
- **D1:** read entry v back on `AlreadyExists`; if it is this transaction's, report `Committed(v)`. This needs the
  payload to identify the transaction (`commitInfo.txnId`).
- **D2:** check entries 0..latest after losing version 0.
- **D3:** count every Remove in the remove-vs-remove check, as Spark and upstream's PR #4943 do. The read-vs-remove
  check keeps the filter, and so does the spec's rule (decision B, `fixes.md`).

## 4. Status

**Step 2 (checker soundness) landed, 2026-11-04.** 128 verified, 0 errors, no auto-chosen triggers, stand-alone and
in the full crate. The pieces:
- **Each of the six checks has a proved postcondition** stating what it checks over the transaction's and the winning
  commit's actions (`conflict_checker.rs`). `check_conflicts` ensures their conjunction `facts(check_in, false)`
  (`coupling/checker.rs`).
- **Host views the checks read:**
  - the read set (`crs_files`, `matching_files`);
  - the read snapshot's protocol (`crs_protocol`);
  - DataFusion's predicate extension (`expr_matches`, with the contract that an empty `predicate_matches` means no
    file matches);
  - the winning commit's views (`removes_of`, `adds_of`, `metadatas_of`, `protocols_of`, `app_ids_of`).
- **`lemma_checker_sound`.** From `facts(c, true)`, where the remove-vs-remove check counts every Remove, and the
  abstraction (`commit_rel`, `txn_rel`: file ids by path, app ids, protocols, with the predicate and the supported
  protocols constrained on the winning commit's files and protocols), it derives `!model::conflict(log, t, w)`.
- **`lemma_d3`.** The pin's facts `facts(c, false)` hold for a winning commit whose only action is a Remove with
  `dataChange = false` of a file the transaction also removes, while `model::conflict` holds. D3 is thus a theorem
  about the verified code's own postcondition, not only a test. (Before decision B the lemma used a file the
  transaction read; that rule now counts only Removes with `dataChange`.)

Trusted additions of the step:
- `file_id` and `app_int` injective: axioms at this step; proved since 2026-12-14 from an encoding of the
  characters, with `axiom_string_view_injective` (a `String` is its characters) the one trusted statement left;
- `newly_enabled_features` (`external_body`: a `HashSet` difference, specified);
- `Clone` of the action types (`r == *self`);
- the host views above.

**Step 3 is done on the fixed port (decided 2026-11-04).** The pin's D1, D2 and D3 obligations cannot be discharged, and
the gate needs a verifying branch. So the loop is proved on the port with the three fixes, which are DL4's, recorded in
`fixes.md`. The pin's failures are kept in two forms:
- verified counterexample lemmas: `lemma_d3` exists, and lemmas for D1 and D2 will follow;
- a negative-control script that verifies the unfixed variant and shows the failing obligations.

Two design points:
- **The store is a ghost `StoreView`.** It holds the entries' bytes and the writer's transaction id, and is passed by
  `&mut` to the calls that touch the store. Each call's contract lets the history grow by entries that are not this
  transaction's, except at the version this call puts. Verus 0.2026.10.18 rejects `Tracked(..)` patterns on async
  parameters, so the view is an ordinary struct of `Ghost` fields, zero-sized at run time.
- **D1's fix compares transaction ids, not bytes.** A retry rewrites `num_retries` in the bytes, and a stale listing
  can make the loop attempt a version twice, so equal bytes is the wrong test. `owner(bytes)` is the commitInfo's
  `txnId`. `CommitData::new` puts a fresh id there, which is the fix's host part.

**Step 3a landed, 2026-11-04 (`5861d6ec`): at most once and P2, with D1's and D2's fixes.** 131 verified, 0 errors.
- `into_future_body` ensures: `Ok(v)` means version v is the transaction's and no other is (`mine_at`); a conflict or
  exhausted-retries error means it is in no version (`absent`).
- Each put is preceded by `absent`, the spec's `phase = Prepared`.

**Negative control** (`scripts/deltars/negative_controls.py d1`). With D1's read-back removed (the pin's code), Verus
rejects one obligation: the loop invariant `absent(sv.h@, sv.me@)` at the end of the body. After `AlreadyExists` the loop
cannot show the transaction is not already in the history, and the next iteration's put would need it.

**D3's fix landed, 2026-11-04**: every Remove counts in the remove-vs-remove check, and `check_conflicts` ensures
`facts(check_in, true)`; 131 verified, 0 errors, no auto-chosen triggers. The read-vs-remove check is the pin's code
(user decision B, `fixes.md`): the spec's rule counts only Removes with `dataChange`, `facts` does the same in that
clause, and `commit_rel` carries the `dataChange` flags. Negative control `d3`: putting the filter back into the
remove-vs-remove check makes Verus reject that loop's invariant (`conflict_checker.rs:895`).
In the full crate, the changed modules (`--verify-module` for the checker, the store view, the loop, the committer
and the spec) give 96 verified, 0 errors. Step 3a had been checked stand-alone only; the full crate's default
mut-ref style also needs `deprecated_postcondition_mut_ref_style(false)` on the committer's `commit` and on
`commit_with_retries`, added with this change.

**Step 3b landed, 2026-11-04: the landing obligation.** 167 verified, 0 errors, no auto-chosen triggers, stand-alone
and in the full crate (all 35 delta-rs modules). `into_future_body` now also ensures `landed_ok`: when it returns
`Ok(v)`, `model::no_conflict` holds for the spec log of versions 0..v-1 and the spec transaction `abs_txn`. The pieces:
- **The history as a spec log** (`coupling/history.rs`). Each version's bytes decode to actions (`decode`, which
  `get_actions` returns). `abs_commit` builds the spec commit and satisfies the checker's `commit_rel`
  (`lemma_abs_commit_rel`); `abs_log` maps it over the history.
- **The record of the checks** (`coupling/landing.rs`). `check_ok_at(K, h, s, k)` holds when version k passed a
  check against the snapshot after versions 0..=s: the checker's `facts`, with the snapshot's protocol no stronger
  than the one at r0. `K` holds the loop's fixed inputs (`txn_in_of`). `checked(K, h, k)` holds when some s works.
  - Loop invariant: every version in r0+1..=snapshot is `checked`, and the snapshot replays the history's prefix
    (`snap_h`).
  - Every point where the history grows re-establishes the invariant with `lemma_grow`.
- **The spec transaction, fixed at the landing version** (the spec's sets are finite):
  - its predicate is the files of versions below v that DataFusion's predicate matches, or the files OPTIMIZE names
    as read, plus the transaction's own removes;
  - its supported protocols are those of versions below v no stronger than the one at r0.
- **`lemma_landing`.** For each version k, `txn_rel` holds (`lemma_txn_rel_at`), and `lemma_checker_sound` gives
  `!conflict`. An empty version, the only one for which the checker downgrades to snapshot isolation (`ensures` of
  `can_downgrade_to_snapshot_isolation`), conflicts with nothing.
- **Read coverage under decision B.** A check at k reads the files live at s, not at r0. A read file that a version
  in r0+1..=s removed without dataChange is not among them, and version k cannot remove it again:
  - the rely says that every version removes only live files and adds only new ones;
  - `lemma_removed_once` in `src/protocol/Delta/live.rs` turns this into "no second Remove of the file".

  `txn_rel`'s coverage clause is weakened to match. It now covers only the files the winning commit removes with
  dataChange and the transaction does not remove itself; the remove-vs-remove fact covers the rest.
- **Creators.** A creator read no table: its r0 is -1, and its obligation is `no_conflict` over every version before
  its own. The fixed port lands a creator only at version 0.

Trusted additions of the step (host contracts, gate class 2):
- **The rely on other writers' versions** (`env_ok`): P5b, new Adds, one Add per file. `grows_except` carried it.
  Step 3c removed it from the store contract and proves it (below).
- **Decode and replay:**
  - `get_actions` returns `decode(bytes)`;
  - the snapshot calls expose the history prefix they replay (`snap_h`, `crs_h`, ...);
  - the replay's files are the spec log's live files, each an Add of a version (`axiom_table_files`);
  - the protocol and table properties are those of the last Protocol and Metadata actions.
- **DataFusion:**
  - the matching files include every file the predicate matches (`axiom_matching_files`);
  - a parsed predicate is a function of its string (`parse_expr`). It also depends on the schema, but no passing
    check lets Metadata through, so the schema is fixed.
- **The preparation** (`PreparedCommit::prepared`):
  - the read snapshot replays versions 0..=r0 of the store;
  - the transaction removes files live at r0;
  - the files OPTIMIZE names as read are live at r0.
- **std:** `Option::as_deref` is a function of its argument (`spec_as_deref`).
- **Scope (3a, recorded 2026-11-04): the log only grows.** delta-rs's log cleanup (`cleanup_expired_logs_for`, a
  post-commit hook) and VACUUM delete commit files older than the retention below a checkpoint. The store contract
  (`read_commit_entry`: a version below the history's length is never missing) does not hold for them. The proof
  uses that clause only for the read-back of the version just put, which cleanup never reaches. Where the loop reads
  a missed version, a missing one stops it with a non-definitive error.

Negative controls (`scripts/deltars/negative_controls.py`). Each fails at exactly one obligation:

| Control | What it undoes | Verus rejects |
|---|---|---|
| `d1` | D1's read-back | `absent` at the end of the loop body |
| `d2` | D2's fix: the pin continues into the loop with a snapshot at the latest version | the loop-entry invariant that every version after r0 = -1 up to the snapshot is checked; versions 0..latest never were |
| `d3` | D3's fix | the remove-vs-remove loop invariant |
| `nocheck` | the conflict check (vacuity): every version is accepted unchecked | the assertion that the version is `checked` |

**Step 3c landed, 2026-11-04: the composition (LogRefines) and the put record (IOMatch).** 189 verified, 0 errors.
- **The spec side** (`src/protocol/Delta/compose.rs`):
  - `landed(log, k, t)` means version k is `commit_of(id, t)`, t satisfies at k what `txn_ok` asks at preparation,
    and the commit guard `no_conflict` holds over the versions before k.
  - `theorem_compose`: a log whose every version is landed, with distinct owners and fresh Adds, is the log of a
    behaviour of the spec (`run_of`, `is_run`: each transaction prepared right before its commit). Its final state
    satisfies `inv`, so P1, P2, P4 and P5 hold of it.
  - `lemma_landed_removes_live`: a landed version removes only live files (P5b).
- **The commit's `isBlindAppend` is a claim.** It is the transaction's field `blind`, and `txn_ok` asks that it be
  true. Spark computes the flag. delta-rs never does: it copies the application's commit metadata and leaves the
  flag unset otherwise (`findings.md`, O1).
- **The writer's guarantee, for every outcome.** Before each put, the loop proves `lands(K, h.take(v), b)` for the
  bytes `b` it puts (`lemma_lands`): if the versions below v satisfy the rely, then `b` at v is a landed commit of
  the spec transaction, with one Add per file, and with a Protocol if v = 0. The rely is now an explicit hypothesis
  on the versions below, not a store contract. A writer's version is a landed commit whatever the writer reports;
  this matters when a put lands and the read-back fails. **At the write itself (SB-4, 2026-11-14):** the guarantee is
  a precondition of `FileSystemCommitter::commit` and of the store's `put_opts` (a ghost argument names the
  transaction), so it is checked where the bytes leave, not only where the loop returns: an execution that put and
  did not return, a dropped future included, wrote only a commit its transaction may land.
  **Since DL7 (2026-11-17)** the precondition is `put_recorded`: the request stands in the writer's ghost log as its
  last segment's send, and the log's handle admits a send only in a segment certified as the writer's `Attempt`
  (`lands` is what certifies it). The guarantee at the write is the same; it is now a fact about the log
  (`roadmap.md` §9.1).
- **The put record (IOMatch, the output half).** A PUT can land after the call that issued it returned (a request
  delayed in the network), so the store view records every put: the history below its version, and its bytes
  (`StoreView::puts`, kept by `grows_except`). `into_future_body` ensures `writer_ok`:
  - every put carries the guarantee and the writer's id (`puts_ok`);
  - every put but the last was lost, its version another writer's (`put_lost`);
  - after a conflict verdict every put was lost, so no delayed put can land;
  - `Ok(v)` names the last put's version.
- **The composition** (`coupling/dist_bridge.rs`, `theorem_exec_delta`; since DL7, 2026-11-17). The writers'
  ghost logs and the store's are composed by the library into a behavior of the distributed spec
  (`protocol/Delta/dist.rs`). The store is one certified node (its contract, gate class 2), the network's premises
  are P1 to P3, and transaction ids and data file paths are fresh (`dcfg_ok`). From the distributed invariant:
  - owners are distinct (P1), because a writer attempts again only when every earlier request is lost;
  - every version is landed, so the store's spec log is the log of a spec behaviour satisfying `inv`;
  - every report agrees with it: `Committed(v)` is the writer's version, and after `Conflict` the writer is in no
    version, delayed puts included.

  Until DL7 this was `theorem_store` in `coupling/compose.rs`, a composition of its own under a closed world
  (`world_ok`: every version is some writer's put, every view a prefix of the store's history). It was removed on
  2026-11-17 (the user asked); `compose.rs` keeps `WriterRun` and `writer_ok`, which `into_future_body` still
  ensures.
- **New preparation contracts** (`prepared_ok`, gate class 2):
  - one reconciling action per file (no file both added and removed, one Add per file);
  - a creator writes Metadata and Protocol;
  - the table is not configured with snapshot isolation;
  - an application's `isBlindAppend` claim is true;
  - the commit's bytes have the views of its actions (`views_eq`), and the retry rewrite keeps them.

The negative controls still fail, each at D-specific obligations:
- `d1` fails at the assertion that the put which got `AlreadyExists` was lost (`put_lost`): without the read-back,
  the writer cannot know whether its version is another writer's;
- `d2` fails at two loop-entry invariants, both D2's obligation: the transaction read a table (`K.r0 >= 0`), and
  every version after its read version was checked;
- `d3` and `nocheck` fail as in 3b.

**The `LogProtocol` instance** (`src/protocol/Delta/ghost_log.rs`). Delta has one shared history, so the node of the
composition is the table:
- Its state is the spec's `State`; its fields are the log, and each transaction's entry, phase and report.
- Each spec action is a closed segment: its field writes, then a `Close` whose label is the action. `action_holds`
  is the action's relation in `model.rs`, with no sends.
- The table's ghost log of a landed history (`glog`) has, per version, its transaction's `Prepare` segment and its
  `Commit` segment.
- `lemma_glog` builds it with the core's push lemmas and proves it certified (`log_inv`) and fully closed, replaying
  to the run's state.
- `theorem_log_refines` of the core makes its trace a behaviour of the spec.

`theorem_dist_safety` and `theorem_exec_delta` state this too (`table_refines`), so the end-to-end theorem is
LogRefines in the core's terms.

**Not covered yet:** the writers' reports as `Respond` steps of the run. `theorem_exec_delta` proves they agree with the
history directly, which gives P2 at the store.

## 5. Steps

1. The store-history contract on the host functions (`shims/object_store.rs`, `logstore/mod.rs`,
   `kernel/snapshot.rs`) and the abstraction functions (§2).
2. Checker soundness: each of the six checks, then `check_conflicts`, against `conflict` of `model.rs`. Expected
   result on the unfixed port: everything verifies except the two removal checks (D3).
3. The loop: ghost transaction record, put obligation, landing obligation, report obligation. Expected result: D1
   and D2 fail.
4. The composition lemma in `src/protocol/Delta` (LogRefines), and the `LogProtocol` instance for Delta, so that the
   case uses the shared core like the others.
5. DL4: the three fixes, after which everything verifies.

## 6. StateMatch in the one format: inventory (phase 0, 2026-11-22)

The format is `theory/contract-framework.md` §8.4 (OpenRaft, raft-rs, smoltcp, quinn, kad and Qdrant are in it).
Measured at `main` `50a52100`.

**What StateMatch is today.** The writer is a node of the distributed spec (`protocol/Delta/dist.rs`): `DNode { hist,
puts, told }`, the replay of its log (`wnode`). The coupling is `wl_coupled(wl, K, sv)` (`coupling/writer.rs`), a
relation, field by field:

| Node field | `wl_coupled` says | What it is tied to | Kind of that state (§8.3) |
|---|---|---|---|
| `hist` | `hist == dh(wl.hk)`, and `wl.hk` is a prefix of `sv.h` | the bytes of the history the writer last learned, and the store's versions as the writer learned them | `hk` LOCAL, `sv.h` H (a `GHist` the store's shims extend) |
| `puts` | `puts.len() == sv.puts.len()`, each request's history is the record's | the PUTs the writer issued | `sv.puts` IO |
| `told` | `None` | nothing: the loop has not returned | (the loop's position) |

and beside them LogRefines (`wlog_ok`, `wcert`) and IOMatch (`io_ok`).

**What stands between delta-rs and the format.** No field of the node is read off executable state, and no clause of
`wl_coupled` mentions one. The writer keeps none of the node's state itself: what it learned, what it sent and what
it told all crossed its I/O. The one executable value near `hist` is the loop's `read_snapshot`, a prefix of `sv.h`
(`snap_h(read_snapshot) == sv.h.take(version + 1)`), but not the node's `hist`: the writer learns the store's
history at its puts and its return (`wl_put`, `wl_finish`, which set `hk = sv.h`), and the loop's snapshot can be
older. So in the format the view is all `[replay]`, and by rule 4 none of `wl_coupled`'s clauses is a tie: each ties
the replay to ghost I/O state, which is IOMatch's matter. delta-rs's StateMatch is empty.

**Ways, for the user.**
- (1) *The degenerate instance.* A view with three `[replay]` fields; three ties, each `true` with its reason (the
  writer keeps no copy; IOMatch ties the field to what crossed); `wl_coupled`'s clauses named for what they are: an
  IOMatch part (`hist` against the learned bytes and the store's versions, `puts` against the put record, `told`
  against the return) beside `io_ok`. Form only. About half a day, plus the gate.
- (2) *Not applicable, recorded.* The lint gets a delta-rs row (all `[replay]`, no ties) over a view written for it;
  `wl_coupled` stays as it is, and §8.4 records why delta-rs's StateMatch is empty. A few hours.
- (3) *Tie `hist` to the snapshot.* Not form only: it changes what the coupling says (the snapshot can lag `hk`).
  Not recommended.

### 6.1 As built (2026-11-22, way (1), the user's choice)

In `coupling/writer.rs`:
- `wview(r)`: the node as the code holds it, every field `[replay]`. `tie_hist`, `tie_puts`, `tie_told`: each `true`,
  with its reason. `replay_fields_inv(s)` is the three.
- `wl_io(wl, sv)`: the six clauses `wl_coupled` held about the node's fields, unchanged and in their order, named for
  what they are: IOMatch for the node (nothing told while the loop runs; the history is the bytes last learned, a
  prefix of the store's versions; the requests are the put record's).
- `wl_coupled` = LogRefines (`wlog_ok`), StateMatch (`wview(n) == n`, `replay_fields_inv(n)`: both hold of every
  node), IOMatch (`wl_io`, `io_ok`), the handle's guarantee (`wcert`).
- The lint has a `delta-rs` row; its forbidden pattern keeps the view off `hk`, the store's view and the log handle.

The field table, generated (`python3 scripts/statematch_lint.py delta-rs --table`):

| `DNode` field | Source | View reads | Tie | Clauses, when, relation |
|---|---|---|---|---|
| `hist` | replay | `r.hist` | `tie_hist`: `true` | when: -; relation: true. reason: the code keeps no history of its own; the history the writer learned is tied to the store's answers and to the bytes it learned by IOMatch (`wl_io`, `io_ok`). The loop's `read_snapshot` is a prefix of the store's versions but can be older than what the writer learned, so it is not this field. |
| `puts` | replay | `r.puts` | `tie_puts`: `true` | when: -; relation: true. reason: the code keeps no list of its requests; they are tied to the put record by IOMatch (`wl_io`, `io_ok`). |
| `told` | replay | `r.told` | `tie_told`: `true` | when: -; relation: true. reason: what the writer told is its return value, tied by IOMatch (`wl_io` while the loop runs: nothing told; `wl_finish` at the return). |

Verified: the delta-rs modules, 261 verified, 0 errors, as at `main` (6 min 57 s against 6 min 53 s). No proof
changed.

Negative controls (each mutant of `coupling/writer.rs`, all delta-rs modules verified):

| Mutant | Result | Where it fails |
|---|---|---|
| A field of the view read wrong: `hist: Seq::empty()` | 1 error | `lemma_wl_push` (`wview(n) == n` after a step) |
| `wl_io`'s `hist == dh(hk)` dropped | 2 errors | `wl_put`, `wl_finish` |
| `wl_io`'s "nothing told" dropped | 2 errors | `wl_put`, `wl_finish` |

The first shows that the equation is checked although it holds of every node by construction: a view that differs
from the replay fails where the log grows. The other two show that the IOMatch part carries the load.

**Gate (2026-11-22).** On `09d84d4b` (this branch with `origin/main` `9a5a8ff9` merged in), clean and pushed: format,
lint, test, rolling, mako, drift all pass; rolling 10,489 verified, 0 errors (as on `main`); 0 trigger notes. Logs
in `~/gate-logs/deltars-statematch-09d84d4b`. Not merged into `main`.
