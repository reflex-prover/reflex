# delta-rs: port audit (DL1)

The port of delta-rs's commit path into Verus (`src/ports/deltars/`). It follows the discipline of the other ports
(`../raftrs/port-audit.md` §1, `../smoltcp/port-audit.md`). This is a port, not a rewrite: it keeps the original's
items, statement order, names and control flow, and every edit belongs to a registered category (§2) and is marked
in place with `[port, Tn]`.

**Reproducing it.**
- `scripts/fetch_deltars.sh` checks out the pin of `third_party/delta-rs.lock` (`460c9040`) into
  `third_party/delta-rs`.
- `scripts/port_seed_deltars.py` copies the carried line ranges of the four ported files (§1) into the port.
- `scripts/port_diff_deltars.py` prints the diff-1 table (§3). With a file argument it prints the unified diff for that
  file.

## 1. What is ported, what is host

| Port file | Original (carried lines) | In `verus!` |
|---|---|---|
| `kernel/transaction/conflict_checker.rs` | `conflict_checker.rs` 1–741: `CommitConflictError`, `TransactionInfo`, `WinningCommitSummary`, `ConflictChecker` and its six checks, `newly_enabled_features`, `can_downgrade_to_snapshot_isolation` | yes; the `Display` impl after it |
| `logstore/committer.rs` | `committer.rs` 1–182: `PayloadKind`, `CommitResponse`, `CommitStrategy`, `FileSystemCommitter` (`commit`, `abort`) | yes, except the `Committer` trait |
| `kernel/transaction/mod.rs` | `mod.rs` 171–223 `TransactionError`; 302–313 `CommitData`; 538–545 `PostCommitHookProperties`; 626–720 `CommitBuilder`, `PreCommit`; 778–1047 `PreparedCommit`, the commit loop, `PostCommit` | yes; the `IntoFuture` glue is in ordinary builds only (DT2) |
| `kernel/transaction/protocol.rs` | `protocol.rs` 1–351: `ProtocolChecker` and its feature tables | **no**: trusted (gate class 1b). Its answer is the spec's `supports` |

**Host**, behind the port's own files, all trusted (§4):
- the object store's `put_opts`;
- listing (`get_latest_version`) and reading an entry;
- snapshot replay (`EagerSnapshot`, `ConflictReadSet`, `LogDataHandler`);
- DataFusion's predicate parsing and file matching;
- JSON encoding and commit-info normalization (`CommitData::{new, get_bytes, update_retry_count_in_bytes}`);
- the `TmpCommit` strategy's rename and delete;
- the preparation step (`PreCommit::into_prepared_commit_future`: protocol check, encoding, committer choice).

The verified entry point is `PreparedCommit::into_future_body`, the commit loop.

## 2. Transformation categories

Shared categories, as in raft-rs §2:
- **T1**: an external crate replaced by a shim with its surface. tracing's macros compile to nothing (call sites
  unchanged); cfg-if is copied. The other crates are opaque (`shims/`).
- **T3**: an iterator chain or `Option` combinator rewritten as an explicit loop or `match`, keeping order, early exits
  and error propagation.
- **T4**: monomorphization:
  - `dyn TableReference` → `EagerSnapshot`;
  - `dyn Committer` → `FileSystemCommitter`, the default log store's;
  - `dyn LogStore` and `dyn ObjectStore` → the host handles;
  - `impl Iterator` returns → `Vec`;
  - `impl Into` / `impl IntoIterator` parameters → the concrete type;
  - the `Committer` trait's one impl made inherent (Verus has no `async fn` in a trait).
- **T6**: a function trusted because its body has no Verus form: a `static OnceLock` (`put_options`), `Vec::sort`.
- **T8**: formatting moved out of `verus!`. This covers thiserror's `#[error]` attributes (with `Display` written
  after `verus!`, messages verbatim), `#[from]` (with `From` impls and their vstd conversion spec), and `format!`
  (as `external_body` functions).
- **T9**: a local rewrite, recorded item by item: `assert_eq!(a, b)` → `assert!(a == b)` (same panic, different
  message); `"..".into()` → `String::from("..")`; `as_deref` and `unwrap_or_default` spelled out.
- **T9-import**: `use crate::X` → `use crate::ports::deltars::X`. External crates keep their `use` lines: a
  `use crate::ports::deltars::shims::{..}` line brings each shim into scope under the crate's name.
- **T11**: a host operation through a glue function: `DynError::new` (the coercion to a boxed `dyn Error`), and
  `LogDataHandler::file_adds` (`.into_iter().map(|f| f.to_add())`).

New categories of this port:

| Category | Meaning |
|---|---|
| **DT0** | `cfg(feature = "datafusion")` resolved by rewriting the attribute: `cfg(all())` for the on branch, `cfg(any())` for the off branch. Both branches stay in the file, verbatim. The `datafusion` build is the one the Python package ships |
| **DT1** | `Box<dyn std::error::Error + Send + Sync + 'static>` → `DynError`, a newtype around it (Verus rejects a `dyn` with more than one trait) |
| **P1** | (2026-11-04, after DL5) A loop restored to the original's cost where an earlier category made it costlier. One site: the read-vs-remove check (`check_for_deleted_files_against_current_txn_read_files`). The original streams the read files and clones each path into the set. The port's `read_files` returns a `Vec` (T4), and the T3 loop cloned each path from it. The loop now drains the `Vec` with `pop` and moves each path into the set (same set, different order of insertion). The checker alone was 4–32% slower than the original on AWS before, mostly from this loop (`perf.md` §5) |
| **DT2** | An `async` block → an `async fn` (Verus has no async blocks). The `IntoFuture` impl's `Box::pin(async move { .. })` becomes `PreparedCommit::into_future_body`, with the body unchanged in a plain block. The block `let result = async { .. }.await` becomes a nested `async fn commit_with_retries`: its captures are parameters, two body lines change (`this.table_data`, `*attempted_version`), and the body keeps its indentation. The inner `async { .. }.instrument(span).await` becomes a plain block, since it is the outer block's tail and its `return`s and `?`s return from the same function. The `IntoFuture` impl remains as glue, compiled in ordinary builds only: in a verification build, rustc's `Send` check of the boxed future reaches into the async fn before Verus sets up erasure (an internal Verus error) |

Marker counts in the seeded files (`grep -o '\[port, [^]]*\]'`; one marker can name several categories):

| File | Markers |
|---|---|
| conflict_checker.rs | T3 25, T9-import 13, DT0 11, T4 8, T8 8, DT1 5, T6 2, T9 2, P1 2, T1 1, T11 1; diff-2 2 |
| mod.rs | DT2 11, T4 6, T8 6, T3 2, DT1 1; diff-2 7 |
| committer.rs | T4 8, T8 4, T9-import 3, T6 1, T1 1, DT1 1; diff-2 1 |
| protocol.rs | DT0 4, T9-import 3, T1 1 |

**DL7 (2026-11-17), specification lines only.** The commit loop carries the writer's ghost log (`roadmap.md` §9.1).
Markers `[port, DL7-2]`: mod.rs 17, committer.rs 2. What they mark:
- a parameter `wl: &mut WLog` on `into_future_body` and `commit_with_retries`, and `wl: &WLog` on
  `FileSystemCommitter::commit` and the store's `put_opts`, in place of the ghost transaction `gk` of SB-4 (`WLog`
  has ghost and tracked fields only: it compiles to nothing);
- two calls of `wl_put` (before each put) and one of `wl_finish` (after the retry block): new wrapper functions of
  the coupling (`coupling/writer.rs`), ghost bodies;
- `wl_coupled` in the two loop invariants and in the contracts, and `lemma_wl_push` / `lemma_wl_grow` beside the
  existing put lemmas.

No executable statement of the original changed. The `IntoFuture` glue passes a fresh `WLog` beside the fresh
`StoreView`.

## 3. Diff-1 (verbatim share)

`scripts/port_diff_deltars.py` at DL1. "Removed" counts carried original lines that do not appear unchanged in the
port. Specification lines added later (diff-2: `requires`, invariants, ghost lines) count only where they split an
original line.

| File | Carried | Port | Removed | Verbatim |
|---|---|---|---|---|
| kernel/transaction/conflict_checker.rs | 740 | 824 | 185 | 75.0% |
| kernel/transaction/protocol.rs | 350 | 353 | 7 | 98.0% |
| kernel/transaction/mod.rs | 438 | 626 | 43 | 90.2% |
| logstore/committer.rs | 181 | 195 | 15 | 91.7% |
| **Total** | 1,709 | | 250 | **85.4%** |

The checker's share is lowest. It has 25 combinator chains and 22 `#[error]` attribute lines, and the chains are the
ones that compute the conflict sets the proof reads.

After DL2 step 3b (2026-11-04) the share is 82.4% (300 lines removed): conflict_checker.rs 69.7%, mod.rs 87.9%,
committer.rs 91.2%, protocol.rs 98.0%. The extra lines are diff-2 only:
- `pub` narrowed to `pub(crate)` where an `ensures` names the crate-private structs' spec accessors;
- `it:` labels on loops that carry invariants;
- return values named in signatures;
- the store view `sv` passed to the calls that touch the store.

## 4. Trusted surface

- **Host functions** (`external_body`), 32 in total:
  - snapshot: 14 (`kernel/snapshot.rs`);
  - log store: 7, including `get_actions`, `commit_uri_from_version`, and the `TmpCommit` rename and delete;
  - `put_opts`: 1 (since DL7 its precondition is `put_recorded`: the request is the last send of the writer's
    log; before, `lands`). **Since DL8** the trusted function is `host_put_opts` (the object store's put: the
    answer and the view's growth, `view_grows`; it does not touch the send record), and `put_opts` is verified: its
    body, the stand-in `unimplemented!`, calls `host_put_opts` and crosses `StoreView::puts` (an `IoRec`), so the
    record's growth is proved where it was assumed;
  - [DL8-2] the three log reads the same way: `LogStoreHandle::read_commit_entry`, `EagerSnapshot::try_new` and
    `update` are verified receive wrappers (the stand-in body calls the trusted `host_read_commit_entry`,
    `host_snapshot_try_new`, `host_snapshot_update`, whose contracts are the old ones with the receive record
    framed, then crosses `StoreView::recvd`). The count of host functions is unchanged: each wrapper's trust moved
    to its forwarding call;
  - DataFusion: 3 (`delta_datafusion.rs`, `state.rs`);
  - `CommitData`'s methods: 3;
  - the checker's formatting and sort functions: 4.
- **Contracts given at DL1:**
  - `EagerSnapshot::version` returns `snapshot_version`;
  - `try_new` and `update` set `snapshot_version` to the version asked for;
  - `get_latest_version` returns a version at or after its argument (with the gate of §5);
    [DL10] the trusted call is now `host_get_latest_version`; `get_latest_version` is a verified wrapper that takes
    the writer's view (`sv`, a ghost argument: diff-2) and records the answer (`roadmap.md` §12);
  - `put_options` returns `PutMode::Create`.

  The rest are DL2's (the put-if-absent register, replay, predicate extension). `coupling.md` §4 lists them per
  step.
- **The entry contract** [DL8-3]: `PreparedCommit::entry_ok(h0)`, the precondition of the real entry
  `into_future_entry` (roadmap §10.4): the configuration gate (`gate_ok`, §5), the commit prepared against the
  store's history `h0` (`prepared`), and its transaction id in no version of `h0` (`absent`; `CommitData::new`
  draws a fresh one). The glue `IntoFuture::into_future` stays external and passes the two ghost arguments as
  `Ghost::assume_new()` (erased); before DL8-3 it built the view and the writer's log itself, and
  `into_future_body`'s precondition was not stated as anyone's obligation.
- **std assumptions** (`assume_specification`, `shims/glue.rs`):
  - `<[T]>::to_vec` (length and element-wise clone);
  - `Option::as_deref` (presence);
  - `core::slice::from_ref` and `Arc::as_ref`, which the crate already specifies once (timely, openraft) and are
    duplicated here only for a stand-alone build.
- **Opaque-type specs:** clone of `Bytes`, `Expr`, `EagerSnapshot`; `PutPayload::from`; `SessionContext`;
  `Metadata::partition_columns`; `DynError::new`.
- **Axioms (T7)**, as raft-rs's `axiom_vec_u8_obeys_key_model`: `String` and `TableFeature` obey vstd's hash-table
  key model. And `axiom_string_view_injective` (`shims/mod.rs`, 2026-12-14): two `String`s with the same
  characters are equal, which vstd does not state. It replaces the two axioms that said `file_id` and `app_int`
  are injective; those are now definitions (`seq_id` of the characters) with a proof (`lemma_seq_id_injective`).
- **Unverified code in the carried files:**
  - all of `protocol.rs` (gate class 1b);
  - the `Committer` trait declaration;
  - the `IntoFuture` glue;
  - the `Display` impls.

## 5. Gate (scope of the claim)

- **Configuration.** Feature `datafusion` on, `nanosecond-timestamps` off. The default log store, whose committer is
  `FileSystemCommitter` with the conditional-put strategy; the `TmpCommit` strategy is host.
- **`max_retries < usize::MAX - 1`** (`PreparedCommit::gate_ok`). Upstream computes `max_retries + 1`, which
  overflows at `usize::MAX`: debug builds panic, release builds wrap to 0 and fail without an attempt.
- **Versions stay below `u64::MAX`,** and the log grows by fewer than 2^31 versions while one commit retries.
  Upstream counts checked conflicts in an `i32` and adds 1 to the latest version. These are environment conditions on
  the listing contract, not reachable in practice.

## 6. Verification status at DL1

**114 verified, 0 errors** (verus 0.2026.10.18, default rlimit, no auto-chosen triggers). It verifies both in a
stand-alone crate (`--cfg deltars_standalone`) and in the full crate with `--verify-module` for every
`ports::deltars` module.

What this covers so far:
- The commit loop terminates (both loops have `decreases`).
- The loop has no arithmetic overflow and no panic under the gate. In particular, the checker's
  `assert!(winning == read + 1)` is proved unreachable from the loop's arguments.
- The error conversions `?` performs are specified exactly.

The refinement to `src/protocol/Delta` is DL2: the ghost history, the coupling, and the store's contract that turns
D1, D2 and D3 into undischargeable obligations.

## 7. Observations made while porting

- **`can_downgrade_to_snapshot_isolation` is dead in practice** (an earlier lead "D4", not a bug). It is passed the
  winning commit's actions, while Spark passes the current transaction's. But every Add or Remove with
  `dataChange = false`, and the `commitInfo` action every commit carries, fall into its "non-file action" arm, which
  forbids the downgrade. So no transaction is ever downgraded, which is conservative. Recorded, not counted.
- **The default isolation level is Serializable**, not WriteSerializable. `TablePropertiesExt::isolation_level` is
  `unwrap_or_default()`, and delta-kernel's `IsolationLevel` defaults to `Serializable`.
