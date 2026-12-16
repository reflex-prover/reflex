# The openraft port: discipline, transformations, ledger

> The port ledger of the O line (`roadmap.md` §4). Started 2026-10-05 with O1a (the protocol tier and
> its boundary compile in-crate) and O1b (the `raft_core` decisions lifted into a carrier), both the same day. Every number here is produced by a script and can be re-derived:
> `scripts/port_seed_openraft.py` (the seed and its per-file rewrite counts), `scripts/port_diff_openraft.sh`
> (the diff-1 table), the module list `scripts/port_openraft_modules.txt`, and the pinned sources in
> `third_party/openraft.lock` (fetched by `scripts/fetch_openraft.sh`).

## 1. Discipline

The same rules as the raft-rs and Timely ports (`../raftrs/port-audit.md` §1, `../timely/port-audit.md`
§1): a port, not a rewrite. The original's module layout, call graph, statement order and names are kept;
the only edits are the registered transformation categories of §2, each counted per file; features the
proof does not cover are gated by configuration (`roadmap.md` §3), not by deleting code.

**One difference from the earlier ports.** The openraft port is *generated*: `scripts/port_seed_openraft.py
--force` rebuilds every seeded file from the pinned originals, applying all transformations (import
re-anchoring, attribute drops, the hand-written derive expansions of `scripts/port_openraft_expansions.py`,
the let-chain split, the one removal). There are no hand edits inside seeded files; the diff-1 ledger is
therefore the diff between the pinned original and the regenerated file, and anyone can reproduce it. Hand-
written files are the port's own files only (§4).

## 2. Transformation categories

The shared categories T1–T9 (`../raftrs/port-audit.md` §2) apply. Used so far:

| Category | Meaning here | Count at O1a |
|---|---|---|
| T1 | external crate replaced by a shim with the same surface | `tracing` (macros compiled out), `maplit` (two macros), `rand` (`Rng`/`RngExt`, one `random_range`), `futures_util` (`Stream` and two marker constructors), `futures_channel` (one oneshot), `anyerror` (`AnyError`), `peel_off` (the trait, verbatim), chrono (in `display_ext/display_instant.rs`, `Debug` rendering of the time); metrics compiled out (`shims::metrics`: `RuntimeStats` with empty recorders, the `MetricsRecorder` trait reduced to the three methods called); the pending-read deadline notifier (records the deadline instead of spawning a timer task) |
| T3 | equivalent rewrite forced by the toolchain | `if .. && let ..` chains (edition 2024) split into nested `if`s: 18 conjuncts in 10 files, none with an `else` |
| T9 | one-off removal of unreachable code | quorum-set's `impl QuorumSet for QuorumTree` + `collect_tree_ids` + two `use` lines (41 lines): openraft never builds a `QuorumTree`, and the `tree` module needs sha2 |
| T9-import | import re-anchoring (`crate::` → `crate::ports::openraft::`, external crates → `shims::`) | 1,138 + 311 + 14 (`$crate` in validit) + 7 (`quorum_set::`) |
| **T4** | **monomorphization to the one type configuration** (O2, 2026-10-05): Verus rejects the generic associated types of `RaftTypeConfig` (`Responder<T>`, `Batch<T>`, the runtime's), so every seeded openraft file is monomorphized to the concrete config `C` of `type_config_impl.rs` (adv leader ids over u64, unit nodes, u64 payloads, `Vec` batches, the oneshot responder, the std host runtime of `shims/host_runtime.rs`). The seed script erases the parameter `C` and its bound from every generic list (declarations and uses alike: `Engine<C>` → `Engine`, `LogIdOf<C>` → `LogIdOf`), drops `where C: RaftTypeConfig`, qualifies `C::X` as `<C as RaftTypeConfig>::X`, turns `PhantomData<C>` into `PhantomData<()>`, treats `Self` as the config in the alias uses of `TypeConfigExt`, and imports the concrete type where a file names it. Per-file: the unit state machine's test gate dropped (it is the default `SM`, which rustc now checks at the declaration), `T: 'static` on `TypeConfigExt::mutex`, `as_slice` for the batch display in `Command`; the two host-only key-log-id scans (`LogIdList::get_key_log_ids`, `RaftLogReader::get_key_log_ids`, startup code of `storage/helper.rs`) removed under T9 since their generic `CLID` is tied to the config. The hand-written slices and shims that were generic over `C` were monomorphized once by the same function. | 1,360 lines in 155 files |

New categories of this port:

| Category | Meaning | Count at O1a |
|---|---|---|
| **TO1** | **slice**: a port-own file carrying verbatim copies of the items the tier reaches from an original file that is otherwise host code, each item citing its original line range; and the **lift** (§7): the protocol decisions of `core/raft_core.rs` extracted by item name into the carrier `core/protocol.rs` by the seed script | slices: `errors/mod.rs` (12 items), `config/mod.rs` (`Config`: 13 fields, 4 accessors), `core/raft_msg/mod.rs` (3 aliases), `raft/stream_append.rs` (1 alias), `raft/mod.rs` (`ReadPolicy`), `raft/linearizable_read/linearizer.rs` (the state half of `Linearizer`), `metrics/mod.rs` (1 struct), `impls/mod.rs` (1 re-export), `base/mod.rs` (`OptionalFeatures`, `OptionalSerde`'s non-serde arm); lift: 23 items, 742 original lines |
| **TO2** | **proc-macro attribute dropped**, with the expansion the tier needs written by hand and appended to the file | 278 attribute lines (`#[since]`, `#[tracing::instrument]`, `#[add_async_trait]`, `#[error(..)]`, `#[display(..)]`, `#[variant_name]`, inline `#[from]`), 24 derives (`thiserror::Error`, `derive_more::{Display,From,TryInto}`, `VariantName`), 54 `use openraft_macros::..` lines, 6 `#[macro_export]` (validit); 352 lines of expansions appended to 19 files (`Display`/`Error`/`From` impls whose format strings are the dropped attributes', cited by line) plus the expansions written directly in the `errors/mod.rs` and `raft/mod.rs` slices |

Categories added at O2 step 2 (2026-10-05, §8; the counts are the seed ledger's, over the regenerated port):

| Category | Meaning | Count |
|---|---|---|
| **T3** (extended) | iterator chains → explicit loops (25 sites); `mut self` receivers → `let mut this = self` (3 functions, 21 lines); `Option` combinators with closures → `match` (5); a trait method whose type parameter is bounded by its own trait → moved to the extension trait (`RaftVote::partial_cmp`, `to_owned_vote`; Verus panics on the default body and rejects the required form as a self-cycle); a trait method returning `Self` → `where Self: Sized` (3); a returned closure → `move` (1); `const X: &str` → `&'static str` (3); a trait-impl dependency cycle (`PartialOrd for LeaderId` through `LeaderIdCompare::std<LID: RaftLeaderId>`) → the comparison written in place (1); the derived `Clone` of the recursive `ChangeMembers` written out, `external_body` with the derive's meaning (`r == *self`); three auto-trait bounds (`RefUnwindSafe`, `Unpin`, `UnwindSafe`) dropped from the runtime shim's `Instant` | 66 lines |
| **T4** (extended) | the state-machine parameter `SM` (default `()`) monomorphized like `C` (the engine only forwards state-machine commands); generic iterator arguments (`impl IntoIterator`, `I: IntoIterator`, `impl Borrow`) → the concrete collection the callers pass (`Vec`, `LeaderLogIds`, a reference; 16); `impl Iterator` returns → `Vec` (`voter_ids`, `learner_ids`; 6); quorum-set's `ids()` → a `BTreeSet` (its `Iter` associated type was `btree_set::IntoIter`, no Verus form; 14); the `(Term, u64)` std log ids and the non-`u64` term impls removed (dead at the adv/u64 config; their macro-generated impls are invisible inside `verus!`) | 1,318 + 37 lines |
| **T6** (extended) | `impl Trait`-returning functions trusted (`external_body`, 9: the membership iterators now replaced, `granters`, `display_lease_info`); `Vec::sort_by` and `binary_search_by` through glue functions (specification with O3) | 9 + 4 |
| **T8** (extended) | functions whose body formats text or whose signature names `Formatter`/`fmt::Result` are `external_body`/`external` (11 + 2); the IO-progress labels are `String`s built by the glue (`text`, 6) | 19 |
| **T9** (extended) | API conversions outside the region (`From<_> for ChangeMembers` made concrete, `IntoNodes` for `BTreeSet`/`HashMap`, `VecProgress::collect_mapped`, `verify_intersection`, the IO id's storage-error subject/verb, `validate_voter_order`; 8); a test-only trait method (`RaftLogId::to_type`) and the unit-node `IntoNodes` impl removed | 10 |
| **T10** | the `validit::Valid<T>` wrapper erased: it validates only under `cfg(debug_assertions)` and is otherwise the identity, and Verus has no auto-deref through a user `Deref`; O3 restates the `Validate` checks as the type invariants (the one explicit debug self-check, `VecProgress::debug_assert_progress_valid`, dropped and counted as an O3 obligation) | 28 lines |
| **T11** | a host operation with no Verus form goes through a function of `shims/verus_glue.rs`: a provided method of an external trait (`C::now()`, `Instant::saturating_duration_since`, `Rng::random_range`), an associated constant (`Duration::ZERO`), `Vec::swap`, `binary_search_by`, `sort_by` | 20 |
| **T12** | a boundary constructor trusted (`EngineConfig::new`: field reads off the host `Config`, opaque to Verus) | 1 |
| **T13** | visibility only: every struct field of the region made `pub(crate)` (Verus reads a datatype with any private field as opaque outside its module, which forbids the handlers' field expressions on the engine state); the region's `pub(crate)` traits made `pub` (a crate-private trait's default methods are missing from other modules' context: Verus internal panic, §8) | 7 traits |

The region's trusted glue (`shims/verus_glue.rs`): the panic macros routed to `check*`/`abort` (556 sites, O3); `external_type_specification` for the host types the region holds (`HostInstant`, `HostOneshotSender<T>`, `SharedIdGenerator`, `Config`, `sm::Command`, `StorageError`, `CoreResponder`); `external_trait_specification` for the external traits in its bounds (`OptionalSend/Sync/Serde/Features`, `AppData`, the runtime's `Instant`); `assume_specification` for the std and host functions without a vstd spec (`cmp::max/min`, `mem::replace`, `Option::or/or_else/is_some_and/is_none_or`, `VecDeque::front`, `Arc::as_ref`, `Duration::{from_millis,is_zero,as_nanos,sub}`, `Config::max_append_entries`, `SharedIdGenerator::{new,next_id,clone}`, `OneshotSender::send`, the four `sm::Command` constructors and `name`). Each is a trusted assumption of O2, listed here so that O3/O4 can give the ones they rely on an `ensures`.

Category added at O2 step 4 (2026-10-06, §9.2):

| Category | Meaning | Count |
|---|---|---|
| **TO3** | **the handler borrow rewrite**: every method of the eight engine handlers with a `self` receiver becomes an associated function whose parameters are the handler's fields in the struct's order; the body names the fields directly; a call to another handler passes the fields on (the handler-internal constructor getters, 8 functions, are gone); the Engine calls the functions with its own fields, extracting the leader in place where a getter did; the lifted carrier keeps the handler values the Engine's constructors give it and calls the functions with their fields. The structs and their `new` constructors stay. Logic, statement order and the call graph are unchanged (`scripts/port_openraft_to3.py`) | 336 ledger lines (10 files) |

## 3. Sources and the module list

| Origin | Pinned at | Seeded into | Files |
|---|---|---|---|
| openraft `openraft/src` | `49488dd5` | `src/ports/openraft/<same path>` | 155 (82 tier + 73 boundary), plus the lift of `core/raft_core.rs` into `core/protocol.rs` |
| quorum-set 0.2.0 (`progress/`, `quorum/`) | crates.io, sha256 in the lock | `quorum_set/` | 11 |
| openraft-rt `rt/src` (the runtime traits) | same checkout | `shims/openraft_rt/` | 9 |
| validit 0.2.6 | crates.io, sha256 | `shims/validit/` | 5 |
| display-more 0.2.6 | crates.io, sha256 | `shims/display_more/` | 6 |

The tier is the verified region to be (`roadmap.md` §0): `engine/`, `raft_state/`, `vote/`, `progress/`,
`membership/`, `proposer/`, `log_id/`, `entry/`, `quorum/`, `log_id_range.rs`, `change_members.rs`,
`node.rs`, `utime.rs`, plus `quorum_set/`. The boundary files are the types the tier names (messages,
errors, storage traits, the type config, responders); they compile, are not protocol logic, and stay
outside `verus!` as external code unless O2 finds a reason to bring one in.

## 4. The port's own files (no original)

| File | Content | Class |
|---|---|---|
| `mod.rs` | mirror of `openraft/src/lib.rs`: `func_name!` (verbatim), module tree, root re-exports, `AppData*` (verbatim) | T9-import |
| `shims/mod.rs` | the T1 shims of §2 and the roots of the three seeded crates | T1 |
| `shims/{openraft_rt,validit,display_more}/mod.rs` | the three crate roots, minus features not carried (`single-threaded`, `bench`, `display_unix_epoch`) | T1 |
| `quorum_set/mod.rs` | quorum-set's `lib.rs` minus `tree` | T9 |
| `errors/mod.rs`, `config/mod.rs`, `core/raft_msg/mod.rs`, `raft/stream_append.rs`, `raft/mod.rs` (`ReadPolicy`), `raft/linearizable_read/linearizer.rs`, `metrics/mod.rs`, `impls/mod.rs` | slices | TO1 |
| `core/protocol.rs` | the lift (§7): generated by the seed script from `LIFTS`; its preamble (imports, the `CoreProtocol` carrier, the impl header) is the port's own text | TO1 |
| `core/linearizable_read/pending_read_deadline_notifier.rs` | the notifier reduced to recording the deadline (the original spawns a timer task) | T1 |
| `base/mod.rs`, `core/mod.rs`, `core/sm/mod.rs`, `display_ext/mod.rs`, `raft/message/mod.rs`, `replication/mod.rs`, `storage/mod.rs`, `storage/v2/mod.rs`, `batch/mod.rs` | declarations and re-exports of the seeded boundary files (the originals declare host modules too) | T9-import |
| `display_ext/display_instant.rs` | the original with chrono's four `format` calls replaced by `Debug` of the `SystemTime` (marked `// T1`) | T1 |
| `type_config_impl.rs` | [O2] the one type configuration `C` (`impl RaftTypeConfig for C`, the target of T4) | T4 |
| `shims/host_runtime.rs` | [O2] `HostRuntime`: std stand-ins for the runtime traits (`Never` futures, std channels and locks, a clock-seeded LCG); host plumbing the verified region never drives | T1 |

## 5. diff-1 ledger at O1b (2026-10-05)

`scripts/port_diff_openraft.sh`, verbatim = original lines kept unchanged (the port header is excluded;
appended expansions count as added lines):

| Group | Files | Original lines | Port lines | Added | Removed | Verbatim |
|---|---|---|---|---|---|---|
| openraft tier | 82 | 13,689 | 13,561 | 938 | 1066 | 92.2% |
| openraft boundary | 73 | 6,696 | 6,849 | 836 | 683 | 89.8% |
| quorum-set | 11 | 1,198 | 1,157 | 15 | 56 | 95.3% |
| openraft-rt | 9 | 793 | 787 | 21 | 27 | 96.6% |
| validit | 5 | 691 | 687 | 35 | 39 | 94.4% |
| display-more | 6 | 954 | 954 | 5 | 5 | 99.5% |
| **TOTAL** | **186** | **24,021** | **23,995** | **1850** | **1876** | **92.2%** |

(The per-group rows are filled from the saved table in the next revision of this file; the total is the
tool's.) **At O2/T4 (2026-10-05):** TOTAL 186 files, 24,021 original lines, 23,704 port lines, +2,889 / −3,206,
**86.7% verbatim** (the drop from 92.2% is T4's 1,360 lines). The lifted carrier `core/protocol.rs` is not in the table (no whole-file original); its 23 items are listed in §7 with
their line ranges. Size of the port: 212 `.rs` files, 186 seeded, 26 the port's own.

## 6. What O1 leaves for O2

- **Compiles, not verified.** Everything is outside `verus!`; `verus --no-verify` builds the crate with 0 errors.
  O2 brings the tier and the carrier inside `verus!`, starting with the forced T4 monomorphization (the GATs of
  `RaftTypeConfig`), and decides how the carrier's host-typed fields (`Arc<RuntimeConfig>` with atomics,
  `Option<Arc<dyn MetricsRecorder>>`, the oneshot senders of the responders) are viewed: as opaque host
  values under contract, or replaced under T4.
- **Host surface not ported** (and not meant to be): the rest of `core/raft_core.rs` (the event loop, the
  command executor `run_command`/`run_*`, I/O plumbing), `replication/` task bodies (K5), `storage/`
  implementations and `helper.rs`, `network/`, `metrics/`, `raft/raft_inner.rs` and the `Raft<C>` API,
  `tests-turmoil`, the examples and stores.

## 7. The lift (O1b): `core/raft_core.rs` → `core/protocol.rs`

`RaftCore` is the async runtime. The methods below take protocol decisions and are extracted verbatim by
item name (`scripts/port_openraft_expansions.py` `LIFTS`; the seed run prints the ranges). The carrier
`CoreProtocol<C, SM>` declares the nine `RaftCore` fields they touch (`id`, `config`, `runtime_config`,
`engine`, `client_responders`, `pending_reads`, `pending_read_deadline_notifier`, `runtime_stats`,
`metrics_recorder`), with the original names and types. Inside the lifted bodies, calls to other `self`
methods resolve to lifted methods only; nothing else of `RaftCore` is referenced.

| Item | Original lines | What it decides |
|---|---|---|
| `pub(crate) struct ApplyResult<C: RaftTypeConfig> {` | `148-152` | |
| `impl<C: RaftTypeConfig> Debug for ApplyResult<C> {` | `154-162` | |
| `impl<C: RaftTypeConfig> fmt::Display for ApplyResult<C> {` | `164-172` | |
| `fn apply_membership_to_payload<C>(` | `174-186` | |
| `ensure_preconditions_satisfied` | `363-372` | |
| `handle_get_linearizer` | `374-447` | |
| `change_membership` | `466-500` | |
| `append_membership` | `502-557` | |
| `ensure_leader_log_committed` | `559-590` | |
| `ensure_leader_handler` | `592-607` | |
| `ensure_writable_leader_handler` | `609-618` | |
| `write_entries` | `620-685` | |
| `send_heartbeat` | `687-721` | |
| `process_pending_reads` | `988-1016` | |
| `fail_pending_reads` | `1018-1023` | |
| `reschedule_pending_read_check` | `1025-1028` | |
| `handle_append_entries_request` | `1676-1690` | |
| `handle_notification` | `1936-2038` | |
| `handle_local_io` | `2066-2091` | |
| `handle_state_machine_result` | `2093-2134` | |
| `handle_tick` | `2040-2064` | |
| `handle_tick_election` | `2136-2217` | |
| `does_vote_match` | `2219-2258` | |

(The "what it decides" column is filled in O4, when each item is mapped to the spec actions it closes.) The
read queue the lifted read admission uses (`core/linearizable_read/`, `raft/linearizable_read/`) is seeded
whole, except the timer notifier (T1) and the `Linearizer` handle (TO1 slice, its await half is host).

## 8. O2 step 2 (2026-10-05): the tier inside `verus!`

**Region.** Inside `verus!` (wrapped by the seed script after each file's leading `use` lines): every seeded file
under `engine/`, `raft_state/`, `vote/`, `progress/`, `membership/`, `proposer/`, `log_id/`, `entry/`, `quorum/`,
`errors/`, `raft/message/`, plus `log_id_range.rs`, `change_members.rs`, `node.rs`, `utime.rs`,
`replication/{response,replicate,replication_session_id,payload}.rs`, `core/server_state.rs`,
`storage/{snapshot,snapshot_meta,snapshot_signature}.rs`, `raft/linearizable_read/read_log_id.rs`, all of quorum-set
except its `Display` adaptor (`progress/display_vec_progress.rs`), and the hand-written `errors/mod.rs` slice (wrapped
by hand, 22 `Display`/`Debug`/`Error` impls external; the body of `change_membership_error_from!` is wrapped in
`verus!` so that its six `From` impls are verified, which Verus 0.2026.12.16 requires of a macro call inside `verus!`,
and each impl gets the `FromSpecImpl` that states what `from` returns). Excluded although named: `errors/{error_source,storage_error,
storage_io_result}.rs` (`AnyError`, `std::io`), declared opaque where the region names their types. The `Display`,
`Debug`, `Validate`, `Deref` and `DerefMut` impls of the region are `#[verifier::external]` (87). The lifted carrier
`core/protocol.rs` stayed outside at this step (its host-typed fields); it is inside since step 5 (§9.3).

**Result.** Verus's front end (type checking, the erasure and lifetime pass, VIR construction, the recursive-type and
trait-conflict checks) accepts the whole region: 0 errors before verification. Verification itself (the exec
obligations) is the next step; its inventory is in §9.

**Verus limitations met, and the rule each became** (all in `scripts/port_seed_openraft.py` /
`scripts/port_openraft_t3.py`; one-off probes in the session's scratch files):

- no `assume_specification` for a *provided* trait method (`Iterator::map/filter/collect`, `TypeConfigExt::now`,
  `Instant::saturating_duration_since`, `Rng::random_range`, `Batch::of/last`) → T3 loops and T11 glue;
- no `impl Trait` in return position (internal panic in the erasure, `VerusErasureCtxt`) → T4 `Vec` returns or T6;
- a default method whose type parameter is bounded by its own trait → internal panic (`vir/traits.rs:487`);
  the required form → "cyclic self-reference" → T3 extension-trait move;
- a projection on an external trait Verus has not declared (`<T as Deref>::Target`, `IntoIterator::Item` in an impl
  header the trait-conflict checker reads) → internal panic (`vir/recursive_types.rs:257`) or an error → the
  `Option::as_deref` sites as `match`, the generic `From<I: IntoIterator>` as three concrete impls;
- a datatype with any private field is opaque outside its module → T13;
- `mut self`, closure tuple parameters, closures that mutate their captures (`upgrade_quorum_set`'s
  `default_entry`, now `new_from(.., old: &mut BTreeMap, ..)`), `const X: &str`, `where Self: Sized` on
  `-> Self` trait methods, `Formatter` in any signature, an uninhabited `enum` (`Infallible`, moved out), a
  recursive enum's derived `Clone`, `()` without `Clone` (`Node = EmptyNode` in the type config), auto-trait
  bounds (`RefUnwindSafe`, `Unpin`), macro-generated impls inside `verus!` (not seen by the macro: the std
  log ids and the integer term impls);
- external traits in the bounds of verified items must be declared with their exact supertrait chain
  (`external_trait_specification` mirrors: `OptionalFeatures`, `AppData`, `Instant`);
- a `pub(crate)` trait's default methods are missing from the other modules' verification context
  (internal panic in `vir/sst_to_air.rs:1991` on every function that calls one — `as_ref_vote`,
  `to_committed`, … of `RaftVoteExt`; found by verifying each function of a module alone in parallel
  copies of the tree, then reproduced on a two-module probe) → the region's seven `pub(crate)` traits are
  `pub` (T13);
- `Valid<T>`'s auto-deref (T10);
- a specification cannot relate a handler's `&'x mut` field to the Engine field it borrows (a `requires` on
  `self.leader.wf()` inside a handler is unprovable at the Engine, and `ensures` on the returned handler
  cannot mention the Engine's fields; probes 2026-10-06), while a `&mut` field passed directly as a function
  argument (`&mut **self.leader.as_mut().unwrap()`, or the `match`/`if let` forms) carries its facts both ways
  (6/6 probe variants) → TO3 (§9.2).

**Seed-script mechanics.** O2 rules are tables of exact (text → text, label) rewrites applied to the transformed
text of a file (`O2_EXTRA`, `T3_EXTRA`; a mismatch aborts the seed with the file's context), plus line rules in
`wrap_verus` (panic-macro routing, `C::now()`, external impls, formatting functions, T13) and the `erase_valid`,
`demut_self`, `monomorphize` (now also `SM`) passes. The lifted carrier goes through the same tables.

## 9. O2 step 3: the exec-obligation inventory (2026-10-06, before any discharge)

One run over the 113 modules of the region (`--verify-module` once per module; the module-only files are not
modules; Verus's `--verify-module m` includes the submodules of `m`): **103 errors, 0 internal panics.**

| Kind | Count | Where | Plan |
|---|---|---|---|
| postcondition not satisfied (vstd contract) | 37 | `PartialOrd`/`Ord`/`PartialEq` impls against `vstd/std_specs/cmp.rs` (the hand-written orders of `leader_id_std.rs` ×5, `vote.rs`, `ref_vote.rs`, `committed.rs`, `io_id.rs` ×2; the hand-written `PartialEq` of `Command`, `ValueSender`, `Entry`); `Iterator::next`/`next_back` of `LeaderLogIdsIter` against `std_specs/iter.rs` (14); 10 without a port location (to be read off the single-module runs) | the roadmap's O2 item "spec impls for the hand-written orders": `obeys_*` specs; the leader-log-id iterator is consumed by one loop (`leader_append_entries`) — index arithmetic or Verus's ghost-iterator protocol |
| precondition: `unwrap`/`expect` | 17 (of 32 sites) | engine handlers, `log_id_list`, `leader.rs` | the panic family is O3's (roadmap §4): routed through the glue like `assert!` (`verus_glue::unwrap`, `expect`), each site counted |
| precondition (other) | 15 | `Vec` indexing and `split_off` bounds in `log_id_list.rs` (7), `following_handler` (`entries[0]`, 2), the progress index loop (1); `Instant + Duration` and `Duration - Duration` (`utime.rs`, `leader.rs`, `leader_handler`: the glue/vstd specs have no `requires` yet) ; `Option::is_some_and`/`is_none_or` closure contracts (2); `*self` on a `Copy` leader id (1) | bounds from the list's invariants (sorted, non-empty where indexed); clock arithmetic trusted through glue specs |
| arithmetic underflow/overflow | 18 | `index + 1`/`- 1` on log indexes and counters (`log_id_list` ×4, `leader_log_ids` ×2, the three `next_index` helpers, `leader.rs:205`, `progress/entry` ×2, `log_handler` ×2, counters `i += 1` ×2, `last_inflight_id += 1`, `RaftTerm::next`) | preconditions (`index < u64::MAX`) and the log-id-list invariants, as raft-rs A2 did |
| loops | 13 | decreases missing on 4 `while`/`loop`s + 1 recursive fn (`compute_target_membership` over `Batch`); for-loop invariants not inferred (7: `for ent in entries.rev()` in `last_two_memberships`, the quorum loops); `continue` in a `for` (1, `initiate_replication`) | `decreases` from the collection lengths; the `rev()` loop and `continue` rewritten (T3) |
| division by zero | 1 | `elapsed.as_nanos() / period.as_nanos()` (`leader_handler`) | `requires` from the config (the `debug_assert!(!period.is_zero())` just above it is the O3 check) |
| closure call contract | 1 | `f(self.state, e)` in `vote_handler::update_vote`-style helper taking `F: FnOnce` | `requires f.requires(..)` on the caller (raft-rs A2's rule for closure parameters) |

The 32 `unwrap`/`expect` sites and the 556 routed panic macros are O3's inventory; the rest is O2 step 3.

### 9.1 Discharge (2026-10-06): 0 errors

The full run over the 113 modules: **683 verified, 0 errors, 0 automatically chosen triggers** on the pinned Verus
and the same on the rolling Verus (`verus-0927`). How each kind of §9 went, in the order the ledger records it:

| Kind | What was done | Ledger |
|---|---|---|
| vstd contracts on hand-written `From`/`PartialEq`/`PartialOrd`/`Ord`/`Iterator` impls | a spec-extension impl per hand-written impl saying `obeys_* = false` (sound: the exec result is unconstrained in proofs; O4 gives the real specifications where the proofs read these comparisons — `scripts/port_openraft_o2.py`, `SPEC_STUBS`); two impls Verus could not match to a stub (`From<ValueSender<StreamAppendResult>>`: the trait-conflict checker cannot name the alias; `PartialOrd for RefVote<'a, _>`: the lifetime) are `external_body` with vstd's contract assumed; `Infallible` (an uninhabited enum) moved out of the region | 30 stubs, 2 trusted |
| `unwrap`/`expect` | routed like the panic macros: `UnwrapGlue::{unwrap_glue, expect_glue}` in the glue, `external_body` (O3 turns each into an obligation) | 594 routed sites in all |
| `Vec` indexing and `split_off` bounds | `VecProgress::index` returns a position below the length (`ensures`); the voter bound `voter_count` is the vector's length by construction, and the two loops that read it gained a conjunct that is true under that invariant (`i + 1 < entries.len()`, `min(voter_count, entries.len())`) so that the bounds are proved locally — the alternative, a `wf` requirement carried from the Engine through the handlers' `&'x mut Leader` fields, does not go through this Verus (specs over `&mut` fields of a returned handler cannot relate them to the Engine's fields; probe 2026-10-06); `binary_search_by_index` ensures the bounds of its result; `do_append_entries` requires a non-empty batch (its caller's `split_off(since)` with `since < len` gives it) | 25 whole-function rewrites (`scripts/port_openraft_fns.py`) |
| the closure-taking progress API (`update_entry_with`, `update_data_with`, `reset_entry_with`, `update_progress_with`) | no contract for a `&mut` closure argument in Verus: the five engine call sites write the closure body out around `index()`, a direct field update and the post step (`update_at`/`reset_at`); `update_progress`/`increase_to` use the new trait method `VecProgressEntry::set_progress`; the closure-taking methods stay for the tests, `external` | 5 sites + 2 methods |
| arithmetic | log indexes, the inflight counter and the term go through `succ`/`add_sat`/`sub_sat` (saturating at the type bound; the specification says exactly what is returned; no reachable state approaches 2⁶⁴); the three counters whose overflow is unreachable but unprovable are rewritten overflow-free (`count > limit / 2` for `2·count > limit`; the symmetric-difference count stops at two; a sum of two lengths in `u128`); the diagnostics counters `wrapping_add` | 15 + 7 + 5 |
| loops | `#[verifier::loop_isolation(false)]` on every function with a loop (40; the module-level form is not read in a module file), four `while`/`loop`s and one recursion under `exec_allows_no_decreases_clause` (termination not proved: `merge_front_append_entries`, `DrainSatisfied::next`, `BTreeSet::is_quorum`, `compute_target_membership`), `move_down` with its `decreases`, the `rev()` loop and the `continue` rewritten, set/map loops over a vector snapshot (`set_to_vec`, `map_keys_vec`, `map_entries_vec`: vstd's ghost iterators need a concrete key type) | 40 + 5 + 23 |
| the closure-parameter and clock contracts | `requires forall|id| default_entry.requires((id,))` (and the same as a loop invariant where the closure is called in a loop); `requires forall|s, e| f.requires((s, e))` on `accept_vote`; `Instant + Duration`, `Duration - Duration` and the nanosecond division through glue functions (`instant_add`, `duration_sub`, `nanos_div`) | 3 + 4 |

The trusted base of O2 is therefore: the glue (`shims/verus_glue.rs`: 2 external types more, `UnwrapGlue`, the clock arithmetic, the snapshot helpers, `sort_by`, `binary_search_by_index`, `succ`/`add_sat`/`sub_sat` — the last three are verified, not trusted), the 594 routed panic sites, the 30 `obeys = false` stubs, the 2 contract-assumed impls, the 5 unproved terminations, and the saturating arithmetic. O3 starts from this list.

### 9.2 O2 step 4, TO3 (2026-10-06): the handler borrow rewrite

openraft's handlers (`engine/handler/*`) are structs of `&'x mut` references into the Engine, built by an Engine
getter for one call (`self.vote_handler().update_vote(..)`). §9.1 proved the progress bounds locally because no
Engine-level fact can cross that construction (§8, last limitation): the step after O2 (O3's structural
invariants, O4's coupling) needs facts about the Engine's `leader`, `state` and `config` inside the handlers, and
the probes show that Verus carries them only through direct function arguments.

TO3 is the registered rewrite the roadmap reserved for this. Each handler method with a `self` receiver
becomes an associated function over the handler's fields (`fn update_vote(config: &mut EngineConfig, state:
&mut RaftState, output: &mut EngineOutput, leader: &mut LeaderState, candidate: &mut CandidateState,
pre_candidate: &mut CandidateState, vote: &VoteOf) -> ..`); `self.f` becomes `f`; `self.m(..)` becomes
`Self::m(fields.., ..)`; a call through a handler-internal getter (`self.log_handler().m(..)`, or a bound
`let mut rh = self.replication_handler();`) becomes `Callee::m(mapped fields.., ..)` with the getter's field
mapping (`VoteHandler::replication_handler` passed `leader.as_mut().unwrap()`: that expression is the
argument now). The 8 handler-internal getters are deleted (they built one handler from another's fields; the
mapping lives in the calls). The structs and their `new` constructors stay: the lifted carrier and the
upstream tests build handlers. In the Engine, the 25 call sites pass the Engine's fields (`&mut self.config,
&mut self.state, ..`); the three sites that went through `try_leader_handler()`/`replication_handler()`
extract the leader in place with the getter's own failure branch (`match self.leader.as_mut() { Some(x) => x,
None => unreachable!/return }`); `following_handler()` becomes `following_leader_vote()` (its body was the
computation of the committed vote plus the struct literal). In the carrier, `lh.m(..)` becomes
`LeaderHandler::m(&mut *lh.config, &mut *lh.leader, &mut *lh.state, &mut *lh.output, ..)` over the handler
value the Engine's constructors still return. Two renames where a local shadowed the field it is stored into
(`let leader = candidate.into_leader(); *leader = Some(..)` → `new_leader`), one lifetime
(`EstablishHandler::establish` returns a borrow of its `leader` parameter: `&'x mut`). Nothing else changes:
statement order, the call graph and every expression are the original's.

Result: **675 verified, 0 errors, 0 automatically chosen triggers** on the pinned and the rolling Verus (683 −
the 8 getters); the ledger is 81.3% verbatim (23,854 lines; TO3 is 336 of them). The §9.1 local bound proofs stay;
TO3 makes an Engine-level requirement expressible for O3/O4.

### 9.3 O2 step 5 (2026-10-06): the carrier inside `verus!`

The lifted carrier `core/protocol.rs` (§7) was the last file of the region outside `verus!`, because of its
host-typed fields. It is now inside and verifies, with the plain data it matches on brought into the tier and
its host bookkeeping declared opaque:

- **Into the tier** (`TIER_FILES`): `core/notification.rs` (the event enum the carrier dispatches on),
  `core/notification_name.rs`, `core/stage.rs`, `core/sm/response.rs` (the state-machine results it
  matches on), `core/raft_msg/membership_payloads.rs` (selected by the lifted `apply_membership_to_payload`),
  `raft/linearizable_read/linearizer_option.rs` (the read options; its two conversions from the host
  `ReadPolicy` are `external`, T6; `with_wait_timeout(mut self)` demuted, T3). 7 modules, 33 items.
- **Opaque host fields** (`external_type_specification` in `shims/verus_glue.rs`): `RuntimeConfig` (atomics),
  `ClientResponderQueue<T>`, `PendingReadQueue`, `PendingRead`, `PendingReadDeadlineNotifier`, `RuntimeStats`,
  `Linearizer`, `ProgressResponder<T>`, and `HostMetricsRecorder`: a host newtype over the carrier's
  `Arc<dyn MetricsRecorder>` (Verus has no trait objects; the field's type in the port-own preamble changed
  to it). Their operations are `assume_specification`s with no contract (16: the read queue's five, the
  responder queue's `push`, the notifier's `set_deadline`, the two stats recorders' five, `Linearizer::new`);
  the read queue's `drain_expired` took a named closure parameter `F` in place of `impl FnMut` so that it
  can be specified (T4, host file). The lease-read completion these implement is boundary row K material
  for O4 (the carrier decides admission; the queue decides when a pending read is answered).
- **Glue functions** (T11, `external_body`): the host config's `heartbeat_interval`, the three runtime flags
  (`enable_heartbeat/elect/pre_vote`: atomic loads), `instant_sub`, `duration_add`, and the responders'
  completion (`respond`, `progress_respond`, `core_responder_progress`: `on_complete` of an external trait
  on an opaque type, and the `CoreResponder::Progress` constructor).
- **Carrier rewrites** (`scripts/port_openraft_carrier.py`, applied by the lift after `wrap_verus`): `for c in
  preconditions` → `.iter()`; `Batch::of([x])` → `vec![x]` (a provided trait method; the batch is a `Vec` at
  this type config); `into_iter().flatten()` and `zip(responders)` written as loops (the log-id iterator as
  `leader_append_entries` already does); `Option::map` with a closure → `match` (7); `Option<&LogId> >=
  Some(..)` written out (`None < Some`); `Some(ref x)` → `Some(x) = &..`; `index + 1` → `succ` (2, as the
  tier); clock arithmetic through the glue (6); `impl fmt::Display` arguments of `send_heartbeat` and
  `does_vote_match` → `&str` (T4: they are only formatted into compiled-out log lines, and the callers pass
  literals); the `runtime-stats` feature's parameter and block removed (T9: the feature is not defined in
  this crate, the code was never compiled). 45 ledger lines in the carrier.

Result: **708 verified, 0 errors, 0 automatically chosen triggers** on the pinned and the rolling Verus
(675 + 33); the ledger stays at 81.3% verbatim (the carrier has no whole-file original and is not in the
table). The whole verified region of roadmap §3 is now inside `verus!`; O2 is complete.

## 10. O3: panic-freedom and the structural invariants (in progress, started 2026-10-06)

The rule is raft-rs's A5: every routed panic site is a proof obligation. `check(b)` requires `b`,
`check_eq`/`check_ne` require the (structural) equality or inequality, `abort` requires `false`, and the
glue's `unwrap_glue`/`expect_glue` carry vstd's contract (`present()`: the value is there). Debug-only
checks are stated invariants the code relies on, so they are obligations in every build (the seed drops
`#[cfg(debug_assertions)]` and reads `cfg!(debug_assertions)` as true; 7 sites). The work is in
`scripts/port_openraft_o3.py` (the `O3` table and the specification texts appended to the files),
`scripts/port_openraft_fns.py` (the progress vector's contracts) and `shims/verus_glue.rs`.

**The inventory.** Flipping the glue produced **84 obligations** in the region (26 `unwrap`/`expect`, 46
`assert`/`debug_assert`, 12 `unreachable`/`panic`, by site). The run now stands at **670 verified, 77
obligations** (2026-10-06, end of the first day): 27 at the Engine's entry points and 10 in the carrier (the
boundary rows the handlers' preconditions reached: every one is a `requires` to be stated on the entry point as a
B/K row, by the user's decision of 2026-10-06), 36 inside the handlers (preconditions of the
state's and the leader's operations that follow from the Engine invariants `wf` to be stated: the leader's last id
continues the log, its vote is the state's, the progress vectors are well formed), 4 in
`proposer`/`raft_state`/the output (the clock-progress reorder, `update_committed`'s commit rule, two rlimit
splits in the following handler, `Leader::new`'s `wf` postcondition). The lower layers (`log_id/`, `vote/`,
`progress/`, `io_progress`, `log_id_list`, `vec_progress`, `membership_state`, `read_log_id`,
`log_state_reader`) are discharged or carry explicit preconditions.

**Contracts stated so far** (188 ledger lines, pure additions) include, beyond step 0: the state's rules
as spec functions (`RaftState::{wf, accept_ok, accept_vote_ok, append_ok, commit_ok, log_below_vote}`), the IO
cursor rule (`cursor_le`), `LogIdList::wf` with `append`/`extend`/`purge`/`by_last_leader` contracts, the
membership state's four preconditions (committed id's index, a new membership above the effective one, no
truncation of the committed membership, same id ⇒ same membership: B rows), the following handler's rows
(entries consecutive after `prev` and ascending, S4's prev-below-commit, the snapshot's id against the leader's
vote and the local commit, the cursors), the leader handler's rows (`leader.wf()`, no transfer, the next id
continues the log, the leader's vote at least the accepted io's), the vote handler's (`state.wf()`; the
`become_following` check), and the voter predicate `Membership::is_voter_spec` (BTreeSet views, vstd's
`laws_cmp`). 26 T3 rewrites, 21 T16 lines, 5 host-contract checks, 2 trusted residues, 7 debug checks made unconditional.

**Step 0: the orders, equalities and clones are specified.** Nothing about a vote, leader id or log id
could be proved while their comparisons were unspecified (O2's `obeys = false` stubs). Found and recorded:
Verus (0.2026.08.02, and the rolling release) gives *no* specification to a derived `PartialOrd`,
`PartialEq` or `Clone` of a **generic** type (probes), and `assume_specification` on an in-crate derived
impl is an internal panic (`vir/traits.rs:586`); a `broadcast` lemma in the glue used by every module makes
the definition graph cyclic; the orphan rule forbids a `PartialOrdSpecImpl for bool`. What was done:

- the derived orders and equalities get trusted specification impls (`PartialOrdSpecImpl`,
  `OrdSpecImpl`, `PartialEqSpecImpl`: lexicographic / field-wise, by UFCS over the parameters'
  specifications): adv `LeaderId<Term, NID>`, `LogId<CLID>`, `RefLogId`, `Vote`, `UncommittedVote`,
  `CommittedVote`, `RefVote`, `LogIOId`; the hand-written `Vote::partial_cmp` and `IOId::partial_cmp` are
  verified against their specifications (`ref_vote_cmp_spec`, `IOId::io_vote_parts`/`last_log_id_spec`);
- **T16**: the leader-id traits (`NodeId`, `RaftLeaderId`, `RaftCommittedLeaderId`) require `Copy`, which
  both leader-id modes have, and the derived `Clone` of the generic log-id and vote types is written out as
  the copy it is with `ensures r == *self` (`Copy` derived on the non-generic `LogIOId`, `IOId`,
  `Inflight`, `LogIdRange`, `ProgressEntry`, `ProgressData`, which Verus then specifies itself); 20 lines;
- the vote and log-id traits gain spec functions (`leader_id_spec`, `committed_spec`, `constructible`,
  `index_spec`, `to_committed_spec`, `next_index_spec`, `has_prev`, `last_log_id_spec`, the progress
  entry's `id_spec`/`progress_spec`) with `ensures` on the accessors; Verus does not connect a
  trait-declared postcondition to a struct-literal tail expression at the impl, so the impls repeat it;
- `bool`'s order and the host clock's order (`std::time::Instant`, opaque) are stated as trusted facts
  (`lemma_bool_order`, an uninterpreted `instant_cmp` with the laws of a total order); the type
  configuration's facts the generic code requires (`clid_ok`, `eq_is_structural`, `clone_is_identity`,
  `order_reflexive`) are proved once in the glue (`lemma_clid_ok_adv`, `lemma_progress_facts_*`).

**Contracts so far** (ledger, pure additions): 116 lines of `requires`/`ensures`/spec fns, among them
`LeaderLogIds::new` (`first <= last`), `IOProgress::{accept,submit,flush}` (`cursor_le`: the cursor does not
go backwards), `VecProgress::{index,reset_at,update_at,update_progress,increase_to}` (the entry found has
the id; the progress does not go backwards for the entry), `LogIdList::{append,push_key_log_id,extend,
extend_from_same_leader,purge,by_last_leader}` (strictly ascending; `wf`), `Leader::{assign_log_ids,
update_clock,is_lease_valid,new}`, `Candidate::into_leader`, `RaftState::accept_log_io` (`io_vote_le`),
`ProgressEntry::{next_send,calc_mid,sending_start,with_inflight}`. 11 T3 rewrites (`Option::map` →
`match`, a `&mut` accessor named as its field, a by-value `for` as an index loop, a generic `clone` of a
`Copy` leader id as the copy).

**Host-contract checks** (`debug_assert_host!`/`unreachable_host!` → `check_host`/`abort_host`, trusted,
5 sites): the follower's acknowledgement lies within the request's range and does not go backwards, and a
snapshot request draws no conflict reply (K5, `inflight/mod.rs`); the clock is monotonic (K6,
`utime.rs`); without `allow_log_reversion` a conflict never lies below the acknowledged match (K8,
`progress/entry/update.rs`).

**Trusted residues** (2): `RefVote::partial_cmp` (15 lines, transcribed into `ref_vote_cmp_spec`; Verus
does not connect the impl's inherited postcondition for the lifetime-carrying type while callers see the
specification) and `CommittedVote::cmp` (total only for a total leader-id order, openraft's own
assumption). The glue's `unwrap_glue`/`expect_glue` bodies are `unwrap`/`expect` themselves (trusted; every
caller proves `present()`).

**Next.** The cascade: `RaftState::wf` (log ids well formed, IO cursors monotone, accepted vote), the
`Leader`/`Candidate` invariants, the Engine `wf` at every entry point, and the protocol-level
preconditions pushed to the Engine boundary as B/K rows. The work is on branch `openraft-o3` until the
region verifies with 0 errors again.

### 10.1 The Engine invariant and the boundary rows (2026-10-06, later)

**State: 693 verified, 31 obligations at 47 sites** (after TO4 and the first preservation proofs, below; the figures at the end of the first pass were 680 / 40 / 63) (branch `openraft-o3`, WIP commits). The ledger's
O3 lines: 265+ contract lines (`requires`/`ensures`/spec fns), 44+ T3 rewrites for the proofs, 22 T16 lines, 7 debug
checks made unconditional, 5 host-contract checks, 2 trusted residues.

**The Engine invariant.** `Engine::wf` = `state.wf()` ∧ `leader_wf()` ∧ `candidate_wf(candidate, state, id)` ∧
`pre_candidate_wf(pre_candidate)`:

- `RaftState::wf`: the log ids well formed, the accepted IO's vote at most the current vote (`io_vote_le`), the
  log's last leader id at most the current vote's (`log_below_vote`);
- `leader_wf`: the leader's two progress vectors well formed, its last log id *is* the state's last, its vote is the
  state's committed vote, the local commit's leader id is the leader's once past the noop id;
- `candidate_wf`: the candidate holds the state's (uncommitted) vote, which is this node's; its last log id is the
  state's and lies at or below the vote; `pre_candidate_wf`: only the progress vector's shape (a Pre-Vote round's vote is
  hypothetical and its last log id a snapshot).

Every Engine entry point `requires self.wf()`; the carrier's methods `requires self.engine.wf()`. All five predicates
are `#[verifier::opaque]`, revealed per function: a function-wide `reveal` of the *open* conjunction drove seven carrier
methods and eight Engine functions over the resource limit (the carrier only passes the invariant on; the Engine reveals
the parts it uses, the handlers `RaftState::wf` where they rebuild it).

**Boundary rows added** (A5 style, by the user's decision; each a `requires` with its `// [B row]`/`// [K row]`
comment): one responder per payload (`write_entries`); a membership has a configuration (`change_membership`,
`next_membership`, `Membership::change`); the payload carries a membership (`append_membership`); an AppendEntries
request carries the leader's *committed* vote and never this node's own (`handle_append_entries`, `append_entries`, the
carrier's `handle_append_entries_request`); the term does not saturate (`elect`/`pre_elect`/`do_elect`/
`elect_by_leadership_transfer`, the carrier's `handle_tick_election`; `RaftTerm::next` saturates at `u64::MAX`, where
a node would reject its own vote); the candidate establishing leadership holds this node's uncommitted vote at or above
its last log id (`EstablishHandler::establish`) and the node is a member (`establish_leader`); `next_send` never hands out
an empty inflight (`send_to_target`); a `Respond` command is postponed only with a condition (`postpone_command`); the
purge target never moves back (`update_purge_upto`); a committed id obeys the commit rule (`try_commit_quorum_accepted`,
pending). The initialize row (K2) and the lease row are from the first day.

**Contracts of the day.** Frames: the vote, the log ids, the membership state and the IO state across the
become-leader chain (`update_vote`, `update_internal_server_state`, `become_leader`, `become_following`,
`leader_append_entries`, `new_leader`, `extend_log_ids_from_same_leader`, `next_send`, `new_inflight_id`, the
replication handler's `append_membership`/`rebuild_progresses`/`rebuild_replication_streams`/`initiate_replication`/
`try_purge_log`, the log handler's four functions, the snapshot handler's two, `update_server_state_if_changed`); the
`&mut EngineConfig` frame (`*config == *old(config)`: only `resample_election_timeout` writes it); `old(state).wf()
==> state.wf()` on the functions that leave the invariant's fields. Meaning: `update_vote` says when it grants
(`r is Ok == is_ge(ref_vote_cmp_spec(..))`), what it leaves (the vote, the log ids when the vote is uncommitted, no
leader when the vote is another node's, a leader when `is_leader_spec` holds); `is_leading`/`is_leader` have spec
twins over `MembershipState::contains_spec`/`Membership::is_voter_spec`; the vote constructors say what they build
(`from_leader_id`: leader id *and* committed flag; `UncommittedVote::constructible` is false, since its constructor
ignores the flag — closed like `CommittedVote`); the leader id's `term_spec`/`new`; the u64 term's `next`
(`succ_spec`); `Candidate::new`/`grant_by`/`into_leader`; `Leader::new`'s `last_log_id`; `LogSegment::new`;
`LogIdList::last_ref`; the log-state readers (`purge_upto`, `last_purged_log_id`, `snapshot_last_log_id`, `io_*`) and
the IO state's setters/readers; `EntryPayload::get_membership` (`r is Some == self is Membership`).

**Verus finding: a returned handle of `&mut` borrows carries no contract.** Probes (`scratchpad/probe/mutret*.rs`,
`handle*.rs`): a function returning `Result<H<'_>, _>` with `H { leader: &mut L, .. }` cannot state anything the caller
keeps — neither about `*h.leader` (the postcondition is accepted but gives the caller nothing) nor about `self` after
the borrow ends; a handle *constructed through a function* (`H::new(..)`) loses the link to the owner's field too, even
with `ensures *r.leader == *old(leader)`; a handle built as a **struct literal at the use site** keeps everything
(reads and writes flow back to the owner), and `Option::as_mut()`/`as_ref()` on a field work. Consequences, all T3:
`EstablishHandler::establish` returns `bool` and `establish_leader` re-reads the leader from `self.leader`;
`new_candidate`/`new_pre_candidate` return nothing and the callers read the field; the carrier's `let mut lh =
self.engine.try_leader_handler()?` sites (`handle_get_linearizer`, `send_heartbeat`, `write_entries`,
`process_pending_reads`, `ensure_*_leader_handler`) remain obligations until a registered transformation (TO4: a
leader check, then the handle as a struct literal over `self.engine`'s fields) replaces the handle-returning helpers.

**Open obligations (40), by class.** (a) The carrier's handle sites above (7) and the carrier-level invariant
preservation (`handle_tick` after `handle_tick_election`: 2); (b) `ensures self.wf()` on the Engine's entry points — the
preservation proofs proper — not yet written: every Engine function that re-enters another (`elect` from
`handle_vote_resp`/`handle_pre_vote_resp`/`pre_elect`, `establish_leader`, `try_purge_log` after a snapshot or a purge
schedule, `update_vote` after `set_greater_log`) shows the gap (9); (c) the become-leader chain under
`RaftState::wf` revealed: `accept_log_io`'s `io_vote_le` after the vote update, `update_internal_server_state`'s
`state.wf()`, `new_leader`'s order, `leader_append_entries`'s `append_ok` (6); (d) protocol-level rows inside the
handlers, each a candidate B/K row or an invariant clause: `last_two_memberships` ⇒ `membership_state.append`'s order
(1), the snapshot install chain (`truncate_logs`, the cursors, `membership_install_snapshot`: 5), a single membership
payload per batch (1), the lease probe interval is non-zero (1, `Duration` has no Verus spec), the replication
handler's `is_leader` checks and `append_membership` order (3), `update_matching`/`update_conflicting`'s progress
order (4), `rebuild_replication_streams`'s node lookup and `next_send`'s `searching_end` bound (2: `leader_wf` clauses
to add), the commit rule at `try_commit_quorum_accepted`/`update_committed` (2); (e) the log-id list: `purge`'s
`wf`/`last` postconditions and `ref_at`'s "within the log" (3: `LogIdList::at_spec` to define), `update_clock`'s
permutation of ids (1); (f) three resource limits (`Engine::append_entries`, the following handler's
`append_entries`/`do_append_entries`, with `spinoff_prover`): to split.

**Next.** TO4 for the carrier handles; `ensures self.wf()` on the Engine's entry points with the preservation proofs
(the become-leader chain first); `Membership::wf` (voters ⊆ nodes, one configuration) as a `RaftState::wf` clause with
the payload K row; `LogIdList::at_spec` and `purge`'s postconditions; the rlimit splits.

**TO4 (2026-10-06, later): the carrier's handles built at the use site.** `scripts/port_openraft_carrier.py` (label `TO4`):
`Engine::try_leader_handler` and the carrier's `ensure_leader_handler`/`ensure_writable_leader_handler` return the *check*
(`Result<(), ForwardToLeader>`, with `ensures self.engine == old(self).engine, r is Ok ==> leader is Some && no transfer`),
and every former `let mut lh = …?` site builds `LeaderHandler { config: &mut self.engine.config, leader: match
self.engine.leader.as_mut() { Some(x) => &mut **x, None => unreachable }, state: …, output: … }` as a literal (the
replication handler likewise); `append_membership` reads the barrier through shared references. The handler functions the
carrier calls carry frames (`is_lease_valid`, `get_read_log_id`, `send_heartbeat`, `heartbeat_is_allowed`,
`quorum_activity_age`). All seven carrier handle sites are discharged. In the TO3 getter arguments the leader is passed as
`&mut **x` through the box (an implicit `Box` deref lost the contract).

**Preservation, first proofs.** `update_vote` ensures `r is Ok ==> state.wf()`: the accepted IO's vote stays at most the
new vote (`lemma_ref_vote_le_trans`), reflexivity for the freshly accepted IO (`lemma_ref_vote_refl`), the log's last
leader at most the new vote (`lemma_ref_vote_ge_leader` + `lemma_leader_id_ge_trans`); all three lemmas are *proved* from
the lexicographic specifications (`group_laws_cmp`), not trusted. `update_internal_server_state`, `become_leader`,
`become_following` ensure `state.wf()`; `leader_append_entries` ensures `state.wf()` and `leader.last_log_id ==
state.log_ids.last_spec()`; `Engine::lemma_leader_append_ok` gives the leader's append preconditions from the invariants
(used by the carrier's `write_entries` and by `become_leader`). `LogIdList::append`/`extend`/`extend_from_same_leader` and
`RaftState::extend_log_ids*` now require and ensure `wf` with strictly ascending indices (`push_key_log_id`'s ensures:
the key ids stay ascending; `clid_ok` gained `order_antisym` and `order_eq_is_eq`, proved for the adv mode).
`new_leader` says what it builds; `assign_log_ids` gives the last index when the range fits.

**K row: the log index does not saturate.** `next_index_spec` saturates at `u64::MAX`, so a leader's append cannot be
shown to continue the log at the top of the index range. `RaftState::has_room` (two indices of room) is required at every
Engine entry point and carrier method; the leader's append requires that the batch fits
(`next_index + payloads.len() <= u64::MAX`; the carrier's `write_entries` states it); the AppendEntries request spec
`append_request_ok` requires consecutive indices below `u64::MAX`.

Open now (34): the Engine's `ensures self.wf()` (re-entries: `elect` from `pre_elect`/`handle_pre_vote_resp`,
`establish_leader` from `handle_vote_resp` — a member B row to add there, `try_purge_log`, the carrier's
`handle_tick`), the install-snapshot chain (5), the replication handler's progress-order and membership rows (8), the
log handler's purge rows (3), `update_clock`, the lease interval, `last_two_memberships`, `initialize`'s state invariant,
`ensure_log_consecutive`'s row, and six resource limits (`LogIdList::append`/`extend`, `leader_append_entries`,
`Engine::append_entries`, the following handler's two) to split.

### 10.2 The fast path to zero errors (2026-10-07): boundary rows, triggers, the follower path

**State: 724 verified, 0 errors on the pinned Verus (0.2026.08.02) and on the rolling release (verus-0927), zero
auto-chosen triggers; branch `openraft-o3`, commit a0d78f4e.** By the user's decision of 2026-10-07 the protocol-level
facts left inside the handlers became boundary rows instead of being proved in O3: O4's coupling invariant gives them,
and proving them here without the ghost log would duplicate O4. O3 closes the structural part: the panic sites, the
Engine invariant at every entry point, its preservation along the election and leader-establishment paths, and the
resource limits.

**The mechanism.** `verus_glue::boundary_row(row: int, b: bool)` is a trusted proof function (`external_body`,
`ensures b`). Each call sits at the site that needs the fact, names its row, and is the only trusted step there; where
the fact is about a value computed in the call's arguments, the argument is first bound to a local (T3, recorded). The
rows are of three kinds: **B** (a protocol fact the abstract protocol guarantees; O4 discharges it from the coupling),
**K** (a property of the inputs or the configuration the host must guarantee), **S** (a structural fact left for O4
because its proof needs the log view or a construct Verus cannot follow here).

| Row | Kind | Site | Fact |
|---|---|---|---|
| 1 | B | `LogHandler::purge_log` | a purge target past the log's last index lies above the last id (the snapshot's id). **False** (F-O5); removed with the assertion it served on `openraft-fix` (2026-10-31) |
| 2 | B | `LogHandler::schedule_policy_based_purge` | the policy's purge target is at or above the scheduled one. **False at the pin** (upstream d3e8d70e, 2026-10-18, found by upstream's turmoil fuzzer). On `openraft-fix` the upstream fix is ported (`[fix, B row 2]`: update only a target above the scheduled one) and the row is removed; without the fix and without the row, the verifier rejects `update_purge_upto`'s precondition (2026-10-31) |
| 3 | B | `LogHandler::calc_purge_upto` | the log has an id at `purge_end - 1`. **Proved** (2026-12-05): from `snap_in` and the snapshot id `update_snapshot` leaves (§24) |
| 4 | B | `FollowingHandler::append_membership` | a membership entry from the leader lies above the effective one. **Proved** (2026-12-05, §25): from row 26's last clause and the batch's consecutive, ascending ids |
| 5 | B | `FollowingHandler::install_full_snapshot` | a conflict's truncation point lies above the purged prefix and the committed membership |
| 6 | B | `FollowingHandler::install_full_snapshot` | the snapshot's log io is at least the accepted io (proved in O4-5, 2026-10-08: the leader's vote is the vote, `RaftState::wf`) |
| 7 | B | `FollowingHandler::install_full_snapshot` | the snapshot's id is at least the apply and snapshot cursors (proved in O4-5, 2026-10-08, from the entry's conditional cursor row: the snapshot is above the commit there) |
| 8 | B | `FollowingHandler::install_full_snapshot` | a snapshot membership with the committed id is the committed membership |
| 9 | B | `ReplicationHandler::append_membership` | it is called by the leader (`server_state == Leader`, `is_leader`). **False** (2026-10-31): a leader the membership in force no longer contains reaches it (upstream #2169); now finding row 5 (`coupling.md` §10) |
| 10 | B | `ReplicationHandler::append_membership` | the leader's new membership entry lies above the effective one. **Proved** (2026-10-31): `append_membership` requires the effective id below the entry (index, leader order); `leader_append_entries` requires `eff_below_vote`; the carrier proves it from `mem_ids_in` (`lemma_eff_below_vote`) |
| 11 | S | `update_matching`, `update_conflicting` sites | the progress updater keeps the entry's id (the updater is a returned `&mut` handle, §10.1). **Proved** (2026-10-31): `new_updater`, `Updater::new` and the two updates are specified with Verus's prophecy operator `final` (`#[verifier::deprecated_postcondition_mut_ref_style(false)]`), so the caller sees what the handle wrote; S row 34 is proved the same way |
| 12 | B | `ReplicationHandler::try_commit_quorum_accepted` | the quorum-accepted id obeys the commit rule (`commit_ok`). **Proved** (2026-10-31, `fcommit::lemma_commit_ok_here` from `lemma_commit_guard`'s new ensures and `mem_ids_in`) |
| 13 | K | `ReplicationHandler::rebuild_replication_streams` | every progress target is a node of the effective membership. **Proved** (2026-12-05): `entries_noded`, from `VecProgress::new_from`'s `ids_from` (§24) |
| 14 | B | `ReplicationHandler::initiate_replication` | a progress entry's `searching_end` is at most the log's next index. **Proved** (2026-10-31): a new clause of `Leader::wf`, `ends_ok`: every entry's window ends at most one past the leader's last log id. A fresh entry starts there (`Leader::new`, `rebuild_progresses`); an acknowledgement moves it to one past an id of the log (`lid_in`, K row 34); a conflict only lowers it; `reset_at`/`move_down` now state that they only reorder; `initiate_replication` requires the leader's last id to be the log's |
| 15 | B | `ReplicationHandler::initiate_replication` | `next_send` hands out a non-empty inflight (the probe range is non-empty). **Proved** (2026-10-31): `start < end` by row 14 (`calc_mid` now states its bounds); both ends are log ids at or above the purge, and the log's leaders do not decrease. `RaftState::probe_ok` states the last two: upstream's `validate` check `last_purged_log_id <= purge_upto`, and the log order. The invariant gives it (`lemma_probe_ok`, from `snap_in`, `log_mono`, `log_ids_agree`), a leader's append keeps it (`lemma_probe_ok_append`), and `next_send`, `initiate_replication`, `append_membership`, `leader_append_entries` and the become-leader chain require it |
| 16 | B | `update_at`, `reset_at` sites | the matching progress moves in the direction the vector's order expects. **Proved** (2026-10-31) with row 11: a conflict keeps the matching or resets it to the bottom |
| 17 | K | `LeaderHandler::leader_append_entries` | a client batch holds at most one membership entry. 2026-12-05: a precondition of `leader_append_entries` and `write_entries`, no longer a call (§24) |
| 18 | K | `LeaderHandler::heartbeat_is_allowed` | the quorum-loss probe interval is non-zero (a host check, `debug_assert_host!`) |
| 19 | B | `Engine::trigger_purge_log` | the log has an id at the purge index. **Proved** (2026-10-31, `purge::lemma_purge_index`) from `snap_in`'s new clauses: the scheduled target is a log id of this log, nothing is purged before one is scheduled, and the target is at most the snapshot (upstream's `RaftState::validate`) |
| 20 | B | `Engine::trigger_purge_log` | the requested purge target is at or above the scheduled one. **Proved** with row 19 |
| 21 | B | `RaftState::update_committed` | the cluster-committed id obeys the commit rule. **Proved** (2026-10-31): `update_committed` requires it, and the carrier proves it (`lemma_learn_lc`, `lemma_commit_ok_here`) |
| 22 | S | `Leader::update_clock` | the clock progress keeps its ids when it reorders. **Proved** (2026-12-05): `update_at` and `increase_to` ensure `ids_kept` (§23) |
| 23 | K | the carrier's election, `VoteHandler::update_internal_server_state` | a voter is a node of the membership (openraft's membership validation). **Proved** (2026-12-05): `mem_wf` gains `voters_noded` (upstream's `ensure_voter_nodes`); the election reads its own voter check, `VoteHandler` takes `voter_noded`, proved from the invariant (`contract-audit.md` §9, §23 here) |
| 24 | B | `Engine::handle_pre_vote_resp` | a node that reaches a pre-vote quorum is a member. **Proved** (2026-12-14): `Engine::wf` gains `round_member` (an open Pre-Vote round of a node that is not a leader is a member's); the commit step keeps it by `lemma_learn_round` (`contract-audit.md` §9, §27 here) |
| 25 | B | `FollowingHandler::append_entries` | a conflicting entry lies above the purged prefix and the committed membership (S4) |
| 26 | B | `FollowingHandler::append_entries` | the batch after the conflict point continues the truncated log (indices, order, membership, below `u64::MAX`). **Proved** (2026-12-05, §25): `lemma_conflict_continues`, from row 25, the request's K row 36 and B row 37, and two new invariant clauses at index 0 |
| 27 | S | `FollowingHandler::truncate_logs` | truncating the log keeps `RaftState::wf` (the new last id is an earlier key's leader at a lower index). **Proved** (2026-12-05): from `probe_ok`'s leader order (§24) |

Entry-level rows stated as `requires` (from §10.1 and since): the log index does not saturate (`RaftState::has_room`,
every Engine entry point and carrier method; a leader batch fits below `u64::MAX`); the term does not saturate (the
election entry points, `handle_pre_vote_resp`, the carrier's tick and notification); AppendEntries and
InstallSnapshot carry the leader's committed vote, never this node's own; `initialize` runs on a fresh store (no
accepted io, no membership entry); a campaigner is a member; the establish rows; one responder per payload; a
membership payload; a membership has a configuration; a postponed `Respond` has a condition; the read path's apply
ceiling (`handle_get_linearizer`).

**Matching loops.** The last resource limits (`LogIdList::append`/`extend`, the follower's `append_entries` and
`do_append_entries`, which failed even at six times the limit) were quantifier matching loops: contracts of the form
`forall|i| 0 < i < n ==> P((#[trigger] x[i]), x[i - 1])` create the term `x[k - 1]` at every instantiation, which
triggers the next one. All fifteen such quantifiers were rewritten to the two-variable form
`forall|i, j| #![trigger x[i], x[j]] 0 < i < n && j == i - 1 ==> P(x[i], x[j])` (no new terms), found by bisecting
with `assume(false)` (`--profile` exhausts memory on this crate).

**Other changes of this stretch.** `LogIdList::wf` is index-only (strictly ascending key indices above the purged
index); the leader-monotone half returns with O4's log view and row 27. The leader invariant was split into
`Engine::leader_shape` (vote-independent) and `leader_wf`; `update_vote` requires the shape and re-establishes the
invariant when the node leads. `establish` and `accept_vote` gained frames on the configuration (the node id was lost
through them). `following_leader_vote` leaves the Engine. The state invariant is carried along the follower path
(`append_entries`, `ensure_log_consecutive`, `truncate_logs`, `install_full_snapshot`). TO3's leader extraction derefs
the box explicitly (`Some(x) => &mut **x`).

**What O3 does not yet state.** `Engine::wf` is required at every entry point and proved preserved by the election
entry points (`elect`, `elect_by_leadership_transfer`, `pre_elect`) and through leader establishment; the other entry
points (`handle_append_entries`, `handle_install_full_snapshot`, the vote request/response handlers, the purge and
transfer triggers, `startup`, `initialize`, `refresh_server_state`, the carrier's direct handler calls) do not yet
`ensure self.wf()`. Their callers outside the region (the async runtime) are where the invariant would be needed, and
O4's per-step proof of the coupling invariant includes it.

### 10.3 O4-8 (2026-10-08): the replication stream's request builder lifted

`replication/stream_state.rs` `next_request` (lines 62-120) and `update_sent` (185-196) are lifted verbatim into the
port-own carrier `replication/stream_protocol.rs` (`StreamProtocol`), as `core/protocol.rs` (TO1). Seeded into the
tier with it: `replication/event_watcher.rs`, `replication/replication_context.rs`, `errors/replication_closed.rs`.
Changes beyond the seed's usual rewrites, all recorded by the table labels:

| Change | Where | Why |
|---|---|---|
| TO5: `async fn` -> `fn`, `.await` dropped at the host helpers (`get_log_id_range`, `read_log_entries`, `backoff_if_enabled`) and the storage-error notification (`verus_glue::notify_storage_error`) | `next_request` | Verus erasure fails on any verified `async fn` in this crate (an internal error; a small crate verifies one). Each removed `await` is a call of the host helper, whose result the proof takes only through its contract, so the core may run between any two calls as before |
| T3: `rx.borrow_watched().clone()` / `rx.borrow_and_update().clone()` -> `verus_glue::read_accepted` / `read_committed` | `next_request` | a watch receiver's guard type is not specifiable |
| host helpers `get_log_id_range`, `read_log_entries`, `backoff_if_enabled`: `external_body`, bodies `unimplemented!` | the carrier's preamble | the carrier is a verification artifact (as `CoreProtocol`); the runtime keeps `StreamState` |
| `ReplicationContext::notify_*`, `ReplicationClosed::new`: `external_body` | seeded files | an async notification over the core's channel; a reason formatted with `to_string` |
| `SharedReplicateBatch` compiled out (T1) | `shims::metrics`, re-exported from `core` | the batch histogram (`base2histogram`) |

## 11. O6, first item (2026-10-07): openraft's own unit tests against the port

**Result: of openraft's 411 unit tests that belong to the verified region, 343 run against the port: 336 pass and 7
fail by design; the other 68 cannot run against the port for the reasons below. No test fails unexpectedly.** On the
pinned original all 608 tests of the openraft library pass (`cargo test -p openraft --lib`, the baseline). Of the
Engine's own tests (`engine::`, 205), 180 run and 177 pass. The 28 unit tests of the quorum-set crate's ported modules
also run and pass. The region still verifies after the changes below (724 verified, 0 errors, pinned and rolling).

**How.** `scripts/openraft_tests/run.sh` (driver crate `scripts/openraft_tests/main.rs`):
1. `scripts/port_openraft_tests.py` writes the 52 test files the port's `#[cfg(test)]` declarations name (engine/tests/*,
   the handlers' `*_test` modules, raft_state/tests/*, membership, progress, ...) from the pinned original, through the
   seed's own per-line rules (re-anchoring, monomorphization) plus test-side forms. These are the handler call form after
   TO3/TO4: a getter call becomes the associated call over the Engine's fields, and a bound handler becomes the struct
   literal. A test configuration helper replaces openraft's `engine/testing.rs`: `UTConfig` = the port's `C`, plus
   `log_id`, `blank_ent`, `to_vec`, `leader_log_ids_of`.
2. Verus builds the port with `--no-verify --compile --test` through the driver crate, which includes the port under
   its own path (as the raft-rs bench driver does). `anyhow` and `pretty_assertions` are stub crates linked with
   `--extern`.
3. The run is compared with `scripts/openraft_tests/expected.txt`, the by-design differences with their reasons. The
   script fails on any other failure, and on a listed failure that passes.

**Changes to the seed (test code only, ledger label "O6 test code").** `TEST_RULES` map the tests' type
configuration (`UTConfig` → `C`, `crate::testing` → `engine::testing`, `impls::Vote` → `Vote`). They also map the node
type: `()` becomes `EmptyNode` in type arguments, values and expected strings. `unroute_test_code` restores, inside every
`#[cfg(test)]` item, the std assertions, `unwrap` and `expect`. The seed routes these to the glue, whose `check` and
`unwrap_glue` are proof obligations with no run-time effect (O3), so without this step every test would pass. The same
function marks test items `#[verifier::external]`, because Verus does not erase `#[test]` functions inside `verus!`.
It also rewrites literal arguments to the T4 signatures (`Vec` for `impl IntoIterator`, `&Vote` for `impl Borrow`,
`LeaderLogIds` for a leader's id list). Six inline test modules are disabled (`#[cfg(any())]`, each with its reason).
`shims/host_runtime.rs` gains a test-only `try_recv` on the oneshot receiver (tokio's).

**The 7 by-design failures** each expect a run-time check to panic (`should_panic` or `catch_unwind`): three snapshot
conflicts in `install_full_snapshot`, two non-monotone `IOProgress` updates, an invalid `LogIdRange` (validit, T10), and
an out-of-range `Inflight::ack` (K5). In the port each such check is a proof obligation or a host contract, with no
run-time effect, and the test drives the code outside its verified contract. **One test is skipped**: the two-shot
responder ordering test waits on a future the port's host runtime never completes.

**The 68 region tests that cannot run**, by reason:

| Tests | Reason |
|---|---|
| 24 (`std_log_id`, `leader_id_std`, `raft_term_impls`) | the std leader-id mode and integer term types other than u64; the port is the adv mode over u64 |
| 9 (`log_id_list_test::test_get_key_log_ids_*`) | the async storage helper `get_key_log_ids` and its mock reader, outside the port |
| 13 (`command_name`, `command_scheduler`) | the strum-derived `as_str`/`ALL`/`COUNT` (the derive is dropped), and `Config::default` of the host configuration |
| 4 (`core::raft_core`) | tests of the async `RaftCore`, of which only the decision methods are lifted (§7) |
| 3 (`elect_test`) | a second type configuration over openraft's deterministic-RNG runtime (election-timeout resampling) |
| 3 (`forward_to_leader_test`) | a second type configuration with u64 nodes |
| 5 (`log_id::tests`) | the generic `RaftLogId::to_type`, removed in the port (T4) |
| 5 (`raft_vote`, `leader_id_cmp`) | user vote and leader-id types; the port's traits carry the O3 specification functions |
| 2 (`notification_name`, `node`) | the strum derive; a user `NodeId` type |

**What this shows and does not show.** The 336 passing tests check, on the port, the behaviour openraft's authors
specified for the Engine, its handlers, the state, the log-id list, the progress vectors and the membership. This
covers most of the T3 rewrites recorded in this ledger (iterator chains as loops, `Option` combinators as matches,
the handler call form TO3/TO4, returned handles, monomorphization). It does not compare the port with the original
under random inputs (the raft-rs differential harness, port-audit of raft-rs §8). That is O6's second item.

## 12. O6, second and third items (2026-10-09): the differential harness and the cost

**Result: across 288 random cluster runs (3 and 5 nodes, 18 scenario mixes, 8 seeds, 10,000 steps each; 224 before
O8-4 added the four membership mixes), the port and the pinned original produce byte-identical traces. The port's protocol code costs the same as the original's:
0.97 to 1.07 of the original's time in the simulated cluster, and 0.90 to 0.99 on openraft's own
`leader_append_entries` benchmark.**

### 12.1 How

The harness lives in `scripts/bench/openraft/diff/`. One cluster simulation, `diff_common.rs`, is compiled twice.
It sees only the names its `prelude` exports. On the original side, `orig_prelude.rs` maps them to openraft's own
types at the pinned commit, under a type configuration spelled as the port's: adv leader ids, u64 terms and
nodes, `EmptyNode`, `Vec` batches. On the port side, `port_prelude.rs` maps them to the port's types
(monomorphized to `C`).

**The boundary is where `RaftCore` calls the protocol code.** The simulation plays everything around that
boundary:
- `RaftCore`'s command executor, with the same scheduling, postponing, pending responds and progress-driven
  commands as `run_engine_commands`;
- a log store whose writes become visible on submission and durable on flush, flushed in order;
- the state-machine worker;
- the replication streams and the heartbeat workers, reduced to the requests they send and the notifications
  they raise;
- a network that reorders and drops messages, and can partition a minority of nodes for hundreds of steps;
- crash and restart from the durable store, rebuilt as `StorageHelper::get_initial_state` builds it (the snapshot
  installed, the committed entries re-applied, a hole below `last_applied` purged);
- snapshots: building on a trigger (`trigger_snapshot`), the state-machine worker's build and install jobs, purging
  after a build, the snapshot transmitter (the current snapshot sent whole, a lost transfer retried), and the
  follower's install;
- a lost AppendEntries RPC reported to the core as a progress error, as `send_progress_error` reports it;
- linearizable reads, with the read-deadline notifier;
- the external commands (elect, pre-vote, heartbeat, transfer leader).

Both builds run the same calls into the protocol code:
- the Engine;
- the lifted `RaftCore` methods (`handle_notification`, `handle_append_entries_request`, `write_entries`,
  `handle_get_linearizer`, `send_heartbeat`, `handle_tick` through `Tick`);
- the host text that calls the Engine directly. This text is not lifted, and the prelude copies it verbatim:
  `handle_vote_request`, `handle_initialize`'s elect, `HandleTransferLeader`, `handle_external_command`.

**What is printed.** Every command executed (its `Display`) is printed, and so is every message delivered and
every notification handled. Each node's vote, server state, last, committed, applied and purged log ids, the
leader's progress and whether a candidate exists are printed after every step. A summary line checks that the
applied sequences of all nodes agree. A statistics line counts commands by kind and fault events.

**The two builds:**
- **Original** (`make_orig.py`): a copy of the pinned workspace, built with cargo (nightly-2026-03-01, as
  openraft pins it, `--features bench` for the unit state machine). It has three edits:
  1. `TokioInstant::now()` reads a virtual clock that the driver advances.
  2. `core/diff_core.rs` holds the carrier `OrigCore` with the nine fields, and the same 19 methods the port
     lifts. They are extracted verbatim from `raft_core.rs` by the seed's own extractor and the `LIFTS` table.
     Visibility is widened to `pub(crate)`.
  3. The driver is mounted at the crate root.
- **Port** (`make_port.py`): a copy of `src/ports/openraft`, built by `verus --no-verify --compile -C
  opt-level=3`, which erases the ghost code. Its edits are the same in kind:
  1. Visibility of the lifted methods.
  2. `HostInstant::now()` reads the same virtual clock, and the oneshot receiver's test-only `try_recv` is
     compiled in.
  3. The driver is mounted inside the port's module tree. Its modules are private to it, as openraft's are to
     its crate root.

  Neither copy changes verified logic.
- **Determinism.** Election timeouts are sampled from a range one millisecond wide (`[150, 151)`), so both
  random generators return the bound. The one instant that reaches the trace (a heartbeat's sending time) is
  printed as microseconds of the virtual clock, because the two display shims format wall-clock instants
  differently.
- `diff.sh [seeds] [steps]` builds both sides, runs every (cluster size, scenario, seed) triple, and compares
  the traces with `cmp`.

### 12.2 Scenarios and coverage

The scenario mixes (`knobs` in `diff_common.rs`) are:

| cfg | Mix |
|---|---|
| 0 | No faults |
| 1 | 5% message drops |
| 2 | Partitions |
| 3 | Partitions with pre-vote |
| 4 | Drops, partitions, pre-vote, heavy writes |
| 5 | Partitions with one-entry requests |
| 6 | Heavy drops and partitions, a fast clock |
| 7 | Crashes |
| 8 | Crashes, partitions, pre-vote |
| 9 | Crashes, drops, partitions, heavy writes |
| 10 | External commands |
| 11 | External commands with crashes, partitions, pre-vote and drops |
| 12 | Snapshots (two log entries kept after a snapshot) with partitions |
| 13 | Snapshots with crashes, partitions, drops, pre-vote |
| 14 | [O8-4] Membership changes (the last node starts outside the membership) |
| 15 | [O8-4] Membership changes with crashes, partitions, drops, pre-vote |
| 16 | [O8-4] Membership changes with snapshots and partitions |
| 17 | [O8-4] Membership changes with snapshots, crashes, partitions, drops, pre-vote |

A crash happens only when all of the node's log writes are flushed. The lossy crash (unflushed entries lost) was
outside the storage contract the port assumed until O10-9 (2026-10-26), and is the F-O2 setting, witnessed separately.
Since O10-9 the proof's restart starts from a certificate (K row 41 restated in `coupling.md`): a crash that loses
accepted, unflushed log writes is in scope; the two windows that stay out are a step whose vote io flushed but whose
log io did not, and a conflicting append whose truncation flushed but whose entries did not. The simulation runs
below predate O10-9 and still crash losslessly.

Counts over the 288 runs (2026-10-10, with the membership mixes; the 224-run counts of 2026-10-09 are in the
git history):

| What the runs covered | Count |
|---|---|
| Commands executed | 293,743 |
| `SaveVote` | 12,253 |
| `SendVote` | 4,137 |
| `SendPreVote` | 1,859 |
| Leader establishments and rebuilt streams (`RebuildReplicationStreams`) | 3,891 |
| Leader step-downs (`CloseReplicationStreams`) | 2,114 |
| Truncations | 263 |
| Transfer-leader broadcasts | 101 |
| Snapshots built | 3,815 |
| Purges | 918 |
| Snapshots sent (`ReplicateSnapshot`) | 146 |
| Snapshots installed | 100 |
| Crash-restarts | 7,346 |
| Partitions | 2,917 |
| Messages cut | 92,802 |
| Messages dropped | 5,122 |
| Client writes | 37,076 (16,989 accepted) |
| Linearizable reads | 24,193 (9,897 answered) |
| Membership requests (mixes 14–17) | 6,825: `AddVoterIds` 1,079, `RemoveVoters` 1,108, `ReplaceAllVoters` 1,077, `AddNodes` (a learner) 1,249, `RemoveNodes` 1,216, `append_membership` 1,096 |
| Membership entries applied (the request completed `Ok`) | 690 |
| Membership requests refused | 6,041: `InProgress` 3,173 (a change is in flight), `ForwardToLeader` 2,231, `LearnerNotFound` 400, `UnsupportedMembershipTransition` 118, `UncommittedLeaderLog` 87 (the barrier), `EmptyMembership` 27, `LogEntryDiscarded` 5 |

Every run's applied sequences agree. The membership mixes drive joint and uniform configurations, learners added
and promoted, voters removed (the leader included, which then steps down), memberships appended directly, and the
responder paths (`ClientWriteResponse` on apply, `LogEntryDiscarded` on purge and truncation); the state line
carries each node's membership state, so a divergence in the effective or committed membership would show.

**Not covered:**
- The lossy crash in the simulation (the proof covers it since O10-9, but for the two windows named above).
- The replication stream's request builder (`StreamProtocol::next_request`, O4-8), except its completion rule. The
  simulation builds the requests itself and calls the payload's own `update_sent`, which is the verified part of
  the builder that decides what is sent next. The rest of the builder is a few calls in a fixed order:
  - the range is read (`get_log_id_range`);
  - the entries are read (`read_log_entries`);
  - the leader is checked;
  - the commit is read off the watch channel.

  The two reads are host code, external in the port, and the commit read is a host glue call. To run the builder
  itself, each side needs its own replication channels and log reader. The port side would also need a second
  implementation of these host helpers, so a difference would mostly measure that implementation. F-O1, the race
  at this site, is a property both builds share, so no differential run can show it.

### 12.3 Cost (`bench.sh`)

The protocol time is the wall time spent inside the calls into the protocol code. The simulation around them is
the same code in both builds. Each figure is the median of 5 runs of 20,000 steps, seed 1. The micro benchmark is
openraft's `benches/bench/leader_append_entries.rs` at the `write_entries` boundary: an established leader of a
three-node cluster appends batches, and the emitted commands are dropped as the original's `clear_commands`
drops them.

| Scenario | Original | Port | Port / original |
|---|---|---|---|
| sim n=3 cfg=0 | 5.87 ms | 5.87 ms | 1.00 |
| sim n=3 cfg=2 | 3.59 ms | 3.50 ms | 0.98 |
| sim n=3 cfg=7 | 5.70 ms | 5.50 ms | 0.97 |
| sim n=3 cfg=10 | 5.48 ms | 5.61 ms | 1.02 |
| sim n=5 cfg=0 | 7.50 ms | 7.69 ms | 1.02 |
| sim n=5 cfg=2 | 4.78 ms | 5.08 ms | 1.06 |
| sim n=5 cfg=7 | 7.35 ms | 7.31 ms | 0.99 |
| sim n=5 cfg=10 | 6.88 ms | 7.34 ms | 1.07 |
| leader_append, batch 1 | 397 ns | 359 ns | 0.90 |
| leader_append, batch 16 | 1,090 ns | 1,077 ns | 0.99 |
| leader_append, batch 256 | 10.57 µs | 10.50 µs | 0.99 |

In the simulation, each protocol call is short, so the timer's own cost (two clock reads per call) is a visible
part of both columns. The ratios are what the table shows, not the absolute times. The micro benchmark times a
batch-sized call and has no such floor.

The ratios sit inside run-to-run noise. The port's representation changes do not show:
- T3: loops for iterator chains, matches for `Option` combinators;
- TO3/TO4: the handler call forms;
- T4: `Vec` for `impl IntoIterator`;
- the erased ghost state.

### 12.4 What is left of O6

The runtime host is left: openraft's own `RaftCore` driving the port's Engine, with openraft's integration
tests, and turmoil and Jepsen if feasible. The port is monomorphized to one type configuration, and openraft's
runtime is generic. The host therefore needs either a fork whose type configuration is the port's (as Timely
D5's fork replaces `timely::progress`), or a generic shell over the port.

## 13. O6, the runtime host (2026-10-09): openraft's runtime over the verified port

**Result: openraft's own runtime runs over the verified port, unchanged.** This runtime is `RaftCore`, the
replication streams, the heartbeat workers, the state-machine worker, the storage helper and the `Raft` API.
The fork forms a cluster, elects, replicates, commits and applies. On openraft's `benchmarks/minimal` workload
it runs at 0.96–1.08 of the original's end-to-end throughput.

### 13.1 The fork (`scripts/bench/openraft/fork/make_fork.py`)

The fork is a copy of the pinned workspace. It builds with plain cargo against `vstd` at the revision the Timely
fork uses, which erases the ghost code, with Verus's rustc (1.98.1, `env.sh`). Its `openraft` crate is
assembled in seven steps.

1. **The port, verbatim.** The port is mounted at `crate::ports::openraft`, the RaftOR spec it names at
   `crate::protocol::RaftOR`, and the set lemmas at `crate::common::collections`, the same paths as in the
   main crate. The port copy's edits:
   - its 149 `mod` declarations are widened to `pub(crate)`, and the 19 lifted methods to `pub(crate)`
     (visibility only);
   - its runtime shims are mapped to the real crates (`fork_shims.py`): openraft-rt, Tokio as the host runtime,
     rand, anyerror, futures-util, and the core's `SharedReplicateBatch`;
   - its ghost-only imports are guarded for the plain build (`fork_ghost_imports.py`, from the Timely fork);
   - the derives and macros the seed dropped (TO2) and the runtime needs are restored: `add_async_trait` on
     the five storage traits (their futures must be `Send` to be spawned) and `VariantName` on the command
     and notification names (the runtime statistics index by them);
   - two host shims become openraft's own code: `Config` (the port carries the slice the Engine reads) and
     the read-deadline notifier (the port's records the deadline; openraft's spawns the timer task).
2. **The carried files.** Each of the 157 original files the port carries becomes a glob re-export of the
   port's module. The children the port leaves out (test modules, the std leader-id mode, test helpers) are
   not built, and neither is `testing` (the storage test suite).
3. **The runtime.** The other 87 original files are monomorphized to the port's `C` by the seed's own
   rule (`make_fork_mono.py`). The state machine `SM` stays generic where the runtime is generic over it,
   and is erased only from the port's own types.
4. **`RaftCore` runs the lifted methods** (`fork_core.py`):
   - the 19 methods and 4 free items the port lifts are removed from `raft_core.rs`;
   - the 7 fields they touch become one field `core: CoreProtocol` (the port's carrier);
   - `self.<field>` becomes `self.core.<field>`, and a lifted call becomes a call on the carrier;
   - `Raft::new` builds the carrier.
5. **One definition per slice item** (`fork_slices.py`). Where the port carries a slice of a host file, the
   host file keeps everything else and re-exports the port's items, the ones the verified code builds:
   - 13 error types;
   - `ReadPolicy`;
   - `Linearizer` (its await half stays host code);
   - the reply-channel aliases;
   - `StreamAppendResult`.

   `metrics::SerdeInstant`, which the port copies bare, goes the other way: the port's copy re-exports the
   host's.
6. **Adapter edits** (`fork_adapt.py`, 81 host edits), each at a call site whose shape the port changed:
   - the handler call forms (TO3/TO4): `try_leader_handler` returns `Result<(), _>`, and handler methods
     are associated functions over the Engine's fields;
   - `voter_ids`/`learner_ids` return a `Vec` (T4);
   - `VoteResponse::new` takes `&Vote` (T4);
   - `as_slice` for the `Vec` batches;
   - the ghost argument of the lifted append-entries handler;
   - the state machine's snapshot data is `()`, as the port's configuration fixes it. Four runtime types
     whose only use of `SM` was that data get a marker field;
   - the storage helper builds the port's `RaftState`, with its ghost field and without `Valid`.
7. **Host code the port leaves out, verbatim** (`fork_impls.rs`):
   - `ReplicationClosed`'s `Display`/`Error` (a thiserror derive, TO2);
   - `LogIdList::get_key_log_ids`, the async storage helper.

**Not in the fork:**
- The port's lifted request builder (`StreamProtocol::next_request`, O4-8). It is the synchronous rewrite
  (TO5) of an async function whose host helpers await. The runtime keeps openraft's async `StreamState`, the
  same text minus the TO5 rewrite.
- `Raft::with_state_machine` (`ExternalFunc`): the port's state-machine command is over `()`.
- The std leader-id mode.
- The legacy v1 network crate.
- The `serde` and `runtime-stats` features.

### 13.2 The benchmark (`make_bench.py`, `bench/`, `e2e.sh`)

The benchmark is openraft's `benchmarks/minimal` (in-memory log store, empty state machine, in-process
network) over the port's type configuration. It is written once and built twice:
- against the unchanged pinned original, with the configuration spelled over openraft's types
  (`bench/tc_orig.rs`);
- against the fork, with the port's `C` itself and the sources monomorphized by the fork's rule.

Both builds use the same toolchain and release profile (thin LTO, one codegen unit, as `benchmarks/minimal`
sets). The bench's own changes from upstream:
- the payload is `u64` and the snapshot data `()`;
- the network implements the v2 trait directly instead of going through the legacy v1 adapter (a crate
  generic over the type configuration);
- the stores sit behind local handles (in the fork the storage traits take no type parameter, so an impl
  for `Arc<_>` is not allowed);
- the arguments come from environment variables.

### 13.3 Cost

The workload is a 3-node cluster: `clients` concurrent clients each write their share of `n` entries to the
leader, and the clock stops when the leader has applied all of them. Each row is the median of 5 runs that
alternate the two builds, on a shared 128-core machine (load about 26).

| Workload | Original (op/ms) | Fork (op/ms) | Fork / original | Original runs | Fork runs |
|---|---|---|---|---|---|
| 1 client, n = 20,000 | 10 | 10 | 1.00 | 10 10 10 9 10 | 10 10 10 10 10 |
| 64 clients, n = 300,000 | 201 | 201 | 1.00 | 207 207 199 201 198 | 197 216 199 201 207 |
| 256 clients, n = 1,000,000 | 325 | 313 | 0.96 | 330 328 319 318 325 | 330 309 313 320 310 |
| 1,024 clients, n = 2,000,000 | 393 | 376 | 0.96 | 393 391 384 402 394 | 385 373 369 376 387 |
| 1,024 clients, batch 4, n = 2,000,000 | 790 | 851 | 1.08 | 794 790 789 774 803 | 850 850 855 879 851 |

Up to 64 clients the two builds are equal. At 256 and 1,024 single-entry clients the fork is about 4%
slower: the ranges overlap at 256 and barely overlap at 1,024. With batches of 4 it is 8% faster, with no
overlap. Neither difference has been attributed. Two candidates:
- the erased `Valid` wrapper (the original checks the state on access), which would favour the fork;
- the T3 rewrites on the leader's paths, which could cost.

The Engine-level measurements (§12.3) put the protocol code itself at 0.90–1.07. The verified port does not
change openraft's end-to-end cost beyond these few percent.

### 13.4 What this does not show

openraft's integration tests do not run on the fork. They are written against memstore's type configuration
and the legacy crate, both generic over it, and would need the same monomorphization (roadmap O6, option B).
The fork runs one workload: elections at start-up, then replication, commit and apply. It does not exercise
snapshots, membership changes or failures; the differential harness (§12) covers those at the Engine boundary.

## 14. O10-10 (2026-10-26): the follower's reply made specifiable

The reply binding (coupling.md E1, O10-10) needs the value the `Respond` command carries to be a spec-level
function of `append_entries`'s result. Three expressions stood in the way, each a `From`/closure whose
specification the port had deferred (O2: `obeys_from_spec` false). They are written out, logic unchanged:

| Change | Where | Why |
|---|---|---|
| T3: `self.entries.last().map(\|e\| e.log_id()).or_else(\|\| self.prev_log_id.clone())` -> `if n > 0 { Some(self.entries[n - 1].log_id()) } else { self.prev_log_id }`, with `ensures r == self.seg_last()` | `LogSegment::last` | the closures have no spec; `LogId` is `Copy` |
| T3: `self.append_entries(vote, segment).map_err(Into::into)` -> a `match` building `StreamAppendError::HigherVote(rv.higher)` / `Conflict(cl.expect)` | `Engine::handle_append_entries` | `From<RejectAppendEntries> for StreamAppendError` has no spec (its `FromSpecImpl` is the deferred stub) |
| T3: `Respond::new(stream_result, tx)` -> `Respond::AppendEntries(ValueSender::new(stream_result, tx))` (`ValueSender::new` gains `ensures r.value == res`) | `Engine::handle_append_entries` | `From<ValueSender<StreamAppendResult>> for Respond` is `external_body` with no spec |
| T3: `return Err(From::from(e))` -> `return Err(RejectAppendEntries::RejectVote(e))` | `Engine::append_entries` | `From<RejectVote> for RejectAppendEntries` has no spec |

Two contract clauses were added to seeded functions (no code change): `VoteHandler::update_vote` ensures a refusal
names this node's vote (`e.higher == old(state).vote.data`), `FollowingHandler::ensure_log_consecutive` ensures a
refusal is a `ConflictingLogId`.

## 15. O10-13 T7 (2026-10-27/28): the reply queue made specifiable

The reply binding became an invariant (`Engine::resp_ok`, coupling.md §3b) that follows a queued reply into
`pending_responds` and to the host's pop. The host's queue code needed contracts, and one generic constructor a
specification. Logic unchanged throughout:

| Change | Where | Why |
|---|---|---|
| T3: `.map(\|p\| p.into_respond())` -> `.map(\|p: PendingRespond<V>\| -> (r: Respond) ensures r == p.respond { p.into_respond() })` | `pending_responds::pop_if_satisfied` | an exec closure exposes nothing without its own `ensures`; `pop_if_satisfied` now ensures the front reply left only once the actual cursor is at or above its io |
| contract only: `ensures r == T::respond_of(ValueSender { value: res, tx })`, `#[verifier::external_body]`, bound `T: RespondOf` | `Respond::new` | the trait method `From::from` has no specification a generic caller can read; `RespondOf` (command.rs) names the variant per value type, and the four one-line `From` impls are the trusted fact |
| contract only: bound `T: RespondOf`; ensures split into `r is Some ==> out_frame` and `r is None ==> out_frame_but_last` with the queued refusal named | `VoteHandler::accept_vote` | the refusal it queues must be bound by its caller |
| contract only: `ensures` on `PendingRespond::new/wait_for/into_respond`, on `EngineOutput::postpone_command` (a reply on `IOFlushed{io}` joins `on_log_io` with that io; other commands go back to the front) | respond_command.rs, engine_output.rs | the lemmas `lemma_resp_ok_postpone/pop` read them |
| `mod respond_command` -> `pub(crate) mod respond_command` | engine/mod.rs | the pending-reply type is named by `resp_ok` |
| contract only: `out_frame` now also says no new `Respond` and the pending queue is unchanged; `handle_append_entries`/`handle_install_full_snapshot` ensure `out_frame_but_last` | view.rs, engine_impl.rs | the three functions that queue a reply are the only ones that may |

## 16. O10-14 (2026-10-28): IOMatch at the replication stream

The lifted `StreamProtocol::next_request` (`replication/stream_protocol.rs`, body verbatim since O4-8) gained a second
postcondition and one proof block; no code changed:

| Change | Where | Why |
|---|---|---|
| contract only: `ensures` the request's components are sends recorded at a state of the stream's vote (`stream_snapshot`, `stream_sent`) | `next_request` | IOMatch at the stream, the entries half (coupling.md §2.12) |
| proof block after the request is built: `boundary_row(57, ..)` (K row 57), then `lemma_stream_sent` | `next_request` | the trusted part is where the values come from; the match with the log is proved |
| host helper contract: `read_log_entries` ensures the entries are consecutive from right after `prev` (`seg_consecutive`) | `read_log_entries` (external, the host's log reader) | K row 53 stated in full |

## 17. O10-15 (2026-10-28): the heartbeats made specifiable

| Change | Where | Why |
|---|---|---|
| new port file: `HeartbeatEvent` verbatim (T1: the `Clone`/`PartialEq`/`Eq` derives and `Display` dropped, only the host and tests use them) | `core/heartbeat/event.rs` | the event the lifted `broadcast_heartbeat` builds |
| host stub `HeartbeatWorkersHandle` (`new_host`, `broadcast` with `requires hb_events_sent`, both external) | `core/heartbeat/mod.rs` | K row 58; the queue's IOMatch is the caller's obligation |
| `Config` gains `heartbeat_min_interval: Option<u64>` and its accessor, verbatim (`config/config.rs`), with an `assume_specification` in `core/heartbeat/mod.rs` | `config/mod.rs` | read by `broadcast_heartbeat` |
| `CoreProtocol` gains `heartbeat_handle` | `core/protocol.rs` (and the stand-in in `scripts/bench/openraft/fork/fork_core.py`, `scripts/bench/openraft/diff/port_prelude.rs`) | the field the lifted method touches |
| lifted `RaftCore::broadcast_heartbeat`: TO4 (`try_leader_handler` is the check, the leader read through a shared borrow), T3 (`progress.iter().filter().filter().map()` as a loop pushing the events), `pub(crate)` (private upstream), the ghost Engine passed to `broadcast` | `core/protocol.rs` | IOMatch for the heartbeat workers (coupling.md §2.14); not in `LIFTS`, so the fork keeps upstream's |
| contract: `update_matching` requires the acknowledged id held in the shadow log (K row 34 in full); `ack_ok` states it | `replication_handler/mod.rs`, `coupling/commit.rs` | the leader invariant's new clause |

## 18. `openraft-fix` (2026-10-31): the fixes of F-O1 and F-O3

On this branch two sites are no longer upstream's code on purpose (`fixes.md`); every changed line carries
`[fix, F-Ox]`. The seed tables were not updated, as for the O10 edits: the port files are the source of truth.

| Change | Where | Why |
|---|---|---|
| fix: the commit read before the leader check, both reads through `verus_glue::read_commit_then_accepted` (T3: the watch receiver's guard), `leader_commit` taken from that read | lifted `next_request` (`replication/stream_protocol.rs`) | F-O1; upstream patch `f_o1_fix.patch` |
| contract: `leader_changed` ensures `!r ==> accepted_io.io_vote_parts().0 == self.leader_vote.leader_id`; `IOId::leader_id`, `LogIOId::leader_id` ensure their value | `replication/replication_context.rs`, `raft_state/io_state/{io_id,log_io_id}.rs` | the check's meaning, for the commit obligation |
| new port files: `InflightAppend` (verbatim, monomorphized, `C::now()` through the glue, `Display` external) and `InflightAppendQueue` (struct `external_body`; `push` and `drain_acked` take the lock and call the verified `push_queue` and `drain_acked_queue`, with the host's ghost stream; `new`, `drain_conflicted` upstream's, `external_body`) | `replication/inflight_append.rs`, `replication/inflight_append_queue.rs` | F-O3; upstream patches `upstream/f_o3_fix.patch` (main), `f_o3_fix.patch` (pin) |
| fix: `InflightAppend::answered` (false when pushed); `drain_acked` marks the oldest unanswered request answered and credits its time if the response acknowledges it, then drops the answered requests at the front that `matching` covers. Replaces the first fix (e1e00652, `last_end`), which was wrong (`fixes.md` §2) | `inflight_append.rs`, `drain_acked_queue` | F-O3 |
| fix: the debug assertion `Some(upto) > self.last()` in the purge past the last index removed; the precondition that served it removed from `LogIdList::purge` and `RaftState::purge_log`, and boundary row 1's call from `LogHandler::purge_log` | `engine/log_id_list.rs`, `raft_state/mod.rs`, `engine/handler/log_handler/mod.rs` | F-O5; upstream patch `upstream/f_o5_fix.patch` |
| fix: upstream d3e8d70e ported: `schedule_policy_based_purge` updates the target only when it lies above the scheduled one (the let chain as a nested `if`, T3); boundary row 2 removed | `engine/handler/log_handler/mod.rs` | B row 2 (an upstream bug fixed after the pin) |
| T3: `q.iter_mut().find(\|req\| !req.answered)` as an index loop; the update in place as `remove` then `insert` (vstd has no `&mut` through `VecDeque` indexing); `while let` as `loop` + `match` | `drain_acked_queue` | Verus |

## 19. O14 (2026-11-14): the send interface

A message is handed to the queue only after its step's segment is certified and its `Send` is recorded
(`roadmap.md` §0.7). The edits to ported files:

| File | Edit | Kind |
|---|---|---|
| `engine/engine_output.rs` | `push_command` and `prepend_command` require `!net_cmd(cmd)`; new `hand_out(&mut self, state, cmd, Ghost(m))`, the same body as `push_command`, requiring `msg_cert(*state, cmd, m)` | spec; one added function with `push_command`'s body |
| `engine/engine_impl.rs` | `do_elect`, `pre_elect`, `handle_append_entries`, `handle_install_full_snapshot`: `self.output.push_command(c)` is `self.output.hand_out(&self.state, c, Ghost(m))`. In `do_elect` and `handle_install_full_snapshot` the ghost recordings (`ghost_flush_all` + `ghost_campaign`; `ghost_snap_install`; `ghost_snap_stale`) are moved before the hand-out. No executable statement is reordered | call renamed, ghost argument; ghost code moved |
| `engine/handler/vote_handler/mod.rs` | `accept_vote` takes `Ghost(rm)`, the refusal's message, and requires it certified when the vote is refused; its `output.push_command` is `output.hand_out(state, ..)` | ghost parameter; call renamed |
| `engine/handler/vote_handler/accept_vote_test.rs` | the two calls pass `vstd::prelude::Ghost::assume_new()` | test call sites |

## 20. A24 (2026-11-21): the send records

The Engine and a replication stream each keep a record of what they handed out (`roadmap.md` §0.10). No executable
statement changed but the one rewrite in the first row. The edits to ported files:

| File | Edit | Kind |
|---|---|---|
| `engine/engine_impl.rs` | `handle_vote_req`: the four `return VoteResponse::new(..)` / tail expressions are `let vr = VoteResponse::new(..); <ghost record>; return vr` (the reply is named so that the record can state it) | **T3**, same value returned, same order of evaluation |
| `engine/engine_output.rs` | field `gsent: Tracked<IoRec<..>>` (erased), initialised in `default` and `new`; `hand_out` takes a second ghost argument, the destinations, and extends the record in a `proof` block; the queue's other methods state the record unchanged | ghost field, ghost parameter, spec |
| `engine/engine_impl.rs` | the five `hand_out` calls pass the destinations (`let ghost ds = ..`); every step states `sent_step`, `sent_gains` or `sent_same`; `establish_leader` states the record unchanged; `handle_install_full_snapshot`'s clause `out_frame_but_last(..)`, which sat behind a `//` on the line before it, is on its own line | ghost, spec |
| `engine/handler/vote_handler/mod.rs`, its test | `accept_vote` takes `Ghost(rd)`, the refusal's destination; the test's two calls pass one more `Ghost::assume_new()` | ghost parameter; test call sites |
| `engine/handler/replication_handler/mod.rs` | `update_matching`, `try_commit_quorum_accepted`, `update_progress`, `update_local_progress` state the record unchanged | spec |
| `core/protocol.rs` | `self.heartbeat_handle.broadcast(events, Ghost(e))` at the end of `broadcast_heartbeat` is `self.hand_heartbeats(events, Ghost(e))`, a new function whose body is that call after a `proof` block that extends the record; the carrier's steps state the send direction | **T3** (a call moved into a one-call function); ghost, spec |
| `replication/stream_protocol.rs` | field `gsent` (erased); `next_request` extends it in a `proof` block; the host functions and `update_sent` state it unchanged | ghost field, spec |

**Phase 2 (2026-11-22): send menus and the receive record.** The send records hold every component a receiver
reads, and a receive record, `EngineOutput::grecvd`, holds what each entry was handed (`roadmap.md` §0.10, phase 2).
No executable statement changed but the rewrite in the first row.

| File | Edit | Kind |
|---|---|---|
| `engine/engine_impl.rs` | `handle_pre_vote_req`: the three `return VoteResponse::new(..)` and the tail expression are `let vr = VoteResponse::new(..); <ghost record>; return vr`, as `handle_vote_req`'s in phase 1 | **T3**, same value returned, same order of evaluation |
| `engine/engine_output.rs` | field `grecvd: Tracked<IoRec<..>>` (erased), initialised in `default` and `new`; the queue's methods state it unchanged | ghost field, spec |
| `engine/engine_impl.rs` | the handlers that are handed a message (`handle_vote_req`, `handle_vote_resp`, `handle_pre_vote_resp`, `handle_install_full_snapshot`, `append_entries`) extend `grecvd` in a `proof` block and state `recvd_gains` and `recv_step`; the other steps `recvd_same` | ghost, spec |
| `engine/handler/vote_handler/mod.rs`, `replication_handler/mod.rs` | the helpers state `grecvd` unchanged | spec |
| `core/protocol.rs` | `handle_notification`: in the vote and Pre-Vote response arms, the four `if`s (two nested in each) that had no `else` gain an `else` whose body is a `proof` block (the response the Engine is not handed is recorded there); the other arms extend the record in `proof` blocks; `handle_append_entries_request` states the receive half | ghost (an `else` with only a `proof` block is erased), spec |
| `coupling/fcommit.rs`, `coupling/read.rs` (port-own) | `ghost_learn_commit` and `ghost_ae_echo` extend `grecvd` with the commit share and the read probe they record | ghost |
| `replication/stream_protocol.rs` | `next_request` records `stream_menu` (the entry components, the commit shares, the read probes) | ghost |

**Phase 2, step 3 (2026-11-22): each record entry tagged with its physical message.** No executable statement
changed.

| File | Edit | Kind |
|---|---|---|
| `engine/engine_output.rs`, `replication/stream_protocol.rs` | the records' element type is `(int, LRaftMessage, PMsg)` (`coupling/wire.rs`, port-own); `hand_out` and `next_request` cross the tagged menu and state its closure | ghost field type, spec |
| `engine/engine_impl.rs` | the crossings and the step statements are tagged; `handle_install_full_snapshot` gives `sent_step` on both paths (`lemma_sent_step_one`) and its rlimit is 60 | ghost, spec, verifier attribute |
| `engine/handler/vote_handler/mod.rs` | `accept_vote`'s refusal gain is tagged with the reply's command and states its closure | spec |
| `core/protocol.rs` | the heartbeats are tagged per event (`hb_twires`); the notifications' readings are tagged (a payload reading, or a row's) | ghost, spec |
| `exec_bridge.rs` (port-own) | the streams' sends are tagged; `theorem_exec_openraft_pnet`; `lemma_orc_kept` hides `Engine::coupled` | proof |

## 21. OCH (2026-11-29): the storage record and the storage interface

A command for the log store or the state machine enters the queue through one interface, which records it and asks
that it say what the node's state says (`coupling.md` §2.17). The edits to ported files:

| File | Edit | Kind |
|---|---|---|
| `engine/engine_output.rs` | field `gstore: Tracked<IoRec<Command>>` (erased), initialised in `default` and `new`; new `hand_store(&mut self, state, cmd)`, the same body as `push_command`, requiring `store_cmd(cmd)` and `store_cert(*state, cmd)` and extending the record in a `proof` block; `push_command` and `prepend_command` require `!store_cmd(cmd)`; the queue's other methods state the record unchanged | ghost field, spec; one added function with `push_command`'s body |
| `engine/handler/vote_handler/mod.rs` | `update_vote`: `output.push_command(SaveVote)` is `output.hand_store(&*state, ..)` | call renamed, one argument (the state, read only) |
| `engine/handler/following_handler/mod.rs` | `do_append_entries`, `truncate_logs`, `install_full_snapshot`: the same for `AppendEntries`, `TruncateLog`, the state machine's install; `do_append_entries` names the batch's last id (`let ghost`) and asserts it is the log's | call renamed; ghost |
| `engine/handler/leader_handler/mod.rs` | `leader_append_entries`: the same for `AppendEntries`; the loop that builds the entries states their ids (two invariant clauses); three assertions after it | call renamed; spec, ghost |
| `engine/handler/log_handler/mod.rs` | `purge_log`: the same for `PurgeLog` | call renamed |
| `engine/handler/snapshot_handler/mod.rs` | `trigger_snapshot`: the same for the state machine's build | call renamed |
| `raft_state/mod.rs` | `extend_log_ids` states the list's last id after a non-empty batch (`LogIdList::extend` ensured it already) | spec |

No executable statement changed but the seven calls' names and their added argument.

OCH-3 and OCH-4 (the same day; `coupling.md` §2.18):

| File | Edit | Kind |
|---|---|---|
| `engine/engine_output.rs` | `hand_store` takes a ghost argument, the node's state before the step, and requires `trunc_cert` of it for a `TruncateLog` | ghost parameter, spec |
| the five handler files of the table above | the seven `hand_store` calls pass it (`Ghost(*state)`; `truncate_logs` passes `Ghost(*old(state))`) | ghost argument |
| `engine/engine_impl.rs` | `next_progress_driven_command` names its result and ensures two clauses; one lemma call in a `proof` block | spec, ghost |

## 22. OCH-5 to OCH-8 (2026-11-30): the stored entries, the requests, and `Node`

**Edits to ported files** (`coupling.md` §2.20, §2.21, §2.23).

| File | Edit | Kind |
|---|---|---|
| `entry/raft_entry.rs`, `entry/entry.rs` | `RaftEntry::payload_spec`; `new` ensures the entry carries its payload | spec |
| `engine/engine_output.rs` | field `greq: Tracked<IoRec<Payload>>` (erased) and `take_requests`; `hand_store` ensures the record grew; five queue functions ensure `greq` is as it was | ghost field, port-own function, spec |
| `engine/handler/leader_handler/mod.rs` | `leader_append_entries`: one loop invariant clause, ghost bindings around `hand_store`, a `proof` block, one postcondition (`batch_stored`) | spec, ghost |
| `engine/handler/following_handler/mod.rs` | `do_append_entries`, `append_entries`: ghost bindings, a `proof` block, postconditions on the storage record | spec, ghost |
| `engine/engine_impl.rs` | `append_entries`: one ghost binding, a `proof` block, one postcondition (`follower_append_held`) | spec, ghost |
| `core/protocol.rs` | `write_entries`: its result named (`r`); `take_requests` called at its start (ghost effect only); a `proof` block; three postconditions. `fail_pending_reads` is `pub(super)` | spec, ghost; visibility |
| `core/mod.rs` | `pub(crate) mod node;` | declaration |
| eight files with a module-level `broadcast use` | the growth lemmas of the I/O records added to it | proof |

No executable statement of a ported function changed. `core/node.rs` is new and port-own (§4): forwarding
functions outside the verified region.

**The reference host is no longer upstream's text where it touches the node.** `port_prelude.rs` reached into
`core.engine`, `core.engine.state`, `core.engine.output` and the queues as `RaftCore` does; it now calls `Node`'s
functions. The shared driver `diff_common.rs` reached in at eighteen places; they are ten prelude functions now,
upstream's text on the original's side (`orig_prelude.rs`). A deliberate exception to "the host is upstream's
text" (user's decision, 2026-11-30), for the same reason as raft-rs's T10: a host that can reach the state
directly makes "every crossing goes through an interface" unfalsifiable.

**The differential harness (§12) had stopped building, and what it shows now.**
- *Stale since October.* `make_port.py` mounted the RaftOR specification only. The port has since come to import
  the ghost-log library (`protocol::ghost_log_*`, thirteen modules), `protocol::Raft`, its two bridge modules, and
  two `std` specifications that live in another port's shims. The harness is not in the gate, so nothing noticed.
  `make_port.py` now mounts them; `diff.sh` no longer stops at the first differing trace (`head` closing the pipe
  under `pipefail`).
- *Against the pinned original: 22 of 36 identical* (3 and 5 nodes, the 18 scenarios, one seed, 1,500 steps). The
  14 that differ are scenarios with crashes or membership changes. The first difference was read in three of
  them: a restarted former leader campaigns in a higher term where the original restores itself (F-O2, upstream
  #2236, ported); `change_membership` on a node that cannot write answers `ForwardToLeader` where the original
  answers `InProgress` (F-O4, upstream #2194, ported). Both are fixes the port carries and the pin predates. The
  other eleven were not read one by one: that they differ for the same two reasons is likely, not checked.
- *So the harness no longer says "the port is the original" for those scenarios.* It would again against a pin
  that has the fixes, or with the fixes switched off in the port. Neither was done.
- *What was used instead for this step:* the port against itself, host before and host after (§2.23).

**OCH-10, OCH-11 (2026-11-30), further edits to ported files** (`coupling.md` §2.25).

| File | Edit | Kind |
|---|---|---|
| `engine/pending_responds.rs` | `take_satisfied`, a verified loop over `pop_if_satisfied` | port-own function |
| `engine/engine_output.rs` | `push_returned_reply`, the body of `push_command` for a reply the Engine returned | port-own function |
| `coupling/view.rs` | `resp_bound_at`: a case for a Pre-Vote reply; `released_msg`, `taken_ok`, two lemmas; one assertion of `lemma_resp_bound_same_tl` dropped | spec, proof |

**OCH-12 (2026-11-30), further edits to ported files** (`coupling.md` §2.26). Ghost code and contracts only; no
executable statement changed.

| File | Edit | Kind |
|---|---|---|
| `core/protocol.rs` | `handle_state_machine_result`, `InstallSnapshot` branch: `ghost_settle` after the cursor's move (the second place the flushed cursor moves); `handle_local_io`: the settle through `lemma_inv_flush_settled` | ghost call, proof |
| `engine/handler/*/mod.rs`, `raft_state/mod.rs` | 47 contracts: "the flushed cursor is as it was" beside "the ghost state is as it was" | contract |
| `coupling/{gstate,view,purge,vote,follow,snap}.rs` | `log_ok = log_ok0 ∧ quiet`; the frame lemmas' and six ghost steps' premise on the cursor; `lemma_inv_flush_settled`; `taken_ok`, `theorem_respond_release` with no condition | spec, proof |

The reference host no longer runs `engine.handle_vote_req` and `output.push_command(Respond)` itself, nor
upstream's `drain_satisfied` iterator: it calls `Node::vote_request` / `pre_vote_request` and
`Node::take_satisfied_responds`, which return the four phases' replies as four lists in the iterator's order.

## 23. Contract-audit rows 22, 23 and B51 (2026-12-05)

Three trusted rows proved (`contract-audit.md` §9). Edits to ported files:

| File | Edit | Kind |
|---|---|---|
| `raft_state/membership_state/mod.rs` | `is_voter_in_effective_or_committed` names its result and ensures it | spec |
| `raft_state/mod.rs` | `voter_noded`, a port-own spec function | spec |
| `engine/handler/vote_handler/mod.rs` | `accept_vote`, `update_vote`, `update_internal_server_state` require `voter_noded(config.id)`; the `boundary_row(23)` call is a comment | contract |
| `engine/engine_impl.rs` | eight lemma calls in `proof` blocks (`lemma_inv_voter_member`) | ghost |
| `core/protocol.rs` | `handle_tick_election`, `handle_tick`, `handle_notification` require `self.id == self.engine.config.id` (`Node::new` builds them so); a ghost binding and `proof` blocks replace two `boundary_row(23)` calls; in `handle_get_linearizer`, `lemma_self_conf` replaces `boundary_row(51)` | contract, ghost |
| `quorum_set/quorum/quorum_set.rs` | `QuorumSet::ids_spec`, `ids_cond`; `ids` names its result and ensures it. The `Arc` impl's `self.as_ref().ids()` is `(**self).ids()`, as its `is_quorum` already was (`Arc::as_ref` has no specification in Verus; the deref is the same reference) | spec; **T3** |
| `quorum_set/quorum/quorum_set_impl.rs`, `membership/membership_impl_quorum_set.rs` | `ids_spec`, `ids_cond`; in `ids`, the two `for` loops name their iterators (`for config in it: ..`, `for id in jt: ..`) for their invariants; lemma calls in `proof` blocks | spec, ghost; **T3** (two labels each) |
| `membership/stored_membership.rs` | `ids_spec`, `ids_cond` | spec |
| `quorum_set/progress/vec_progress.rs` | `new_from`, `new` and `upgrade_quorum_set` ensure `voters_ok`; `update_at` and `increase_to` ensure the voter prefix keeps its ids, and (row 22) `ids_kept`, every id stays. `new_from`'s voter loop names its iterator (`for id in it: ..`); invariant clauses on it and on `upgrade_quorum_set`'s map loop; `proof` blocks | spec, ghost; **T3** (one label) |
| `proposer/leader.rs` | `Leader::wf` requires `voters_ok` of the read clock; `is_self_quorum` names its result and ensures it; in `update_clock`, a `proof` block replaces `boundary_row(22)` | spec, ghost |
| `engine/handler/replication_handler/mod.rs` | `rebuild_progresses`: a `proof` block (a fresh clock entry carries its id) | ghost |
| `coupling/vote.rs` | `ghost_become_leader`: one lemma call (`lemma_qs_conf`), since `voters_noded` is opaque | ghost |

The T3 rewrites change no executable statement: an iterator label is Verus syntax that names the loop's ghost
iterator, and `(**self)` and `self.as_ref()` are the same reference. The spec-side additions are in
`coupling/member.rs` (`voters_noded`, `lemma_voter_member`), `coupling/view.rs` (`lemma_inv_voter_member`),
`coupling/quorum.rs` (`union_upto`, `ids_upto`, `voters_ok`, `ids_kept` and their lemmas) and `coupling/read.rs`
(`lemma_self_conf`).

## 24. Contract-audit rows 3, 13, 17 and 27 (2026-12-05)

Four more trusted rows removed (`contract-audit.md` §9). Edits to ported files:

| File | Edit | Kind |
|---|---|---|
| `engine/handler/snapshot_handler/mod.rs` | `update_snapshot`: a `true` answer leaves a snapshot id; a `proof` block | spec, ghost |
| `engine/handler/log_handler/mod.rs` | `schedule_policy_based_purge`, `calc_purge_upto` require `wf`, `snap_in`, `has_room` and a snapshot id; a `proof` block replaces `boundary_row(3)` | contract, ghost |
| `engine/handler/leader_handler/mod.rs` | `leader_append_entries` requires at most one membership payload; a `proof` block replaces `boundary_row(17)` in the loop | contract, ghost |
| `core/protocol.rs` | `write_entries` requires the same | contract |
| `membership/membership.rs` | `get_node` and `learner_ids` name their results and ensure them; `learner_ids`'s loop names its iterator (`for x in kt: ..`); a `proof` block | spec, ghost; **T3** (one label) |
| `membership/stored_membership.rs` | the same, forwarded | spec |
| `quorum_set/progress/vec_progress.rs` | `new_from`, `new`, `upgrade_quorum_set` ensure `ids_from`; `new_from`'s two learner loops name their iterators (`for id in at: ..`, `for id in lt: ..`); invariant clauses; `proof` blocks. `increase_to`: one lemma call (row 22's chain, kept below the resource limit) | spec, ghost; **T3** (two labels) |
| `proposer/leader.rs` | `Leader::new` ensures `ids_from`; the learner ids' copy is named (`learner_ids_c`) | spec, ghost; **T3** |
| `proposer/candidate.rs` | `Candidate::new` ensures `learner_ids`; `grant_by` ensures it unchanged; `into_leader` ensures `ids_from` | spec |
| `engine/handler/establish_handler/mod.rs` | `establish` ensures `ids_from`; a `proof` block | spec, ghost |
| `raft_state/mod.rs` | `new_leader` ensures `entries_noded`; its learners argument and its result are named | spec, ghost; **T3** |
| `engine/engine_impl.rs` | `candidate_wf` gains the learners clause; `new_candidate` ensures it; `establish_leader`: a `proof` block | spec, ghost |
| `engine/handler/vote_handler/mod.rs` | `accept_vote`, `update_vote`, `update_internal_server_state`, `become_leader` require `voters_noded` of the effective membership; a ghost binding and a `proof` block in `become_leader` | contract, ghost |
| `engine/handler/replication_handler/mod.rs` | `append_membership` requires `voters_noded(m)`; `rebuild_progresses` ensures `entries_noded` (the learner ids' copy is named, `learner_ids_c`); `rebuild_replication_streams` requires it; `proof` blocks replace `boundary_row(13)` | contract, ghost; **T3** |
| `engine/handler/following_handler/mod.rs` | `truncate_logs`, `append_entries`, `ensure_log_consecutive`, `install_full_snapshot` require `probe_ok` and room below `u64::MAX`; a `proof` block replaces `boundary_row(27)` | contract, ghost |

The T3 rewrites change no executable statement. An iterator label names the loop's ghost iterator. A named copy
(`learner_ids_c`, `learners`, `r`) is the same expression bound to a name before its use; in `new_leader` the
learner ids are computed before the membership's copy instead of after it, and both only read `self`. The
spec-side additions are in `coupling/member.rs` (`entries_noded`, `lemma_ids_from_noded`, `lemma_eff_voters_noded`;
`lemma_mem_same` also states `voters_noded`), `coupling/quorum.rs` (`ids_from`; `ids_kept` made opaque, with
`lemma_ids_kept_refl` and `lemma_ids_kept_pointwise`) and `coupling/view.rs` (`lemma_inv_voter_member` also gives
`voters_noded`).

## 25. Contract-audit rows 4 and 26 (2026-12-05)

Two more trusted rows removed (`contract-audit.md` §9). Edits to ported files, all specification and ghost code (no
T3 rewrite):

| File | Edit | Kind |
|---|---|---|
| `engine/handler/following_handler/mod.rs` | `append_entries` requires the request's consecutive indices, their `u64::MAX` bound, terms above index 0, the ids' agreement, the first entry's leader at least the prev's, the prev's presence, `commit_in` and `mem_ids_in`; a ghost binding and a `proof` block replace `boundary_row(26)`. `append_membership` requires consecutive indices; a `proof` block replaces `boundary_row(4)` | contract, ghost |
| `engine/engine_impl.rs` | `handle_append_entries`: a `proof` block before the handler call (the request's rows against the state after the vote) | ghost |

The spec side: `coupling/follow.rs` gains `lemma_enc_le_leader`, `lemma_present_held`, `lemma_batch_leaders`,
`lemma_cut_eff` and `lemma_conflict_continues`; `coupling/member.rs` gains `RaftState::zero_held`, a clause of
`mem_ids_in` for each membership; `coupling/view.rs`'s `commit_in` gains it for the commit, with
`lemma_commit_in_frame` (what `commit_in` reads). `ghost_learn_commit` (`coupling/fcommit.rs`) hides `commit_in`
and carries it over by that lemma: the new clause's `at_view(0)` pushed the step past its resource limit (120).

## 26. Contract-audit rows 31 and 43 (2026-12-14)

Two more trusted rows removed (`contract-audit.md` §9); the two `boundary_row` calls are gone. Edits to ported
files, all specification and ghost code (no T3 rewrite, no executable statement changed):

| File | Edit | Kind |
|---|---|---|
| `engine/engine_impl.rs` | `establish_leader`: a lemma call (`lemma_inv_member_holds_log`) replaces `boundary_row(31)` | ghost |
| `engine/engine_config.rs` | `EngineConfig::no_reversion`, a port-own spec function: the configuration's `allow_log_reversion` is off (K8) | spec |
| `progress/entry/update.rs` | `Updater::update_conflicting` ensures that the matching stays when the entry's flag and the configuration's are off, and that the entry's flag is only ever cleared; `update_matching` ensures the flag unchanged | spec |
| `progress/entry/mod.rs` | `ProgressData::new` and `ProgressEntry::empty` ensure the flag off; `next_send` ensures it unchanged | spec |
| `proposer/leader.rs` | `no_revert` (opaque) and `Leader::no_reversion`, a new clause of `Leader::wf`; `lemma_no_revert_members`, `lemma_no_revert_same`; `Leader::new`: the entry closure ensures the flag off, one assertion, one `reveal` | spec, ghost |
| `engine/handler/replication_handler/mod.rs` | `update_conflicting` and `update_progress` require `config.no_reversion()`; a `proof` block replaces `boundary_row(43)`; `allow_next_revert` requires `!allow`; `rebuild_progresses` (the entry closure ensures the flag off), `update_matching`, `update_conflicting`, `update_progress`, `rebuild_replication_streams` and `initiate_replication` (one loop-invariant clause each) keep `Leader::no_reversion` in `proof` blocks | contract, ghost |
| `core/protocol.rs` | `handle_notification` requires `self.engine.config.no_reversion()` | contract |

`allow_next_revert` is called by no verified function of the port (the port carries no caller but the handler's own
test); that test (`update_conflicting_test.rs`, not verified) still calls it with `true`.
The run-time check in `update_conflicting`'s other branch (`debug_assert_host!`, K8 in §10's host-contract checks) is
unchanged: it is about what a follower reports, not about the flags.

The spec side: `coupling/member.rs` gains `RaftState::lemma_member_holds_log`, `coupling/view.rs`
`Engine::lemma_inv_member_holds_log`; `coupling/commit.rs`'s `lemma_after_ack` requires the caller's
`Leader::no_reversion` (as it does `ends_ok`) and `lemma_after_flush` that the entries' flags stay.

## 27. Contract-audit row 24 (2026-12-14)

The last trusted row about the code's own state removed (`contract-audit.md` §9); the `boundary_row(24)` call is
gone. Edits to ported files, all specification and ghost code (no T3 rewrite, no executable statement changed):

| File | Edit | Kind |
|---|---|---|
| `engine/engine_impl.rs` | `Engine::round_member`, a port-own spec function and a new clause of `Engine::wf`; in `handle_pre_vote_resp`, a `proof` block (`reveal`, one assertion) replaces `boundary_row(24)`; `elect` and `do_elect` require the membership only when there is no leader (`self.leader is None ==> ..`), `elect_by_leadership_transfer` and `pre_elect` as before | spec, contract, ghost |

`elect`'s weaker premise is sound for the code as it is: `do_elect` drops the pre-candidate, returns on a leader,
and reads the membership only after that return.

The spec side:
- `coupling/view.rs`: `RaftState::commit_not_due`, a new clause of `cc_vote_ok`; `inv_owed(v)` gains "a request at
  the current vote left no pre-candidate", and `lemma_inv_owed` takes it as a premise.
- `coupling/follow.rs`: `acc_req` and `conflict_req` gain `mid.pre_candidate is None`; `lemma_acc_log` and
  `lemma_acc_mono_order` hide the invariant's parts they do not read (the limit).
- `coupling/fcommit.rs`: `lemma_learn_round`, `lemma_learn_round_low`; `lemma_learn_lc` also ensures that the new
  commit's index is at most the accepted id's; `lemma_learn_post` calls `lemma_learn_round`.
- `coupling/member.rs`: `lemma_one_config`, `RaftState::lemma_member_commit_zero`.
- `coupling/snap.rs`: `lemma_snap_not_due`, called by `lemma_snap_post`.
