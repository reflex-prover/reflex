# libp2p-kad port audit (diff-1 ledger)

> Started 2026-10-05 at K1 (`roadmap.md` §1, §7). Subject: rust-libp2p `protocols/kad/src` at
> `4c08378612b6d410a22d141a0fe9df3e114b8755` (`libp2p-kad` 0.49.0), pinned in `third_party/libp2p-kad.lock`;
> `scripts/fetch_libp2p_kad.sh` fetches the reference copy, `scripts/port_seed_kad.py` seeds the port from it,
> and `scripts/port_diff_kad.sh` measures every entry of this ledger file by file. The port is
> `src/ports/kad/`. It is a new port of the **unmodified** upstream code, made after the abstract spec was
> committed (`roadmap.md` §6); the first cut's ports of the corrected fork (`src/ports/libp2p_kad/`,
> `first-cut.md`) are separate and untouched.

This document is the static chain of evidence for the claim "the port = the original". As for raft-rs and
Timely, the two diffs are recorded in separate ledgers: **diff-1**, the port diff (original source →
compilable version, no ghost code; this document), and **diff-2**, the instrumentation diff (pure additions;
from K3 on).

## 1. Porting discipline

The rules are raft-rs's and Timely's (`../raftrs/port-audit.md` §1, `../timely/port-audit.md` §1): change the
original as little as possible; never change code logic, only rewrite constructs the toolchain rejects into
supported ones; record every change; analyze consistency with the original afterwards, including performance.
Two rules are specific to this port:

1. **The original, not the fork.** The port starts from the pinned upstream source, not from the corrected
   fork of the first cut, and no finding is fixed in it. A defect the proof meets becomes a KG row or a finding
   (`roadmap.md` §5, §6); fixing comes later and separately.
2. **Mechanisms are shims, not rewrites.** The crate links no external crates, so the twenty crates the kad crate
   depends on are supplied by `src/ports/kad/shims/` with the smallest surface the ported sources touch, and every
   call site stays verbatim. In the K5 fork the port is compiled against the real crates instead.

## 2. Allowed transformations (diff-1 categories, with measurements)

T1–T9 are raft-rs's categories and keep their numbers; T10 is Timely's (SmallVec), reused. The "applied at K1"
column is what the seed and the hand edits changed; everything else waits for K2, when files enter `verus!` and
the subset restrictions bite.

| Category | No. | Transformation | Measured (probe) | Applied at K1 | Performance argument |
|---|---|---|---|---|---|
| logging | T1 | the `tracing` macros stay in the source; the shim macros expand to nothing, `enabled!` to `false` | 37 macro paths | 0 lines changed (shim) | zero cost: tracing is compiled out unless a subscriber is installed |
| combinators | T3 | iterator chains → explicit loops; closures inlined | 213 chain hits / 118 closures | 0 | equivalent |
| proof bindings | T3-bind | [K3-10, 2026-10-16] an application event's result, statistics and step bound to locals before the event is built, so that a proof can name the event (`query_finished`, `query_timeout`) | — | 4 sites | identical code |
| edition | T3-edition | a `let` chain (edition 2024; the crate compiles as 2021) → a nested `if` with the same evaluation order; none of the seven has an `else` | 7 sites | 7 sites (§4.2) | identical code after desugaring |
| generics / traits | T4 | the swarm traits stay generic; `Box<dyn ..>` in the handler | 44 generic sites, 2 `dyn` | 0 | — |
| unsafe removal | T5 | — | 0 | 0 | — |
| sorting | T6 | sort / search with a specification | 3 sites | 0 | equivalent |
| collection types | T7 | `HashMap` / `HashSet` / `VecDeque` / `BTreeMap` | 27 / 17 sites | 0 | — |
| strings / formatting | T8 | `format!`, `Display` | 5 sites | 0 | not on the hot path |
| other | T9 | one-off rewrites (`mem::take` ×3, …) | — | 0 | recorded item by item |
| T9-import | | import re-anchoring: `crate::` → `crate::ports::kad::`, and the external crates → `crate::ports::kad::shims::`; one `pub(crate) mod shims;` declaration in `mod.rs` | — | 175 paths + 1 declaration (§4.1) | none |
| T9-derive | | proc-macro attributes no shim can supply, dropped: `thiserror::Error` (7 derives, 11 `#[error(..)]`), `#[tracing::instrument(..)]` (2), prost's derives (3 `Message` → `Default, Debug`, the two traits it implemented that the crate uses; 2 `Enumeration`, whose `TryFrom<i32>` and `Default` the `prost` shim provides) and 14 `#[prost(..)]` field attributes; two multi-line derive lists joined to one line first | — | 37 (§4.1) | none: the derives generate `Display` text, tracing spans and protobuf encoding, none of which the protocol logic reads |
| SmallVec | T10 | `SmallVec<[T; N]>` → the shim's `SmallVec<A>`, a `Vec<A::Item>` behind SmallVec's name (as in the Timely port) | 13 sites | 0 lines of ported code changed (shim) | the inline storage for ≤ N elements is lost; measured in K5 |

**Pre-port probe (2026-10-05, `scripts/raftrs_compat_probe.py third_party/rust-libp2p/protocols/kad/src`, test
modules excluded):** 6,404 code lines in 21 files. Iterator chains 213, closures 118, generic sites 44, `dyn` 2,
`unwrap` / `panic` / `assert` 55, sort / search 3, `VecDeque` / `BTree*` 17, `HashMap` / `HashSet` 27, `mem::` 3,
`format!` / `String` 5, `unsafe` 0, `SmallVec` 13. The incompatible constructs sit inside the core functions
(`behaviour.rs` alone has 83 chain hits), so, as for raft-rs and Timely, "mark it external wholesale" is not an
option at K2, and the transformations will be statement by statement.

**K1 measurements (2026-10-05):** getting the port to compile needed T9-import, T9-derive and T3-edition only.
Every other category stays at zero lines changed: the external crates are behind shims, and code outside
`verus!` is compiled by rustc as it is.

## 3. What is ported, what is a shim, what is left out

### 3.1 File-level disposition

| upstream file | Lines (physical) | Disposition |
|---|---|---|
| `lib.rs` → `mod.rs`, `addresses.rs`, `behaviour.rs`, `bootstrap.rs`, `handler.rs`, `jobs.rs`, `kbucket.rs`, `kbucket/{bucket,entry,key}.rs`, `protocol.rs`, `query.rs`, `query/peers.rs`, `query/peers/closest.rs`, `query/peers/closest/disjoint.rs`, `query/peers/fixed.rs`, `record.rs`, `record/store.rs`, `record/store/memory.rs` | 11,642 | ported, file by file |
| `generated/{mod,dht.pb}.rs` | 164 | ported; the prost derives and attributes dropped (T9-derive) |
| `behaviour/test.rs` | 1,690 | carried because `behaviour.rs` declares it unconditionally; `#![cfg(test)]`, never compiled, not measured |
| the twenty external crates | — | **shims** (`src/ports/kad/shims/`, §3.2) |

At K1 everything compiles; the gate of `roadmap.md` §5 (one `Behaviour` with the `MemoryStore`, server mode, the
closest and fixed iterators, …) is K3's, stated as the coupling's `gate` predicate.

### 3.2 The shims

Two kinds. A **faithful** shim computes what the crate computes, so code running inside this crate behaves as the
original. A **signature-level** shim has the crate's types and method shapes and panics if its body is reached;
it stands for machinery the protocol core does not run inside this crate (the connection handler's I/O, the
protobuf codec, upgrade negotiation). In the K5 fork both kinds are replaced by the real crates.

| Shim | Stands for | Kind | Notes |
|---|---|---|---|
| `tracing` | the logging macros, `Level`, `enabled!` | faithful (no-op) | outside the proof |
| `thiserror` | the `Error` derive | macro-namespace placeholder | the derive is dropped (T9-derive); the name exists so `use thiserror::Error` resolves |
| `serde` | `Serialize`, `Deserialize` | marker traits | used only under the crate's optional `serde` feature |
| `uint` | `construct_uint!` | faithful | the one type declared, `U256`: little-endian limbs, `from_big_endian` / `to_big_endian`, `bit`, `leading_zeros`, `overflowing_add`, `checked_pow` / `pow`, panicking `+` / `-`, `^`, the order; `Display` prints hex (uint prints decimal; display only) |
| `sha2` | `Sha256::digest`, `Array<u8, U32>` | faithful | SHA-256 per FIPS 180-4; the digest is a 32-byte array behind the crate's type names |
| `bytes` | `Bytes`, `BytesMut` | faithful | owned byte vectors; reference counting is representation |
| `smallvec` | `SmallVec<[T; N]>` | faithful (T10) | a `Vec`; `inline_size` reports `N` |
| `fnv` | `FnvHashMap`, `FnvHashSet` | faithful | FNV-1a 64, so iteration orders match the crate's |
| `either` | `Either` | faithful | |
| `web_time` | `Instant` | faithful | `std::time::Instant`, which is what `web_time` re-exports on native targets |
| `rand` | `rng`, `random`, `random_range`, `Rng`, `RngExt`, `SeedableRng`, `StdRng` | faithful in shape | xorshift64*; the kad crate uses randomness for refresh targets, random peer ids and tests only |
| `futures` | `Stream`, `Sink`, the `*Ext` traits, `future::{ok, ready, Either, BoxFuture, poll_fn}`, `SelectAll`, `oneshot`, `AsyncRead`, `AsyncWrite` | faithful in shape | the traits are the crate's; `SelectAll` and `oneshot` are small implementations; `executor::block_on` panics (tests only) |
| `futures_timer` | `Delay` | faithful in shape | a deadline polled against the clock; no waker is registered (KG6) |
| `futures_bounded` | `FuturesTupleSet`, `Delay`, `Timeout` | faithful in shape | the capacity bound is kept; timeouts are not enforced inside this crate |
| `asynchronous_codec` | `Encoder`, `Decoder`, `Framed` | signature level | the byte stream (KG7) |
| `prost`, `prost_codec` | the `alloc` paths, `TryFrom<i32>` / `Default` for the two generated enums, `Codec` | `prost`: faithful; `prost_codec`: signature level | encoding is KG7 |
| `libp2p_identity` | `PeerId` | faithful | a multihash under the identity or SHA-256 code, byte encoding as the crate's; `to_base58` and `Display` print hex (display only) |
| `libp2p_core` | `Multiaddr`, `multihash::Multihash`, `ConnectedPoint`, `Endpoint`, `PortUse`, the upgrade traits, `DeniedUpgrade`, `util::unreachable` | mostly faithful | `Multiaddr` is held as its byte encoding; `with_p2p` appends the `/p2p` component unless the address already ends with this peer's (it does not detect a different peer's trailing `/p2p`, which needs the component parser); `iter` and `with` are signature level |
| `libp2p_swarm` | `NetworkBehaviour`, `ConnectionHandler`, the swarm and handler events, `ToSwarm`, `DialOpts`, `DialError`, `StreamProtocol`, `ConnectionId`, `ExternalAddresses`, `ListenAddresses`, `SupportedProtocols`, `SubstreamProtocol`, `StreamUpgradeError` | faithful in shape | the two traits have the crate's method signatures, so the ported `impl` blocks are verbatim; `ConnectionHandler`'s protocol bounds are the upgrade traits over `Stream` directly instead of the crate's `*UpgradeSend` aliases |

## 4. diff-1 ledger

### 4.1 Seed: import re-anchoring and proc-macro attributes (2026-10-05)

`scripts/port_seed_kad.py`, per file (the counts the script prints; `behaviour/test.rs` included):

| File | Rewrites | Of which |
|---|---:|---|
| `mod.rs` (`lib.rs`) | 3 | 2 re-anchored paths, 1 `shims` declaration |
| `addresses.rs` | 2 | re-anchored paths |
| `behaviour.rs` | 53 | 39 re-anchored paths (26 of them `tracing`), 8 `#[error]`, 6 `Error` derives dropped, 1 `#[tracing::instrument]` |
| `behaviour/test.rs` | 11 | re-anchored paths |
| `bootstrap.rs` | 4 | re-anchored paths |
| `handler.rs` | 22 | 21 re-anchored paths, 1 `#[tracing::instrument]` |
| `jobs.rs` | 10 | re-anchored paths |
| `kbucket.rs` | 8 | re-anchored paths |
| `kbucket/bucket.rs` | 2 | re-anchored paths |
| `kbucket/entry.rs` | 0 | |
| `kbucket/key.rs` | 6 | re-anchored paths |
| `protocol.rs` | 13 | re-anchored paths |
| `query.rs` | 11 | re-anchored paths |
| `query/peers.rs` | 1 | re-anchored path |
| `query/peers/closest.rs` | 5 | re-anchored paths |
| `query/peers/closest/disjoint.rs` | 3 | re-anchored paths |
| `query/peers/fixed.rs` | 1 | re-anchored path |
| `record.rs` | 6 | re-anchored paths |
| `record/store.rs` | 6 | 2 re-anchored paths, 3 `#[error]`, 1 `Error` derive dropped |
| `record/store/memory.rs` | 4 | re-anchored paths |
| `generated/mod.rs` | 0 | |
| `generated/dht.pb.rs` | 31 | 10 re-anchored paths, 14 `#[prost]`, 5 derives (3 `Message` → `Default, Debug`, 2 `Enumeration` dropped), 2 multi-line derives joined |
| **total** | **202** | 175 re-anchored paths (27 `crate::`, 148 external crates), 1 declaration, 26 attributes dropped |

### 4.2 Hand edits: let chains (T3-edition, 2026-10-05)

Each is marked `// [port, T3-edition]` in the source. `if A && let P = e { B }` becomes `if A { if let P = e { B } }`;
`e` is evaluated only when `A` holds, as before, and none of the seven has an `else` branch.

| File | Function | Condition |
|---|---|---|
| `behaviour.rs` | `Behaviour::remove_record` | the stored record's publisher is the local peer |
| `behaviour.rs` | `Behaviour::connection_updated`, `Entry::Present` arm | an address was given and is newly inserted |
| `behaviour.rs` | `NetworkBehaviour::poll` | the bootstrap timer fired and starting a bootstrap failed |
| `handler.rs` | `ConnectionHandler::poll` | below the stream limit and a pending message exists |
| `jobs.rs` | `PeriodicJob::check_ready` | the job is waiting and its deadline passed or its delay fired |
| `query/peers/fixed.rs` | `FixedPeersIter::on_success` | the iterator is waiting and the peer is waiting |
| `query/peers/fixed.rs` | `FixedPeersIter::on_failure` | the iterator is waiting and the peer is waiting |

### 4.3 K2: files into `verus!` (exec obligations; started 2026-10-05)

K2 = move the files into `verus!` and discharge the exec obligations (overflow, out-of-bounds, `unwrap`, panic),
with no protocol ghost code (the raft-rs A2 and Timely D2 shape). Functional contracts are K3's. Every edit carries
a `[port, K2, ...]` comment at the site. Not-yet-verified functions inside a `verus!` region carry
`#[verifier::external]`, so a region's layout and order stay the original's.

**Mechanism decisions**, each backed by a probe on the pinned Verus (scratch files, not in the repo):

- **`Instant` is a newtype.** Verus rejects `std::time::Instant` as a field type until it has an
  `external_type_specification`, and the orphan rule forbids implementing vstd's `PartialOrdSpecImpl` for a std type.
  So `shims::web_time::Instant` wraps std's (the same API, re-implemented as one-line forwards), is opaque, and its
  order is specified over an uninterpreted point `ticks(i)`: `==`, `partial_cmp`, hence `<` / `>=`, compare points.
  Trusted (KG3).
- **Opaque identity types.** `PeerId`, `Multihash`, `Multiaddr`, `KeyBytes` and the digest `Array` are
  `external_body`; derives on them are fine except those that construct the value (`Default`, and `Clone` of a
  non-`Copy` type), which move outside `verus!` as hand-written impls. `PeerId` equality is specified by its byte
  encoding `peer_bytes`.
- **`Bytes` and `SmallVec` are transparent** with a sequence view (the `SmallVec` of the Timely port: reads through
  `Deref` to vstd's `Vec` specs, writes through a final-style `DerefMut`). `SmallVec`'s inline capacity is a
  separate `Capacity` trait outside `verus!`, because an associated constant of `Array` cannot be.
- **T13-shell: a trait implementation stays outside `verus!` and forwards.** `impl RecordStore for MemoryStore`
  names std iterator types (`iter::Map<hash_map::Values<..>, fn(..)>`) in its associated types, which Verus does not
  know. The trait implementation therefore stays outside `verus!`; each method with logic is a one-line forward to
  the inherent method of the same name, whose body is the original's, verbatim but for the marked T3 rewrites,
  inside `verus!`. The methods without logic (`get`, `records`, `provided`) stay in the shell as they were. This is
  the shape of Timely's `Schedule::schedule` (a trusted shell around the verified `step`).
- **HashMap entries need no rewrite.** vstd specifies `entry`, `OccupiedEntry::{insert, get_mut, remove}` and
  `VacantEntry::insert`, so the store's `match self.records.entry(..)` stays as written. `Entry::or_insert_with`
  has a trusted `assume_specification` with no postcondition (`shims::std_specs`).
- **No key-model axiom for `ProviderRecord`.** Its `PartialEq` and `Hash` compare key and provider only, so it does
  not obey vstd's key model, and asserting it would be unsound. K2 needs none: the HashSet calls have no
  preconditions. K3 will state what the `provided` set holds by its own view.

| Step | Files | What entered `verus!` | Edits | Items |
|---|---|---|---|---|
| 1 | `shims/{web_time, bytes, libp2p_identity, libp2p_core}.rs`, `record.rs` | `Instant`, `Bytes`, `PeerId`, `Multihash`, `Multiaddr`; `Key` (view: its bytes), `Record`, `ProviderRecord` | both `is_expired`: `self.expires.is_some_and(\|t\| now >= t)` → the same test as a `match` (T3), contract `expired_at` | 8 |
| 2 | `shims/{sha2, smallvec, std_specs}.rs`, `kbucket/key.rs`, `record/store.rs`, `record/store/memory.rs` | the digest `Array`, `SmallVec`; `kbucket::Key<T>` (`preimage`, `into_preimage` verified; `new`, `distance`, `hashed_bytes`, `for_distance` external), `KeyBytes` (opaque); the store's `Result` and `Error`; `MemoryStore`, `MemoryStoreConfig` | T13-shell for `put`, `remove`, `add_provider`, `providers`, `remove_provider`; in `add_provider`, `for p in providers.iter_mut()` → an index loop (`*p = record` → `providers[i] = record`, `self.provided.remove(p)` → `remove(&providers[i])`); in `providers`, `map_or_else(Vec::new, \|ps\| ..)` → a `match`; in `remove_provider`, `iter().position(..)` → an index search with `break` | 9 (+7 shim) |
| 3 | `shims/{web_time, futures_timer, std_specs}.rs`, `record/store.rs`, `jobs.rs` | `Instant + Duration` (`AddSpecImpl`: defined when `instant_add_ok`, result `instant_add`, `ticks` advance by `dur_ticks`, trusted axiom), `Delay` (opaque, `delay_fired`; a positive delay is not fired when created), `Context`, `Poll`, `Cow::into_owned` (signature-level), `abort`; the `RecordStore` trait; `PeriodicJob`, `PutRecordJob`, `AddProviderJob` (`check_ready` `external_body` under a contract, KG6) | both `assert!(!self.inner.check_ready(cx, now))` → `if .. { abort(..) }` (an abort, `requires false`); the snapshot chains `records().filter_map(..).collect().into_iter()` and `provided().map(..).collect().into_iter()` → `while let` loops over the same iterator into the same vector (T3); `for r in records` / `for r in keys` → `while let` (T3); `is_some_and`, `or_else`, `map` on options → `match` (T3); contracts: `new` requires a positive bounded interval, `poll` requires `wf` and a clock reading, ensures `wf` | 9 (+2 store) |
| 4 | `shims/{bytes, web_time, std_specs, libp2p_identity}.rs`, `record.rs`, `generated/dht.pb.rs`, `protocol.rs` | `Bytes::from`, `Instant - Instant` (std and `web_time` saturate at zero: no precondition), `Duration::{from_secs, as_secs}`, `io::Error` (opaque), `PeerId::{from_bytes, to_bytes}` (`external_body`, by `peer_bytes`); `Key::to_vec` (`external_body`), `From<Vec<u8>> for Key`; the wire `proto::Record`; `record_from_proto`, `record_to_proto` (the TTL conversion, KG7's exception) | `.map(Some)` → `.map(\|p\| Some(p))` and `\|_\|` → `\|_e\|` (T3: Verus takes neither a constructor as a function value nor a pattern parameter); `invalid_data` stays outside `verus!` (its bound is a `dyn` of three traits) and the verified code calls it through `invalid_data_msg(&'static str)` (T9-call) | 2 |
| 5 | `shims/{libp2p_core, smallvec, std_specs}.rs`, `addresses.rs` | `Multiaddr` equality (by `addr_bytes`) and `Clone` (`external_body`); `SmallVec`'s inherent `remove`, `shrink_to_fit`, `push`, `set` and `inline_size` (the `Capacity` trait is gone); `Vec::shrink_to_fit`; `Addresses` with the type invariant "never empty" | `iter().position(..)`, `iter().all(..)` and `iter_mut().find(..)` → index loops (T3; the found slot is written with `set`); `#[derive(Clone)]` → the same clone written out, reading the source's invariant (T9-derive); `iter` external (returns `impl Iterator`) | 3 (+5 shim) |
| 6 | `shims/{libp2p_identity, fnv, std_specs}.rs`, `query/peers.rs`, `query/peers/fixed.rs` | `PeersIterState`; `FixedPeersIter` with `wf`: a waiting iterator's counter is the number of peers it waits for; trusted axioms: `PeerId` obeys vstd's key model (its `Eq`/`Hash` are the multihash's; `peer_bytes` is injective), FNV builds valid hashers; `BuildHasherDefault` (opaque) | `new` splits at its `collect`: the generic shell stays outside `verus!` (Verus crashes translating `I: IntoIterator<Item = PeerId>`) and forwards to `new_collected`, the original struct literal, verified (T13-shell); in `next`, the loop's `None` arm becomes `break` and its body moves below the loop, the same path, so that the loop no longer assigns the `self.state` it borrows (T3); `into_result` external (returns `impl Iterator`) | 5 (+2 shim axioms) |
| 7 | `shims/{uint, std_specs, web_time}.rs`, `kbucket.rs`, `kbucket/key.rs`, `query/peers/closest.rs` | `U256Impl` (opaque); `Distance` (opaque; its comparisons are the derived ones of the `U256`, specified by an uninterpreted integer value `dist_val`; trusted: `dist_val` is injective and the order obeys vstd's laws); `Key::distance`, `KeyBytes::distance`, `From<PeerId> for Key<PeerId>` (`external_body`, signature-level); `btree_get_mut`; `clock_reading` moves to `web_time`; `ClosestPeersIter` with `wf`: the waiting counter is exact, a stall counter stays below `parallelism`, the peer timeout is bounded | `with_config` and `on_success` split at their generic conversions (T13-shell: the keys are taken in the shell, the map to `(distance, Peer)` commuting with `take`, and the map is built by inserts in order, as `from_iter` keeps the last duplicate; `closer_peers` is collected first); `entry` matches → `btree_get_mut` / `contains_key` + `insert` (T3); `iter().enumerate().nth(n - 1).or_else(last)` → one pass (T3); `for peer in self.closest_peers.values_mut()` → a key snapshot reached through `btree_get_mut` (T3, the raft-rs port's key-snapshot loops), whose one borrow-returning branch leaves with the key and returns the same borrow after the loop; three `debug_assert!(self.num_waiting > 0)` → `abort`; `waiting`, `is_waiting`, `into_result` external; `Default for Distance` and `for ClosestPeersIterConfig` outside `verus!`; `kbucket.rs` re-exports the distance axioms (T9-import) | 21 (+7 key) |
| 8 | `kbucket.rs`, `kbucket/bucket.rs` | `KBucketConfig` with `wf` (room for a node, a bounded pending timeout); `KBucket` with `wf`: room for a node, at most `capacity` nodes, the first connected position names a node, a bounded pending timeout; `NodeStatus` derives `Structural` (exec `==` visible to specs, the raft-rs port's T9) | `debug_assert!(..is_none_or(\|p\| p > 0))`, `expect("by (*)")` and two `unreachable!` → `abort`; `is_none_or`, `is_some_and`, `map_or_else`, `or` → `match` (T3); `position`, `get_mut`, `as_pending` `external_body` (they compare through the generic `AsRef`; `position` promises an index in range, as std's does); `iter` external; `Default for KBucket` and `for KBucketConfig` outside `verus!` (`K_VALUE`) | 11 (+1 config) |
| 9 | `shims/{libp2p_swarm, std_specs, web_time}.rs`, `bootstrap.rs`, `protocol.rs`, `query.rs`, `handler.rs`, `kbucket.rs`, `kbucket/key.rs`, `behaviour.rs` | the behaviour's types: `ToSwarm`, `NotifyHandler`, `CloseConnection` (transparent); `ConnectionId`, `StreamProtocol`, `DialOpts`, `ListenOpts`, `ListenerId`, `ExternalAddresses`, `ListenAddresses`, `Waker`, `bootstrap::Status`, `QueryPool` (opaque); `ConnectionType`, `KadPeer`, `ProtocolConfig`, `QueryId`, `QueryConfig`, `QueryStats`, `HandlerIn`, `RequestId`, `KBucketsTable`; `Behaviour` with `wf` (bounded record and provider TTLs); `Event` and the result types; `Option::or`, `u64::checked_shr` (a forward, `checked_shr_u64`, since Verus 0.2026.12.20); `bounded_dur` defined by whole seconds (`dur_secs` against a trusted `max_dur_secs() >= u32::MAX`), so that a shorter duration is bounded too; `record_received`, `provider_received`, `exp_decrease` verified | the behaviour's impl block enters `verus!` with every method external except the verified ones; the two TTL closures → `match` (T3); `Event`'s derived `Clone` external (`#[verifier::external_derive(Clone)]`: it copies a tuple); `Quorum::eval`, `ProgressStep::{first, first_and_last, next}` external for now; `QueryPool::config`, `KBucketsTable::count_nodes_between`, `kbucket::Key::new` `external_body` (signature-level); the opaque shims' constructing derives written out; in `exp_decrease`, `.checked_shr(exp)` → `checked_shr_u64(.., exp)` (T9-call, Verus 0.2026.12.20: vstd specifies `checked_shr` from that release on and not before, so the step's `assume_specification` clashed there and became a forward) | 3 (+8 types) |
| 10 | `shims/{futures_timer, libp2p_swarm}.rs`, `bootstrap.rs`, `query.rs`, `kbucket.rs`, `behaviour.rs` | `Config` with `wf` (the conjunction of what the constructors need); `with_config` verified, `requires config.wf()` (KG10); `KBucketsTable::new` verified (`requires config.wf()`), `NUM_BUCKETS`; `bootstrap::Status` transparent, `Status::new` verified (`requires` a bounded periodic interval), `ThrottleTimer`; `QueryPool::new` and the address sets' `Default` `external_body`; correction to step 3's shim: `Delay::new` now `requires bounded_dur(d)` (futures-timer 3.0.3, which upstream's lock pins, panics on the overflow; 3.0.4 saturates) | the two job constructions and the periodic delay's `map` closures → `match` (T3; one passed a function as a value); `(0..NUM_BUCKETS).map(..).collect()` → a loop (T3) | 3 (+1 table) |
| 11 | `shims/std_specs.rs`, `query.rs`, `kbucket.rs`, `behaviour.rs` | `put_record`, `put_record_to`, `Quorum::eval` verified (`requires`/`ensures` `wf`); `QueryInfo`, `AddProviderContext`, `PutRecordContext`, `AddProviderPhase`, `PutRecordPhase`; `QueryStats::empty`; `Option::or_else`; `exact_size_len`, a forward for `ExactSizeIterator::len` whose result is a function of the iterator (`exact_len`; the rolling vstd declares the trait, the pinned one does not); `KBucketsTable::closest_keys`, `QueryPool::{add_fixed, add_iter_closest}` `external_body` (signature-level; Verus takes their `impl Iterator` result and generic bounds there) | the record TTL's `or_else` closure → `match` (T3, twice); `QueryInfo::to_request` external; `peers.len()` → `exact_size_len(&peers)` (T9-call, twice) | 3 |

Step 3 is the first K2 obligation that the unmodified code does not discharge on its own: the jobs' `abort`
needs `dur_ticks(interval) > 0`, which the public `Config` setters do not ensure. Recorded as KAD-11 in
`findings.md` §5, with its witness. Two mechanisms are new here. The loops that drain a job's state iterate
through `&mut self.inner.state`, so their invariant cannot name `self`; they state it of a ghost copy taken
before the borrow and carry the rest with `#[verifier::loop_isolation(false)]`. Loops over a generic iterator
have no measure and use `#[verifier::exec_allows_no_decreases_clause]` (termination is not a K2 obligation).

After step 3, `scripts/port_diff_kad.sh` reports 97.6% of the upstream lines verbatim (`jobs.rs` 90.4%); the
crate builds with 0 errors.

Step 4 discharges with no new precondition: `Instant::now() + Duration::from_secs(ttl as u64)` needs only that
`u32::MAX` seconds can be added to a clock reading (`from_secs`'s trusted contract, KG3), and `record_to_proto`'s
`t - now` cannot panic. KAD-05 (a sub-second lifetime sent as "never expires") is a functional property and
waits for K3's contract on `record_to_proto`. Two `From` impls entered `verus!` here (`Bytes`, `Key`); vstd extends `From` with `FromSpecImpl`, so each says
`obeys_from_spec() == false` and is specified by its own `ensures`. After step 4: 45 items over the K2 modules,
0 errors.

Step 5 proves the doc comment "a non-empty list" as a type invariant of `Addresses`, so `first`'s `self.addrs[0]` is
in bounds for every caller without a precondition: `remove` refuses to drop the last address, and its search
loop shows that when one address is left and it differs from the argument, nothing is removed. A type invariant
forbids handing a `&mut` of the field to a function that may unwind, and a trait method cannot declare
`no_unwind`, so `SmallVec` gets the inherent mutators the smallvec crate has (method resolution picks them before
`Deref`, so the call sites stay verbatim), each `no_unwind` under its precondition. No new obligation on the
callers; KAD-09 (a replacement that duplicates an address) is functional and waits for K3. After step 5: 56 items,
0 errors; 97.5% verbatim.

Step 6 discharges the waiting counter of the fixed-peers iterator: `on_success` and `on_failure` decrement only after
finding the peer `Waiting`, so the counter is at least one; `next` increments only below `parallelism`. The invariant
is exact (the counter equals the size of the waiting set), proved by two set lemmas. `HashMap::get_mut` uses the
crate's existing specification in `ports::raftrs::shims` (an `assume_specification` is global to the crate). Two
proof lessons: after a `&mut` borrow of a field ends without a write, an assertion that names the field again lets
the verifier settle the borrow; and a loop that borrows a field must not assign it, since the loop then forgets the
borrow's link to the field (the T3 move above). No finding. After step 6: 70 items, 0 errors; 97.4% verbatim.

Step 7 discharges the closest-peers iterator: the three `debug_assert!(self.num_waiting > 0)` hold by the exact
waiting counter (`next` decrements on a timeout, `on_success` and `on_failure` on an answer, each after finding the
peer `Waiting`); `no_progress + 1` stays below `parallelism` because the iterator stalls on reaching it; the result
counter's `+= 1` stays below `num_results` because the loop returns on reaching it; `num_waiting += 1` happens only
below the capacity; and `now + peer_timeout` needs a bounded timeout, which the crate always sets to 10 s (`query`
is private, so users cannot change it). No finding. `BTreeMap::get_mut` goes through `btree_get_mut` because the
rolling vstd specifies it and the pinned one does not, so an `assume_specification` would clash on one of them.
This vstd's sets are all finite, so step 6's finiteness axiom was dropped. After step 7: 94 items, 0 errors and
no automatically chosen triggers, on both the pinned and the rolling (0.2026.10.04) Verus; 96.6% verbatim. One
warning remains: `AsRef` bounds the distance functions' type parameter without a trait declaration ("a warning for
now"); declaring it needs `feature(sized_hierarchy)` in the shared crate root, left for when it becomes an error.

Step 8 discharges the bucket: both `remove(0)` and `nodes[0]` run on a full bucket, which is non-empty because
`capacity >= 1`; the `(*)` assertion and `expect("by (*)")` hold because a full bucket whose first node is not
connected has its first connected position above zero; the two `unreachable!` hold because a bucket with room
always inserts, and `update` removes before it reinserts; `insert(*p, ..)` and `*p += 1` stay in range by the
position invariant. The pending deadline `Instant::now() + self.pending_timeout` needs a bounded timeout, which
`Config::set_kbucket_pending_timeout` does not ensure: KAD-12 (`findings.md` §5), witnessed with two in-memory
swarms. The disjoint-paths iterator (`query/peers/closest/disjoint.rs`) is outside the gate (roadmap §5, K7)
and stays outside `verus!` in K2; its `unreachable!` and `expect` are K7's.

Step 9 brings the behaviour's state into `verus!` and verifies the two inbound-request handlers. Run on the
unchanged functions with no contract, the verifier rejected exactly the two expiry computations
(`now + exp_decrease(ttl, ..)` and `Instant::now() + ttl`); with the invariant that the configured TTLs are
bounded, both verify. `Config::set_record_ttl` and `set_provider_record_ttl` do not ensure it: KAD-13
(`findings.md` §5), witnessed with two in-memory swarms, triggered by any remote PUT_VALUE or ADD_PROVIDER.
`put_record` and `put_record_to` (the same TTL on a local call) wait for a T13-shell, since they pass a
`closest_keys` iterator and a generic `ExactSizeIterator` on.

Step 10 verifies `with_config`. Run with its postcondition and no precondition, the verifier rejected five
things and nothing else ([evidence/k2-step10-raw.txt](evidence/k2-step10-raw.txt)): the postcondition
`r.wf()` (bounded TTLs, KAD-13), the preconditions of `PutRecordJob::new` and `AddProviderJob::new` (positive
bounded intervals, KAD-11), of `KBucketsTable::new` (the bucket pending timeout, KAD-12), and of
`bootstrap::Status::new` (the periodic bootstrap interval, recorded with KAD-11). `with_config` now
requires `config.wf()`, their conjunction, which no setter ensures: boundary row KG10. Writing this step also
corrected the timer shim, which had no precondition although the futures-timer that upstream's lock pins
(3.0.3) panics on the same overflow.

Step 11 verifies the two local PUT calls. Run unchanged with no contract, the verifier rejected exactly their
record-TTL additions ([evidence/k2-step11-raw.txt](evidence/k2-step11-raw.txt)), the local half of KAD-13;
`put_record_to`'s `expect("> 0")` and `expect("1 > 0")` and `Quorum::eval`'s two `expect`s verified as they
stand. No T13-shell was needed after all: the iterator-taking pool and table functions are signature-level
`external_body`, and Verus accepts their bounds there.

### 4.5 K3: instrumentation (class I) and the edits it needed (started 2026-10-06)

K3 adds ghost state and proof only (`coupling.md` §5); these rows record what it touched.

| Step | File | Ghost additions (I) | Other edits |
|---|---|---|---|
| K3-2a | `behaviour.rs` | twelve `Ghost` fields on `Behaviour` (the log, the model constants, the records' ghost fields, the last clock reading, and stand-ins for the views later steps tie to the code); `node_view`, `inv`; segments in `with_config` (the empty log), `remove_record`, `stop_providing`, `put_record` (store half), `start_providing` | `with_config` binds its result to prove the base case; `start_providing`'s `add_provider(record)?` → the same call and early return as a `match`, so that the error path can close its segment |
| K3-2a | `record/store.rs`, `record/store/memory.rs` | the `RecordStore` views (`records_view`, `providers_view`, `owner_rank`) and the contracts of `put`, `remove`, `add_provider`, `remove_provider` (KG5, with KG12's clause); `MemoryStore`'s trait impl enters `verus!` as `external` to define the views | none |
| K3-2a | `record.rs`, `kbucket/key.rs`, `kbucket.rs`, `view.rs` (new) | `spec_preimage`, `spec_local_key` and the contracts that expose them; `view.rs`, the value views (KG1, KG3) | `Record` and `record::Key`: `#[derive(Clone)]` → the same clone written out with `ensures r == *self` (T9-derive); `ProviderRecord::new` signature-level (`Into<Key>`) |
| K3-3a | `behaviour.rs`, `transport.rs` (new), `shims/web_time.rs` | segments in `record_received` and `provider_received`; `transport.rs`: KG2's contract for an inbound PUT_VALUE and ADD_PROVIDER, KG3's clock order (trusted proof functions, each call site marked); `Instant` gets `OrdSpecImpl` and its `Ord` enters `verus!` (`Option<Instant>::min` needs it) | none in the port's statements |
| K3-6 prep | `kbucket/key.rs`, `kbucket.rs`, `view.rs` | key and distance specifications (`spec_bytes`, `kb_of`, `kb_dist`, `asref_kb`, `borrow_bytes`, `rank_of_kb`) on `Key::new`, `From<PeerId>`, `Key::distance`, `KeyBytes::distance`; trusted KG1 axioms (hashing injective, XOR distance symmetric and injective from a target, the spec's `dist` is the XOR distance) | `kbucket.rs` re-exports them (T9-import) |
| K3-8a | `kbucket/bucket.rs`, `view.rs` | `KBucket::view_b`, the distinct-entries invariant, functional contracts and proofs for `new`, `insert`, `remove`, `update`, `update_pending`, `remove_pending`, `apply_pending`; a ghost field for `apply_pending`'s clock reading (`GhostNat`, since `KBucket` derives `Debug`); `position`'s trusted contract names the found node's key | `apply_pending` binds its clock reading (`let now_r = Instant::now();`, same evaluation order, class I); `Position` derives `Structural` (T9-derive) |
| K3-8b | `kbucket.rs`, `kbucket/key.rs`, `view.rs` | `table_wf` (256 well-formed buckets, each entry and candidate in the bucket `bucket_of` gives it), `bucket_view`, `bucket_at`, `spec_applied`, `local_rank`; contracts for `KBucketsTable::new`, `BucketIndex::new`/`get`, `Distance::ilog2` (signature-level: the `U256` is opaque), and `KBucketsTable::entry` (verified: the key's bucket applies its candidate, is lent to the entry, and the table is well formed again once the lent bucket is); trusted KG1 `axiom_bucket_coupling` (the spec's bucket is `log2` of the XOR distance) | `BucketIndex::new`/`get` enter `verus!`, `d.ilog2().map(..)` → the same as a `match` (T3); `entry`'s `self.local_key.as_ref()` → the forwarder `kb_ref` (T9-call; vstd has no `AsRef` specification) |
| K3-8b | `kbucket/entry.rs`, `kbucket/bucket.rs`, `kbucket/key.rs` | `entry.rs` enters `verus!` with new-style `&mut` contracts on every method of `Entry`, `PresentEntry`, `PendingEntry`, `AbsentEntry` (the four `expect("...; QED")` are discharged by the key's place in the bucket); `Entry::lent`, `Entry::place_of`; bucket side: `keeps_keys` (a lent value changes nothing the spec sees), `lemma_status_view`, `lemma_view_dom`, `pending_applied` (`apply_pending`'s contract, named), contracts on `PendingNode::{status, value_mut, into_node}`, `pending_mut`, `remove_pending`'s result; trusted contracts on `get_mut` and `as_pending` (same justification as `position`); `clone_keeps_rank` with `lemma_key_clone_keeps_rank` | `EntryRef` and the three entries' tuple fields `pub(crate)` (T-vis: contracts name the lent bucket); `Entry::view` and `Entry::value` `external` for now; `pending_mut`'s `self.pending.as_mut()` → the same as a `match` (T3); `Key<T>`: `#[derive(Clone)]` → the same field-by-field clone written out with `ensures r.spec_bytes() == self.spec_bytes()` (T9-derive) |
| K3-8c | `behaviour.rs`, `table_log.rs` (new), `kbucket.rs`, `kbucket/bucket.rs`, `kbucket/entry.rs`, `view.rs` | the spec's table is the code's: `node_view.table` = the touched buckets of `kbuckets` (`gtouched` replaces the stand-in `gtable`), with `table_inv` (opaque: well formed, the node's, the model's capacity, untouched buckets empty) in `inv`; `table_log.rs`: the segment for one bucket's change and for every bucket's maintenance in order (`DropPending`, `ApplyPending`, `JoinPending`); `put_record` and `start_providing` log what the closest-keys iterator did; trusted contracts: `closest_keys` (each bucket the iterator reaches applies its pending candidate, nothing else changes, as `ClosestIter::next` reads) and `count_nodes_between` (reads only); capacity preserved by every bucket mutator; `bucket_maint`, `lemma_table_maint`, `lemma_view_len`, `lemma_pending_fresh` | `put_record` binds `add_iter_closest`'s result before returning (class I, same evaluation order) |
| K3-8d | `behaviour.rs`, `table_log.rs`, `kbucket.rs`, `kbucket/bucket.rs`, `kbucket/entry.rs`, `shims/libp2p_core.rs`, `shims/libp2p_swarm.rs`, `shims/std_specs.rs` | `remove_peer` and `remove_address` verified against the spec (the lookup's maintenance segment, then `RemoveEntry` or `DropPending`); `entry_log`/`lemma_entry_log` (the entry's segment may also set the application's peers, `op_log`); `entry()` ensures the spec-side maintenance and keeps the local rank; trusted contracts on `KBucketsTable::iter` and `bucket` (each bucket reached applies its pending candidate; `KBucketRef` has no mutator); `KBucket::insert` reports the clock reading that sets a candidate and its deadline; shims: `Multiaddr::with_p2p`, `DialOpts::peer_id`, `WithPeerId::build` enter `verus!` (external body), `ToOwned::to_owned` specified as `clone` | `remove_peer`, `remove_address`: `match self.kbuckets.entry(&key)? {..}` → `let e = ..?; let r = match e {..}; .. r` (class I, same evaluation order); `KBucket::insert` binds the clock reading before building the candidate (class I); `iter` and `bucket` move into the verified `impl` block (bodies unchanged); `RoutingUpdate` enters `verus!` |
| K3-8e | `behaviour.rs`, `kbucket.rs`, `kbucket/bucket.rs` | `add_address` verified against the spec on every path (`ManualInsert`; `SetPending` with `manual`; no change for a known peer's address; each lookup's maintenance, including `bootstrap_on_low_peers` and the event's `bucket()` lookup); ghost-only helpers `log_lookup` and `log_maint` (exec functions that touch ghost fields only); trusted contract on `bootstrap_on_low_peers` (iterator adapters: the walk applies pending candidates, only the bootstrap status changes besides); a gate KG14 (positive pending timeout) was added here and withdrawn the same day when failure-log #10 was reclassified | `add_address`: the `RoutingUpdated` event's `addresses` and `bucket_range` fields are bound before the `push_back` (class I; evaluation order unchanged up to taking `&mut self.queued_events`) |
| K3-8f | `behaviour.rs` | `connection_updated` verified against the spec on every path (`UpdateStatus`, followed by `DropPending` when the least-recently connected entry reconnects; `UpdatePendingStatus`; `Insert` and `SetPending` for a confirmed peer; no change otherwise); its precondition states the handler boundary (a peer reported connected is a server-mode peer, KG2, to be discharged at the call sites); `entry_log`/`log_lookup` take the bucket after the entry's step and append the candidate's drop | `connection_updated`: the two `RoutingUpdated` events' `addresses`/`bucket_range` bound before the push, ghost logging before the early `return` (class I) |
| K3-8g | `behaviour.rs`, `table_log.rs` | the catch-up rule: a ghost `gtab` (the table the log has reached) is what `node_view` reads; `inv` relates the live table to it by at most one maintenance per bucket (`live_ok`, opaque; `lemma_maint_compose`: two maintenances are one); `catch_up` logs that maintenance at the start of every entry point that touches the table, and the helpers set `gtab` to the live table; `kbuckets()`/`kbucket()` get trusted contracts (`walked`: once the application drops what they lend, each bucket applied its pending candidate at most) and `lemma_walked_inv` shows the invariant survives them; `lemma_walk_log` generalises the closest-keys log to any readings | `with_config` binds its result mutably to initialise `gtab` (class I) |
| K3-3b | `kbucket.rs`, `kbucket/key.rs`, `routing.rs` (spec) | `ClosestBucketsIter` enters `verus!`: a ghost record of the yielded indices, the schedule invariant, `next`'s contract (a bucket not yielded before, but for bucket 0: KAD-08), contracts on `new`, `next_in`, `next_out`; the iterator opts out of vstd's prophetic iterator laws; `BucketIndex` gets the type invariant `index < 256`; `dist_bit` and the trusted `axiom_top_bit` (the logarithm of a non-zero distance is a set bit); spec: `theorem_reply_size` | `next_in`/`next_out`: `(..).rev().find_map(..)` / `(..).find_map(..)` → the same searches as loops (T3); `self.distance.0.bit(i)` → the forwarder `distance_bit` (T9-call, the `Distance` is opaque) |
| K3-3c | `kbucket.rs`, `kbucket/key.rs`, `reply.rs` (new), `behaviour.rs`, `view.rs`, `routing.rs` (spec) | the schedule exactly: `sched`, `zin`, `zout`; `ClosestBucketsIter::next` yields `sched(d)` and nothing else, `lemma_sched_covers` (every bucket), `lemma_sched_repeats` (only bucket 0 twice), `lemma_sched_range`; trusted `axiom_high_bits_clear`, `axiom_log2_bound` (`U256` arithmetic); `reply.rs`: the walk, the requester's removal and the cut, `lemma_reply` (distinct, sorted, nothing nearer left out unless full), trusted `axiom_bucket_order` (`ClosestIter` sorts a bucket) and `axiom_xor_geometry` (KG1: the schedule's order is the distance order), `lemma_code_reply`; `Behaviour::closest_of`, the trusted contract of `find_closest_local_peers` (its iterator yields `closest_of` of the table it leaves, after a walk), `lemma_serves_closest`; gates KG15 (`axiom_no_unit_distance`) and KG16 (`Config::kg16`, in `table_inv`) | none in the port's statements |
| K3-6a | `query/peers/closest.rs` | the closest iterator's candidates: `cands` (each entry's peer, read by `peer_rank`, with its state), the invariant that an entry's key is its peer's hash at its distance from the target (`entry_ok`), `lemma_entry_inj`, `lemma_cands_write`, `lemma_peer_at`; contracts: `with_config_collected` (the known peers, none contacted; requires the known keys to be their peers' hashes), `on_success_collected` (`learn_cands`, the spec's `learn` on candidates), `on_failure` (the candidate fails) | none |
| K3-6a | `query/peers/closest.rs`, `shims/std_specs.rs`, `view.rs` | `next`'s contract (part 1): the same candidates, each in its old state, timed out (the spec's `Timeout`), or the one returned contacted (`contact`); `lemma_next_cands`, `lemma_cands_at`, `lemma_cands_dom`, `lemma_entry_dist`; trusted `axiom_dist_kb` (KG1: the spec's distance from a target given by its hashed bytes) | `next`: the key collection loop over `closest_peers.keys()` → the forward `btree_keys` (T9-call; the same loop, trusted for the order std's `keys` gives) |
| K3-6a | `query/peers/closest.rs` | `next`'s contract (part 2): it finishes only when the spec's `ready` holds: by counting (`lemma_ready_counted`: up to the `num_results`-th answered peer in distance order every peer is resolved; the answered peers' ranks are as many as their entries) or with every peer resolved (`lemma_ready_all`); `key_order`, `answered_upto`, `lemma_answered_step`; the walk's loop gets an `ensures` for the exit without a contact | none |
| K3-6a | `query/peers/closest.rs` | the lookup's result: the trusted contract of `into_result` (its iterator yields the first `num_results` answered peers in distance order, `result_is`), `answered_seq`, `result_of`, `lemma_answered_seq`, `lemma_rank_answered`, `lemma_result_closest`, `lemma_result` (the result is the spec's `closest_set`, without duplicates) | none |
| K3-6a | `query/peers/fixed.rs` | the fixed iterator's members: a ghost set of the peers it was built with; `wf` (now prophetic, reading the backlog's `remaining`) keeps every emitted and every remaining peer a member; `new_collected` and `next` state it (a peer emitted is a member) | `new_collected` binds the backlog before building the iterator (class I) |
| K3-6b | `query.rs`, `query/peers/closest.rs`, `query/peers/fixed.rs`, `query/peers/closest/disjoint.rs` | `Query`, `QueryPeers`, `QueryPeerIter` enter `verus!`; `Query`'s views (`wf`, prophetic, with the gate D5: no disjoint iterator; `looks_up`, `cands`, `members`, `spec_finished`, `spec_target`, `spec_num_results`, `spec_id`, `spec_info`, `keeps`) and the contracts of `new`, `id`, `on_failure`, `on_success_collected`, `next`, `finish`, `is_finished`, lifting the iterators'; `finish`/`is_finished` contracts on both iterators; trusted KG17 `axiom_query_stats_bounded` (a query, bounded by its timeout, keeps its `u32` counters below the maximum) | `Query::on_success<I>` → a shell that collects and calls `on_success_collected` (T13-shell); `try_finish<I>` stays outside `verus!`; the disjoint arms call signature-level forwards `*_k3` (T9-call; the disjoint iterator's struct enters `verus!` as `external_body`); the iterators' `State` enums derive `Structural` (T9-derive) |
| K3-6b | `query.rs`, `shims/std_specs.rs` | `QueryPool` opened (no longer `external_body`): `pool`, `spec_next_id`, `wf` (prophetic: every query well formed, filed under its id, older than the next id); contracts of `new` (now verified), `config` (now verified), `next_query_id`, `get`, `get_mut` (new-style: the pool holds what the caller leaves); trusted `axiom_query_id_key_model` (`QueryId`'s derived `Eq`/`Hash`) and KG19 `axiom_query_ids_bounded` (fewer than `usize::MAX` queries, so `wrapping_add` never wraps) | `next_query_id`, `get`, `get_mut` move into a `verus!` `impl` block (bodies unchanged); `QueryId` derives `Structural` (T9-derive) |
| K3-6b | `query.rs`, `query/peers/closest.rs`, `query/peers/fixed.rs`, `query/peers/closest/disjoint.rs` | `continue_fixed_collected` and `continue_iter_closest_collected` verified: the new query, filed under the given fresh id, publishes to the given peers or looks up from the known ones (none contacted); the other queries stay; constructors' contracts strengthened (not finished, the target, the number of results); `QueryId::idx`, `QueryPool::spec_config` | `continue_fixed<I>` / `continue_iter_closest<T, I>` → shells that collect (as `FixedPeersIter::new` and the iterators' `with_config` do: `into`, the first `K_VALUE`) and call the `_collected` bodies (T13-shell; the peers are now collected before the `assert!` instead of after it, a reordering only observable on the panic path); `assert!` → `abort` (requires false); `K_VALUE` → the forward `k_value` (T9-call); `ClosestPeersIterConfig::default` enters `verus!` as `external_body` (it reads constants outside `verus!`); the disjoint arm calls the forward `with_config_k3` |
| K3-6c | `behaviour.rs`, `query.rs`, `query_log.rs` (new), `kbucket.rs`, `kbucket/key.rs`, `shims/std_specs.rs` | the query view: `gqueries` is the ghost record of every query (the stand-in `gnext_query` removed; `next_query` is the pool's `next_id`), `acks_of`, `query_view`, `queries_view`, the opaque `query_inv` in `inv`; the pool's `at`, `lemma_at`, `lemma_at_none`, `lemma_at_insert`; `query_log.rs`: `StartQuery` and `Seed` segments (`fresh_query`, `start_log`, `seeds_log`, `seeded_all`, their lemmas); `log_new_query` logs a start (the walk's maintenance, `StartQuery`, one `Seed` per peer) with `lemma_new_query_view`, `lemma_seeds_in_table`, `seeds_of`, `seeds_ok`, `lemma_seeds_of`, `lemma_honest_rank`, `lemma_query_cfg`, `lemma_publish_guard`, `lemma_targets_len`, `unread_now` (the time of an action that reads no clock); `put_record`, `start_providing`, `put_record_to` log their starts; contracts: `Quorum::eval` (`1 <= r <= total`), `QueryPool::config`, `QueryPool::new` (its configuration); trusted: the glue contracts of `add_fixed` / `add_iter_closest` (the next id, then the verified `continue_*`), `closest_keys` (it yields keys the table holds, each once, each its peer's hash: `honest_key`, `axiom_honest_key`, `into_kb`, `axiom_into_kb_key`), `axiom_exact_len` (`ExactSizeIterator::len` is the number of items) | `Quorum::eval`: `NonZeroUsize::min(total, *n)` → the forward `nonzero_min` (T9-call; vstd specifies no `Ord` for `NonZero`); `put_record_to`: contract upgraded from `wf` to `inv` with KG21, `catch_up` first (class I), the query id bound before returning (class I); `put_record`: the record's original deadline bound as a ghost (class I); `KBucket::apply_pending` gets `#[verifier::spinoff_prover]` (a verifier attribute: its proof is near the limit in the module's shared solver) |
| K3-6c | `behaviour.rs`, `query_log.rs`, `record/store.rs`, `shims/std_specs.rs`, `query.rs` | part 2: `get_record`, `get_closest_peers`, `get_n_closest_peers`, `get_closest_peers_inner`, `get_providers` verified and coupled (`StartQuery` and seeds; `Expire`, `ExpireProvider` for expired local copies; `ReportLocal`, `ReportLocalProviders` for the local hits); `query_log.rs`: `local_hit_log`, `expire_log`, `local_providers_log`, `expire_provider_log` and lemmas; `log_expire_provider` (ghost only); `own_ok` in `inv` (the node's own provider records never expire), `lemma_own_insert`, `lemma_own_remove`; `log_new_query` states the new query's view; `ProgressStep::first`, `first_and_last`, `next` verified (the K2 leftover); KG5 contracts of `RecordStore::get` (the stored record) and `providers` (copies of the key's records, each provider once); `cow_rec` (the record a `Cow<Record>` stands for); trusted `axiom_vec_into_iter` (a vector yields its elements in order) | `get_providers`: the `into_iter().filter(..).map(..).collect()` chain → a loop over the copies (T3; the same reading, removal and insertion per record, in order); `get_record`, `get_providers`: the clock reading bound before `is_expired` (class I); `get_record`: `record.is_expired(now)` and `record.into_owned()` on the store's `Cow<Record>` → the forwards `cow_record_ref` / `cow_record_owned` (T9-call; specifying the generic `Cow` methods instead is global and perturbed an unrelated proof, the earlier port's `records_store.rs::add_provider`, which now runs with `#[verifier::spinoff_prover]`); `get_closest_peers_inner`: `.collect()` → the forward `collect_vec` (T9-call; vstd's `collect` specification does not reach an opaque `impl Iterator`); `get_closest_peers`, `get_n_closest_peers`: `K_VALUE` → `k_value()`, `std::cmp::min` on `NonZeroUsize` → `nonzero_min` (T9-call); `ProgressStep::next`: `assert!` → `abort`; `QueryPool::k_value` made `pub(crate)`; `log_new_query` gets `#[verifier::spinoff_prover]` |
| K3-6d-1 | `query.rs`, `shims/std_specs.rs` | `QueryPool::poll` verified (coupling.md §10 E1): per outcome, every query the pool visited is `advanced` (the same query, candidates the same or timed out), the one that returned a peer is `contacted` (and the pool holds what the caller leaves in it, new-style), a finished or timed-out query is removed and returned (a finished lookup is `ready`); `QueryPoolState` enters `verus!` | the `iter_mut` loop → a loop over the map's keys in its iteration order (the forward `hash_keys`) with `get_mut` (T3; the same queries, in the same order, with the same `break`s); `peer_id.into_owned()` on a `Cow<PeerId>` → the forward `cow_peer_owned` (T9-call); the four `expect("s.a.")` → `match` with an aborting `None` arm |
| K3-6d-2 | `behaviour.rs`, `query.rs`, `query_log.rs`, `shims/libp2p_swarm.rs` | `query_finished` and `query_timeout` verified and coupled (coupling.md §10 E4): `ReportClosest`, `EndStep`, `ReportPut` per arm, the publication's second phase filed again under the query's identifier (`lemma_refile`); ghost-only helpers `log_end_step`, `log_report_closest`, `log_report_put`, `log_timeout`, `lemma_meta_update`, `lemma_refile_pre`; `query_log.rs`: `end_step_log`, `report_closest_log`, `report_put_log`, `put_output` and lemmas; `query_inv` relaxed (an active query the pool no longer holds is one whose end is about to be logged) with `pq_ok` (no bootstrap; a closest-peers query's key, count and result size; a publication's quorum and record, both ways; a provider publication's second phase inactive; a publication's acknowledging peers distinct, a met quorum finished); `query_view` takes `active` from the ghost record; `stepped` / `advanced` in `QueryPool::poll`'s contract (a timed-out query is not finished); `num_results_of` in the constructors' contracts; `QueryPeers::result_is`, `Query::lemma_peers_result`; trusted glue contracts of `continue_fixed` and `into_peerids_iter` | the bootstrap arms of both functions → `bootstrap_finished_k3` / `bootstrap_timeout_k3`, verbatim, `requires false` (T13-shell; KG22); `q.peers.into_peerinfos_iter()` → the forward `peerinfos_k3` (T9-call; the verifier does not take its `mut self`); the `.collect()`s → `collect_vec` (T9-call); `self.external_addresses.iter().cloned().collect()` → `external_addrs_k3` (T9-call); `mk_result` inlined at its two uses (T3); the closest-peers result bound before the event (class I); `Query::id` made `pub(crate)` (T9-vis: a private field makes the struct opaque to the crate's specs), `spec_id` / `spec_info` open; `QueryStats::merge` enters `verus!` as `external_body` (statistics only; its counters bounded by KG17) |
| K3-6d-3 (part 1) | `query_log.rs`, `behaviour.rs`, `record.rs`, `view.rs` | the segments `poll` will log: a batch of `Timeout`s (`timed_out`, `changed`, `lemma_query_timeouts`, `queries_timed_out`, `lemma_timeouts`), `SendRequest` (`after_send`, `send_request_log`, `lemma_send_request_log`), `SendAddProvider` (`send_add_provider_log`), `lemma_apply4`; `QueryInfo::to_request` verified with its contract (the request each info asks for); `pq_ok` / `query_inv` strengthened for `SendRequest`: the code looks up exactly when the spec does, a lookup's target is the spec query's key, a publication's first and second phases, chosen destinations published to only, an ordinary publication's targets among the lookup's closest (`publishes_among_closest`, `lemma_put_targets`, `lemma_result_among`), a lookup's number of results; trusted: `axiom_key_of_kb` (KG1: a key's hashed bytes stand for that key), `into_key` with `axiom_into_key_refl` (std's reflexive `From`), `ProviderRecord::new` states the key it stores | `query_finished`: the lookup's result bound before `continue_fixed` (class I); `start_providing` gets `#[verifier::spinoff_prover]` |
| K3-6d-3 (part 2) | `behaviour.rs`, `query.rs`, `query_log.rs`, `bootstrap.rs`, `kbucket.rs`, `kbucket/key.rs`, `transport.rs`, `shims/std_specs.rs` | `Behaviour::poll` verified and coupled (coupling.md §10 E2): every outcome of `QueryPool::poll` is logged (`log_advanced`, `log_removed`, `log_sent` with `lemma_sent`, `lemma_contact_log`, `lemma_send_step`, `lemma_request_ok`, `lemma_announce_ok`; `lemma_pool_advanced`, `lemma_pool_removed`, `lemma_pool_contacted`, `before_contact`, `lemma_pool_pq_ok`); the request's wire content is checked against the spec's body (`transport::request_body`, `proto_ttl`, `encoded_at`, `lemma_proto_ttl_le`); `inv` gains the gates KG24 (no jobs) and KG22 (`Status::disabled`), `announce_ok`, `providing_ok` (KG26) and the model's granularity; `query_inv` / `pq_ok` gain the keys of the infos; `QueryPool::lemma_wf_ids`, `lemma_wf_of`, `lemma_at_idx`, `QueryPool::lemma_views_frame`; next-call contracts state that a finished iterator stays finished; trusted: KG25 `axiom_encoded_with_lifetime`, `axiom_encoded_after` (KG3/KG20), KG23 `app_key_bytes` with the forwards `into_kbucket_key_k3`, `into_vec_k3` | `poll`'s body → `poll_k3` (T13-shell: a trait method takes no precondition); its job section → `run_jobs_k3`, its applied-candidate arm → `applied_event_k3` (T13-shell, verbatim; the latter trusted for its `expect`, the table never holding the local key); `query.on_success(&peer_id, vec![])` → `on_success_collected` (T13-shell); `cx.waker().clone()` → `waker_k3`, `queued_events.is_empty()` → `vec_deque_is_empty` (T9-call); `get_closest_peers_inner`'s two conversions → KG23 forwards (T9-call); `Status::poll_next_bootstrap` and `KBucketsTable::take_applied_pending` enter `verus!` (the former `external_body` with a contract); `bootstrap()` becomes `external_body` with `requires false` (KG22); `NoKnownPeers` enters `verus!`; `stop_providing` requires no running publication of the key (KG26) |
| K3-5a | `behaviour.rs`, `handler.rs`, `query.rs`, `transport.rs`, `shims/std_specs.rs`, `shims/libp2p_core.rs`; spec `node.rs`, `node_inv.rs` (new) | `on_connection_handler_event` verified as `on_connection_handler_event_k3` (coupling.md §11): `ProtocolConfirmed` / `ProtocolNotSupported` (`connection_updated`; KG27 `axiom_confirmed_server`), FIND_NODE (`ServeFindNode`: the walk logged by `catch_up`, the reply `closest_reply` via `lemma_serves_closest`, `lemma_closest_of_frame`), GET_VALUE (`Expire`, then `ServeGet` at the expiry check's reading; the served record's lifetime `proto_ttl` at `reply_encoded_at`, KG20/KG25), `QueryError` (`RequestFailed` when the lookup fails the candidate: `log_request_failed`, `informed`, `lemma_request_failed`), `AddProvider`, `PutRecord`; `log_serve`; `lemma_pool_updated`, `lemma_pool_same`; `Query::lemma_cands_lookup`; `get_mut`'s contract keeps the configuration; `pq_ok` gains "a lookup is in its first step"; `connection_updated`'s precondition narrowed to a peer with an address; trusted (KG2): `axiom_inbound_find_node`, `axiom_inbound_get_value`, `axiom_inbound_get_providers`, `axiom_reply_encoded_after`, `axiom_request_outcome` (an outcome concerns a request issued to the source for the query, pending while its step lasts); spec: step `RequestFailed`, `node_inv.rs` (`step_ok`, `node_ok`, `lemma_log_node_ok`: a log with `log_inv` replays to a state with the node-local invariants) | the trait method's body → `on_connection_handler_event_k3` (T13-shell); `debug_assert!(..)` → `debug_assert_k3` (T9-call: the macro's panic path is not in the verified language; the condition has no side effect); two `.collect::<Vec<_>>()` → `collect_vec`, `record.is_expired(..)` → through `cow_record_ref`, `record.into_owned()` → `cow_record_owned` (T9-call); the GET arm's `Instant::now()` bound before the expiry check (I, same evaluation order); `HandlerEvent`, `HandlerQueryErr` enter `verus!` (`handler.rs`), and so do the shims' `ConnectedPoint`, `Endpoint`, `PortUse`. **Not yet verified (K3-5b)**: the arms `FindNodeRes`, `GetProvidersReq`, `GetProvidersRes`, `GetRecordRes`, `PutRecordRes` are verbatim in `external_body` shells (`*_k3b`, T13-shell) whose contract (`inv` kept) is assumed |
| K3-5b (part 1) | `behaviour.rs`, `query.rs`, `query/peers/closest.rs`, `transport.rs`, `shims/std_specs.rs` | the response arms `FindNodeRes`, `GetRecordRes`, `GetProvidersRes` verified: `discovered_k3` (with `reported`, `ranks`, `learn_set`, `lemma_reported`, `lemma_reported_refs`, `learnt`), `lemma_response` / `log_response` (`RecvResponse` for the packet KG2 delivers; `responded`, `info_changed`, `info_ok`, `lemma_learnt_responded`, `lemma_info_responded`, `lemma_info_changed_wf`, `lemma_responded_frames`, `lemma_pq_ok_info`, `lemma_pool_set`); `ClosestPeersIter::on_success_collected` and `Query::on_success_collected` state when a reply is learnt (completeness); `Query::lemma_iter_frame`, `try_finish_k3`; `query_inv`: every lookup in the pool has not finished (was: a closest-peers query); `pq_ok`: a GET or GET_PROVIDERS query's progress step is not the last; trusted: KG2 `axiom_response` (`delivers_reply_record`), KG28/KG29 `axiom_response_gate`, KG17 `axiom_step_bounded`, `axiom_count_bounded` | `discovered`'s body → `discovered_k3` over the collected references (T13-shell); its filtered iterator, walked twice, → one loop that files the addresses and collects the other peers (T3); `on_success(source, iter)` → `on_success_collected` (T13-shell); `closer_peers.iter()` / `.chain(provider_peers.iter())` → `refs_k3` / `refs_chain_k3` (bound to `peers`), `multiaddrs.iter().cloned().collect()` → `addrs_collect_k3`, the address map's `insert` → `addrs_insert_k3`, the caching candidates' `insert`/`len`/`pop_last` → `btree_*_k3`, `provider_peers.iter().map(..).collect()` → `node_ids_k3`, `kbucket::Key::from(key.clone())` → `Key::new(key.clone())` (the `From` impl's body) (T9-call); `ref key, ref mut providers_found, ref mut step` → the same bindings through `&mut` (T3); `QueryPeers::peer_iter` and `QueryPeerIter` `pub(crate)` (T9-vis); `learn_cands` re-exported from `query.rs`. The three arms' shells are gone; `GetProvidersReq` and `PutRecordRes` are still shells |
| K3-5b (part 2) | `behaviour.rs`, `query.rs`, `query/peers/fixed.rs`, `transport.rs`; spec `node_inv.rs` | the `PutRecordRes` arm verified (`put_responded`, `lemma_put_ack`, `lemma_put_response`, `log_put_response`, `lemma_put_frames`): a publication's acknowledgement is `RecvResponse` for the pending PUT_VALUE request to the source; any other echo changes nothing the spec sees or is a lookup reply (`lemma_response`). `inv` gains `puts_ok` (`put_targets_ok`, `fresh_put`, `lemma_puts_frame`, `lemma_puts_sub`, `lemma_puts_sent`, `sent_one`, `lemma_no_puts_yet`): a publication puts to each target once, so no target acknowledges twice (`success` has no duplicates); `FixedPeersIter::emitted` and `Query::emitted` with contracts on `next`, `on_success`, `on_failure`, `finish`, `new_collected`, `continue_fixed`, `add_fixed`; `advanced` / `contacted` state the emitted targets; `Query::lemma_iter_frame_if`, `QueryId::lemma_idx_injective`; `pq_ok`: a publication's second phase is in its publication step; spec `step_ok`: a publication request was issued at a step that does not look up; KG28 stated against the issued request | `query.on_success(&source, vec![])` → `on_success_collected` (T13-shell); `query.try_finish(peers.iter())` → `try_finish_k3` (T13-shell, no disjoint paths); the event bound as ghost before the dispatcher's `match` (I). No `*_k3b` shell is left but `GetProvidersReq` |
| K3-5b (part 3) | `behaviour.rs`, `shims/libp2p_swarm.rs` | the GET_PROVIDERS request arm verified: `provider_peers` (one `ExpireProvider` per expired entry, at its own reading; the peers returned live at the earliest reading they were checked at, `providers_live`), `table_addrs_k3` (the entry lookup's maintenance logged by `log_lookup`, the entry unchanged), then `ServeGetProviders` with the walk logged by `catch_up`; the dispatcher has no shell left (`#[verifier::rlimit(40)]`) | `provider_peers`: `store.providers(key).into_iter().filter_map(..).take(k).collect()` → a loop over the copies by index that stops once `k` peers are collected, the closure inlined, the moved `p.addresses` cloned (T3); `Instant::now()` bound before the expiry check (I); the table lookup `entry(..).as_mut().and_then(|e| e.view()).map(..)` → `table_addrs_k3` (T13-shell) over the forward `entry_addrs_k3` (T9-call); `listen.iter().chain(external.iter()).cloned().collect()` → `listen_external_addrs_k3` (T9-call) |
| K3-4b (part 1) | `behaviour.rs` | ghost only: `inv` gains `waits_ok` (a lookup in the pool that has not finished has a pending lookup request to each candidate it waits for), kept at every site through `lemma_waits` (`shrinks`, `waited`), `lemma_waits_sent`, `lemma_waits_cancel`, `lemma_waits_refile`, `lemma_shrinks_advanced`; `sent_one` states that a lookup's contact always issues its request; `lemma_request_failed`, `lemma_response`, `lemma_put_ack`, `lemma_put_response` ensure `waits_ok` | none |
| K3-4b (part 2) | `behaviour.rs`, `bootstrap.rs`, `query.rs`, `query/peers/closest.rs`, `transport.rs`, `shims/libp2p_swarm.rs`, `shims/libp2p_core.rs` | `on_swarm_event` verified as `on_swarm_event_k3` (coupling.md §12): `on_connection_established`, `on_connection_closed`, `on_dial_failure`, `on_address_change`, `address_failed` verified; a dial failure and the last connection's close fail the peer in every query, each lookup that waited for it logging `RequestFailed` for its pending request (`log_request_failed` with `conn`: the request from `waits_ok`); the address books' edits log nothing (`log_addresses`: the views ignore the address book, `lemma_views_frame` now asks only for the iterator); the table lookups of `address_failed` and `on_address_change` log their maintenance (`log_lookup`); `Query::on_failure` and `ClosestPeersIter::on_failure` ensure that a finished query's candidates stay; `QueryPool::ids_k3`; trusted: KG2 `axiom_dial_condition` (the swarm never refuses a dial whose condition is `Always`), `determine_mode_from_external_addresses` (external_body: changes the mode and queues events only), `Status::trigger` (external_body: a disabled bootstrap stays disabled); the swarm's events, `DialError`, `PeerCondition`, `ConnectedPoint::get_remote_address` enter `verus!` (`ListenerError`, `ListenerClosed`, `ConnectionDenied`, `ConnectionError` opaque), the address sets' `on_swarm_event` external_body | the trait method's body → `on_swarm_event_k3` (T13-shell); the four handlers' parameter patterns → a `let` of the same pattern (T3: Verus takes identifiers as parameters); `self.kbuckets.entry(&key).as_mut().and_then(\|e\| e.value())` in `address_failed` and `on_address_change` → a match on the entry, the body once for a present and once for a pending entry (T3: no `&mut` through a closure); `for addr in failed_addresses` and `for (addr, _) in addresses` → index loops, `for query in self.queries.iter_mut()` (three loops) → loops over `ids_k3()` with `get_mut` (T3, as in `QueryPool::poll`); `addrs.retain(\|a\| a != address)` → `retain_ne_k3`, the `iter_mut` replacement loop over a query's address book → `replace_eq_k3`, `unreachable!(..)` → `abort` (T9-call); the `NewListenAddr` arm's guard `if self.connected_peers.is_empty()` → an `if` inside the arm, the other arm doing nothing (T3: a guard that calls a method of `self` loses the postcondition in this Verus) |
| K3-4b (part 3) | `behaviour.rs`, `transport.rs` | ghost and trusted only: KG2's response clause restated (`axiom_response`: a lookup's request need not be pending), `axiom_request_outcome` removed (`lemma_request_failed` takes the lookup's pending request to the source from `waits_ok`, `log_request_failed` loses its flag); `lemma_response` ensures one spec output per event the arm pushes (`reports_output`) and splits on whether the lookup waits for the source; the branch where the lookup no longer waits for the source logs nothing, its event excluded by the gate KG30 (`axiom_late_reply_gate`, failure-log #31, KAD-18; a first widening, spec step `RecvLate`, was withdrawn) | none |
| K3-7 (part 1) | `behaviour.rs`, `jobs.rs`, `query.rs` | `run_jobs_k3` verified (coupling.md §13): KG24 lifted (`Config::kg24` → `kg22`, the bootstrap half; `inv` keeps `jobs_ok`); `PutRecordJob::poll` ensures `job_removed` (the store lost the keys of snapshot copies it found expired), `AddProviderJob::poll` ensures the store unchanged and keeps `own_snapshot` (its copies are the node's own provider records, which never expire); the removals are logged as `Expire` (`log_job_removals`, `lemma_job_expires`; KG31 `jobs::axiom_job_removes_expired`, failure-log #32, KAD-04 case A); `lemma_store_frame`; `PutRecordJob::skip` keeps `wf` (`record_received` skips the received key in the record job); `QueryPool::size` enters `verus!`; trusted (KG5): `provided_owned_k3`; `start_add_provider` / `start_put_record` are external_body shells keeping `inv` until part 2 | `store.provided().map(\|r\| r.into_owned()).collect::<Vec<_>>()` in `AddProviderJob::poll`: K2's loop (T3) → `provided_owned_k3` (T9-call, the original expression); the two job loops' invariants and `jobs_query_capacity`'s `invariant_except_break` are ghost; `start_add_provider`, `start_put_record`: verbatim bodies in external_body shells (T13-shell, temporary) |
| K3-7 (part 2) | `behaviour.rs`, `jobs.rs` | `start_add_provider` and `start_put_record` verified: `catch_up`, then `StartQuery` and the seeds (`log_new_query`; a provider publication is a lookup of the key, a record publication carries the stored record's provenance `grec`); their preconditions (the key provided; the record the stored one) are discharged at the job's call sites by the gates KG32 (`axiom_job_provider_current`, failure-log #33, KAD-04 case B) and KG33 (`axiom_job_record_current`, failure-log #34, KAD-04 case D) | the result of `add_iter_closest` bound (I, as in `put_record`); the external_body shells of part 1 removed |
| K3-2b | `record/store/memory.rs`, `record/store.rs`, `record.rs` | `MemoryStore` proved against the `RecordStore` contract (KG5 for this store): inherent views `records_view_m` (`rv`, with `lemma_rv_insert`, `lemma_rv_remove`, `lemma_rv_get`) and `providers_view_m` (a ghost record by class, `gpv`), the trait impl's views defined as these; the store's invariant `wf_m` (`wf_parts`; kept through `lemma_wf_new_list`, `lemma_wf_update`, `lemma_wf_push`, `lemma_wf_remove`, `lemma_wf_drop_empty`, `lemma_class_of_key`); `get`, `put`, `remove`, `add_provider`, `providers`, `remove_provider` verified with the contract's clauses, `with_config` enters `verus!` and establishes `wf_m`; `lemma_provided_conforms`; `has_resolved` for the dropped map entries; trusted: `Key` obeys vstd's key model and `key_view` is injective on keys (`axiom_key_key_model`, `axiom_key_view_injective`, KG1), `pset` (std's `HashSet` under `ProviderRecord`'s class-only `Eq`/`Hash`) with `pset_remove_k3`, `pset_insert_k3`, `pset_new_k3`; gate KG12 at the store (`axiom_own_record_room`, failure-log #35) | `self.records.get(k).map(Cow::Borrowed)` in the trait's `get` → the inherent `get` (T13-shell), a `match` (T3: a function as a value); `.or_insert_with(Default::default)` → `.or_insert(Default::default())` (T3: vstd specifies `or_insert`; the default is pure); `self.provided.remove(..)`, `self.provided.insert(..)`, `HashSet::default()` → `pset_remove_k3`, `pset_insert_k3`, `pset_new_k3` (T9-call); `HashMap::default()` → `HashMap::new()` (T9-call, the same empty map); `remove_provider`'s `if let Occupied(mut e) = ..` → a `match` whose vacant arm only resolves the entry (T3), with an `else` for the non-empty list that only resolves it (I); `ProviderRecord`'s derived `Clone` written out with its contract (T9-derive); `add_provider`'s loop not isolated, `remove_provider`'s loop gains an `ensures` (ghost) |
| K3-9 | `behaviour.rs` | `handle_pending_outbound_connection` verified as `handle_pending_outbound_connection_k3`: the table lookup's maintenance logged (`log_lookup`), the address books only read | the trait method's body → `handle_pending_outbound_connection_k3` (T13-shell); `if let Some(Entry::Present(mut entry, _)) = self.kbuckets.entry(&key) { .. } else { Vec::new() }` → a match whose other arms give the empty vector (T3); `entry.value().iter().cloned().collect()` → `addrs_vec_k3`, `peer_addrs.extend(addrs.iter().cloned())` → `extend_addrs_k3`, `debug_assert!(..)` → `debug_assert_k3` (T9-call); `for query in self.queries.iter()` → a loop over `ids_k3()` with `get` (T3) |
| K4 | `behaviour.rs`; spec `compose.rs` (new), `mod.rs` | ghost only: `Behaviour::log_of`, `cfg_of`, `theorem_port_compose`; the spec's composition (`boundaries`, `lemma_bnd_basic`, `lemma_bnd_gap`, `lemma_seg`, `ds_at`, `ds_props`, `lemma_tick_next`, `lemma_node_next`, `theorem_compose` and two corollaries) | none |
| K5 (P-K1) | `query/peers/closest.rs`, `shims/std_specs.rs` | `lemma_walk_step` (the least key above `ks[i]` is `ks[i + 1]`); the keys in order as a ghost value (`btree_keys_ghost`, trusted like the forward it replaces) | `next`'s loop over `values_mut()`: the K3 key snapshot (`btree_keys`, then `btree_get_mut` per key) → one `range_mut` descent per entry after the previous key (the forward `btree_next_mut`, T9-call; the same entries in the same order, the same `break`s); `btree_keys` removed (§6, P-K1) |
| K7-1 | `behaviour.rs`, `bootstrap.rs`, `query.rs`, `query_log.rs`, `transport.rs`, `kbucket/key.rs`, `shims/std_specs.rs`; spec `node.rs`, `lookup.rs`, `binding.rs`, `node_inv.rs` | the spec's `Continue` and per-step lookup facts; `boot_ok`/`boot_room` and lemmas, `announced`, `log_continue`, `lemma_continue_view`, `lemma_phase_unreported`; `Status::requests` and contracts of `reset_timers`, `on_started`, `on_finish` (external bodies, trusted for what they state); KG35 axioms, KG36 forward, KG37 gate; `Key::into_preimage`'s contract | `bootstrap()`: `.collect::<Vec<_>>()` → `collect_vec` (T9-call); the finished arm: `remaining.unwrap_or_else(\|\| { debug_assert_eq!(..); <walk> })` → a `match` whose `None` arm aborts on the `debug_assert_eq!` (K2's rule) and calls the walk, which becomes the shell `bootstrap_targets_k3` (T13-shell); `remaining.len()`, `remaining.next()` → the forwards `into_iter_len_k3`, `next_target_k3` (T9-call); the timeout arm: `remaining.as_ref().map(\|r\| ..)` and `remaining.take().and_then(\|mut r\| Some((r.next()?, r)))` → `match`es (T3; the variable is not read after the `take`); the two statements that start the next phase (`closest_keys`, `continue_iter_closest`) in the helper `continue_phase_k3` with the phase's log (T13-shell); `poll`'s `if let Poll::Ready(()) = self.bootstrap_status.poll_next_bootstrap(cx)` → the result bound first (T3); `continue_iter_closest` enters `verus!` with a contract (external body, as `add_iter_closest`) |
| K7-2 | `query/peers/closest/disjoint.rs`, `query/peers/closest.rs`, `query.rs`; spec `types.rs`, `lookup_defs.rs`, `node.rs`, `lookup.rs`, `binding.rs`, `node_inv.rs`, `global.rs`, `paths.rs` (new); the port's `behaviour.rs`, `query_log.rs` | the spec's disjoint paths and `theorem_disjoint_paths`; the disjoint iterator's views (`path`, `owner_of`, `cache_of`, by rank), `wf`, contracts, `step_cand`/`path_stepped`, cycle lemmas; KG38 gate; the closest iterator's `on_failure` (when it fails a peer) and `next` (a finished iterator changes nothing) contracts; `pq_ok`/`query_inv`: no query has paths yet (KG18) | the struct enters `verus!`; `iter_order`'s `Cycle<Map<Range<usize>, fn>>` in the wrapper `IterOrderK3` (T3), `.next().expect(..)` its forward `next_k3`; `IteratorIndex`, `PeerState`, `ResponseState` `pub(crate)` (T9-vis), `PeerState::new` with a contract; `self.iters[*initiated_by]` (the `IndexMut` impl) -> `self.iters[initiated_by.0]`, `let iter = &mut self.iters[i]` -> `self.iters[i]` at each use (T3); `if let Some(PeerState { .. }) = self.contacted_peers.get_mut(peer)` -> the owner read with `get`, the response written with `get_mut` after the owner's callback (T3, the same order of effects); `for (i, iter) in self.iters.iter_mut().enumerate()`, `for iter in &mut self.iters`, `iter().all(..)`, `for _ in 0..len` -> index loops (T3); in `next`, the yielded `Cow` owned first (`cow_peer_owned`, T9-call), the cached state read before the callback, `peer.clone().into_owned()` -> the owned `Copy` peer, `state.unwrap_or(Finished)` -> a `match`, `unreachable!()` -> `abort` (proved unreachable); `with_config`, `on_success`, `finish_paths` generic shells over `*_collected` bodies (T13-shell); `config.clone()` written out (T9-derive), `peers.clone()` -> `keys_clone_k3` (T9-call); `into_result` (the `ResultIter` merge) unchanged, outside `verus!` |
| K7-2d | `query.rs`, `query/peers/closest/disjoint.rs`, `query_log.rs`, `behaviour.rs` | the disjoint lookup in the query's and the pool's views (coupling.md §16, as built): `ucands`/`uowner` (the union view, the owners), `outcomes_ok`, `agree`, `merged`/`result_is`, the view lemmas (`lemma_next_view`, `lemma_failure_view`, `lemma_success_view`, `lemma_finish_view`, `lemma_fresh`, `lemma_result`), `next`'s contract restated in the spec's terms (the lemma called at its two returns); `QueryPeerIter`'s path views and `Query`'s open wrappers (`is_disjoint`, `npaths`, `path_cands`, `path_done`, `owner`, `contact_path`), `Query::wf` with the disjoint iterator, the contracts of `next`, `on_failure`, `on_success_collected`, `finish` per path (`paths_after`, `success_paths`, `failure_paths`), `stepped`/`contacted` with the paths, the frame lemmas; the segments `Split`, `Seed` with paths, `Join`/`TimeoutPath`/`FinishPath` (`lemma_path_moves`), `SendPathRequest`, `ReportPaths`; `query_view`, `pq_ok` (`paths_ready`), `start_of`, `sent_view`, `put_target`, `paths_learnt`/`paths_failed` and their lemmas; proof blocks in the `Query` arms, `QueryPool::poll` and the behaviour's response and failure arms | `continue_iter_closest_collected`: `ClosestDisjointPeersIter::with_config(cfg, target, known)` -> its body `with_config_collected` (T13-shell; the `with_config_k3` forward removed); `try_finish_k3` requires a non-disjoint query (its one caller is a publication's second phase); `into_peerids_iter` and `peerinfos_k3` (trusted) state the disjoint iterator's result too (`ResultIter`'s merge); `Config::kg18` and the `with_config` gate removed (KG18 lifted) |
| A24 (KIO, 2026-11-23) | `behaviour.rs`, `surface/io.rs` (new), `surface/inputs.rs`, `surface/couple.rs`, `exec_bridge.rs` | the I/O records on the library's `IoRec` (`coupling.md` §21): `Behaviour::gsent` and `::grecvd` replace `ginputs`; `tx_ok` in `inv`; `sent_new` from `lemma_send_step` through `log_sent`; the two-records-as-they-were clause on the helpers and in the loops; `sent_same` / `sent_some` / `recvd_same` / `recvd_gains` at the 17 steps | none to executable code. Signatures: `hand_out` takes the send record and the packet (tracked and ghost); `on_connection_handler_event_k3` and five helpers take the entry's name as a ghost value where they took the shell's token, and the shell's call loses `Tracked::assume_new()` (KG39 retired); `park_recorded` is a proof function |
| KCH (2026-11-30) | `behaviour.rs`, `surface/outputs.rs` | the inbound requests' reports bound to the log (`coupling.md` §23): `inbound_need`, `event_need` and `event_ok` over it, two witness lemmas (port-owned file); in `behaviour.rs` three `let ghost` (the report named), the witnesses in `proof` blocks, `put_report` / `add_report` and their two lemmas | none to executable code |

### 4.6 A16: the audit surface (2026-10-17)

| Step | File | Edit | Class |
|---|---|---|---|
| A16 | `behaviour.rs` | the 27 fields of `Behaviour` are `pub(crate)` (they were private), so that `surface/couple.rs` and `surface/views_gen.rs` can read them; nothing else about the struct changes | visibility only (no T class: not a Verus restriction; recorded here because it touches diff-1) |
| A16 | `behaviour.rs` | the 22 clause predicates of `inv` and `inv`'s clauses themselves (`inv_body`) and `jobs_ok` moved to `surface/couple.rs`; `node_view`'s definition generated as `surface/views_gen.rs`'s `node_view_body`. `inv` and `node_view` stay as one-line `pub closed` wrappers: the port's public entry points name them in their contracts, and Verus lets a public contract name a `pub` function only, while a `pub open` body may not read `pub(crate)` fields | ghost only (I) |
| A16 | `view.rs`, `transport.rs`, `outputs.rs` | moved to `surface/views.rs`, `surface/transport.rs`, `surface/outputs.rs`; every `crate::ports::kad::view::` (`transport::`, `outputs::`) path rewritten | port-own files, paths only |
| A17 (2026-10-18) | `query.rs`, `behaviour.rs`, `bootstrap.rs` | nine counter increments abort instead of wrapping: `QueryStats`'s three `+= 1` (`checked_inc_u32`), `next_phase`'s `+ 1` and `next_query_id`'s `wrapping_add(1)` (`checked_inc_usize`), `ProgressStep::next`'s `+ 1` (its `count < usize::MAX` precondition gone), the provider count's `+=` (`checked_add_usize`), the bootstrap status's `+= 1` (inside the trusted `on_started`, `checked_add`). They replace the universal axioms KG17 / KG19 / KG35, which were false as stated (`roadmap.md` §12.1) | T-A17: wrap → abort (an exec change, the only kind that states the fact honestly) |
| A17 | `behaviour.rs`, `surface/scope.rs` (new) | `on_connection_handler_event_k3` requires `event_premise(source, &event)` (KG27), `on_swarm_event_k3` / `on_dial_failure` require `swarm_premise` / `dial_premise` (KG2): the host's promises about the events, in place of the universal axioms `axiom_confirmed_server` / `axiom_dial_condition` | ghost only (I): premises of the `_k3` bodies; the shells pass them through |
| A17 | `surface/trusted.txt` | rebuilt from the fixed scanner: every `admit()` (any form) and every `external_body` type; 259 items on 249 lines (was 213 on 187, with 52 admits missing) | manifest |
| A17b (2026-10-18) | `behaviour.rs`, `surface/scope.rs`, `surface/transport.rs` | ghost and trusted only: `axiom_response` (an admitted lemma over every node, false at an empty `issued`) became the predicate `response_pkt` and the premise `response_premise` of `event_premise`'s four `*Res` arms; `lemma_response` / `lemma_put_ack` / `lemma_put_response` and `log_response` / `log_put_response` require it; the arms assert the body they read equals the premise's (`closer_of`); a ghost copy `ev0` of the event as handed in. No exec change. |

### 4.4 The port's own files

`src/ports/kad/shims.rs` and `src/ports/kad/shims/*.rs` (twenty modules, §3.2); since A16 (2026-10-17) the
audit surface `src/ports/kad/surface/`: `views.rs` (was `view.rs`), `views_gen.rs` (the node view, generated
from `view_schema.json`), `transport.rs` and `outputs.rs` (the bindings, moved from the port's root),
`couple.rs` (the clauses of `inv` over the pool, the table and the store, and `inv_body`, moved out of
`behaviour.rs`), `trusted.txt` (every trusted item, with its reason); `scripts/port_seed_kad.py`;
`scripts/port_diff_kad.sh`.

## 5. Compile status (K1 acceptance)

2026-10-05: the whole crate builds with the port (`verus --crate-type=dylib src/lib.rs --no-verify`), 0 errors and
no warnings from `src/ports/kad/`. `scripts/port_diff_kad.sh`:

| Measure | Value |
|---|---|
| Upstream lines (physical, 21 files, tests included) | 11,906 |
| Kept verbatim | 98.1% |
| Lowest file | `generated/dht.pb.rs`, 70.2% (the prost attributes) |
| Next lowest | `record/store.rs`, 94.0% (the `thiserror` attributes) |
| Highest | `kbucket/entry.rs` and `generated/mod.rs`, 100% |

For comparison: raft-rs 98% at A1, Timely 97.8% at D1.

## 6. Fidelity and performance (K5)

1. **Differential testing against the original crate.** The first cut's harness (`scripts/bench/libp2p-kad/`,
   `first-cut.md`) compares its standalone ports with upstream on the closest, fixed, disjoint and bucket
   surfaces; it is to be pointed at this port, which, unlike the first cut's, is the unmodified code. The
   witnesses of `findings.md` are to run against it too: they should all still show the original behaviour.
2. **Shim fidelity.** The faithful shims (`sha2`, `fnv`, `uint`, `PeerId`, `Multihash`) get known-answer tests
   against the real crates' outputs. The one known approximation, `Multiaddr::with_p2p` on an address that ends
   with another peer's `/p2p`, is listed in §3.2.
3. **The fork.** The port replaces `protocols/kad/src` in a fork of rust-libp2p at the pin, compiled against the
   real crates, and runs the crate's own test suite (75 tests on the corrected fork in the first cut).
4. **Benchmarks.** Lookups and record operations, port vs. original, ghost code erased; T10 measured separately.

**As built, step 1 (2026-10-08): the fork, its test suite, the witnesses.** `scripts/bench/libp2p-kad/fork/make_fork.sh`
generates a copy of rust-libp2p at the pin whose `protocols/kad/src` is the verified port (the port's `mod.rs` the
crate root, paths into the port re-rooted at the crate, the spec as module `kspec`, vstd a dependency) and builds it
with plain `cargo` (Verus's toolchain 1.98.1, vstd `3cf18325`; Verus erases the ghost code). What the fork changes
beside the port's own sources, each mechanical:

| Change | Why |
|---|---|
| each shim is the real crate (`scripts/bench/libp2p-kad/fork/shims/`, `pub use ::crate::*`), but for `std_specs` (the port's forwards over std) and `serde` (the optional feature) | the shims stood in for the crates inside this repository; their specifications are ghost |
| `libp2p_swarm`'s shim keeps the port's two forwards (`external_addrs_k3`, `listen_external_addrs_k3`); `smallvec`'s adds the shim's `set` as an extension trait, imported in `addresses.rs` | exec helpers the port calls |
| `generated/dht.pb.rs` is the original file | the seed dropped prost's derives (T9-derive); the codec is trusted (KG7) |
| the `thiserror::Error` types of `behaviour.rs` and `record/store.rs` are copied back whole from the original (`fork_derives.py`: `GetRecordError`, `PutRecordError`, `BootstrapError`, `GetClosestPeersError`, `GetProvidersError`, `AddProviderError`, `store::Error`) | the seed dropped the derive and its `#[error(..)]` attributes |
| `use` of ghost-only items under `#[cfg(verus_only)]`, impls of vstd's spec traits under `#[cfg(verus_keep_ghost)]` (`fork_ghost_imports.py`, as the Timely fork); `#[verifier::loop_isolation(..)]` on loops deleted, `#[verifier::external]` outside `verus!` a `cfg_attr` | Verus-only syntax |
| the one spec item the port borrows from the raft-rs port (`axiom_key_of`, ghost) is a module of the fork | a ghost import |

`tracing::instrument` attributes the seed dropped are not restored (logging only).

Results ([evidence/k5-fork-tests-witnesses.txt](evidence/k5-fork-tests-witnesses.txt)): upstream kad's own suite passes on
the fork exactly as on the original, 73 unit tests (the original's, carried in the port's files, with
`behaviour/test.rs`'s 20 swarm-level tests) and `tests/client_mode.rs`'s 4, in the same time (42.2 s vs 42.4 s,
dominated by the tests' timers). The K2 and K3 witnesses (KAD-04 case D, KAD-11 to KAD-18;
`scripts/bench/libp2p-kad/fork/witnesses.sh`) print the same lines on the fork as on the original: the verified code is
the code the findings are about. The first cut's witnesses (KAD-01 to KAD-10) build on the port too
(`integration/prepare.py --fork DIR`; one adapter's struct literal gains the port's ghost field `gmembers`, zero-sized
under `cargo`) and print the same 82 lines as on the original: all 18 findings reproduce on the verified code.

**As built, step 2b (2026-10-08): the lifecycle differential.** The first cut's trace generators (`lifecycle.py`)
run on the witness crate built from the port (`scripts/bench/libp2p-kad/fork/lifecycle_diff.py`), each against the
original crate: closest 1,348 traces (119,080 observations), fixed 520 (45,940), disjoint 743 (69,619), bucket 705
(71,432), geometry 408 and expiry 64, all equal step for step (the first cut compared its own ports, and the last
four against its corrected source; here every surface is the verified code against the unmodified original).

**As built, step 3 (2026-10-08): benchmarks.** `scripts/bench/libp2p-kad/perf/` (`run.sh`, `main.rs`) builds one
release binary per tree against its kad crate and times four workloads, 7 runs each, median wall time
([evidence/k5-perf.txt](evidence/k5-perf.txt); a shared 128-core machine at load ≈ 25, so a few percent is noise):

| Workload | Upstream (ms) | Port, K3 cut (ms) | Port, after P-K1 (ms) |
|---|---|---|---|
| `add_addresses_5000`: routing-table inserts | 7.3 / 7.7 | 8.1 | 7.8 |
| `queries_2000_and_poll`: 2000 lookups over a 1000-peer table, `Behaviour::poll` until idle (no network) | 746 / 755 | 4519 | 1180 |
| `store_ops`: `MemoryStore`, 100,000 record puts/gets/removes, 10,000 provider adds and lookups | 210 / 200 | 208 | 211 |
| `network_lookups_30nodes_60`: 30 swarms over the memory transport, 60 lookups | 1621 / 1670 | 1866 | 1755 |

(upstream: two runs, before and after the fix.) Two performance findings, both from the T3 rewrite of a mutable
iteration (vstd has no model of `iter_mut`/`values_mut`), the analogue of the Timely port's P-1:

- **P-K1 (fixed).** `ClosestPeersIter::next` collected all of `closest_peers`' keys into a `Vec` (`btree_keys`) and
  looked each up again (`btree_get_mut`), on every call; the original walks `values_mut()` and usually stops after
  a few entries (a contact, or a waited-for peer at capacity). Under the query workload that collection was 55% of
  all instructions (callgrind). The fix keeps the walk's order and exits and replaces the snapshot with one
  `range_mut` descent per entry after the previous key (`btree_next_mut`); the proof follows a ghost list of the keys
  (`btree_keys_ghost`, the old forward's contract with nothing collected) and `lemma_walk_step` ties each step to it.
  The query workload drops from 6.0× to 1.6× the original; nothing else changed (639 verified, the suite and all
  witnesses as before).
- **P-K2 (recorded).** What remains of the 1.6×: `QueryPool::poll` still snapshots the pool's ids (`hash_keys`, a
  pass over the hash table and an allocation per call) where the original's `iter_mut` stops at the first query with
  something to report, and each step of `next` is a tree descent (O(log n)) where the original's iterator step is
  O(1). callgrind at 800 queries: `QueryPool::poll` 407M instructions vs 217M, of which `next` 182M vs 104M. A hash
  map has no "next key after" to step by, so removing the snapshot needs a specification of mutable iteration
  (a trusted `IterMut` wrapper with a prophecy for the values left behind), which we do not write. The realistic
  workload (`network_lookups`) is within 5–8% of the original. Tried and withdrawn: keeping the snapshot's buffer
  in the pool between calls (a field `ids_k5`, filled by `clear` + `extend`; verified) left the query workload
  unchanged (1218 ms vs 1180 ms), so the allocation is not the cost. With the cache simulated (callgrind,
  800 queries), the pool's extra work is the per-identifier `get_mut` (70M instructions) and the snapshot's pass,
  and `next`'s is the `range_mut` descent per entry (112M): both are what the original's iterators avoid, and
  only a specification of mutable iteration removes them.
- **P-K2 fixed (branch `libp2p-kad-perf`, merged into `libp2p-kad-fixes`, 2026-10-09).** Both loops now walk std's own iterators through trusted
  forwards with a prophecy (`shims/std_specs.rs`: `BTreeIterMutK` / `btree_iter_mut` for `ClosestPeersIter::next`,
  `HashIterMutK` / `hash_iter_mut` for `QueryPool::poll`). Each step lends one value mutably; `fin`, a prophetic
  view, is the map when the loan ends; a lent value ends as its loan does, and `finish` (the iterator's drop, marked
  in the code) says the values not reached keep theirs. The proofs follow the map through a ghost copy while it is
  lent and take it back after `finish` (`lemma_walk_ended`). A prototype first checked, under both the pinned and
  the rolling Verus, that this style verifies: writes through the loans, an early exit, and the map read again
  mid-function once the loan has ended. The forwards `btree_keys_ghost` and `btree_next_mut` are gone. 759 items
  verified, 0 errors; the fork passes upstream's suite (90 + 4) and the witnesses and the lifecycle differential are
  as on the fixes branch. The query workload is at upstream's speed: 769 / 786 ms vs 756 / 772 ms, its disjoint
  variant 1715 / 1722 ms vs 1702 / 1725 ms ([evidence/perf-pk2.txt](evidence/perf-pk2.txt)). `make_fork.sh` strips
  `#[verifier::allow_complex_invariants]` on a loop, as it does `loop_isolation`.
- **P-K3 (fixed, branch `kad-perf`, 2026-11-02).** The performance study ([perf.md](perf.md), K1) found the disjoint
  query workload 1.30× upstream on a Sapphire Rapids machine (1.02× on the shared AMD box, which is why the earlier
  measurements missed it), growing with the number of queries. The instruction counts were equal and the cycles and
  L1 misses 30% and 26% higher: P-K2's walk copied each entry's key (`let k = *kr;`) at every step, so it read the
  tree node's key array, where the original's `values_mut()` reads only the values. The key is now read only for
  a contact (`let ghost k = *kr;` for the proof, `contacted = Some(*kr)` in the branch that needs it). The module
  verifies (82, 0 errors, default rlimit) and the fork passes upstream's suite (90 + 4); the workload is at
  upstream's speed ([evidence/perf-pk3.txt](evidence/perf-pk3.txt); the grid's numbers in perf.md).

**As built, step 4 (2026-10-08): the shims' known-answer tests (item 2).** `scripts/bench/libp2p-kad/shim_kat/run.sh`
compiles the faithful shims of `src/ports/kad/shims` with plain `cargo` (ghost imports guarded as in the fork) next to
the real crates at the pin's versions and compares them on a fixed-seed random stream
([evidence/k5-shim-kat.txt](evidence/k5-shim-kat.txt)): `sha2` (1,001 inputs up to 5,000 bytes), `fnv` (2,000
hashes and a 5,000-operation map's iteration order), `uint`'s `U256` (220,000 checks: the byte conversions, `^`,
`leading_zeros`, `bit`, the order, overflowing `+`/`-`/`*`, `checked_pow`), `Multihash<64>` and `PeerId` (65,000:
encodings, `from_bytes` on valid, mutated and arbitrary bytes, equality and order) and `Multiaddr::with_p2p`
(3,343): no mismatch. The deviations it shows are the ones listed in §3.2: `Display` of `U256` and `PeerId` prints
hex, and `with_p2p` appends to an address ending with another peer's `/p2p` where the crate refuses (1,657 cases).
None reaches the fork, which links the real crates; they bound what the in-repo shims' trusted contracts rest on.

## 7. Evaluation (K8)

**K8-1 (2026-10-08): a real network.** rust-libp2p's own `ipfs-kad` example, built from upstream and from the fork
(the verified port, at 9c090104), joins the public IPFS DHT, whose servers are mostly go-libp2p-kad-dht nodes. Each
run does `get-peers` (a lookup of a random peer id) and `put-pk-record` (a record PUT with quorum 3)
(`scripts/bench/libp2p-kad/real/ipfs_kad.sh`, [evidence/k8-ipfs-dht.txt](evidence/k8-ipfs-dht.txt)). Both succeed in
5 of 5 runs on both trees: every lookup returns 20 closest peers, every PUT reaches its quorum. Wall times are 2–12 s
on both, a spread the live network sets. The example runs under the default configuration, which includes automatic
bootstrap (in the gate since K7-1).

**K8-2 (2026-10-08): interoperability with go-libp2p-kad-dht.** Three go-libp2p-kad-dht v0.42.2 servers (go-libp2p
v0.50.0) and one rust-libp2p node on localhost, under a private protocol name. The Go side accepts any value in
namespace `v` (`scripts/bench/libp2p-kad/interop/`, [evidence/k8-interop-go.txt](evidence/k8-interop-go.txt)). Per
run, the Rust node:
- looks up a random id and finds the three Go servers;
- reads the record a Go node stored;
- stores its own record (quorum 1);
- announces itself as a provider;
- finds the Go node's provider record.

The Go side then reads the Rust record, looks for the Rust provider and finds the Rust peer. Upstream and the fork give
the same results in all 12 runs (3 runs × 2 address settings × 2 trees):

| Operation | Upstream | Fork |
|---|---|---|
| Rust lookup finds the Go servers | 6/6 | 6/6 |
| Rust reads the Go record / Go reads the Rust record | 6/6 / 6/6 | 6/6 / 6/6 |
| Rust finds the Go provider | 6/6 | 6/6 |
| Go finds the Rust provider: Rust without an external address / with one | 0/3 / 3/3 | 0/3 / 3/3 |
| Go finds the Rust peer | 6/6 | 6/6 |

Observation I-1 (interoperability, not a defect of the verified code). `start_providing` announces the node's
external addresses, and without a confirmed external address it announces none. go-libp2p-kad-dht drops a provider
record without addresses (`handlers.go`, "no valid addresses for provider"), yet the Rust node reports
`StartProviding(Ok)`: ADD_PROVIDER has no response, so it cannot know. The spec allows any announced address set
(failure-log #25), so the proof says nothing here. Upstream behaves the same. An application must confirm an
external address (identify, AutoNAT) before providing. No public issue was found under the obvious searches.

**K8-3 (2026-10-08): the findings on the public network.** Do the trigger conditions of the findings occur on a real
network? A copy of upstream with log-only counters (`scripts/bench/libp2p-kad/wild/instrument.py`: read-only hooks
and a counter module, no decision changed) ran on the public IPFS DHT for three 10-minute runs, under the default
configuration. Each second it started a query (closest peers of a random id, a `/pk/` record of a random id, or the
providers of four popular CIDs), with at most 24 at once, and it ran a bootstrap every minute
([evidence/k8-wild-counts.txt](evidence/k8-wild-counts.txt)). Per run, about 230,000 requests and 180,000 responses:

| Finding | Condition counted | Run 1 | Run 2 | Run 3 |
|---|---|---|---|---|
| KAD-18 | a reply from a peer the query counts as failed (a dial failure or a closed connection failed it while its request was out) | 228 | 223 | 228 |
| | of these, a record or providers reported to the application | 87 | 94 | 122 |
| KAD-02 | a reply while the oldest request to that peer still out is from an earlier phase of the query (bootstrap) | 608 | 447 | 240 |
| | of these, taken by the current phase, which waits for that peer | 31 | 12 | 10 |
| KAD-16 | GET_PROVIDERS replies whose providers, not among the closer peers, become lookup candidates | 38,418 | 39,359 | 39,757 |
| | providers learned as candidates | 402,088 | 423,509 | 417,573 |
| KAD-01 | a reply of another kind, a record for another key, a PUT echo of another key or value | 0 | 0 | 0 |

KAD-18 and KAD-16 occur all the time. KAD-02 occurs every few minutes, and the count is conservative. A reply names
its query, not the request it answers, so the counter assumes that a peer answers a query's requests in order. It
also forgets a peer's outstanding requests when a dial to that peer fails or its last connection closes, so a dropped
request is never taken for the one a later reply answers. KAD-01 needs a peer that answers dishonestly, and the
honest public network shows none.
