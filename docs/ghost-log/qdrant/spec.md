# Qdrant CSM: the spec

The abstract cluster-metadata model (`src/protocol/Qdrant/`), ours: Qdrant has no upstream spec (`roadmap.md` §3).
This file records what the model says and the choices behind it. First slice (QD1-3, 2026-11-08): collections, their
shards and replicas, and ordinary shard transfers.

## 1. State (`types.rs`)

- **The cluster** (`CState`): its collections (`Map<CId, Coll>`) and its peers.
- **A collection** (`Coll`): its shards, each a map from peer to replica state (`RState`, all eleven of Qdrant's
  `ReplicaState`), and its registered transfers.
- **A transfer** (`Transfer`): a shard, a source and a destination peer, `sync` (replication keeps the source, a move
  does not), and the method. The method decides the destination's state while the transfer runs: `Partial` for
  stream records, `Recovery` for snapshot and WAL delta.
- **A source of truth** (`has_source`): an Active replica (`Active` or `ReshardingScaleDown`, Qdrant's `is_active`)
  or, when none is active, a founding one (`Initializing` or `Listener`). This is what Qdrant's
  `is_last_source_of_truth` protects.

Collection names are abstract identifiers; aliases are resolved before an operation reaches the model. Later slices
add configuration, shard keys, resharding, payload schemas, aliases, peer metadata and the cluster settings.

## 2. Operations (`model.rs`)

One spec step is one committed operation. Either it is accepted (`step` is `Some`), or it is rejected and changes
nothing.

| Operation | Precondition | Effect |
|---|---|---|
| `CreateCollection(c, shards)` | `c` is new; every shard lists at least one peer | every listed replica `Initializing` |
| `DeleteCollection(c)` | none | `c` removed (accepted even when absent: Qdrant answers `false`) |
| `StartTransfer(c, t)` | the shard exists; both peers exist and differ; the source replica is active; no transfer has `t`'s name; no other transfer of the shard shares a peer with `t` | the destination replica set to the method's running state; `t` registered |
| `FinishTransfer(c, t)` | a transfer named as `t` is registered | the destination `Active`; if `t` is a move, the source replica removed; `t`'s name unregistered |
| `AbortTransfer(c, k)` | a transfer named `k`; **no shard loses its source of truth** | the destination's copy discarded (`Dead` for a replication, removed for a move); `k` unregistered |
| `SetReplicaState(c, shard, peer, st, from)` | the shard exists; the peer exists or holds a replica; `from` matches if given; **no shard loses its source of truth** | if `st` is `Dead`, the transfers the replica takes part in are aborted first; then the replica set to `st` |
| `RemoveReplica(c, shard, peer)` | the replica exists; **no shard loses its source of truth** | the transfers the replica takes part in are aborted (its own copy left to the removal); the replica removed |

**Decision S1 (2026-11-08, mine; for the user to confirm).** The guard "no shard loses its source of truth" is
stated of the state *after* the operation, including the transfer aborts the operation causes. Qdrant's error
messages state the same rule ("must have at least one active replica after removing"), but Qdrant checks it on the
state *before*. This is where K1 shows up: Qdrant accepts operations the model rejects (`findings.md` K1). The
alternative was to state P2 as a theorem over unguarded operations. P2 would then simply be false for the model, and
the model would have to choose a fix, which is Qdrant's choice, not ours.

**Not in the first slice.** Resharding transfers, transfer restarts, mixed-version clusters
(`all_peers_at_version`), batches of replica removals (`plan_replica_changes` takes a list; the slice takes one), and
the remaining operations.

## 3. Properties

| # | Where | Statement |
|---|---|---|
| P1 | `actions.rs`: `replay_safe(plan)` | after a crash that executed the first `k` actions of an accepted plan, planning the operation again is accepted and reaches the state the whole plan reaches; a rejection is allowed only if that state was reached already |
| P2 | `safety.rs`: `inv`, `p2()` | every shard has a source of truth (`sources_ok`); every transfer names an existing shard and two different peers, one transfer per name, and two transfers of one shard share no peer (`transfers_ok`). `theorem_p2_init` proved; every operation keeps it, accepted or rejected (`p2.rs`, `theorem_p2`, QD4-1) |
| refinement | `actions.rs`: `plans_refine(plan)` | an accepted plan executes to the model's step; `plans_complete(plan)` is the converse (not needed for safety) |

**Storage actions** (`actions.rs`). `Act` keeps the actions that change cluster state, and `Local` stands for the ones
that change nothing (drivers, proxies, local shards). `apply` is Qdrant's `ClusterState::apply_action` on the
abstract state: total, and a no-op for a missing collection or shard. P1 and the refinement are stated over any
planner; the port proves them of Qdrant's `plan`.

## 4. Changes for the coupling (QD3)

**S2 (2026-11-09, mine).** Collection names are their characters (`CId = Seq<char>`), so the view of a `String` key
is its characters. Peer and shard identifiers keep the implementation's widths (`u64`, `u32`). The model only compares
identifiers and never computes with them, so this removes a layer of conversions without making the model less
abstract.

**S3 (2026-11-09, mine).** `FinishTransfer` carries the transfer it finishes, as Qdrant's `Finish(ShardTransfer)` does,
and the operation's `sync` decides whether the source replica goes. Qdrant reads `sync` from the operation, not from
the registered record. The proposer is the transfer driver, which holds a copy of the record, so the two agree unless a
record was replaced under the same name (L8). P2 holds either way: the destination is Active before the source goes.

**S4 (2026-11-09, mine).** `CreateCollection` no longer requires the listed peers to be cluster peers. No property
needs it, and Qdrant does not check it: the proposer places the shards on the peers it knows, and a peer can leave
before the operation commits. The precondition "at least one peer per shard" stays, because P2 needs it; Qdrant does
not check it either, and the refinement takes it as the proposer's contract (`couple.rs`, `op_wf`).

**Refactoring for the coupling (no change in meaning).** The effects of the three guarded operations are named:
`abort_after`, `set_after` and `remove_after`. The refinement's premise K1 is stated on them.

## 5. Resharding (QD12, 2026-11-18)

**State.** A collection also keeps the shards listed under each shard key (`keys`; a shard under no key is on the
collection's one ring) and the resharding in progress, one at most (`resharding`: what names it, and its stage).
A resharding is named by an identifier, a direction (`Up` adds a shard to a ring, `Down` takes one away), the peer
that drives it, the shard it adds or removes, and the shard key whose ring changes. The stages, in order:
`Migrating`, `ReadCommitted`, `WriteCommitted`.

**Operations** (`model.rs`, `resharding_step`).

| Operation | Precondition | Effect |
|---|---|---|
| `StartResharding(c, k)` | the key fits the sharding method (a key exactly under custom sharding) and, if any, is known. No resharding in progress: a scale-up names a shard that does not exist; a scale-down names a shard on the key's ring. One in progress: it is `k` | new: a scale-up creates the shard with one replica, `Resharding`, on `k`'s peer and lists it under the key; the resharding is recorded at `Migrating`. In progress already: nothing |
| `CommitRead(c, k)`, `CommitWrite(c, k)` | none in progress, or `k` is in progress at the stage before or at a later one | the stage moves to `ReadCommitted`, or to `WriteCommitted`; committing again changes nothing |
| `FinishResharding(c, k)` | none in progress, or `k` is in progress at `WriteCommitted`; **a scale-up's new shard has a source of truth; no transfer names a scale-down's shard** | a scale-down's shard goes, off its key's list; the record is cleared |
| `AbortResharding(c, k)` | none in progress, another one in progress (nothing to abort), or `k` in progress before `ReadCommitted`; **no transfer names a scale-up's shard** | a scale-up's new shard goes, off its key's list; a scale-down gives the other shards of the ring their replicas back (those in a resharding state become `Active`); the record is cleared |

**Decisions** (roadmap §13, R1–R4; mine, confirmed by the user 2026-11-18). R1: P2's "every shard has a source of truth"
excepts the shard a running scale-up is filling. R2: the two guards in bold are on the state after, as S1; Qdrant
checks neither. R3: what a start may name; Qdrant accepts more. R4: a collection has a sharding method, automatic
or custom (`auto`), set by `CreateCollection` and never changed; a start's key must fit it.

**P2 gains** (`safety.rs`): every shard listed under a key exists, and under one key at most (`coll_keys_ok`); the
resharding in progress names an existing shard on its key's ring and has a key exactly under custom sharding
(`coll_resharding_ok`). Proved for the twelve
operations (`p2.rs`).

**Storage actions** (`actions.rs`): `PutShard`, `Unlist`, `DropShard`, `SetResharding`, `SetStage`.

**`SetReplicaState` with a resharding in progress** (QD12-4b, the model). Setting `Dead` a replica that is in a
resharding state, while a resharding is in progress, aborts the resharding first (`abort_resharding`, the same
step as `AbortResharding`, except that the deactivated replica is not given back). If the resharding cannot be
aborted any more, the operation is rejected. If the abort drops the replica's shard (a scale-up's new shard),
nothing is left to deactivate. Otherwise the deactivation goes on from the collection the abort left. The guard
"no shard loses its source of truth" compares the collection before the operation with the one after. P2 is
proved for it (`p2.rs`, `lemma_abort_resharding`), and `plan_set_shard_replica_state` is proved to refine it
(QD12-4b). The premises: no shard loses its source of truth by the whole operation (K1, restated on
`set_outcome`), and an aborted scale-up's new shard is named by no transfer (R2).

**Resharding transfers** (QD12-5). A collection keeps its resharding transfers, the *moves*, apart from the
ordinary transfers (`moves`). A move is named by its source shard, its target shard and its two peers.

| Operation | Precondition | Effect |
|---|---|---|
| `StartMove(c, mv)` | both shards exist; a resharding is in progress; **no shard loses its source of truth** | the destination replica takes the resharding's state (`Resharding` for a scale-up, `ReshardingScaleDown` for a scale-down); the move is registered |
| `FinishMove(c, mv)` | the move is registered; **no shard loses its source of truth** | the destination replica, if it exists, takes the resharding's state, or `Dead` when no resharding is in progress any more; the source stays; the move is unregistered |
| `AbortMove(c, mv)` | the move is registered; the resharding in progress, if any, can still be aborted | the resharding in progress is aborted (below), then the move is unregistered |

The abort of a resharding (`AbortResharding`, a deactivation, `AbortMove`) also unregisters the resharding's
moves: those into a scale-up's new shard, those out of a scale-down's shard. The drop guards of R2 count moves.
P2 gains: every move names two existing shards (`coll_moves_ok`).

The two guards in bold are on the state after, as S1. Qdrant checks neither: a move may target a shard other
than the resharding's own, and a move finished after its resharding ended marks its destination `Dead`
(findings K4, K5).

**A deactivated or removed replica that takes part in a move** (QD12-5e, QD12-5f). `SetReplicaState(Dead)` and
`RemoveReplica` first abort the moves the replica is the source or the destination of, as `AbortMove` does
(`abort_touching`: the resharding in progress goes with them, once; the operation is rejected if it cannot be
aborted any more). If that drops the replica's shard, the operation ends there. The model aborts all of them in no
order (QD12-5g; one move before). Qdrant aborts every transfer and move of the replica in the order of their names;
a name that is gone by its turn is passed over by the removal and makes the deactivation fail (findings L12). The
port proves that an accepted plan is the model's step, for a replica in any number of moves, with or without an
ordinary transfer (`touch_ok`; the transfer's abort commutes with the moves', QD12-5h), and for a deactivated replica in a resharding state whose moves all belong to the resharding
in progress (`touch_related`).

**Not yet.** A deactivated replica in a resharding state that also takes part in a move of an earlier resharding; P1 for the five operations and
the moves, and for a deactivation that aborts a resharding (P1's scope for `SetShardReplicaState` is
"no resharding in progress when a replica is deactivated", `quiet_for`).

## 6. Shard keys and peers (QD19, 2026-12-15)

Four operations, approved by the user. No field was added to the state (`CState.peers`, `Coll.keys` were there).

| Operation | Accepted when | Effect |
|---|---|---|
| `CreateShardKey(c, key, shards, state)` | the collection uses custom sharding (`!auto`); the key is new; `shards` lists at least one shard; every listed shard is new, lists at least one peer and known peers only; **`state` makes a replica a source of truth** (`active` or `founding`) | each listed shard is created with a replica in `state` on each of its peers; the key lists the shards (`add_key`) |
| `DropShardKey(c, key)` | custom sharding; a resharding of the key's ring, if one is in progress, can be aborted (`key_aborted`: at any stage; a scale-up's new shard is named by no transfer); **no registered transfer or move names a shard of the key** (`key_unnamed`) | that resharding aborted; the key and the shards it lists removed (`remove_key`); an unknown key changes nothing more |
| `AddPeer(peer)` | always | `peers` gains the peer |
| `RemovePeer(peer)` | in every collection (`remove_peer_step`): the resharding the peer drives and the moves of the peer can be aborted, and **no shard loses its last source of truth** (`keeps_sources`) | per collection (`remove_peer_outcome`): the resharding the peer drives aborted at any stage; the peer's moves unregistered, the resharding in progress aborted with them; the peer's transfers aborted and its replicas removed (`without_peer`); then `peers` loses the peer |

The guards in bold are the ones Qdrant's planner does not check (`findings.md`, K6, K7, L15, L16); they are
premises of the plans' refinement, as S1 and R2 are for the earlier operations. `CreateShardKey` takes the new
shards and their state as the operation's arguments: which ids the planner picks and which default state it
takes are the code's, read by the coupling (`keys.rs`, `create_key_view`).

What changed beside the four operations:

- `actions.rs`: four storage actions, `PutShards` (several shards created and listed under a key at once, the
  reading of `CreateAndRegisterShards` with more or fewer than one shard), `RemoveKey`, `AddPeer`, `RemovePeer`.
  Qdrant has these actions; the model's action alphabet did not.
- `model.rs`: `op_coll` gives the empty name for the two peer operations (they belong to no collection); `step`
  handles them before the per-collection case. No existing operation, guard or invariant changed; `safety.rs`
  (`inv`, `p2`) is as it was, and `p2.rs` gains the cases (`lemma_create_key`, `lemma_drop_key`,
  `lemma_remove_peer` and their helpers).
