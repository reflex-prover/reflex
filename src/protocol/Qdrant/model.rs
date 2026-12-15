//! [QD1-3] The operations of the first slice and what each does to the cluster (spec.md §2). One spec step is one
//! committed operation: accepted (`step` is `Some`), or rejected, which changes nothing. The effects are the cluster
//! metadata protocol's, stated on the abstract state: an aborted transfer discards its destination's copy (`Dead`
//! for a replication, removed for a move); deactivating or removing a replica aborts the transfers it takes part in.
//!
//! **Guards.** Each operation has the preconditions its meaning needs. The operations that can take a replica away
//! (abort, deactivate, remove) also require that no shard loses its last source of truth (`keeps_sources`), the
//! rule Qdrant states in its errors ("must have at least one active replica after removing"). Qdrant checks it on
//! the state before the operation; the model states it of the state after.
use vstd::prelude::*;
use super::types::*;

verus! {

pub enum Op {
    /// [QD12] `auto`: the new collection's sharding method.
    CreateCollection { c: CId, shards: Map<ShardId, Set<PeerId>>, auto: bool },
    DeleteCollection { c: CId },
    StartTransfer { c: CId, t: Transfer },
    /// [S3] Qdrant's `Finish` carries the transfer it finishes; its `sync` decides whether the source goes.
    FinishTransfer { c: CId, t: Transfer },
    AbortTransfer { c: CId, k: TKey },
    SetReplicaState { c: CId, shard: ShardId, peer: PeerId, state: RState, from: Option<RState> },
    RemoveReplica { c: CId, shard: ShardId, peer: PeerId },
    /// [QD12] Resharding (Qdrant's `ReshardingOperation`): start, the two hash-ring commits, finish, abort.
    StartResharding { c: CId, k: RKey },
    CommitRead { c: CId, k: RKey },
    CommitWrite { c: CId, k: RKey },
    FinishResharding { c: CId, k: RKey },
    AbortResharding { c: CId, k: RKey },
    /// [QD12-5] Resharding transfers: start, finish, abort.
    StartMove { c: CId, mv: Move },
    FinishMove { c: CId, mv: Move },
    AbortMove { c: CId, mv: Move },
    /// [QD19] A shard key created with its shards (Qdrant's `CreateShardKey`): each shard of `shards` with a replica,
    /// in `state`, on each of its peers.
    CreateShardKey { c: CId, key: SKey, shards: Map<ShardId, Set<PeerId>>, state: RState },
    /// [QD19] A shard key dropped with its shards.
    DropShardKey { c: CId, key: SKey },
    /// [QD19] The cluster's peers: one joins; one leaves, and with it its replicas, its transfers and the
    /// resharding it drives, in every collection.
    AddPeer { peer: PeerId },
    RemovePeer { peer: PeerId },
}

// ---------------------------------------------------------------------------------------------
// Pieces of the effects
// ---------------------------------------------------------------------------------------------

/// `coll` with replica `peer` of `shard` set to `st` (the shard exists).
pub open spec fn set_replica(coll: Coll, shard: ShardId, peer: PeerId, st: RState) -> Coll {
    Coll { shards: coll.shards.insert(shard, coll.shards[shard].insert(peer, st)), ..coll }
}

/// `coll` without replica `peer` of `shard` (the shard exists).
pub open spec fn drop_replica(coll: Coll, shard: ShardId, peer: PeerId) -> Coll {
    Coll { shards: coll.shards.insert(shard, coll.shards[shard].remove(peer)), ..coll }
}

/// The registered transfer named `k` (one per name, `safety.rs`'s `transfers_ok`).
pub open spec fn transfer_of(coll: Coll, k: TKey) -> Transfer {
    choose|t: Transfer| #![trigger coll.transfers.contains(t)] coll.transfers.contains(t) && t.key() == k
}

/// The destination's copy of `t` discarded: `Dead` for a replication, removed for a move. A replica `skip` (the
/// one the caller removes anyway) is left alone, as is a destination without a replica.
pub open spec fn discard_dest(coll: Coll, t: Transfer, skip: Option<(ShardId, PeerId)>) -> Coll {
    if coll.shards.contains_key(t.shard) && coll.shards[t.shard].contains_key(t.to) && skip != Some((t.shard, t.to)) {
        if t.sync { set_replica(coll, t.shard, t.to, RState::Dead) } else { drop_replica(coll, t.shard, t.to) }
    } else {
        coll
    }
}

/// The transfer named `k` aborted: its destination's copy discarded, its record removed.
pub open spec fn abort(coll: Coll, k: TKey, skip: Option<(ShardId, PeerId)>) -> Coll {
    let c1 = discard_dest(coll, transfer_of(coll, k), skip);
    Coll { transfers: c1.transfers.filter(|x: Transfer| x.key() != k), ..c1 }
}

/// Some registered transfer takes `(shard, peer)` part (as source or destination).
pub open spec fn involved(coll: Coll, shard: ShardId, peer: PeerId) -> bool {
    exists|t: Transfer| #![trigger coll.transfers.contains(t)] coll.transfers.contains(t) && t.involves(shard, peer)
}

/// The transfer that `(shard, peer)` takes part in: there is at most one (`safety.rs`'s `transfers_ok`: the
/// transfers of a shard have pairwise disjoint peers, as Qdrant's start check enforces).
pub open spec fn involving(coll: Coll, shard: ShardId, peer: PeerId) -> Transfer {
    choose|t: Transfer| #![trigger coll.transfers.contains(t)] coll.transfers.contains(t) && t.involves(shard, peer)
}

/// Every transfer `(shard, peer)` takes part in, aborted.
pub open spec fn abort_involving(coll: Coll, shard: ShardId, peer: PeerId, skip: Option<(ShardId, PeerId)>) -> Coll {
    if involved(coll, shard, peer) { abort(coll, involving(coll, shard, peer).key(), skip) } else { coll }
}

/// No shard present before and after loses its last source of truth.
pub open spec fn keeps_sources(before: Coll, after: Coll) -> bool {
    forall|sh: ShardId| #![trigger after.shards.contains_key(sh)]
        before.shards.contains_key(sh) && after.shards.contains_key(sh) && has_source(before.shards[sh])
            ==> has_source(after.shards[sh])
}

/// What aborting the transfer named `k` leaves (before the guard).
pub open spec fn abort_after(coll: Coll, k: TKey) -> Coll {
    abort(coll, k, None)
}

/// What setting replica `peer` of `shard` to `state` leaves (before the guard): deactivating a replica first aborts
/// the transfers it takes part in.
pub open spec fn set_after(coll: Coll, shard: ShardId, peer: PeerId, state: RState) -> Coll {
    let c1 = if state is Dead { abort_involving(coll, shard, peer, None) } else { coll };
    set_replica(c1, shard, peer, state)
}

/// [QD12-4b] What setting replica `peer` of `shard` to `state` leaves (before the guard), with a resharding in
/// progress taken into account: deactivating a replica in a resharding state aborts the resharding first (the
/// deactivated replica is not given back); `None` if it cannot be aborted any more. If the abort drops the
/// replica's shard, there is nothing left to deactivate.
/// [QD12-5e] Then, for a deactivation, the move the replica takes part in is aborted (`abort_touching`), which
/// again may drop the replica's shard.
pub open spec fn set_outcome(coll: Coll, shard: ShardId, peer: PeerId, state: RState) -> Option<Coll> {
    let s1 = if deactivates_resharding(coll, shard, peer, state) { abort_resharding(coll, Some((shard, peer))) } else { Some(coll) };
    match s1 {
        None => None,
        Some(c1) => {
            let s2 = if state is Dead { abort_touching(c1, shard, peer) } else { Some(c1) };
            match s2 {
                None => None,
                Some(c2) => Some(if c2.shards.contains_key(shard) { set_after(c2, shard, peer, state) } else { c2 }),
            }
        },
    }
}

/// [QD12-5e] What removing replica `peer` of `shard` leaves (before the guard): the move it takes part in is aborted
/// first; `None` if the resharding in progress cannot be aborted any more.
pub open spec fn remove_outcome(coll: Coll, shard: ShardId, peer: PeerId) -> Option<Coll> {
    match abort_touching(coll, shard, peer) {
        None => None,
        Some(c1) => Some(if c1.shards.contains_key(shard) { remove_after(c1, shard, peer) } else { c1 }),
    }
}

/// What removing replica `peer` of `shard` leaves (before the guard): the transfers it takes part in are aborted,
/// its own copy left to the removal.
pub open spec fn remove_after(coll: Coll, shard: ShardId, peer: PeerId) -> Coll {
    let c1 = abort_involving(coll, shard, peer, Some((shard, peer)));
    drop_replica(c1, shard, peer)
}

// ---------------------------------------------------------------------------------------------
// [QD12] Pieces of resharding
// ---------------------------------------------------------------------------------------------

/// Shard `sh` put into the collection with replicas `r`, and listed under `key` if there is one.
pub open spec fn put_shard(coll: Coll, sh: ShardId, r: Replicas, key: Option<SKey>) -> Coll {
    let keys = match key {
        Some(k) => {
            let listed = if coll.keys.contains_key(k) { coll.keys[k] } else { Set::<ShardId>::empty() };
            coll.keys.insert(k, listed.insert(sh))
        },
        None => coll.keys,
    };
    Coll { shards: coll.shards.insert(sh, r), keys, ..coll }
}

/// A new shard with one replica on `peer`, `Resharding`, listed under `key` if there is one.
pub open spec fn add_shard(coll: Coll, sh: ShardId, peer: PeerId, key: Option<SKey>) -> Coll {
    put_shard(coll, sh, Map::<PeerId, RState>::empty().insert(peer, RState::Resharding), key)
}

/// Shard `sh` taken off `k`'s list (nothing to do when the key is unknown).
pub open spec fn unlist(coll: Coll, sh: ShardId, k: SKey) -> Coll {
    if coll.keys.contains_key(k) { Coll { keys: coll.keys.insert(k, coll.keys[k].remove(sh)), ..coll } } else { coll }
}

/// Shard `sh` taken off `key`'s list and dropped.
pub open spec fn drop_shard(coll: Coll, sh: ShardId, key: Option<SKey>) -> Coll {
    let c1 = match key {
        Some(k) => unlist(coll, sh, k),
        None => coll,
    };
    Coll { shards: c1.shards.remove(sh), ..c1 }
}

/// Some registered transfer names shard `sh`.
pub open spec fn names_shard(coll: Coll, sh: ShardId) -> bool {
    ||| exists|t: Transfer| #![trigger coll.transfers.contains(t)] coll.transfers.contains(t) && t.shard == sh
    ||| exists|mv: Move| #![trigger coll.moves.contains(mv)] coll.moves.contains(mv) && (mv.shard == sh || mv.to_shard == sh)
}

/// [QD12-5] The moves of resharding `k` unregistered, but `keep` (a move the caller unregisters itself).
pub open spec fn unrelated(coll: Coll, k: RKey, keep: Option<Move>) -> Coll {
    Coll { moves: coll.moves.filter(|mv: Move| !related(mv, k) || Some(mv) == keep), ..coll }
}

/// [QD12-5] The state a move gives its destination replica: the resharding's own state, or `Dead` when no resharding
/// is in progress any more (a finish).
pub open spec fn move_state(coll: Coll) -> RState {
    match coll.resharding {
        Some(r) => match r.k.dir {
            Dir::Up => RState::Resharding,
            Dir::Down => RState::ReshardingScaleDown,
        },
        None => RState::Dead,
    }
}

/// [QD12-5] What starting move `mv` leaves (before the guard): the destination replica in the resharding's state,
/// the move registered.
pub open spec fn start_move_after(coll: Coll, mv: Move) -> Coll {
    let c1 = set_replica(coll, mv.to_shard, mv.to, move_state(coll));
    Coll { moves: c1.moves.insert(mv), ..c1 }
}

/// [QD12-5] What finishing move `mv` leaves (before the guard): the destination replica, if it exists, in the
/// resharding's state (`Dead` when no resharding is in progress any more); the move unregistered.
pub open spec fn finish_move_after(coll: Coll, mv: Move) -> Coll {
    let dest = coll.shards.contains_key(mv.to_shard) && coll.shards[mv.to_shard].contains_key(mv.to);
    let c1 = if dest { set_replica(coll, mv.to_shard, mv.to, move_state(coll)) } else { coll };
    Coll { moves: c1.moves.remove(mv), ..c1 }
}

/// [QD12-5] The collection after an accepted operation on a move (`None`: rejected).
pub open spec fn move_step(coll: Coll, op: Op) -> Option<Coll> {
    match op {
        // both shards exist and a resharding is in progress: the destination replica takes the resharding's state
        Op::StartMove { c: _, mv } => {
            let ok = coll.shards.contains_key(mv.shard) && coll.shards.contains_key(mv.to_shard) && coll.resharding is Some;
            let after = start_move_after(coll, mv);
            if ok && keeps_sources(coll, after) { Some(after) } else { None }
        },
        // the destination replica, if it exists, takes the resharding's state; the source stays
        Op::FinishMove { c: _, mv } => {
            let after = finish_move_after(coll, mv);
            if coll.moves.contains(mv) && keeps_sources(coll, after) { Some(after) } else { None }
        },
        // the resharding in progress, if any, is aborted with it
        Op::AbortMove { c: _, mv } => {
            if !coll.moves.contains(mv) {
                None
            } else if coll.resharding is Some {
                match abort_resharding(coll, None) {
                    Some(c1) => Some(Coll { moves: c1.moves.remove(mv), ..c1 }),
                    None => None,
                }
            } else {
                Some(Coll { moves: coll.moves.remove(mv), ..coll })
            }
        },
        _ => None,
    }
}

/// The replicas of shard `sh` a resharding was filling or draining, active again; replica `skip` (the one the
/// caller deactivates anyway) is left alone.
pub open spec fn restored(r: Replicas, sh: ShardId, skip: Option<(ShardId, PeerId)>) -> Replicas {
    Map::new(r.dom(), |p: PeerId| if r[p].resharding() && skip != Some((sh, p)) { RState::Active } else { r[p] })
}

/// An aborted scale-down gives the other shards of the ring their replicas back.
pub open spec fn restore(coll: Coll, k: RKey, skip: Option<(ShardId, PeerId)>) -> Coll {
    Coll {
        shards: Map::new(
            coll.shards.dom(),
            |sh: ShardId| if sh != k.shard && belongs(coll, sh, k.key) { restored(coll.shards[sh], sh, skip) } else { coll.shards[sh] },
        ),
        ..coll
    }
}

/// The resharding in progress aborted (`None`: it cannot be aborted). Its moves are unregistered. A scale-up's new
/// shard goes, off its key's list; a scale-down gives the other shards of the ring their replicas back.
pub open spec fn abort_resharding(coll: Coll, skip: Option<(ShardId, PeerId)>) -> Option<Coll> {
    abort_resharding_keep(coll, skip, None)
}

/// The same, with one of the resharding's moves left registered for the caller to unregister (the abort of that
/// move). The guard does not count it.
pub open spec fn abort_resharding_keep(coll: Coll, skip: Option<(ShardId, PeerId)>, keep: Option<Move>) -> Option<Coll> {
    let r = coll.resharding.unwrap();
    let c0 = unrelated(coll, r.k, keep);
    if r.stage.rank() >= Stage::ReadCommitted.rank() {
        // readers use the new ring already: the resharding must be completed
        None
    } else {
        match r.k.dir {
            Dir::Up => {
                if !names_shard(unrelated(coll, r.k, None), r.k.shard) {
                    Some(Coll { resharding: None, ..drop_shard(c0, r.k.shard, r.k.key) })
                } else {
                    None
                }
            },
            Dir::Down => Some(Coll { resharding: None, ..restore(c0, r.k, skip) }),
        }
    }
}

/// [QD12-5e] Move `mv` has replica `(shard, peer)` as its source or its destination (Qdrant's
/// `is_source_or_target` on a resharding transfer).
pub open spec fn touches(mv: Move, shard: ShardId, peer: PeerId) -> bool {
    (mv.from == peer && mv.shard == shard) || (mv.to == peer && mv.to_shard == shard)
}

pub open spec fn touched(coll: Coll, shard: ShardId, peer: PeerId) -> bool {
    exists|mv: Move| #![trigger coll.moves.contains(mv)] coll.moves.contains(mv) && touches(mv, shard, peer)
}

/// A move the replica takes part in (the one, where there is one only).
pub open spec fn touching(coll: Coll, shard: ShardId, peer: PeerId) -> Move {
    choose|mv: Move| #![trigger coll.moves.contains(mv)] coll.moves.contains(mv) && touches(mv, shard, peer)
}

/// [QD12-5g] The moves the replica takes part in unregistered.
pub open spec fn untouched(coll: Coll, shard: ShardId, peer: PeerId) -> Coll {
    Coll { moves: coll.moves.filter(|mv: Move| !touches(mv, shard, peer)), ..coll }
}

/// [QD12-5e] The moves the replica takes part in aborted, as `AbortMove` does it: the resharding in progress, if
/// any, is aborted with them (`None`: it cannot be aborted any more). Nothing to do when the replica is in no move.
/// [QD12-5g] All of them, in no order: the abort of a resharding happens once, and unregistering commutes.
pub open spec fn abort_touching(coll: Coll, shard: ShardId, peer: PeerId) -> Option<Coll> {
    if touched(coll, shard, peer) {
        if coll.resharding is Some {
            match abort_resharding(coll, None) {
                Some(c1) => Some(untouched(c1, shard, peer)),
                None => None,
            }
        } else {
            Some(untouched(coll, shard, peer))
        }
    } else {
        Some(coll)
    }
}

/// [QD12-4b] Deactivating a replica that a resharding is filling or draining aborts the resharding first.
pub open spec fn deactivates_resharding(coll: Coll, shard: ShardId, peer: PeerId, state: RState) -> bool {
    state is Dead && coll.resharding is Some && coll.shards.contains_key(shard) && coll.shards[shard].contains_key(peer)
        && coll.shards[shard][peer].resharding()
}

// ---------------------------------------------------------------------------------------------
// [QD19] Pieces of the shard-key and peer operations
// ---------------------------------------------------------------------------------------------

/// [QD19] The shards a new shard key brings: a replica in `state` on every listed peer.
pub open spec fn key_shards(shards: Map<ShardId, Set<PeerId>>, state: RState) -> Map<ShardId, Replicas> {
    Map::new(shards.dom(), |sh: ShardId| Map::new(shards[sh], |p: PeerId| state))
}

/// [QD19] The collection with a new shard key and its shards.
pub open spec fn add_key(coll: Coll, key: SKey, shards: Map<ShardId, Set<PeerId>>, state: RState) -> Coll {
    Coll { shards: coll.shards.union_prefer_right(key_shards(shards, state)), keys: coll.keys.insert(key, shards.dom()), ..coll }
}

/// [QD19] Shard key `key` and the shards listed under it removed (nothing to do when the key is unknown).
pub open spec fn remove_key(coll: Coll, key: SKey) -> Coll {
    if coll.keys.contains_key(key) {
        Coll { shards: coll.shards.remove_keys(coll.keys[key]), keys: coll.keys.remove(key), ..coll }
    } else {
        coll
    }
}

/// [QD19] The resharding in progress aborted at any stage (dropping the key it works on, or removing the peer that
/// drives it, leaves nothing to complete it with). As `abort_resharding` otherwise: its moves unregistered; a
/// scale-up's new shard gone, if no transfer names it (`None` otherwise); a scale-down's replicas given back.
pub open spec fn abort_resharding_forced(coll: Coll) -> Option<Coll> {
    let r = coll.resharding.unwrap();
    let c0 = unrelated(coll, r.k, None);
    match r.k.dir {
        Dir::Up => {
            if !names_shard(c0, r.k.shard) {
                Some(Coll { resharding: None, ..drop_shard(c0, r.k.shard, r.k.key) })
            } else {
                None
            }
        },
        Dir::Down => Some(Coll { resharding: None, ..restore(c0, r.k, None) }),
    }
}

/// [QD19] Before shard key `key` is dropped, a resharding of that key's ring is aborted, at any stage (`None`: a
/// transfer names the shard the abort would drop).
pub open spec fn key_aborted(coll: Coll, key: SKey) -> Option<Coll> {
    if coll.resharding is Some && coll.resharding.unwrap().k.key == Some(key) {
        abort_resharding_forced(coll)
    } else {
        Some(coll)
    }
}

/// [QD19] No registered transfer or move names a shard listed under `key`.
pub open spec fn key_unnamed(coll: Coll, key: SKey) -> bool {
    coll.keys.contains_key(key) ==> forall|sh: ShardId| #![trigger coll.keys[key].contains(sh)]
        coll.keys[key].contains(sh) ==> !names_shard(coll, sh)
}

/// [QD19] Some registered move has `peer` as its source or its destination peer.
pub open spec fn peer_moves(coll: Coll, peer: PeerId) -> bool {
    exists|mv: Move| #![trigger coll.moves.contains(mv)] coll.moves.contains(mv) && (mv.from == peer || mv.to == peer)
}

/// [QD19] The moves of `peer` unregistered.
pub open spec fn without_moves(coll: Coll, peer: PeerId) -> Coll {
    Coll { moves: coll.moves.filter(|mv: Move| mv.from != peer && mv.to != peer), ..coll }
}

/// [QD19] The collection without `peer`: in every shard, the transfer the peer's replica takes part in aborted and
/// the replica removed, as `RemoveReplica` leaves that shard (`remove_after`); the peer's transfers unregistered.
pub open spec fn without_peer(coll: Coll, peer: PeerId) -> Coll {
    Coll {
        shards: Map::new(coll.shards.dom(), |sh: ShardId| remove_after(coll, sh, peer).shards[sh]),
        transfers: coll.transfers.filter(|t: Transfer| t.from != peer && t.to != peer),
        ..coll
    }
}

/// [QD19] What removing `peer` leaves of one collection (before the guard). The resharding the peer drives is
/// aborted, at any stage. The moves of the peer are aborted as `AbortMove` does it: the resharding in progress, if
/// any, with them (`None`: it cannot be aborted any more). Then the peer's transfers are aborted and its replicas
/// removed.
pub open spec fn remove_peer_outcome(coll: Coll, peer: PeerId) -> Option<Coll> {
    let s1 = if coll.resharding is Some && coll.resharding.unwrap().k.peer == peer {
        abort_resharding_forced(coll)
    } else {
        Some(coll)
    };
    match s1 {
        None => None,
        Some(c1) => {
            let s2 = if peer_moves(c1, peer) {
                if c1.resharding is Some {
                    match abort_resharding(c1, None) {
                        Some(x) => Some(without_moves(x, peer)),
                        None => None,
                    }
                } else {
                    Some(without_moves(c1, peer))
                }
            } else {
                Some(c1)
            };
            match s2 {
                Some(c2) => Some(without_peer(c2, peer)),
                None => None,
            }
        },
    }
}

/// [QD19] One collection after the removal of `peer` (`None`: rejected): no shard loses its source of truth.
pub open spec fn remove_peer_step(coll: Coll, peer: PeerId) -> Option<Coll> {
    match remove_peer_outcome(coll, peer) {
        Some(after) => if keeps_sources(coll, after) { Some(after) } else { None },
        None => None,
    }
}

/// A hash-ring commit: the resharding named `k` moves from the stage before `to` to `to`; committing again changes
/// nothing; with no resharding in progress there is nothing to commit.
pub open spec fn commit(coll: Coll, k: RKey, to: Stage) -> Option<Coll> {
    match coll.resharding {
        None => Some(coll),
        Some(r) => {
            if r.k == k && r.stage.rank() >= to.rank() {
                Some(coll)
            } else if r.k == k && r.stage.rank() + 1 == to.rank() {
                Some(Coll { resharding: Some(Reshard { stage: to, ..r }), ..coll })
            } else {
                None
            }
        },
    }
}

/// [QD12] The collection after an accepted resharding operation (`None`: rejected).
pub open spec fn resharding_step(coll: Coll, op: Op) -> Option<Coll> {
    match op {
        Op::StartResharding { c: _, k } => {
            // the key fits the sharding method (a key exactly under custom sharding), and is known
            let key_ok = coll.auto == (k.key is None) && (k.key is Some ==> coll.keys.contains_key(k.key.unwrap()));
            match coll.resharding {
                // started already: nothing to do; another one in progress: rejected
                Some(r) => if key_ok && r.k == k { Some(coll) } else { None },
                None => {
                    // a scale-up names a new shard; a scale-down names a shard of the ring it shrinks
                    let ok = key_ok && match k.dir {
                        Dir::Up => !coll.shards.contains_key(k.shard),
                        Dir::Down => coll.shards.contains_key(k.shard) && belongs(coll, k.shard, k.key),
                    };
                    if ok {
                        let c1 = if k.dir is Up { add_shard(coll, k.shard, k.peer, k.key) } else { coll };
                        Some(Coll { resharding: Some(Reshard { k, stage: Stage::Migrating }), ..c1 })
                    } else {
                        None
                    }
                },
            }
        },
        Op::CommitRead { c: _, k } => commit(coll, k, Stage::ReadCommitted),
        Op::CommitWrite { c: _, k } => commit(coll, k, Stage::WriteCommitted),
        Op::FinishResharding { c: _, k } => {
            match coll.resharding {
                None => Some(coll),
                Some(r) => {
                    if r.k == k && r.stage is WriteCommitted {
                        match k.dir {
                            // the new shard serves from now on: it has a source of truth
                            Dir::Up => {
                                if coll.shards.contains_key(k.shard) ==> has_source(coll.shards[k.shard]) {
                                    Some(Coll { resharding: None, ..coll })
                                } else {
                                    None
                                }
                            },
                            // the drained shard goes: no transfer names it any more
                            Dir::Down => {
                                if !names_shard(coll, k.shard) {
                                    Some(Coll { resharding: None, ..drop_shard(coll, k.shard, k.key) })
                                } else {
                                    None
                                }
                            },
                        }
                    } else {
                        None
                    }
                },
            }
        },
        Op::AbortResharding { c: _, k } => {
            match coll.resharding {
                None => Some(coll),
                Some(r) => {
                    if r.k != k {
                        // not the resharding in progress: nothing to abort
                        Some(coll)
                    } else {
                        abort_resharding(coll, None)
                    }
                },
            }
        },
        _ => None,
    }
}

// ---------------------------------------------------------------------------------------------
// The operations
// ---------------------------------------------------------------------------------------------

/// A new collection: every listed replica `Initializing` (its peer activates it once the shard is built).
pub open spec fn new_coll(shards: Map<ShardId, Set<PeerId>>, auto: bool) -> Coll {
    Coll {
        shards: Map::new(shards.dom(), |sh: ShardId| Map::new(shards[sh], |p: PeerId| RState::Initializing)),
        transfers: Set::empty(),
        keys: Map::empty(),
        resharding: None,
        auto,
        moves: Set::empty(),
    }
}

/// The collection after an accepted operation on it (`None`: rejected). `s` is the cluster before.
pub open spec fn coll_step(s: CState, coll: Coll, op: Op) -> Option<Coll> {
    match op {
        Op::StartTransfer { c: _, t } => {
            let ok = coll.shards.contains_key(t.shard) && s.peers.contains(t.from) && s.peers.contains(t.to)
                && t.from != t.to
                && coll.shards[t.shard].contains_key(t.from) && coll.shards[t.shard][t.from].active()
                && !has_key(coll, t.key())
                // no other transfer of the shard shares a peer with this one
                && !involved(coll, t.shard, t.from) && !involved(coll, t.shard, t.to);
            if ok {
                let c1 = set_replica(coll, t.shard, t.to, t.running_state());
                Some(Coll { transfers: c1.transfers.insert(t), ..c1 })
            } else {
                None
            }
        },
        Op::FinishTransfer { c: _, t } => {
            if has_key(coll, t.key()) {
                let dest = coll.shards.contains_key(t.shard) && coll.shards[t.shard].contains_key(t.to);
                let c1 = if dest { set_replica(coll, t.shard, t.to, RState::Active) } else { coll };
                // a move hands the shard over: the source replica goes once the destination is active
                let c2 = if !t.sync && dest { drop_replica(c1, t.shard, t.from) } else { c1 };
                Some(Coll { transfers: c2.transfers.filter(|x: Transfer| x.key() != t.key()), ..c2 })
            } else {
                None
            }
        },
        Op::AbortTransfer { c: _, k } => {
            let after = abort_after(coll, k);
            if has_key(coll, k) && keeps_sources(coll, after) { Some(after) } else { None }
        },
        Op::SetReplicaState { c: _, shard, peer, state, from } => {
            let ok = coll.shards.contains_key(shard)
                && (s.peers.contains(peer) || coll.shards[shard].contains_key(peer))
                && (from is Some ==> coll.shards[shard].contains_key(peer) && coll.shards[shard][peer] == from.unwrap());
            match set_outcome(coll, shard, peer, state) {
                Some(after) => if ok && keeps_sources(coll, after) { Some(after) } else { None },
                None => None,
            }
        },
        Op::RemoveReplica { c: _, shard, peer } => {
            let ok = coll.shards.contains_key(shard) && coll.shards[shard].contains_key(peer);
            match remove_outcome(coll, shard, peer) {
                Some(after) => if ok && keeps_sources(coll, after) { Some(after) } else { None },
                None => None,
            }
        },
        Op::StartResharding { .. } | Op::CommitRead { .. } | Op::CommitWrite { .. } | Op::FinishResharding { .. }
        | Op::AbortResharding { .. } => resharding_step(coll, op),
        Op::StartMove { .. } | Op::FinishMove { .. } | Op::AbortMove { .. } => move_step(coll, op),
        // [QD19] custom sharding; the key is new; it brings at least one shard; every shard is new, lists at least
        // one peer and known peers only; the replicas' state makes each a source of truth
        Op::CreateShardKey { c: _, key, shards, state } => {
            let ok = !coll.auto && !coll.keys.contains_key(key)
                && (exists|sh: ShardId| shards.contains_key(sh))
                && (forall|sh: ShardId| #![trigger shards.contains_key(sh)] shards.contains_key(sh) ==>
                        !coll.shards.contains_key(sh) && shards[sh] != Set::<PeerId>::empty()
                        && shards[sh].subset_of(s.peers))
                && (state.active() || state.founding());
            if ok { Some(add_key(coll, key, shards, state)) } else { None }
        },
        // [QD19] custom sharding; a resharding of the key's ring is aborted first; no transfer names a dropped
        // shard. Dropping an unknown key changes nothing more
        Op::DropShardKey { c: _, key } => {
            if coll.auto {
                None
            } else {
                match key_aborted(coll, key) {
                    Some(c1) => if key_unnamed(c1, key) { Some(remove_key(c1, key)) } else { None },
                    None => None,
                }
            }
        },
        _ => None,
    }
}

/// The collection an operation names ([QD19] none for the operations on the peers).
pub open spec fn op_coll(op: Op) -> CId {
    match op {
        Op::CreateCollection { c, .. } | Op::DeleteCollection { c } | Op::StartTransfer { c, .. }
        | Op::FinishTransfer { c, .. } | Op::AbortTransfer { c, .. } | Op::SetReplicaState { c, .. }
        | Op::RemoveReplica { c, .. } | Op::StartResharding { c, .. } | Op::CommitRead { c, .. }
        | Op::CommitWrite { c, .. } | Op::FinishResharding { c, .. } | Op::AbortResharding { c, .. }
        | Op::StartMove { c, .. } | Op::FinishMove { c, .. } | Op::AbortMove { c, .. }
        | Op::CreateShardKey { c, .. } | Op::DropShardKey { c, .. } => c,
        Op::AddPeer { .. } | Op::RemovePeer { .. } => Seq::empty(),
    }
}

/// One committed operation. `None`: rejected (the state does not change).
pub open spec fn step(s: CState, op: Op) -> Option<CState> {
    match op {
        Op::CreateCollection { c, shards, auto } => {
            let ok = !s.collections.contains_key(c)
                && (forall|sh: ShardId| #![trigger shards.contains_key(sh)] shards.contains_key(sh) ==>
                        shards[sh] != Set::<PeerId>::empty());
            if ok { Some(CState { collections: s.collections.insert(c, new_coll(shards, auto)), ..s }) } else { None }
        },
        // deleting an absent collection is accepted and changes nothing (Qdrant answers `false`)
        Op::DeleteCollection { c } => Some(CState { collections: s.collections.remove(c), ..s }),
        // [QD19] a peer joins (joining again changes nothing)
        Op::AddPeer { peer } => Some(CState { peers: s.peers.insert(peer), ..s }),
        // [QD19] a peer leaves every collection, then the cluster; rejected if a collection rejects it
        Op::RemovePeer { peer } => {
            let ok = forall|c: CId| #![trigger s.collections[c]] s.collections.contains_key(c)
                ==> remove_peer_step(s.collections[c], peer) is Some;
            if ok {
                Some(CState {
                    collections: Map::new(s.collections.dom(), |c: CId| remove_peer_step(s.collections[c], peer).unwrap()),
                    peers: s.peers.remove(peer),
                })
            } else {
                None
            }
        },
        _ => {
            let c = op_coll(op);
            if s.collections.contains_key(c) {
                match coll_step(s, s.collections[c], op) {
                    Some(coll) => Some(CState { collections: s.collections.insert(c, coll), ..s }),
                    None => None,
                }
            } else {
                None
            }
        },
    }
}

/// The state after an operation, accepted or rejected.
pub open spec fn after(s: CState, op: Op) -> CState {
    match step(s, op) { Some(s2) => s2, None => s }
}

/// The initial cluster: a set of peers, no collections.
pub open spec fn init(s: CState) -> bool {
    s.collections == Map::<CId, Coll>::empty()
}

/// Every peer applies the same sequence of committed operations: a behaviour of the model is that sequence's
/// states.
pub open spec fn run(s0: CState, ops: Seq<Op>) -> CState
    decreases ops.len(),
{
    if ops.len() == 0 { s0 } else { after(run(s0, ops.drop_last()), ops.last()) }
}

} // verus!
