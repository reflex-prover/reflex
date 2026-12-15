//! [QD1-3] Storage actions, the crash granularity (roadmap.md §3, P1). Qdrant plans an operation as a sequence of
//! actions; storage executes them in order, and a crash can stop it after any of them. `apply` is what one action
//! does to the cluster state (Qdrant's `ClusterState::apply_action`, which cannot fail: a missing collection or shard
//! makes it a no-op). P1 and the plan's refinement of the model are stated over a planner, any function from a
//! state and an operation to a plan; the port proves them of Qdrant's `plan` (QD3, QD4).
use vstd::prelude::*;
use super::types::*;
use super::model::*;
use super::safety::*;

verus! {

pub enum Act {
    CreateCollection { c: CId, coll: Coll },
    DropCollection { c: CId },
    SetReplicaState { c: CId, shard: ShardId, peer: PeerId, st: RState },
    RemoveReplica { c: CId, shard: ShardId, peer: PeerId },
    RegisterTransfer { c: CId, t: Transfer },
    UnregisterTransfer { c: CId, k: TKey },
    /// [QD12] One shard created with its replicas and listed under its shard key (`CreateAndRegisterShards`).
    PutShard { c: CId, shard: ShardId, r: Replicas, key: Option<SKey> },
    /// [QD12] `RemoveShardFromKeyMapping`.
    Unlist { c: CId, shard: ShardId, key: SKey },
    /// [QD12] `DropShard`.
    DropShard { c: CId, shard: ShardId },
    /// [QD12] `SetReshardingState`.
    SetResharding { c: CId, r: Option<Reshard> },
    /// [QD12] `SetReshardingStage` (nothing to do with no resharding in progress).
    SetStage { c: CId, stage: Stage },
    /// [QD12-5] A resharding transfer registered, unregistered.
    RegisterMove { c: CId, mv: Move },
    UnregisterMove { c: CId, mv: Move },
    /// [QD19] Several shards created with their replicas and listed under their shard key, in order
    /// (`CreateAndRegisterShards` with any number of shards; the key is known afterwards even with none).
    PutShards { c: CId, shards: Seq<(ShardId, Replicas)>, key: Option<SKey> },
    /// [QD19] `RemoveShardKey`: the key and the shards listed under it.
    RemoveKey { c: CId, key: SKey },
    /// [QD19] `AddPeer`, `RemovePeer`.
    AddPeer { peer: PeerId },
    RemovePeer { peer: PeerId },
    /// Changes no cluster state: transfer drivers, proxies, local shards (`state/apply.rs:128, 225, 270-275`).
    Local,
}

/// `s` with collection `c`'s state changed by `f`, if `c` exists.
pub open spec fn on_coll(s: CState, c: CId, coll: Coll) -> CState {
    CState { collections: s.collections.insert(c, coll), ..s }
}

/// [QD19] Shards put one after the other, listed under `key`; the key is known afterwards.
pub open spec fn put_shards(coll: Coll, shards: Seq<(ShardId, Replicas)>, key: Option<SKey>) -> Coll
    decreases shards.len(),
{
    if shards.len() == 0 {
        match key {
            Some(k) => if coll.keys.contains_key(k) { coll } else { Coll { keys: coll.keys.insert(k, Set::empty()), ..coll } },
            None => coll,
        }
    } else {
        put_shard(put_shards(coll, shards.drop_last(), key), shards.last().0, shards.last().1, key)
    }
}

pub open spec fn apply(s: CState, a: Act) -> CState {
    match a {
        Act::CreateCollection { c, coll } => on_coll(s, c, coll),
        Act::DropCollection { c } => CState { collections: s.collections.remove(c), ..s },
        Act::SetReplicaState { c, shard, peer, st } => {
            if s.collections.contains_key(c) && s.collections[c].shards.contains_key(shard) {
                on_coll(s, c, set_replica(s.collections[c], shard, peer, st))
            } else { s }
        },
        Act::RemoveReplica { c, shard, peer } => {
            if s.collections.contains_key(c) && s.collections[c].shards.contains_key(shard) {
                on_coll(s, c, drop_replica(s.collections[c], shard, peer))
            } else { s }
        },
        Act::RegisterTransfer { c, t } => {
            if s.collections.contains_key(c) {
                let coll = s.collections[c];
                on_coll(s, c, Coll { transfers: coll.transfers.insert(t), ..coll })
            } else { s }
        },
        Act::UnregisterTransfer { c, k } => {
            if s.collections.contains_key(c) {
                let coll = s.collections[c];
                on_coll(s, c, Coll { transfers: coll.transfers.filter(|x: Transfer| x.key() != k), ..coll })
            } else { s }
        },
        Act::PutShard { c, shard, r, key } => {
            if s.collections.contains_key(c) { on_coll(s, c, put_shard(s.collections[c], shard, r, key)) } else { s }
        },
        Act::Unlist { c, shard, key } => {
            if s.collections.contains_key(c) { on_coll(s, c, unlist(s.collections[c], shard, key)) } else { s }
        },
        Act::DropShard { c, shard } => {
            if s.collections.contains_key(c) {
                let coll = s.collections[c];
                on_coll(s, c, Coll { shards: coll.shards.remove(shard), ..coll })
            } else { s }
        },
        Act::SetResharding { c, r } => {
            if s.collections.contains_key(c) {
                on_coll(s, c, Coll { resharding: r, ..s.collections[c] })
            } else { s }
        },
        Act::SetStage { c, stage } => {
            if s.collections.contains_key(c) && s.collections[c].resharding is Some {
                let coll = s.collections[c];
                on_coll(s, c, Coll { resharding: Some(Reshard { stage, ..coll.resharding.unwrap() }), ..coll })
            } else { s }
        },
        Act::RegisterMove { c, mv } => {
            if s.collections.contains_key(c) {
                let coll = s.collections[c];
                on_coll(s, c, Coll { moves: coll.moves.insert(mv), ..coll })
            } else { s }
        },
        Act::UnregisterMove { c, mv } => {
            if s.collections.contains_key(c) {
                let coll = s.collections[c];
                on_coll(s, c, Coll { moves: coll.moves.remove(mv), ..coll })
            } else { s }
        },
        Act::PutShards { c, shards, key } => {
            if s.collections.contains_key(c) { on_coll(s, c, put_shards(s.collections[c], shards, key)) } else { s }
        },
        Act::RemoveKey { c, key } => {
            if s.collections.contains_key(c) { on_coll(s, c, remove_key(s.collections[c], key)) } else { s }
        },
        Act::AddPeer { peer } => CState { peers: s.peers.insert(peer), ..s },
        Act::RemovePeer { peer } => CState { peers: s.peers.remove(peer), ..s },
        Act::Local => s,
    }
}

pub open spec fn apply_all(s: CState, acts: Seq<Act>) -> CState
    decreases acts.len(),
{
    if acts.len() == 0 { s } else { apply(apply_all(s, acts.drop_last()), acts.last()) }
}

/// A planner: Qdrant's `ConsensusStateMachine::plan` seen through the model (`None`: rejected).
pub type Planner = spec_fn(CState, Op) -> Option<Seq<Act>>;

/// The plan refines the model's step: an accepted plan leads where the model's step does, and the model accepts it.
/// (A rejection is always allowed: it changes nothing, a stutter.)
pub open spec fn plans_refine(plan: Planner) -> bool {
    forall|s: CState, op: Op| #![trigger plan(s, op)] inv(s) && plan(s, op) is Some
        ==> step(s, op) is Some && apply_all(s, plan(s, op).unwrap()) == step(s, op).unwrap()
}

/// The converse: the plan accepts every operation the model accepts. Not needed for safety; a gap here is a
/// rejection the model would not make.
pub open spec fn plans_complete(plan: Planner) -> bool {
    forall|s: CState, op: Op| #![trigger plan(s, op)] inv(s) && step(s, op) is Some ==> plan(s, op) is Some
}

/// P1, replay safety (Qdrant's rules, `consensus_state_machine/mod.rs:1-19`): after a crash that executed the
/// first `k` actions of an accepted plan, planning the operation again is accepted and reaches the state the
/// whole plan reaches; it may be rejected only if that state was reached already.
pub open spec fn replay_safe(plan: Planner) -> bool {
    forall|s: CState, op: Op, k: int| #![trigger plan(s, op), apply_all(s, plan(s, op).unwrap().take(k))]
        inv(s) && plan(s, op) is Some && 0 <= k <= plan(s, op).unwrap().len() ==> {
            let acts = plan(s, op).unwrap();
            let mid = apply_all(s, acts.take(k));
            let goal = apply_all(s, acts);
            match plan(mid, op) {
                Some(again) => apply_all(mid, again) == goal,
                None => mid == goal,
            }
        }
}

} // verus!
