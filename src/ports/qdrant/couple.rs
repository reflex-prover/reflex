//! [QD3-1] The coupling of the CSM port to the cluster-metadata model (docs/ghost-log/qdrant/roadmap.md §4,
//! spec.md §1): the view from `ClusterState` to the model's `CState`, the first slice's scope (`gate`), and the lemmas
//! the refinement proofs share. Port-owned.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::protocol::Qdrant::types as m;
use crate::protocol::Qdrant::actions as qa;
use crate::protocol::Qdrant::model as qm;
use crate::protocol::Qdrant::safety as qs;
use crate::ports::qdrant::csm::action::Action;
use crate::ports::qdrant::deps::*;
use crate::ports::qdrant::csm::state::ClusterState;
use crate::ports::qdrant::support_specs::{str_key, conflicts, replica_filter, removed_replica_filter, spec_update_aliases,
    skey_id, skey_of, uuid_id, listed_under};
use crate::ports::qdrant::ops::{ShardTransferOperations, SetShardReplicaState, UpdateCollectionOperation, Change,
    CreateCollectionOperation, CollectionMetaOperations, ConsensusOperations, ChangeAliasesOperation, ReshardingOperation};
use crate::ports::qdrant::support_specs::dist_view;

verus! {

// ---------------------------------------------------------------------------------------------
// The view
// ---------------------------------------------------------------------------------------------

pub open spec fn rstate_view(r: ReplicaState) -> m::RState {
    match r {
        ReplicaState::Active => m::RState::Active,
        ReplicaState::Dead => m::RState::Dead,
        ReplicaState::Partial => m::RState::Partial,
        ReplicaState::Initializing => m::RState::Initializing,
        ReplicaState::Listener => m::RState::Listener,
        ReplicaState::PartialSnapshot => m::RState::PartialSnapshot,
        ReplicaState::Recovery => m::RState::Recovery,
        ReplicaState::Resharding => m::RState::Resharding,
        ReplicaState::ReshardingScaleDown => m::RState::ReshardingScaleDown,
        ReplicaState::ActiveRead => m::RState::ActiveRead,
        ReplicaState::ManualRecovery => m::RState::ManualRecovery,
    }
}

/// The ordinary methods; `ReshardingStreamRecords` is outside the first slice (`gate`).
pub open spec fn method_view(x: ShardTransferMethod) -> m::Method {
    match x {
        ShardTransferMethod::StreamRecords => m::Method::StreamRecords,
        ShardTransferMethod::Snapshot => m::Method::Snapshot,
        ShardTransferMethod::WalDelta => m::Method::WalDelta,
        ShardTransferMethod::ReshardingStreamRecords => m::Method::StreamRecords,
    }
}

/// An ordinary transfer (the first slice): no target shard, no filter, a method that is not resharding.
pub open spec fn ordinary(t: ShardTransfer) -> bool {
    &&& t.to_shard_id is None
    &&& t.filter is None
    &&& t.method is Some
    &&& !(t.method.unwrap() is ReshardingStreamRecords)
}

pub open spec fn transfer_view(t: ShardTransfer) -> m::Transfer {
    m::Transfer { shard: t.shard_id, from: t.from, to: t.to, sync: t.sync, method: method_view(t.method.unwrap()) }
}

pub open spec fn key_view(k: ShardTransferKey) -> m::TKey {
    m::TKey { shard: k.shard_id, from: k.from, to: k.to }
}

pub open spec fn replicas_view(r: Map<PeerId, ReplicaState>) -> m::Replicas {
    r.map_values(|st: ReplicaState| rstate_view(st))
}

pub open spec fn shards_view(sh: Map<ShardId, ShardInfo>) -> Map<ShardId, m::Replicas> {
    sh.map_values(|si: ShardInfo| replicas_view(si.replicas@))
}

/// The ordinary transfers among the registered ones ([QD12-5] the others are moves).
pub open spec fn transfers_view(ts: Set<ShardTransfer>) -> Set<m::Transfer> {
    ts.filter(|t: ShardTransfer| ordinary(t)).map(|t: ShardTransfer| transfer_view(t))
}

/// A registered ordinary transfer whose view is `x`.
pub open spec fn view_pre(ts: Set<ShardTransfer>, x: m::Transfer) -> ShardTransfer {
    choose|e: ShardTransfer| #[trigger] ts.contains(e) && ordinary(e) && transfer_view(e) == x
}

/// A transfer in the view is the view of a registered ordinary transfer.
pub proof fn lemma_view_pre(ts: Set<ShardTransfer>, x: m::Transfer)
    requires transfers_view(ts).contains(x),
    ensures ts.contains(view_pre(ts, x)), ordinary(view_pre(ts, x)), transfer_view(view_pre(ts, x)) == x,
{
    let f = ts.filter(|t: ShardTransfer| ordinary(t));
    let e = choose|e: ShardTransfer| #[trigger] f.contains(e) && transfer_view(e) == x;
    assert(ts.contains(e) && ordinary(e) && transfer_view(e) == x);
}

/// [QD12-5] A resharding transfer, a move: a target shard, no filter, the resharding method.
pub open spec fn rmove(t: ShardTransfer) -> bool {
    &&& t.to_shard_id is Some
    &&& t.filter is None
    &&& t.method == Some(ShardTransferMethod::ReshardingStreamRecords)
    &&& t.sync // [QD17-4] as Qdrant builds it; then a move's name determines its transfer (`lemma_move_name`)
}

/// [QD17-4] Two moves of one name are one transfer.
pub proof fn lemma_move_name(t1: ShardTransfer, t2: ShardTransfer)
    requires rmove(t1), rmove(t2), spec_key(t1) == spec_key(t2),
    ensures t1 == t2,
{
}

pub open spec fn move_view(t: ShardTransfer) -> m::Move {
    m::Move { shard: t.shard_id, to_shard: t.to_shard_id.unwrap(), from: t.from, to: t.to }
}

/// [QD12-5] A move's name is the move.
pub open spec fn mkey_view(k: ShardTransferKey) -> m::Move {
    m::Move { shard: k.shard_id, to_shard: k.to_shard_id.unwrap(), from: k.from, to: k.to }
}

pub open spec fn moves_view(ts: Set<ShardTransfer>) -> Set<m::Move> {
    ts.filter(|t: ShardTransfer| rmove(t)).map(|t: ShardTransfer| move_view(t))
}

// [QD12-2] shard keys and the resharding in progress

pub open spec fn dir_view(d: ReshardingDirection) -> m::Dir {
    match d {
        ReshardingDirection::Up => m::Dir::Up,
        ReshardingDirection::Down => m::Dir::Down,
    }
}

pub open spec fn stage_view(s: ReshardingStage) -> m::Stage {
    match s {
        ReshardingStage::MigratingPoints => m::Stage::Migrating,
        ReshardingStage::ReadHashRingCommitted => m::Stage::ReadCommitted,
        ReshardingStage::WriteHashRingCommitted => m::Stage::WriteCommitted,
    }
}

pub open spec fn opt_key_view(k: Option<ShardKey>) -> Option<m::SKey> {
    match k {
        Some(x) => Some(skey_id(x)),
        None => None,
    }
}

pub open spec fn rkey_view(k: ReshardKey) -> m::RKey {
    m::RKey { id: uuid_id(k.uuid), dir: dir_view(k.direction), peer: k.peer_id, shard: k.shard_id, key: opt_key_view(k.shard_key) }
}

pub open spec fn reshard_view(r: ReshardState) -> m::Reshard {
    m::Reshard { k: rkey_view(spec_rkey(r)), stage: stage_view(r.stage) }
}

pub open spec fn opt_reshard_view(r: Option<ReshardState>) -> Option<m::Reshard> {
    match r {
        Some(x) => Some(reshard_view(x)),
        None => None,
    }
}

/// The shard keys by their identifiers.
pub open spec fn keys_view(km: Map<ShardKey, std::collections::HashSet<ShardId>>) -> Map<m::SKey, Set<ShardId>> {
    Map::new(km.dom().map(|k: ShardKey| skey_id(k)), |i: int| km[skey_of(i)]@)
}

pub open spec fn coll_view(st: State) -> m::Coll {
    m::Coll {
        shards: shards_view(st.shards@),   // [code]
        transfers: transfers_view(st.transfers@),   // [code]
        keys: keys_view(st.shards_key_mapping.shard_key_to_shard_ids@),   // [code]
        resharding: opt_reshard_view(st.resharding),   // [code]
        auto: auto(st),   // [code]
        moves: moves_view(st.transfers@),   // [code]
    }
}

/// Collections by name: the key is the name's characters.
pub open spec fn collections_view(c: Map<String, State>) -> Map<m::CId, m::Coll> {
    Map::new(c.dom().map(|s: String| s@), |k: Seq<char>| coll_view(c[str_key(k)]))
}

/// [StateMatch] The model's view of a cluster state (theory/contract-framework.md §8.4; qdrant/host.md §9): every field
/// is read off storage, each collection through `coll_view`.
pub open spec fn view(s: ClusterState) -> m::CState {
    m::CState {
        collections: collections_view(s.collections@),   // [code]
        peers: s.peer_address_by_id@.dom(),   // [code]
    }
}

/// [StateMatch] The ties of the replay's fields to the code: none. when: -; relation: true. reason: every field of the
/// views (`view`, `coll_view`, and `hview`'s other three parts) is read off storage, so the equation alone ties the
/// replay to the code; the model and the host keep no state the code does not.
pub open spec fn replay_fields_inv(s: ClusterState, r: m::CState) -> bool {
    true
}

/// A storage action as the model's (`None`: outside the first slice). Actions that touch nothing the view keeps
/// (configuration, payload schemas, aliases, metadata, the node-local drivers, proxies and shards) are `Local`.
pub open spec fn act_view(a: Action) -> Option<qa::Act> {
    match a {
        Action::CreateCollection { collection, state } =>
            if coll_gate(*state) { Some(qa::Act::CreateCollection { c: collection@, coll: coll_view(*state) }) } else { None },
        Action::DropCollection { collection } => Some(qa::Act::DropCollection { c: collection@ }),
        Action::SetReplicaState { collection, shard_id, peer_id, state } =>
            Some(qa::Act::SetReplicaState { c: collection@, shard: shard_id, peer: peer_id, st: rstate_view(state) }),
        Action::RemoveReplica { collection, shard_id, peer_id } =>
            Some(qa::Act::RemoveReplica { c: collection@, shard: shard_id, peer: peer_id }),
        Action::RegisterTransfer { collection, transfer } =>
            if ordinary(transfer) { Some(qa::Act::RegisterTransfer { c: collection@, t: transfer_view(transfer) }) } else { None },
        Action::UnregisterTransfer { collection, key, outcome: _ } =>
            if key.to_shard_id is None { Some(qa::Act::UnregisterTransfer { c: collection@, k: key_view(key) }) } else { None },
        Action::UpdateCollectionConfig { .. } | Action::AddNamedVector { .. } | Action::DropNamedVector { .. }
        | Action::SetPayloadIndex { .. } | Action::DropPayloadIndex { .. } | Action::SetShardNumber { .. }
        | Action::InvalidateCleanLocalShards { .. } | Action::InitLocalShard { .. } | Action::DeleteMigratedPoints { .. }
        | Action::RevertHashRing { .. } | Action::StopTransferDriver { .. } | Action::RevertProxyShard { .. }
        | Action::UnproxifyShard { .. } | Action::SpawnTransferDriver { .. } | Action::UpdateAliases { .. }
        | Action::SetPeerMetadata { .. } | Action::SetClusterMetadataKey { .. } | Action::SetQuotaConfig { .. } =>
            Some(qa::Act::Local),
        // [QD12-4] resharding: one shard created, one dropped, one taken off a key's list, the resharding's record
        // and its stage
        Action::CreateAndRegisterShards { collection, shard_key, shards } =>
            if shards@.len() == 1 {
                Some(qa::Act::PutShard { c: collection@, shard: shards@[0].0, r: uniform(shards@[0].1@, shards@[0].2),
                    key: opt_key_view(shard_key) })
            } else {
                // [QD19] any number of shards (a new shard key's)
                Some(qa::Act::PutShards { c: collection@, shards: shards_seq_view(shards@), key: opt_key_view(shard_key) })
            },
        Action::DropShard { collection, shard_id } => Some(qa::Act::DropShard { c: collection@, shard: shard_id }),
        Action::RemoveShardFromKeyMapping { collection, shard_id, shard_key } =>
            Some(qa::Act::Unlist { c: collection@, shard: shard_id, key: skey_id(shard_key) }),
        Action::SetReshardingState { collection, state } =>
            Some(qa::Act::SetResharding { c: collection@, r: opt_reshard_view(state) }),
        Action::SetReshardingStage { collection, stage } =>
            Some(qa::Act::SetStage { c: collection@, stage: stage_view(stage) }),
        // [QD19] a shard key removed with its shards
        Action::RemoveShardKey { collection, shard_key } =>
            Some(qa::Act::RemoveKey { c: collection@, key: skey_id(shard_key) }),
        // transfer restarts: a later slice; [QD19] the peers' two actions are read by `keys::act_view_p`
        Action::AddPeer { .. } | Action::RemovePeer { .. } | Action::SetTransferMethod { .. } => None,
    }
}

/// [QD12-2] The replicas `CreateAndRegisterShards` gives a shard: every listed peer, in the one state.
pub open spec fn uniform(peers: Seq<PeerId>, st: ReplicaState) -> m::Replicas {
    Map::new(peers.to_set(), |p: PeerId| rstate_view(st))
}

/// [QD19] The shards of a `CreateAndRegisterShards`, each with its replicas.
pub open spec fn shards_seq_view(s: Seq<(ShardId, Vec<PeerId>, ReplicaState)>) -> Seq<(ShardId, m::Replicas)> {
    s.map_values(|x: (ShardId, Vec<PeerId>, ReplicaState)| (x.0, uniform(x.1@, x.2)))
}

/// [QD19] Shards put into a map one after the other (a later one replaces an earlier one of the same id).
pub open spec fn ins_all(sh: Map<ShardId, m::Replicas>, s: Seq<(ShardId, m::Replicas)>) -> Map<ShardId, m::Replicas>
    decreases s.len(),
{
    if s.len() == 0 { sh } else { ins_all(sh, s.drop_last()).insert(s.last().0, s.last().1) }
}

/// [QD19] The shards listed under a key of the model's collection (none for an unknown key).
pub open spec fn key_listed(coll: m::Coll, k: m::SKey) -> Set<ShardId> {
    if coll.keys.contains_key(k) { coll.keys[k] } else { Set::empty() }
}

/// [QD19] `put_shards` in closed form: the shards put, and the key's list grown by their ids.
pub proof fn lemma_put_shards(coll: m::Coll, s: Seq<(ShardId, m::Replicas)>, key: Option<m::SKey>)
    ensures
        qa::put_shards(coll, s, key) == (m::Coll {
            shards: ins_all(coll.shards, s),
            keys: match key {
                Some(k) => coll.keys.insert(k, key_listed(coll, k).union(s.map_values(|x: (ShardId, m::Replicas)| x.0).to_set())),
                None => coll.keys,
            },
            ..coll
        }),
    decreases s.len(),
{
    let ids = s.map_values(|x: (ShardId, m::Replicas)| x.0);
    let goal = m::Coll {
        shards: ins_all(coll.shards, s),
        keys: match key {
            Some(k) => coll.keys.insert(k, key_listed(coll, k).union(ids.to_set())),
            None => coll.keys,
        },
        ..coll
    };
    if s.len() == 0 {
        assert(ids.to_set() =~= Set::<ShardId>::empty());
        match key {
            Some(k) => {
                assert(key_listed(coll, k).union(ids.to_set()) =~= key_listed(coll, k));
                assert(qa::put_shards(coll, s, key).keys =~= goal.keys);
            },
            None => {},
        }
    } else {
        let d = s.drop_last();
        let dids = d.map_values(|x: (ShardId, m::Replicas)| x.0);
        lemma_put_shards(coll, d, key);
        let prev = qa::put_shards(coll, d, key);
        assert(ids =~= dids.push(s.last().0));
        dids.lemma_push_to_set_commute(s.last().0);
        match key {
            Some(k) => {
                assert(prev.keys.contains_key(k));
                assert(prev.keys[k].insert(s.last().0) =~= key_listed(coll, k).union(ids.to_set()));
                assert(qa::put_shards(coll, s, key).keys =~= goal.keys);
            },
            None => {},
        }
    }
}

/// [QD19] The view commutes with removing one key.
pub proof fn lemma_keys_view_remove(km: Map<ShardKey, std::collections::HashSet<ShardId>>, k: ShardKey)
    ensures keys_view(km.remove(k)) == keys_view(km).remove(skey_id(k)),
{
    broadcast use crate::ports::qdrant::support_specs::axiom_skey;
    let l = keys_view(km.remove(k));
    let r = keys_view(km).remove(skey_id(k));
    assert forall|i: int| #[trigger] l.contains_key(i) == r.contains_key(i) by {
        if l.contains_key(i) {
            let x = choose|x: ShardKey| km.remove(k).dom().contains(x) && #[trigger] skey_id(x) == i;
            lemma_keys_view(km, x);
            assert(skey_of(skey_id(x)) == x && skey_of(skey_id(k)) == k);
        }
        if r.contains_key(i) {
            let x = choose|x: ShardKey| km.dom().contains(x) && #[trigger] skey_id(x) == i;
            assert(x != k);
            lemma_keys_view(km.remove(k), x);
        }
    }
    assert forall|i: int| #[trigger] l.contains_key(i) implies l[i] == r[i] by {
        let x = choose|x: ShardKey| km.remove(k).dom().contains(x) && #[trigger] skey_id(x) == i;
        lemma_keys_view(km.remove(k), x);
        lemma_keys_view(km, x);
    }
    assert(l =~= r);
}

/// [QD3-3] Every action of a sequence is inside the scope.
pub open spec fn in_slice(acts: Seq<Action>) -> bool {
    forall|i: int| 0 <= i < acts.len() ==> #[trigger] act_view(acts[i]) is Some
}

/// [QD3-3] A sequence of actions as the model's (meaningful when `in_slice`).
pub open spec fn acts_view(acts: Seq<Action>) -> Seq<qa::Act> {
    acts.map_values(|a: Action| act_view(a).unwrap())
}

// ---------------------------------------------------------------------------------------------
// The first slice's scope
// ---------------------------------------------------------------------------------------------

/// A collection inside the scope: its transfers are ordinary. [QD12-4] A resharding may be in progress.
pub open spec fn coll_gate(st: State) -> bool {
    forall|t: ShardTransfer| #[trigger] st.transfers@.contains(t) ==> ordinary(t)
}

pub open spec fn gate(s: ClusterState) -> bool {
    forall|k: String| #[trigger] s.collections@.contains_key(k) ==> coll_gate(s.collections@[k])
}

// ---------------------------------------------------------------------------------------------
// [QD12-5] The scope with resharding transfers (moves). The names above keep their meaning (every registered
// transfer is ordinary), so the first slice's proofs stand; the `_w` names admit moves.
// ---------------------------------------------------------------------------------------------

/// A storage action as the model's, with moves: registering a move, unregistering one, and the rest as `act_view`.
pub open spec fn act_view_w(a: Action) -> Option<qa::Act> {
    match a {
        Action::RegisterTransfer { collection, transfer } =>
            if rmove(transfer) { Some(qa::Act::RegisterMove { c: collection@, mv: move_view(transfer) }) } else { act_view(a) },
        Action::UnregisterTransfer { collection, key, outcome: _ } =>
            if key.to_shard_id is Some { Some(qa::Act::UnregisterMove { c: collection@, mv: mkey_view(key) }) } else { act_view(a) },
        _ => act_view(a),
    }
}

pub open spec fn in_slice_w(acts: Seq<Action>) -> bool {
    forall|i: int| 0 <= i < acts.len() ==> #[trigger] act_view_w(acts[i]) is Some
}

pub open spec fn acts_view_w(acts: Seq<Action>) -> Seq<qa::Act> {
    acts.map_values(|a: Action| act_view_w(a).unwrap())
}

// [QD19] The peers' two actions. They change the cluster's peers, which the compared part keeps as addresses
// (`hview`, whose steps `hstep` leave the addresses alone), so they have a reading of their own, used by the plans of
// `AddPeer` and `RemovePeer` only; the `_w` names keep their meaning.

/// [QD19] A storage action as the model's, with the peers' two actions.
pub open spec fn act_view_p(a: Action) -> Option<qa::Act> {
    match a {
        Action::AddPeer { peer_id, uri: _ } => Some(qa::Act::AddPeer { peer: peer_id }),
        Action::RemovePeer { peer_id } => Some(qa::Act::RemovePeer { peer: peer_id }),
        _ => act_view_w(a),
    }
}

pub open spec fn in_slice_p(acts: Seq<Action>) -> bool {
    forall|i: int| 0 <= i < acts.len() ==> #[trigger] act_view_p(acts[i]) is Some
}

pub open spec fn acts_view_p(acts: Seq<Action>) -> Seq<qa::Act> {
    acts.map_values(|a: Action| act_view_p(a).unwrap())
}

/// [QD19] The plan refines the model's step, with the peers' actions in scope.
pub open spec fn refines_p(s: ClusterState, op: qm::Op, acts: Seq<Action>) -> bool {
    &&& in_slice_p(acts)
    &&& qm::step(view(s), op) is Some
    &&& qa::apply_all(view(s), acts_view_p(acts)) == qm::step(view(s), op).unwrap()
}

/// [QD19] Actions in the wide scope are in this one, with the same view.
pub proof fn lemma_slice_p(acts: Seq<Action>)
    requires in_slice_w(acts),
    ensures in_slice_p(acts), acts_view_p(acts) == acts_view_w(acts),
{
    assert forall|i: int| 0 <= i < acts.len() implies #[trigger] act_view_p(acts[i]) is Some
        && act_view_p(acts[i]) == act_view_w(acts[i]) by {
        assert(act_view_w(acts[i]) is Some);
    }
    assert(acts_view_p(acts) =~= acts_view_w(acts));
}

/// [QD19] P2 at the code for a plan with the peers' actions (as `theorem_plan_keeps_p2`).
pub proof fn theorem_plan_keeps_p2_p(s: ClusterState, op: qm::Op, acts: Seq<Action>)
    requires qs::inv(view(s)), refines_p(s, op, acts),
    ensures qs::inv(qa::apply_all(view(s), acts_view_p(acts))),
{
    crate::protocol::Qdrant::p2::theorem_p2_step(view(s), op);
}

/// A collection in the scope: every registered transfer is ordinary or a move.
pub open spec fn coll_gate_w(st: State) -> bool {
    forall|t: ShardTransfer| #[trigger] st.transfers@.contains(t) ==> ordinary(t) || rmove(t)
}

pub open spec fn gate_w(s: ClusterState) -> bool {
    forall|k: String| #[trigger] s.collections@.contains_key(k) ==> coll_gate_w(s.collections@[k])
}

/// [QD12-5d] No registered move touches replica `(shard, peer)`: neither as its source, nor as its destination,
/// nor as a peer of a move out of the shard (the three ways Qdrant's filters pick the transfers of a replica).
pub open spec fn mv_untouched(coll: m::Coll, shard: ShardId, peer: PeerId) -> bool {
    forall|mv: m::Move| #![trigger coll.moves.contains(mv)] coll.moves.contains(mv) ==>
        !((mv.from == peer && mv.shard == shard) || (mv.to == peer && mv.to_shard == shard)
            || (mv.shard == shard && mv.to == peer))
}

/// [QD12-5d] A collection in the scope where the transfers of replica `(shard, peer)` are ordinary.
pub open spec fn coll_gate_at(st: State, shard: ShardId, peer: PeerId) -> bool {
    coll_gate_w(st) && mv_untouched(coll_view(st), shard, peer)
}

/// [QD12-5d] The cluster in the wide scope, and collection `c` in the scope of replica `(shard, peer)`.
pub open spec fn gate_at(s: ClusterState, c: String, shard: ShardId, peer: PeerId) -> bool {
    gate_w(s) && (s.collections@.contains_key(c) ==> mv_untouched(coll_view(s.collections@[c]), shard, peer))
}

/// [QD12-5d] In that scope, the registered transfers Qdrant's filters pick for the replica are ordinary.
pub proof fn lemma_at(st: State, shard: ShardId, peer: PeerId)
    requires coll_gate_at(st, shard, peer),
    ensures
        forall|t: ShardTransfer| #[trigger] st.transfers@.contains(t)
            && (replica_filter(t, peer, shard, true) || replica_filter(t, peer, shard, false)
                || removed_replica_filter(t, peer, shard, true) || (t.shard_id == shard && (t.from == peer || t.to == peer)))
            ==> ordinary(t),
{
    assert forall|t: ShardTransfer| #[trigger] st.transfers@.contains(t)
        && (replica_filter(t, peer, shard, true) || replica_filter(t, peer, shard, false)
            || removed_replica_filter(t, peer, shard, true) || (t.shard_id == shard && (t.from == peer || t.to == peer)))
        implies ordinary(t) by {
        if rmove(t) {
            assert(st.transfers@.filter(|x: ShardTransfer| rmove(x)).contains(t));
            assert(moves_view(st.transfers@).contains(move_view(t)));
            assert(coll_view(st).moves.contains(move_view(t)));
        }
    }
}

/// [QD12-5d] As `gate_at`, asking for the replica's scope only when it is deactivated (`dead`).
pub open spec fn gate_dead(s: ClusterState, c: String, shard: ShardId, peer: PeerId, dead: bool) -> bool {
    gate_w(s) && (dead && s.collections@.contains_key(c) ==> mv_untouched(coll_view(s.collections@[c]), shard, peer))
}

/// [QD12-5d] The narrow scope is inside the wide one.
pub proof fn lemma_gate_narrow(s: ClusterState)
    requires gate(s),
    ensures gate_w(s),
{
    assert forall|k: String| #[trigger] s.collections@.contains_key(k) implies coll_gate_w(s.collections@[k]) by {
        assert(coll_gate(s.collections@[k]));
    }
}

/// [QD12-5d] The narrow scope is every replica's scope.
pub proof fn lemma_gate_at(s: ClusterState, c: String, shard: ShardId, peer: PeerId)
    requires gate(s),
    ensures gate_at(s, c, shard, peer), forall|dead: bool| gate_dead(s, c, shard, peer, dead),
{
    lemma_gate_narrow(s);
    if s.collections@.contains_key(c) {
        lemma_no_moves(s.collections@[c]);
    }
}

/// No move is registered in any collection.
pub open spec fn calm(v: m::CState) -> bool {
    forall|c: m::CId| #![trigger v.collections[c]] v.collections.contains_key(c) ==> v.collections[c].moves == Set::<m::Move>::empty()
}

/// The plan refines the model's step, with moves in scope.
pub open spec fn refines_w(s: ClusterState, op: qm::Op, acts: Seq<Action>) -> bool {
    &&& in_slice_w(acts)
    &&& qm::step(view(s), op) is Some
    &&& qa::apply_all(view(s), acts_view_w(acts)) == qm::step(view(s), op).unwrap()
}

/// Actions in the narrow scope are in the wide one, with the same view.
pub proof fn lemma_slice_w(acts: Seq<Action>)
    requires in_slice(acts),
    ensures in_slice_w(acts), acts_view_w(acts) == acts_view(acts),
{
    assert forall|i: int| 0 <= i < acts.len() implies #[trigger] act_view_w(acts[i]) == act_view(acts[i]) by {
        assert(act_view(acts[i]) is Some);
    }
    assert(acts_view_w(acts) =~= acts_view(acts));
}

/// The first `i + 1` actions: the first `i`, then the `i`-th (as `lemma_acts_take`, in the wide scope).
pub proof fn lemma_acts_take_w(s: m::CState, acts: Seq<Action>, i: int)
    requires 0 <= i < acts.len(), act_view_w(acts[i]) is Some,
    ensures
        qa::apply_all(s, acts_view_w(acts.take(i + 1)))
            == qa::apply(qa::apply_all(s, acts_view_w(acts.take(i))), act_view_w(acts[i]).unwrap()),
{
    assert(acts.take(i + 1) =~= acts.take(i).push(acts[i]));
    assert(acts_view_w(acts.take(i).push(acts[i])) =~= acts_view_w(acts.take(i)).push(act_view_w(acts[i]).unwrap()));
    lemma_apply_all_push(s, acts_view_w(acts.take(i)), act_view_w(acts[i]).unwrap());
}

/// With no move registered, the wide scope is the narrow one.
pub proof fn lemma_gate_calm(s: ClusterState)
    requires gate_w(s), calm(view(s)),
    ensures gate(s),
{
    assert forall|k: String| #[trigger] s.collections@.contains_key(k) implies coll_gate(s.collections@[k]) by {
        let st = s.collections@[k];
        lemma_collections_view(s.collections@, k);
        assert(view(s).collections[k@].moves == Set::<m::Move>::empty());
        assert forall|t: ShardTransfer| #[trigger] st.transfers@.contains(t) implies ordinary(t) by {
            if rmove(t) {
                assert(st.transfers@.filter(|x: ShardTransfer| rmove(x)).contains(t));
                assert(moves_view(st.transfers@).contains(move_view(t)));
            }
        }
    }
}

/// With ordinary transfers only, the view has no move.
pub proof fn lemma_no_moves(st: State)
    requires coll_gate(st),
    ensures coll_view(st).moves == Set::<m::Move>::empty(),
{
    let f = st.transfers@.filter(|x: ShardTransfer| rmove(x));
    assert forall|x: m::Move| !moves_view(st.transfers@).contains(x) by {
        if moves_view(st.transfers@).contains(x) {
            let y = choose|y: ShardTransfer| #[trigger] f.contains(y) && move_view(y) == x;
            assert(st.transfers@.contains(y));
        }
    }
    assert(moves_view(st.transfers@) =~= Set::<m::Move>::empty());
}

/// The view commutes with registering a move.
pub proof fn lemma_moves_view_insert(ts: Set<ShardTransfer>, t: ShardTransfer)
    requires rmove(t),
    ensures
        moves_view(ts.insert(t)) == moves_view(ts).insert(move_view(t)),
        transfers_view(ts.insert(t)) == transfers_view(ts),
{
    let f0 = ts.filter(|x: ShardTransfer| rmove(x));
    let f1 = ts.insert(t).filter(|x: ShardTransfer| rmove(x));
    assert(f1 =~= f0.insert(t));
    assert(moves_view(ts.insert(t)) =~= moves_view(ts).insert(move_view(t))) by {
        assert forall|x: m::Move| #[trigger] moves_view(ts.insert(t)).contains(x) implies moves_view(ts).insert(move_view(t)).contains(x) by {
            let y = choose|y: ShardTransfer| #[trigger] f1.contains(y) && move_view(y) == x;
            if y != t { assert(f0.contains(y)); }
        }
        assert forall|x: m::Move| #[trigger] moves_view(ts).insert(move_view(t)).contains(x) implies moves_view(ts.insert(t)).contains(x) by {
            if x != move_view(t) {
                let y = choose|y: ShardTransfer| #[trigger] f0.contains(y) && move_view(y) == x;
                assert(f1.contains(y));
            } else {
                assert(f1.contains(t));
            }
        }
    }
    assert(ts.insert(t).filter(|x: ShardTransfer| ordinary(x)) =~= ts.filter(|x: ShardTransfer| ordinary(x)));
}

/// The view commutes with unregistering the transfers named by a move's name.
pub proof fn lemma_moves_view_filter(ts: Set<ShardTransfer>, key: ShardTransferKey)
    requires key.to_shard_id is Some,
    ensures
        moves_view(ts.filter(|t: ShardTransfer| spec_key(t) != key)) == moves_view(ts).remove(mkey_view(key)),
        transfers_view(ts.filter(|t: ShardTransfer| spec_key(t) != key)) == transfers_view(ts),
{
    let g = ts.filter(|t: ShardTransfer| spec_key(t) != key);
    let f0 = ts.filter(|x: ShardTransfer| rmove(x));
    let f1 = g.filter(|x: ShardTransfer| rmove(x));
    let l = moves_view(g);
    let r = moves_view(ts).remove(mkey_view(key));
    assert forall|x: m::Move| #[trigger] l.contains(x) implies r.contains(x) by {
        let y = choose|y: ShardTransfer| #[trigger] f1.contains(y) && move_view(y) == x;
        assert(f0.contains(y));
        assert(spec_key(y) != key);
    }
    assert forall|x: m::Move| #[trigger] r.contains(x) implies l.contains(x) by {
        let y = choose|y: ShardTransfer| #[trigger] f0.contains(y) && move_view(y) == x;
        assert(spec_key(y) != key);
        assert(f1.contains(y));
    }
    assert(l =~= r);
    assert(g.filter(|x: ShardTransfer| ordinary(x)) =~= ts.filter(|x: ShardTransfer| ordinary(x)));
}

// ---------------------------------------------------------------------------------------------
// [QD3-3] Operations: what an accepted plan must do, and the premises the proof takes
// ---------------------------------------------------------------------------------------------

/// `ClusterState::resolve_collection`: an alias resolves to its collection, any other name to itself.
pub open spec fn resolve(s: ClusterState, name: Seq<char>) -> String {
    if s.aliases.0@.contains_key(str_key(name)) { s.aliases.0@[str_key(name)] } else { str_key(name) }
}

/// The plan refines the model's step: its actions are in the slice, the model accepts the operation, and the
/// actions lead where the model's step does.
pub open spec fn refines(s: ClusterState, op: qm::Op, acts: Seq<Action>) -> bool {
    &&& in_slice(acts)
    &&& qm::step(view(s), op) is Some
    &&& qa::apply_all(view(s), acts_view(acts)) == qm::step(view(s), op).unwrap()
}

/// The same for an operation on collection `c`, stated on the collection's step.
pub open spec fn coll_refines(s: ClusterState, c: String, op: qm::Op, acts: Seq<Action>) -> bool {
    let coll = coll_view(s.collections@[c]);
    &&& in_slice(acts)
    &&& qm::coll_step(view(s), coll, op) is Some
    &&& qa::apply_all(view(s), acts_view(acts)) == qa::on_coll(view(s), c@, qm::coll_step(view(s), coll, op).unwrap())
}

/// Premise (category 2, the proposer's contract): the operation is well formed as the proposer builds it. A transfer
/// names two different peers (`validate_shard_different_peers` on the request); a new collection lists at least
/// one peer per shard (`ShardDistributionProposal::new`, replication factor at least 1).
pub open spec fn op_wf(op: qm::Op) -> bool {
    match op {
        qm::Op::StartTransfer { c: _, t } => t.from != t.to,
        qm::Op::CreateCollection { c: _, shards, auto: _ } =>
            forall|sh: m::ShardId| #[trigger] shards.contains_key(sh) ==> shards[sh] != Set::<m::PeerId>::empty(),
        _ => true,
    }
}

/// [QD12-4b] K1 for a replica-state change, with the abort of a resharding the deactivation may cause. Opaque: only
/// the plan's proof looks inside (the host's proofs carry the premise whole).
#[verifier::opaque]
pub open spec fn set_keeps(coll: m::Coll, shard: m::ShardId, peer: m::PeerId, state: m::RState) -> bool {
    match qm::set_outcome(coll, shard, peer, state) {
        Some(after) => qm::keeps_sources(coll, after),
        None => true,
    }
}

/// Premise K1 (findings.md): the operations that take a replica away leave every shard a source of truth. Qdrant
/// checks this on the state before the operation; the model on the state after (spec.md S1).
pub open spec fn k1_free(s: m::CState, op: qm::Op) -> bool {
    let coll = s.collections[qm::op_coll(op)];
    match op {
        qm::Op::AbortTransfer { c: _, k } => qm::keeps_sources(coll, qm::abort_after(coll, k)),
        qm::Op::SetReplicaState { c: _, shard, peer, state, from: _ } => set_keeps(coll, shard, peer, state),
        qm::Op::RemoveReplica { c: _, shard, peer } => match qm::remove_outcome(coll, shard, peer) {
            Some(after) => qm::keeps_sources(coll, after),
            None => true,
        },
        _ => true,
    }
}

/// Premise L8 (findings.md): a started transfer's name is not registered yet. Qdrant accepts a start under a
/// registered name when the destination is not in a transfer state, and registers a second record under it.
pub open spec fn l8_free(s: m::CState, op: qm::Op) -> bool {
    match op {
        qm::Op::StartTransfer { c, t } => !m::has_key(s.collections[c], t.key()),
        _ => true,
    }
}

// [QD12-3] resharding: the operations and their premises

/// A resharding operation on collection `c` as the model's.
pub open spec fn rs_op_view(c: Seq<char>, op: ReshardingOperation) -> qm::Op {
    match op {
        ReshardingOperation::Start(k) => qm::Op::StartResharding { c, k: rkey_view(k) },
        ReshardingOperation::CommitRead(k) => qm::Op::CommitRead { c, k: rkey_view(k) },
        ReshardingOperation::CommitWrite(k) => qm::Op::CommitWrite { c, k: rkey_view(k) },
        ReshardingOperation::Finish(k) => qm::Op::FinishResharding { c, k: rkey_view(k) },
        ReshardingOperation::Abort(k) => qm::Op::AbortResharding { c, k: rkey_view(k) },
    }
}

/// Premise R3 (category 2, the proposer's contract): a new scale-up names a shard that does not exist yet, a new
/// scale-down a shard on the ring it shrinks. Qdrant checks neither.
pub open spec fn start_wf(coll: m::Coll, k: m::RKey) -> bool {
    coll.resharding is None ==> match k.dir {
        m::Dir::Up => !coll.shards.contains_key(k.shard),
        m::Dir::Down => m::belongs(coll, k.shard, k.key),
    }
}

/// Premise R2: a finished scale-up leaves its new shard a source of truth; a finished scale-down drops a shard no
/// registered transfer names. Qdrant checks neither; the model does, on the state after (spec.md S1).
pub open spec fn finish_wf(coll: m::Coll, k: m::RKey) -> bool {
    coll.resharding is Some ==> match k.dir {
        m::Dir::Up => coll.shards.contains_key(k.shard) ==> m::has_source(coll.shards[k.shard]),
        m::Dir::Down => !qm::names_shard(coll, k.shard),
    }
}

/// Premise R2, for the abort of a scale-up, which drops the new shard.
pub open spec fn abort_wf(coll: m::Coll, k: m::RKey) -> bool {
    coll.resharding is Some && k.dir is Up ==> !qm::names_shard(qm::unrelated(coll, k, None), k.shard)
}

/// The collection shards automatically (Qdrant's default).
pub open spec fn auto(st: State) -> bool {
    st.config.params.sharding_method is None || st.config.params.sharding_method.unwrap() is Auto
}

/// Premises R2 and R3 on a resharding operation. Opaque: only the plans' proofs look inside.
#[verifier::opaque]
pub open spec fn rs_free(s: m::CState, op: qm::Op) -> bool {
    let coll = s.collections[qm::op_coll(op)];
    match op {
        qm::Op::StartResharding { c: _, k } => start_wf(coll, k),
        qm::Op::FinishResharding { c: _, k } => finish_wf(coll, k),
        qm::Op::AbortResharding { c: _, k } => abort_wf(coll, k),
        // [QD12-4b] a deactivation that aborts a scale-up drops its new shard too
        qm::Op::SetReplicaState { c: _, shard, peer, state, from: _ } =>
            qm::deactivates_resharding(coll, shard, peer, state) ==> abort_wf(coll, coll.resharding.unwrap().k),
        // [QD12-5] a move's start and finish leave every shard its source of truth (Qdrant checks neither that a
        // move's destination is the resharding's own shard, nor that a resharding is still in progress at a finish);
        // a move's abort aborts the resharding in progress
        qm::Op::StartMove { c: _, mv } => qm::keeps_sources(coll, qm::start_move_after(coll, mv)),
        qm::Op::FinishMove { c: _, mv } => qm::keeps_sources(coll, qm::finish_move_after(coll, mv)),
        qm::Op::AbortMove { c: _, mv } => coll.resharding is Some ==> abort_wf(coll, coll.resharding.unwrap().k),
        _ => true,
    }
}

/// [QD12-4] No resharding is in progress in collection `c` when one of its replicas is set `Dead`: the scope of
/// P1 for a replica-state change (a deactivation may abort the resharding in progress; its replay is not proved).
pub open spec fn quiet_for(s: m::CState, c: m::CId, st: m::RState) -> bool {
    st is Dead && s.collections.contains_key(c) ==> s.collections[c].resharding is None
}

/// [QD12-5e] The replica takes part in moves, and their abort is allowed: it is not in a resharding state with a
/// resharding in progress (that abort comes first and is proved apart), and an aborted scale-up's shard is named by
/// no transfer (R2). [QD12-5g] Any number of moves (one before). [QD12-5h] It may be in an ordinary transfer too.
pub open spec fn touch_ok(coll: m::Coll, shard: ShardId, peer: PeerId) -> bool {
    &&& qm::touched(coll, shard, peer)
    &&& !qm::deactivates_resharding(coll, shard, peer, m::RState::Dead)
    &&& coll.resharding is Some ==> abort_wf(coll, coll.resharding.unwrap().k)
}

/// [QD12-5g] The deactivated replica is in a resharding state with a resharding in progress (its abort comes first),
/// and every move it takes part in belongs to that resharding: the abort unregisters them all. This is the replica
/// a resharding fills or drains into, the destination of the resharding's moves.
pub open spec fn touch_related(coll: m::Coll, shard: ShardId, peer: PeerId) -> bool {
    &&& qm::deactivates_resharding(coll, shard, peer, m::RState::Dead)
    &&& forall|mv: m::Move| #![trigger coll.moves.contains(mv)] coll.moves.contains(mv)
        && ((mv.from == peer && mv.shard == shard) || (mv.to == peer && mv.to_shard == shard) || (mv.shard == shard && mv.to == peer))
        ==> m::related(mv, coll.resharding.unwrap().k)
}

/// [QD12-5e] A registered transfer Qdrant's filter picks for the replica is one of its moves, or [QD12-5h] the
/// ordinary transfer it takes part in.
pub proof fn lemma_touch_key(st: State, shard: ShardId, peer: PeerId, t: ShardTransfer)
    requires
        coll_gate_w(st), qs::coll_transfers_ok(coll_view(st)),
        st.transfers@.contains(t), replica_filter(t, peer, shard, true),
    ensures
        rmove(t) || ordinary(t),
        rmove(t) ==> coll_view(st).moves.contains(move_view(t)) && qm::touches(move_view(t), shard, peer)
            && spec_key(t).to_shard_id is Some && mkey_view(spec_key(t)) == move_view(t),
        ordinary(t) ==> qm::involved(coll_view(st), shard, peer) && spec_key(t).to_shard_id is None
            && key_view(spec_key(t)) == qm::involving(coll_view(st), shard, peer).key(),
{
    let coll = coll_view(st);
    if ordinary(t) {
        lemma_filters(t, peer, shard, true);
        lemma_transfer_in_view(st, t);
        assert(coll.transfers.contains(transfer_view(t)) && transfer_view(t).involves(shard, peer));
        assert(qm::involved(coll, shard, peer));
        let u = qm::involving(coll, shard, peer);
        lemma_involving_unique(coll, transfer_view(t), u, shard, peer);
    } else {
        assert(st.transfers@.filter(|x: ShardTransfer| rmove(x)).contains(t));
        assert(moves_view(st.transfers@).contains(move_view(t)));
        assert(coll.moves.contains(move_view(t)));
        assert(qm::touches(move_view(t), shard, peer));
    }
}

/// Premise (scope, category 3a; [QD12-5d], [QD12-5e]): a removed replica takes part in no move; a deactivated one in
/// none, or in exactly one and nothing else (`touch_ok`). Qdrant aborts every transfer and move of the replica, in
/// the order of their names, and rejects the operation when one of them is gone by then; the model says what
/// happens with one. Opaque: only the plans' proofs look inside.
#[verifier::opaque]
pub open spec fn touch_free(s: m::CState, op: qm::Op) -> bool {
    let coll = s.collections[qm::op_coll(op)];
    match op {
        qm::Op::SetReplicaState { c: _, shard, peer, state, from: _ } =>
            state is Dead ==> mv_untouched(coll, shard, peer) || touch_ok(coll, shard, peer) || touch_related(coll, shard, peer),
        qm::Op::RemoveReplica { c: _, shard, peer } => mv_untouched(coll, shard, peer) || touch_ok(coll, shard, peer),
        _ => true,
    }
}

/// The premises on an operation, together.
pub open spec fn op_premises(s: m::CState, op: qm::Op) -> bool {
    op_wf(op) && k1_free(s, op) && l8_free(s, op) && rs_free(s, op) && touch_free(s, op)
}

/// `Option<ReplicaState>` as the model's.
pub open spec fn opt_rstate_view(o: Option<ReplicaState>) -> Option<m::RState> {
    match o {
        Some(r) => Some(rstate_view(r)),
        None => None,
    }
}

/// `SetShardReplicaState` as the model's operation, on the resolved collection.
pub open spec fn set_op_view(s: ClusterState, op: SetShardReplicaState) -> qm::Op {
    qm::Op::SetReplicaState {
        c: resolve(s, op.collection_name@)@,
        shard: op.shard_id,
        peer: op.peer_id,
        state: rstate_view(op.state),
        from: opt_rstate_view(op.from_state),
    }
}

/// [QD18] `plan_set_shard_replica_state`: the proof's ghost values that the abort loop leaves alone (`plan.rs`,
/// `set_loop_inv`). `g0`, `cs` and `coll0` are the state's view, the collection and its view; `p4`, `quiet`, `slice`,
/// `sr` and `w3d` name the scopes of the postcondition's clauses; `took`, `rs`, `tm` and `one4` say what the
/// deactivation aborts first; `acts4` and `c4` are the actions before the loop and what they leave; `bst` and `a`
/// are the collection the loop starts from and its view.
pub ghost struct SetGhost {
    pub g0: m::CState,
    pub cs: String,
    pub coll0: m::Coll,
    pub p4: bool,
    pub one4: bool,
    pub acts4: Seq<Action>,
    pub c4: m::Coll,
    pub quiet: bool,
    pub slice: bool,
    pub sr: bool,
    pub w3d: bool,
    pub took: bool,
    pub rs: bool,
    pub tm: bool,
    pub bst: State,
    pub a: m::Coll,
}

/// A replica change of `UpdateCollection` (only removals exist).
pub open spec fn change_shard(ch: Change) -> ShardId {
    ch->Remove_0
}

pub open spec fn change_peer(ch: Change) -> PeerId {
    ch->Remove_1
}

/// `UpdateCollection` as the model's operation: in the first slice, one replica removal (configuration changes
/// touch nothing the view keeps). `None`: no removal, or a batch of them (spec.md §2, not in the first slice).
pub open spec fn update_op_view(s: ClusterState, op: UpdateCollectionOperation) -> Option<qm::Op> {
    match op.shard_replica_changes {
        Some(changes) => if changes@.len() == 1 {
            Some(qm::Op::RemoveReplica {
                c: resolve(s, op.collection_name@)@,
                shard: change_shard(changes@[0]),
                peer: change_peer(changes@[0]),
            })
        } else {
            None
        },
        None => None,
    }
}

/// Premise (scope, category 3a): every peer runs the transfer-cancellation fix (Qdrant 1.16.3). Before it, removing a
/// replica also aborts the peer's transfers of other shards (spec.md §2, mixed-version clusters).
pub open spec fn cancellation_fixed(s: ClusterState) -> bool {
    crate::ports::qdrant::csm::state::spec_all_peers_at_version(s.peer_address_by_id@, s.peer_metadata_by_id@,
        crate::ports::qdrant::support_specs::spec_abort_fix_version())
}

/// What the validation of one removal knows (`plan_replica_changes`): the replica exists, and the list names exactly
/// the registered transfers the removal's filter selects.
pub open spec fn validated_ok(st: State, fixed: bool, ch: Change, v: (ShardId, PeerId, Vec<ShardTransferKey>)) -> bool {
    &&& v.0 == change_shard(ch) && v.1 == change_peer(ch)
    &&& st.shards@.contains_key(v.0) && st.shards@[v.0].replicas@.contains_key(v.1)
    &&& forall|k: int| 0 <= k < v.2@.len()
        ==> #[trigger] crate::ports::qdrant::support_specs::removed_replica_key(st.transfers@, v.2@[k], v.1, v.0, fixed)
    &&& forall|t: ShardTransfer| #[trigger] st.transfers@.contains(t) && removed_replica_filter(t, v.1, v.0, fixed)
        ==> v.2@.contains(spec_key(t))
}

/// [QD12-4] The sharding method a creation asks for is automatic (Qdrant's default).
pub open spec fn create_auto(op: CreateCollectionOperation) -> bool {
    op.create_collection.sharding_method is None || op.create_collection.sharding_method.unwrap() is Auto
}

/// `CreateCollection` as the model's operation: the shards the proposer placed. `None`: no distribution (a single
/// node puts every shard on itself from its own configuration; not in the first slice, findings.md L5).
pub open spec fn create_op_view(op: CreateCollectionOperation) -> Option<qm::Op> {
    match op.distribution {
        Some(d) => Some(qm::Op::CreateCollection { c: op.collection_name@, shards: dist_view(d.distribution@),
            auto: create_auto(op) }),
        None => None,
    }
}

/// A collection-metadata operation of the first slice, as the model's. Collection names resolve through aliases,
/// except for `DeleteCollection` (Qdrant: it must name the collection itself).
pub open spec fn meta_op_view(s: ClusterState, o: CollectionMetaOperations) -> Option<qm::Op> {
    match o {
        CollectionMetaOperations::CreateCollection(op) => create_op_view(op),
        CollectionMetaOperations::UpdateCollection(op) => update_op_view(s, op),
        CollectionMetaOperations::DeleteCollection(op) => Some(qm::Op::DeleteCollection { c: op.0@ }),
        CollectionMetaOperations::TransferShard(name, op) => transfer_op_view(s, name@, op),
        CollectionMetaOperations::SetShardReplicaState(op) => Some(set_op_view(s, op)),
        // [QD12-3]
        CollectionMetaOperations::Resharding(name, op) => Some(rs_op_view(resolve(s, name@)@, op)),
        _ => None,
    }
}

/// A committed operation of the first slice, as the model's (`None`: outside the slice).
pub open spec fn op_view(s: ClusterState, o: ConsensusOperations) -> Option<qm::Op> {
    match o {
        ConsensusOperations::CollectionMeta(m) => meta_op_view(s, *m),
        _ => None,
    }
}

/// All the premises the refinement takes, on an operation of the first slice.
pub open spec fn premises(s: ClusterState, op: qm::Op) -> bool {
    &&& op_premises(view(s), op)
    &&& op is RemoveReplica ==> cancellation_fixed(s)
    // [QD12-5e] before the cancellation fix, a deactivation does not abort the moves into the replica
    &&& touched_dead(view(s), op) ==> cancellation_fixed(s)
}

/// [QD12-5e] The operation deactivates a replica that takes part in a move.
pub open spec fn touched_dead(s: m::CState, op: qm::Op) -> bool {
    match op {
        qm::Op::SetReplicaState { c, shard, peer, state, from: _ } =>
            state is Dead && s.collections.contains_key(c) && qm::touched(s.collections[c], shard, peer),
        _ => false,
    }
}

/// A one-action plan that creates collection `name` with state `st`.
pub open spec fn creates(a: Action, name: Seq<char>, st: State) -> bool {
    match a {
        Action::CreateCollection { collection, state } => collection@ == name && *state == st,
        _ => false,
    }
}

/// `key` names a registered transfer that `(shard, peer)` takes part in.
pub open spec fn involving_key(st: State, key: ShardTransferKey, shard: ShardId, peer: PeerId) -> bool {
    exists|t: ShardTransfer| #[trigger] st.transfers@.contains(t) && spec_key(t) == key && transfer_view(t).involves(shard, peer)
}

/// The model's abort of a given transfer: its destination's copy discarded, its record removed.
pub open spec fn abort_with(coll: m::Coll, t: m::Transfer, skip: Option<(m::ShardId, m::PeerId)>) -> m::Coll {
    let c1 = qm::discard_dest(coll, t, skip);
    m::Coll { transfers: c1.transfers.filter(|x: m::Transfer| x.key() != t.key()), ..c1 }
}

/// The transfer operations of the first slice, as the model's, on the resolved collection.
pub open spec fn transfer_op_view(s: ClusterState, name: Seq<char>, op: ShardTransferOperations) -> Option<qm::Op> {
    let c = resolve(s, name)@;
    match op {
        ShardTransferOperations::Start(t) =>
            if ordinary(t) { Some(qm::Op::StartTransfer { c, t: transfer_view(t) }) } else { None },
        ShardTransferOperations::Finish(t) =>
            if ordinary(t) { Some(qm::Op::FinishTransfer { c, t: transfer_view(t) }) } else { None },
        ShardTransferOperations::Abort { transfer, reason: _ } =>
            if transfer.to_shard_id is None { Some(qm::Op::AbortTransfer { c, k: key_view(transfer) }) } else { None },
        _ => None,
    }
}

// [QD12-5] The operations with moves in scope

/// An operation on a move, as the model's, on the resolved collection.
pub open spec fn move_op_view(s: ClusterState, name: Seq<char>, op: ShardTransferOperations) -> Option<qm::Op> {
    let c = resolve(s, name)@;
    match op {
        ShardTransferOperations::Start(t) => if rmove(t) { Some(qm::Op::StartMove { c, mv: move_view(t) }) } else { None },
        ShardTransferOperations::Finish(t) => if rmove(t) { Some(qm::Op::FinishMove { c, mv: move_view(t) }) } else { None },
        ShardTransferOperations::Abort { transfer, reason: _ } =>
            if transfer.to_shard_id is Some { Some(qm::Op::AbortMove { c, mv: mkey_view(transfer) }) } else { None },
        _ => None,
    }
}

pub open spec fn meta_op_view_w(s: ClusterState, o: CollectionMetaOperations) -> Option<qm::Op> {
    match o {
        CollectionMetaOperations::TransferShard(name, op) => match move_op_view(s, name@, op) {
            Some(x) => Some(x),
            None => meta_op_view(s, o),
        },
        _ => meta_op_view(s, o),
    }
}

/// A committed operation as the model's, with moves in scope (`None`: outside).
pub open spec fn op_view_w(s: ClusterState, o: ConsensusOperations) -> Option<qm::Op> {
    match o {
        ConsensusOperations::CollectionMeta(m) => meta_op_view_w(s, *m),
        _ => None,
    }
}

/// The operations proved with moves registered: resharding and the moves themselves.
pub open spec fn wide_op(op: qm::Op) -> bool {
    op is StartResharding || op is CommitRead || op is CommitWrite || op is FinishResharding || op is AbortResharding
        || op is StartMove || op is FinishMove || op is AbortMove
}

/// The premises with moves in scope: the same ([QD12-5d] the first slice's operations no longer need a calm
/// state; `touch_free` is what is left of that).
pub open spec fn premises_w(s: ClusterState, op: qm::Op) -> bool {
    premises(s, op)
}

// ---------------------------------------------------------------------------------------------
// Lemmas
// ---------------------------------------------------------------------------------------------

/// Looking a collection up in the view by its name's characters finds the collection stored under the name.
pub proof fn lemma_collections_view(c: Map<String, State>, name: String)
    ensures
        collections_view(c).contains_key(name@) == c.contains_key(name),
        c.contains_key(name) ==> collections_view(c)[name@] == coll_view(c[name]),
{
    broadcast use crate::ports::qdrant::support_specs::group_string_keys;
    if c.contains_key(name) {
        assert(c.dom().map(|s: String| s@).contains(name@));
    }
    if collections_view(c).contains_key(name@) {
        let s = choose|s: String| c.dom().contains(s) && #[trigger] s@ == name@;
        assert(str_key(s@) == s && str_key(name@) == name);
    }
}

/// Two transfers in the slice with the same view are the same transfer.
pub proof fn lemma_transfer_view_injective(a: ShardTransfer, b: ShardTransfer)
    requires ordinary(a), ordinary(b), transfer_view(a) == transfer_view(b),
    ensures a == b,
{
    assert(a.method.unwrap() == b.method.unwrap()) by {
        assert(method_view(a.method.unwrap()) == method_view(b.method.unwrap()));
    }
}

/// The view commutes with updating one replica.
pub proof fn lemma_replicas_view_insert(r: Map<PeerId, ReplicaState>, p: PeerId, rs: ReplicaState)
    ensures replicas_view(r.insert(p, rs)) == replicas_view(r).insert(p, rstate_view(rs)),
{
    assert(replicas_view(r.insert(p, rs)) =~= replicas_view(r).insert(p, rstate_view(rs)));
}

/// The view commutes with removing one replica.
pub proof fn lemma_replicas_view_remove(r: Map<PeerId, ReplicaState>, p: PeerId)
    ensures replicas_view(r.remove(p)) == replicas_view(r).remove(p),
{
    assert(replicas_view(r.remove(p)) =~= replicas_view(r).remove(p));
}

/// The view commutes with updating one shard.
pub proof fn lemma_shards_view_insert(sh: Map<ShardId, ShardInfo>, k: ShardId, si: ShardInfo)
    ensures shards_view(sh.insert(k, si)) == shards_view(sh).insert(k, replicas_view(si.replicas@)),
{
    assert(shards_view(sh.insert(k, si)) =~= shards_view(sh).insert(k, replicas_view(si.replicas@)));
}

/// [QD12-2] The view commutes with dropping one shard.
pub proof fn lemma_shards_view_remove(sh: Map<ShardId, ShardInfo>, k: ShardId)
    ensures shards_view(sh.remove(k)) == shards_view(sh).remove(k),
{
    assert(shards_view(sh.remove(k)) =~= shards_view(sh).remove(k));
}

/// [QD12-2] Looking a key up in the view by its identifier finds the shards listed under the key.
pub proof fn lemma_keys_view(km: Map<ShardKey, std::collections::HashSet<ShardId>>, k: ShardKey)
    ensures
        keys_view(km).contains_key(skey_id(k)) == km.contains_key(k),
        km.contains_key(k) ==> keys_view(km)[skey_id(k)] == km[k]@,
{
    broadcast use crate::ports::qdrant::support_specs::axiom_skey;
    if km.contains_key(k) {
        assert(km.dom().map(|x: ShardKey| skey_id(x)).contains(skey_id(k)));
    }
    if keys_view(km).contains_key(skey_id(k)) {
        let x = choose|x: ShardKey| km.dom().contains(x) && #[trigger] skey_id(x) == skey_id(k);
        assert(skey_of(skey_id(x)) == x && skey_of(skey_id(k)) == k);
    }
}

/// [QD12-2] The view commutes with replacing one key's list.
pub proof fn lemma_keys_view_insert(old_m: Map<ShardKey, std::collections::HashSet<ShardId>>,
    new_m: Map<ShardKey, std::collections::HashSet<ShardId>>, k: ShardKey)
    requires
        new_m.dom() == old_m.dom().insert(k),
        forall|j: ShardKey| j != k && #[trigger] old_m.contains_key(j) ==> new_m[j] == old_m[j],
    ensures keys_view(new_m) == keys_view(old_m).insert(skey_id(k), new_m[k]@),
{
    broadcast use crate::ports::qdrant::support_specs::axiom_skey;
    let l = keys_view(new_m);
    let r = keys_view(old_m).insert(skey_id(k), new_m[k]@);
    assert forall|i: int| #[trigger] l.contains_key(i) == r.contains_key(i) by {
        if l.contains_key(i) {
            let x = choose|x: ShardKey| new_m.dom().contains(x) && #[trigger] skey_id(x) == i;
            if x != k { lemma_keys_view(old_m, x); }
        }
        if r.contains_key(i) && i != skey_id(k) {
            let x = choose|x: ShardKey| old_m.dom().contains(x) && #[trigger] skey_id(x) == i;
            assert(new_m.dom().contains(x));
            lemma_keys_view(new_m, x);
        }
        lemma_keys_view(new_m, k);
    }
    assert forall|i: int| #[trigger] l.contains_key(i) implies l[i] == r[i] by {
        let x = choose|x: ShardKey| new_m.dom().contains(x) && #[trigger] skey_id(x) == i;
        lemma_keys_view(new_m, x);
        if x != k {
            lemma_keys_view(old_m, x);
            assert(old_m.contains_key(x));
        }
    }
    assert(l =~= r);
}

/// The view commutes with updating one collection (by name).
pub proof fn lemma_collections_view_insert(c: Map<String, State>, name: String, st: State)
    ensures collections_view(c.insert(name, st)) == collections_view(c).insert(name@, coll_view(st)),
{
    broadcast use crate::ports::qdrant::support_specs::group_string_keys;
    let l = collections_view(c.insert(name, st));
    let r = collections_view(c).insert(name@, coll_view(st));
    assert forall|k: Seq<char>| #[trigger] l.contains_key(k) == r.contains_key(k) by {
        lemma_collections_view(c.insert(name, st), str_key(k));
        lemma_collections_view(c, str_key(k));
    }
    assert forall|k: Seq<char>| #[trigger] l.contains_key(k) implies l[k] == r[k] by {
        lemma_collections_view(c.insert(name, st), str_key(k));
        lemma_collections_view(c, str_key(k));
    }
    assert(l =~= r);
}

/// Storing back, under its name, a collection state with the same view changes nothing in the view.
pub proof fn lemma_collections_view_same(c: Map<String, State>, name: String, st: State)
    requires c.contains_key(name), coll_view(st) == coll_view(c[name]),
    ensures collections_view(c.insert(name, st)) == collections_view(c),
{
    lemma_collections_view_insert(c, name, st);
    lemma_collections_view(c, name);
    assert(collections_view(c).insert(name@, coll_view(st)) =~= collections_view(c));
}

/// The view commutes with dropping one collection (by name).
pub proof fn lemma_collections_view_remove(c: Map<String, State>, name: String)
    ensures collections_view(c.remove(name)) == collections_view(c).remove(name@),
{
    broadcast use crate::ports::qdrant::support_specs::group_string_keys;
    let l = collections_view(c.remove(name));
    let r = collections_view(c).remove(name@);
    assert forall|k: Seq<char>| #[trigger] l.contains_key(k) == r.contains_key(k) by {
        lemma_collections_view(c.remove(name), str_key(k));
        lemma_collections_view(c, str_key(k));
    }
    assert forall|k: Seq<char>| #[trigger] l.contains_key(k) implies l[k] == r[k] by {
        lemma_collections_view(c.remove(name), str_key(k));
        lemma_collections_view(c, str_key(k));
    }
    assert(l =~= r);
}

/// The view commutes with registering one transfer.
pub proof fn lemma_transfers_view_insert(ts: Set<ShardTransfer>, t: ShardTransfer)
    requires ordinary(t),
    ensures
        transfers_view(ts.insert(t)) == transfers_view(ts).insert(transfer_view(t)),
        moves_view(ts.insert(t)) == moves_view(ts), // [QD12-5]
{
    assert(moves_view(ts.insert(t)) =~= moves_view(ts)) by {
        assert(ts.insert(t).filter(|x: ShardTransfer| rmove(x)) =~= ts.filter(|x: ShardTransfer| rmove(x)));
    }
    assert(transfers_view(ts.insert(t)) =~= transfers_view(ts).insert(transfer_view(t))) by {
        assert forall|x: m::Transfer| #[trigger] transfers_view(ts.insert(t)).contains(x)
            implies transfers_view(ts).insert(transfer_view(t)).contains(x) by {
            lemma_view_pre(ts.insert(t), x);
            let y = view_pre(ts.insert(t), x);
            if y != t { assert(ts.filter(|z: ShardTransfer| ordinary(z)).contains(y)); }
        }
        assert forall|x: m::Transfer| #[trigger] transfers_view(ts).insert(transfer_view(t)).contains(x)
            implies transfers_view(ts.insert(t)).contains(x) by {
            if x != transfer_view(t) {
                lemma_view_pre(ts, x);
                let y = view_pre(ts, x);
                assert(ts.insert(t).filter(|z: ShardTransfer| ordinary(z)).contains(y));
            } else {
                assert(ts.insert(t).filter(|z: ShardTransfer| ordinary(z)).contains(t));
            }
        }
    }
}

/// The view commutes with unregistering the transfers named `key` (in the slice: no target shard).
pub proof fn lemma_transfers_view_filter(ts: Set<ShardTransfer>, key: ShardTransferKey)
    requires key.to_shard_id is None,
    ensures
        transfers_view(ts.filter(|t: ShardTransfer| spec_key(t) != key))
            == transfers_view(ts).filter(|x: m::Transfer| x.key() != key_view(key)),
        moves_view(ts.filter(|t: ShardTransfer| spec_key(t) != key)) == moves_view(ts), // [QD12-5]
{
    assert(moves_view(ts.filter(|t: ShardTransfer| spec_key(t) != key)) =~= moves_view(ts)) by {
        assert(ts.filter(|t: ShardTransfer| spec_key(t) != key).filter(|x: ShardTransfer| rmove(x))
            =~= ts.filter(|x: ShardTransfer| rmove(x)));
    }
    let l = transfers_view(ts.filter(|t: ShardTransfer| spec_key(t) != key));
    let r = transfers_view(ts).filter(|x: m::Transfer| x.key() != key_view(key));
    assert forall|x: m::Transfer| #[trigger] l.contains(x) implies r.contains(x) by {
        let f = ts.filter(|t: ShardTransfer| spec_key(t) != key);
        lemma_view_pre(f, x);
        let y = view_pre(f, x);
        assert(ts.filter(|z: ShardTransfer| ordinary(z)).contains(y));
    }
    assert forall|x: m::Transfer| #[trigger] r.contains(x) implies l.contains(x) by {
        lemma_view_pre(ts, x);
        let y = view_pre(ts, x);
        assert(ts.filter(|t: ShardTransfer| spec_key(t) != key).filter(|z: ShardTransfer| ordinary(z)).contains(y));
    }
    assert(l =~= r);
}

// ---------------------------------------------------------------------------------------------
// [QD3-3] Sequences of actions
// ---------------------------------------------------------------------------------------------

/// One more action, applied after the others.
pub proof fn lemma_apply_all_push(s: m::CState, acts: Seq<qa::Act>, a: qa::Act)
    ensures qa::apply_all(s, acts.push(a)) == qa::apply(qa::apply_all(s, acts), a),
{
    assert(acts.push(a).drop_last() =~= acts);
}

/// Two sequences of actions, one after the other.
pub proof fn lemma_apply_all_append(s: m::CState, a: Seq<qa::Act>, b: Seq<qa::Act>)
    ensures qa::apply_all(s, a + b) == qa::apply_all(qa::apply_all(s, a), b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_apply_all_append(s, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

/// Pushing an action in the slice: the sequence stays in the slice, and its view gains the action's view.
pub proof fn lemma_acts_push(s: m::CState, acts: Seq<Action>, a: Action)
    requires act_view(a) is Some,
    ensures
        in_slice(acts) ==> in_slice(acts.push(a)),
        acts_view(acts.push(a)) == acts_view(acts).push(act_view(a).unwrap()),
        qa::apply_all(s, acts_view(acts.push(a))) == qa::apply(qa::apply_all(s, acts_view(acts)), act_view(a).unwrap()),
{
    assert(acts_view(acts.push(a)) =~= acts_view(acts).push(act_view(a).unwrap()));
    lemma_apply_all_push(s, acts_view(acts), act_view(a).unwrap());
    if in_slice(acts) {
        assert forall|i: int| 0 <= i < acts.push(a).len() implies #[trigger] act_view(acts.push(a)[i]) is Some by {
            if i < acts.len() { assert(acts.push(a)[i] == acts[i]); }
        }
    }
}

/// Appending a sequence of actions in the slice.
pub proof fn lemma_acts_append(s: m::CState, a: Seq<Action>, b: Seq<Action>)
    ensures
        in_slice(a) && in_slice(b) ==> in_slice(a + b),
        acts_view(a + b) == acts_view(a) + acts_view(b),
        qa::apply_all(s, acts_view(a + b)) == qa::apply_all(qa::apply_all(s, acts_view(a)), acts_view(b)),
{
    assert(acts_view(a + b) =~= acts_view(a) + acts_view(b));
    lemma_apply_all_append(s, acts_view(a), acts_view(b));
    if in_slice(a) && in_slice(b) {
        assert forall|i: int| 0 <= i < (a + b).len() implies #[trigger] act_view((a + b)[i]) is Some by {
            if i < a.len() { assert((a + b)[i] == a[i]); } else { assert((a + b)[i] == b[i - a.len()]); }
        }
    }
}

/// The first `i + 1` actions: the first `i`, then the `i`-th.
pub proof fn lemma_acts_take(s: m::CState, acts: Seq<Action>, i: int)
    requires 0 <= i < acts.len(), act_view(acts[i]) is Some,
    ensures
        qa::apply_all(s, acts_view(acts.take(i + 1)))
            == qa::apply(qa::apply_all(s, acts_view(acts.take(i))), act_view(acts[i]).unwrap()),
{
    assert(acts.take(i + 1) =~= acts.take(i).push(acts[i]));
    lemma_acts_push(s, acts.take(i), acts[i]);
}

/// The model's state with one collection replaced, twice: the second wins.
pub proof fn lemma_on_coll_twice(s: m::CState, c: m::CId, a: m::Coll, b: m::Coll)
    ensures qa::on_coll(qa::on_coll(s, c, a), c, b) == qa::on_coll(s, c, b),
{
    assert(s.collections.insert(c, a).insert(c, b) =~= s.collections.insert(c, b));
}

/// Replacing a collection by itself changes nothing.
pub proof fn lemma_on_coll_same(s: m::CState, c: m::CId)
    requires s.collections.contains_key(c),
    ensures qa::on_coll(s, c, s.collections[c]) == s,
{
    assert(s.collections.insert(c, s.collections[c]) =~= s.collections);
}

/// Appended actions (`extend_vec`'s postcondition): the model applies them after the others.
pub proof fn lemma_extended(s: m::CState, before: Seq<Action>, after: Seq<Action>)
    requires
        before.len() <= after.len(),
        after == before + after.subrange(before.len() as int, after.len() as int),
    ensures
        in_slice(before) && in_slice(after.subrange(before.len() as int, after.len() as int)) ==> in_slice(after),
        qa::apply_all(s, acts_view(after)) == qa::apply_all(qa::apply_all(s, acts_view(before)),
            acts_view(after.subrange(before.len() as int, after.len() as int))),
{
    lemma_acts_append(s, before, after.subrange(before.len() as int, after.len() as int));
}

/// Unregistering the transfers named `k` from a collection the actions so far set to `c2`.
pub proof fn lemma_unregister_end(g0: m::CState, c: m::CId, c2: m::Coll, g: m::CState, kv: m::TKey, k2: m::TKey)
    requires g == qa::on_coll(g0, c, c2), kv == k2,
    ensures
        qa::apply(g, qa::Act::UnregisterTransfer { c, k: kv })
            == qa::on_coll(g0, c, m::Coll { transfers: c2.transfers.filter(|x: m::Transfer| x.key() != k2), ..c2 }),
{
    assert(g.collections.contains_key(c) && g.collections[c] == c2);
    assert(c2.transfers.filter(|x: m::Transfer| x.key() != kv) =~= c2.transfers.filter(|x: m::Transfer| x.key() != k2));
    lemma_on_coll_twice(g0, c, c2, m::Coll { transfers: c2.transfers.filter(|x: m::Transfer| x.key() != k2), ..c2 });
}

/// A transfer that conflicts with no registered one, under a name not registered: neither of its peers takes part
/// in a registered transfer of its shard.
pub proof fn lemma_not_involved(st: State, t: ShardTransfer, p: PeerId)
    requires
        forall|e: ShardTransfer| #[trigger] st.transfers@.contains(e) ==> !conflicts(e, t),
        !m::has_key(coll_view(st), transfer_view(t).key()),
        p == t.from || p == t.to,
    ensures !qm::involved(coll_view(st), t.shard_id, p),
{
    if qm::involved(coll_view(st), t.shard_id, p) {
        let x = choose|x: m::Transfer| #[trigger] coll_view(st).transfers.contains(x) && x.involves(t.shard_id, p);
        lemma_view_pre(st.transfers@, x);
        let e = view_pre(st.transfers@, x);
        assert(!conflicts(e, t));
        assert(spec_key(e) == spec_key(t));
        assert(x.key() == transfer_view(t).key());
        assert(coll_view(st).transfers.contains(x) && x.key() == transfer_view(t).key());
    }
}

/// An empty sequence of actions is in the slice and changes nothing.
pub proof fn lemma_acts_empty(s: m::CState, acts: Seq<Action>)
    requires acts.len() == 0,
    ensures in_slice(acts), qa::apply_all(s, acts_view(acts)) == s,
{
    assert(acts_view(acts).len() == 0);
}

/// One pushed action: the step from `before` to `after` (`Vec::push`'s postcondition) in the model; also the
/// state-changing actions so far (`replay.rs`, `strip`) and whether aliases and peers stay untouched (QD4-2).
pub proof fn lemma_pushed(s: m::CState, before: Seq<Action>, after: Seq<Action>, a: Action)
    requires after == before.push(a), act_view(a) is Some,
    ensures
        in_slice(before) ==> in_slice(after),
        qa::apply_all(s, acts_view(after)) == qa::apply(qa::apply_all(s, acts_view(before)), act_view(a).unwrap()),
        crate::ports::qdrant::replay::strip(acts_view(after)) == if act_view(a).unwrap() is Local {
            crate::ports::qdrant::replay::strip(acts_view(before))
        } else {
            crate::ports::qdrant::replay::strip(acts_view(before)).push(act_view(a).unwrap())
        },
        crate::ports::qdrant::replay::keeps_aliases_and_peers(before)
            && !(a is UpdateAliases || a is AddPeer || a is RemovePeer || a is SetPeerMetadata)
            ==> crate::ports::qdrant::replay::keeps_aliases_and_peers(after),
{
    lemma_acts_push(s, before, a);
    crate::ports::qdrant::replay::lemma_pushed_strip(before, after, a);
    if crate::ports::qdrant::replay::keeps_aliases_and_peers(before)
        && !(a is UpdateAliases || a is AddPeer || a is RemovePeer || a is SetPeerMetadata) {
        crate::ports::qdrant::replay::lemma_keeps_push(before, after, a);
    }
}

/// One transfer per name: two registered transfers with the same name are the same.
pub proof fn lemma_key_unique(coll: m::Coll, t: m::Transfer, u: m::Transfer)
    requires qs::coll_transfers_ok(coll), coll.transfers.contains(t), coll.transfers.contains(u), t.key() == u.key(),
    ensures t == u,
{
    if t != u {
        assert(t.from != u.from);
    }
}

/// The model's abort by name is the abort of the registered transfer of that name.
pub proof fn lemma_abort_with(coll: m::Coll, t: m::Transfer, skip: Option<(m::ShardId, m::PeerId)>)
    requires qs::coll_transfers_ok(coll), coll.transfers.contains(t),
    ensures
        m::has_key(coll, t.key()),
        qm::transfer_of(coll, t.key()) == t,
        qm::abort(coll, t.key(), skip) == abort_with(coll, t, skip),
{
    assert(coll.transfers.contains(t) && t.key() == t.key());
    let u = qm::transfer_of(coll, t.key());
    lemma_key_unique(coll, t, u);
}

/// A registered transfer of the code is registered in the view, under the view of its key.
pub proof fn lemma_transfer_in_view(st: State, t: ShardTransfer)
    requires st.transfers@.contains(t), ordinary(t),
    ensures
        coll_view(st).transfers.contains(transfer_view(t)),
        transfer_view(t).key() == key_view(spec_key(t)),
        m::has_key(coll_view(st), key_view(spec_key(t))),
{
    assert(st.transfers@.filter(|z: ShardTransfer| ordinary(z)).contains(t));
    assert(transfers_view(st.transfers@).contains(transfer_view(t)));
    let coll = coll_view(st);
    assert(coll.transfers.contains(transfer_view(t)) && transfer_view(t).key() == key_view(spec_key(t)));
}

/// A name is registered in the code exactly when it is in the view (the slice's transfers have no target shard).
pub proof fn lemma_registered_key(st: State, k: ShardTransferKey)
    requires coll_gate_w(st), k.to_shard_id is None,
    ensures
        (exists|e: ShardTransfer| #[trigger] st.transfers@.contains(e) && spec_key(e) == k)
            <==> m::has_key(coll_view(st), key_view(k)),
{
    if exists|e: ShardTransfer| #[trigger] st.transfers@.contains(e) && spec_key(e) == k {
        let e = choose|e: ShardTransfer| #[trigger] st.transfers@.contains(e) && spec_key(e) == k;
        lemma_transfer_in_view(st, e);
        assert(coll_view(st).transfers.contains(transfer_view(e)) && transfer_view(e).key() == key_view(k));
    }
    if m::has_key(coll_view(st), key_view(k)) {
        let x = choose|x: m::Transfer| #[trigger] coll_view(st).transfers.contains(x) && x.key() == key_view(k);
        lemma_view_pre(st.transfers@, x);
        let e = view_pre(st.transfers@, x);
        assert(spec_key(e) == k);
    }
}

/// The view's collection `c@` is the view of collection `c`.
pub proof fn lemma_view_coll(s: ClusterState, c: String)
    requires s.collections@.contains_key(c),
    ensures
        view(s).collections.contains_key(c@),
        view(s).collections[c@] == coll_view(s.collections@[c]),
{
    lemma_collections_view(s.collections@, c);
}

/// An operation on an existing collection: the collection's step is the model's step.
pub proof fn lemma_coll_refines(s: ClusterState, c: String, op: qm::Op, acts: Seq<Action>)
    requires
        s.collections@.contains_key(c),
        qm::op_coll(op) == c@,
        !(op is CreateCollection), !(op is DeleteCollection),
        coll_refines(s, c, op, acts),
    ensures refines(s, op, acts),
{
    lemma_view_coll(s, c);
}

/// [QD12-5f] `coll_refines` in the wide scope.
pub open spec fn coll_refines_w(s: ClusterState, c: String, op: qm::Op, acts: Seq<Action>) -> bool {
    let coll = coll_view(s.collections@[c]);
    &&& in_slice_w(acts)
    &&& qm::coll_step(view(s), coll, op) is Some
    &&& qa::apply_all(view(s), acts_view_w(acts)) == qa::on_coll(view(s), c@, qm::coll_step(view(s), coll, op).unwrap())
}

/// [QD12-5f] One pushed action in the wide scope (as `lemma_pushed`).
pub proof fn lemma_pushed_w(s: m::CState, before: Seq<Action>, after: Seq<Action>, a: Action)
    requires after == before.push(a), act_view_w(a) is Some,
    ensures
        in_slice_w(before) ==> in_slice_w(after),
        qa::apply_all(s, acts_view_w(after)) == qa::apply(qa::apply_all(s, acts_view_w(before)), act_view_w(a).unwrap()),
{
    assert(acts_view_w(after) =~= acts_view_w(before).push(act_view_w(a).unwrap()));
    lemma_apply_all_push(s, acts_view_w(before), act_view_w(a).unwrap());
    if in_slice_w(before) {
        assert forall|i: int| 0 <= i < after.len() implies #[trigger] act_view_w(after[i]) is Some by {
            if i < before.len() { assert(after[i] == before[i]); }
        }
    }
}

/// [QD12-5d] The same in the wide scope.
pub proof fn lemma_coll_refines_w(s: ClusterState, c: String, op: qm::Op, acts: Seq<Action>)
    requires
        s.collections@.contains_key(c),
        qm::op_coll(op) == c@,
        !(op is CreateCollection), !(op is DeleteCollection),
        in_slice_w(acts),
        qm::coll_step(view(s), coll_view(s.collections@[c]), op) is Some,
        qa::apply_all(view(s), acts_view_w(acts))
            == qa::on_coll(view(s), c@, qm::coll_step(view(s), coll_view(s.collections@[c]), op).unwrap()),
    ensures refines_w(s, op, acts),
{
    lemma_view_coll(s, c);
}

/// The model's abort, seen as the operation: accepted when the name is registered and no shard loses its source.
pub proof fn lemma_abort_refines(s: ClusterState, c: String, key: ShardTransferKey)
    requires
        s.collections@.contains_key(c), gate_w(s), qs::inv(view(s)), key.to_shard_id is None,
        k1_free(view(s), qm::Op::AbortTransfer { c: c@, k: key_view(key) }),
    ensures
        qs::coll_transfers_ok(coll_view(s.collections@[c])),
        forall|acts: Seq<Action>|
            (exists|t: ShardTransfer| #[trigger] s.collections@[c].transfers@.contains(t) && spec_key(t) == key)
            && in_slice(acts)
            && qa::apply_all(view(s), acts_view(acts))
                == qa::on_coll(view(s), c@, qm::abort(coll_view(s.collections@[c]), key_view(key), None))
            ==> #[trigger] refines(s, qm::Op::AbortTransfer { c: c@, k: key_view(key) }, acts),
{
    lemma_view_coll(s, c);
    assert(qs::coll_transfers_ok(view(s).collections[c@]));
    assert forall|acts: Seq<Action>|
        (exists|t: ShardTransfer| #[trigger] s.collections@[c].transfers@.contains(t) && spec_key(t) == key)
        && in_slice(acts)
        && qa::apply_all(view(s), acts_view(acts))
            == qa::on_coll(view(s), c@, qm::abort(coll_view(s.collections@[c]), key_view(key), None))
        implies #[trigger] refines(s, qm::Op::AbortTransfer { c: c@, k: key_view(key) }, acts) by {
        let t = choose|t: ShardTransfer| #[trigger] s.collections@[c].transfers@.contains(t) && spec_key(t) == key;
        lemma_transfer_in_view(s.collections@[c], t);
    }
}

/// For a transfer of the slice, both filters (the removal's with the fix) select the transfers the replica takes part
/// in.
pub proof fn lemma_filters(t: ShardTransfer, peer: PeerId, shard: ShardId, fixed: bool)
    requires ordinary(t),
    ensures
        replica_filter(t, peer, shard, fixed) == transfer_view(t).involves(shard, peer),
        removed_replica_filter(t, peer, shard, true) == transfer_view(t).involves(shard, peer),
{
}

/// Two registered transfers that `(shard, peer)` takes part in are the same.
pub proof fn lemma_involving_unique(coll: m::Coll, x: m::Transfer, y: m::Transfer, shard: ShardId, peer: PeerId)
    requires
        qs::coll_transfers_ok(coll), coll.transfers.contains(x), coll.transfers.contains(y),
        x.involves(shard, peer), y.involves(shard, peer),
    ensures x == y,
{
    if x != y {
        assert(x.from != y.from && x.from != y.to && x.to != y.from && x.to != y.to);
    }
}

/// The first abort of a replica's transfers: it is the model's `abort_involving`, and leaves no transfer the replica
/// takes part in.
pub proof fn lemma_first_abort(st: State, shard: ShardId, peer: PeerId, key: ShardTransferKey, skip: Option<(ShardId, PeerId)>)
    requires coll_gate_at(st, shard, peer), qs::coll_transfers_ok(coll_view(st)), involving_key(st, key, shard, peer),
    ensures
        qm::involved(coll_view(st), shard, peer),
        qm::abort(coll_view(st), key_view(key), skip) == qm::abort_involving(coll_view(st), shard, peer, skip),
        !qm::involved(qm::abort(coll_view(st), key_view(key), skip), shard, peer),
        qm::transfer_of(coll_view(st), key_view(key)) == qm::involving(coll_view(st), shard, peer), // [QD4-2]
{
    let coll = coll_view(st);
    let t = choose|t: ShardTransfer| #[trigger] st.transfers@.contains(t) && spec_key(t) == key && transfer_view(t).involves(shard, peer);
    let tv = transfer_view(t);
    lemma_at(st, shard, peer);
    lemma_transfer_in_view(st, t);
    assert(coll.transfers.contains(tv) && tv.involves(shard, peer));
    let x = qm::involving(coll, shard, peer);
    lemma_involving_unique(coll, x, tv, shard, peer);
    lemma_abort_with(coll, tv, skip);
    let after = qm::abort(coll, key_view(key), skip);
    if qm::involved(after, shard, peer) {
        let y = choose|y: m::Transfer| #[trigger] after.transfers.contains(y) && y.involves(shard, peer);
        assert(coll.transfers.contains(y));
        lemma_involving_unique(coll, y, tv, shard, peer);
    }
}

/// After the first abort, no later key of the list names a registered transfer.
pub proof fn lemma_no_second(now: State, st: State, shard: ShardId, peer: PeerId, key: ShardTransferKey)
    requires
        coll_gate_w(now), coll_gate_at(st, shard, peer),
        involving_key(st, key, shard, peer),
        !qm::involved(coll_view(now), shard, peer),
        exists|u: ShardTransfer| #[trigger] now.transfers@.contains(u) && spec_key(u) == key,
    ensures false,
{
    let t = choose|t: ShardTransfer| #[trigger] st.transfers@.contains(t) && spec_key(t) == key && transfer_view(t).involves(shard, peer);
    lemma_at(st, shard, peer);
    let u = choose|u: ShardTransfer| #[trigger] now.transfers@.contains(u) && spec_key(u) == key;
    assert(ordinary(u)); // the name has no target shard
    lemma_transfer_in_view(now, u);
    assert(transfer_view(u).involves(shard, peer));
    assert(coll_view(now).transfers.contains(transfer_view(u)) && transfer_view(u).involves(shard, peer));
}

/// No listed key: the replica takes part in no registered transfer.
pub proof fn lemma_none_involved(st: State, shard: ShardId, peer: PeerId, keys: Seq<ShardTransferKey>)
    requires
        keys.len() == 0,
        forall|t: ShardTransfer| #[trigger] st.transfers@.contains(t) && transfer_view(t).involves(shard, peer)
            ==> keys.contains(spec_key(t)),
    ensures !qm::involved(coll_view(st), shard, peer),
{
    if qm::involved(coll_view(st), shard, peer) {
        let x = choose|x: m::Transfer| #[trigger] coll_view(st).transfers.contains(x) && x.involves(shard, peer);
        lemma_view_pre(st.transfers@, x);
        let t = view_pre(st.transfers@, x);
        assert(keys.contains(spec_key(t)));
    }
}

/// A new collection's state, as `plan_create_collection` builds it, is the model's new collection.
pub proof fn lemma_new_coll(st: State, d: Seq<(ShardId, Vec<PeerId>)>)
    requires
        st.shards@.dom() == dist_view(d).dom(),
        forall|sh: ShardId| #[trigger] st.shards@.contains_key(sh) ==> st.shards@[sh].replicas@.dom() == dist_view(d)[sh],
        forall|sh: ShardId, p: PeerId| #![trigger st.shards@[sh].replicas@[p]]
            st.shards@.contains_key(sh) && st.shards@[sh].replicas@.contains_key(p)
                ==> st.shards@[sh].replicas@[p] == ReplicaState::Initializing,
        st.transfers@ == Set::<ShardTransfer>::empty(),
        st.resharding is None,
        st.shards_key_mapping.shard_key_to_shard_ids@ == Map::<ShardKey, std::collections::HashSet<ShardId>>::empty(), // [QD12-2]
    ensures coll_gate(st), coll_view(st) == qm::new_coll(dist_view(d), auto(st)),
{
    assert(keys_view(st.shards_key_mapping.shard_key_to_shard_ids@) =~= Map::<m::SKey, Set<ShardId>>::empty());
    let dv = dist_view(d);
    let l = shards_view(st.shards@);
    let r = qm::new_coll(dv, auto(st)).shards;
    assert forall|sh: ShardId| #[trigger] l.contains_key(sh) implies l[sh] == r[sh] by {
        let a = replicas_view(st.shards@[sh].replicas@);
        let b = r[sh];
        assert forall|p: PeerId| #[trigger] a.contains_key(p) implies a[p] == b[p] by {
            assert(st.shards@[sh].replicas@[p] == ReplicaState::Initializing);
        }
        assert(a =~= b);
    }
    assert(l =~= r);
    assert(transfers_view(st.transfers@) =~= Set::<m::Transfer>::empty());
    assert(moves_view(st.transfers@) =~= Set::<m::Move>::empty()); // [QD12-5]
}

/// Creating a collection: a one-action plan whose state is the model's new collection refines the model's step.
pub proof fn lemma_create_refines(s: ClusterState, name: String, st: State, op: qm::Op)
    requires
        !s.collections@.contains_key(name),
        coll_gate(st),
        op is CreateCollection,
        op->CreateCollection_c == name@,
        coll_view(st) == qm::new_coll(op->CreateCollection_shards, op->CreateCollection_auto),
        op_wf(op),
    ensures
        forall|acts: Seq<Action>| acts.len() == 1 && creates(acts[0], name@, st) ==> #[trigger] refines(s, op, acts),
{
    lemma_collections_view(s.collections@, name);
    assert forall|acts: Seq<Action>| acts.len() == 1 && creates(acts[0], name@, st) implies #[trigger] refines(s, op, acts) by {
        assert(acts =~= Seq::<Action>::empty().push(acts[0]));
        lemma_acts_empty(view(s), Seq::<Action>::empty());
        lemma_acts_push(view(s), Seq::<Action>::empty(), acts[0]);
    }
}

/// [QD4-1] P2 at the code: an accepted plan that refines the model's step executes to a state whose view satisfies
/// P2. With `ConsensusStateMachine::plan`'s and `apply_actions`' contracts, every committed operation of the first
/// slice, under the premises, keeps P2 of the cached state.
pub proof fn theorem_plan_keeps_p2(s: ClusterState, op: qm::Op, acts: Seq<Action>)
    requires qs::inv(view(s)), refines(s, op, acts),
    ensures qs::inv(qa::apply_all(view(s), acts_view(acts))),
{
    crate::protocol::Qdrant::p2::theorem_p2_step(view(s), op);
}

/// [QD4-2] No two registered ordinary transfers of a collection share a name.
pub proof fn lemma_code_keys_unique(st: State)
    requires qs::coll_transfers_ok(coll_view(st)),
    ensures
        forall|t1: ShardTransfer, t2: ShardTransfer| #![trigger st.transfers@.contains(t1), st.transfers@.contains(t2)]
            st.transfers@.contains(t1) && st.transfers@.contains(t2) && ordinary(t1) && ordinary(t2)
                && spec_key(t1) == spec_key(t2) ==> t1 == t2,
{
    assert forall|t1: ShardTransfer, t2: ShardTransfer| #![trigger st.transfers@.contains(t1), st.transfers@.contains(t2)]
        st.transfers@.contains(t1) && st.transfers@.contains(t2) && ordinary(t1) && ordinary(t2)
            && spec_key(t1) == spec_key(t2) implies t1 == t2 by {
        lemma_transfer_in_view(st, t1);
        lemma_transfer_in_view(st, t2);
        lemma_key_unique(coll_view(st), transfer_view(t1), transfer_view(t2));
        lemma_transfer_view_injective(t1, t2);
    }
}

/// [QD4-2] The keys of the transfers a replica takes part in, without repeats, are at most one.
pub proof fn lemma_list_short(st: State, shard: ShardId, peer: PeerId, keys: Seq<ShardTransferKey>, fixed: bool)
    requires
        coll_gate_at(st, shard, peer), qs::coll_transfers_ok(coll_view(st)), keys.no_duplicates(),
        forall|i: int| #![trigger keys[i]] 0 <= i < keys.len()
            ==> crate::ports::qdrant::support_specs::replica_key(st.transfers@, keys[i], peer, shard, fixed),
    ensures keys.len() <= 1,
{
    lemma_at(st, shard, peer);
    if keys.len() >= 2 {
        assert(crate::ports::qdrant::support_specs::replica_key(st.transfers@, keys[0], peer, shard, fixed));
        assert(crate::ports::qdrant::support_specs::replica_key(st.transfers@, keys[1], peer, shard, fixed));
        let t0 = choose|t: ShardTransfer| #[trigger] st.transfers@.contains(t) && spec_key(t) == keys[0]
            && replica_filter(t, peer, shard, fixed);
        let t1 = choose|t: ShardTransfer| #[trigger] st.transfers@.contains(t) && spec_key(t) == keys[1]
            && replica_filter(t, peer, shard, fixed);
        lemma_filters(t0, peer, shard, fixed);
        lemma_filters(t1, peer, shard, fixed);
        lemma_transfer_in_view(st, t0);
        lemma_transfer_in_view(st, t1);
        lemma_involving_unique(coll_view(st), transfer_view(t0), transfer_view(t1), shard, peer);
        lemma_transfer_view_injective(t0, t1);
        assert(keys[0] == keys[1]);
    }
}

// ---------------------------------------------------------------------------------------------
// [QD5a] What the host compares between its cached state and storage
// ---------------------------------------------------------------------------------------------

/// The part of a cluster state the host's theorem compares between the cached state and storage: the model's view,
/// the aliases (operations name collections through them, `resolve`), and the peers with their metadata (the premise
/// on the cancellation fix reads them, `cancellation_fixed`).
pub type HView = (m::CState, Map<String, CollectionId>, Map<PeerId, Uri>, Map<PeerId, PeerMetadata>);

pub open spec fn hview(s: ClusterState) -> HView {
    (
        view(s),   // [code] the model's view (`view`)
        s.aliases.0@,   // [code]
        s.peer_address_by_id@,   // [code]
        s.peer_metadata_by_id@,   // [code]
    )
}

/// One action on the aliases: only `UpdateAliases` changes them.
pub open spec fn alias_step(al: Map<String, CollectionId>, a: Action) -> Map<String, CollectionId> {
    match a {
        Action::UpdateAliases { set, remove } => spec_update_aliases(al, remove, set),
        _ => al,
    }
}

/// One action of the first slice on the peers' metadata: only `SetPeerMetadata` changes it (`AddPeer` and
/// `RemovePeer` are outside the slice).
pub open spec fn metadata_step(md: Map<PeerId, PeerMetadata>, a: Action) -> Map<PeerId, PeerMetadata> {
    match a {
        Action::SetPeerMetadata { peer_id, metadata } => md.insert(peer_id, metadata),
        _ => md,
    }
}

/// One action of the first slice on the compared part (the peers' addresses change only outside the slice).
pub open spec fn hstep(h: HView, a: Action) -> HView {
    (qa::apply(h.0, act_view_w(a).unwrap()), alias_step(h.1, a), h.2, metadata_step(h.3, a))
}

/// Actions of the first slice, in order, on the compared part.
pub open spec fn hsteps(h: HView, acts: Seq<Action>) -> HView
    decreases acts.len(),
{
    if acts.len() == 0 { h } else { hstep(hsteps(h, acts.drop_last()), acts.last()) }
}

/// One more action.
pub proof fn lemma_hsteps_take(h: HView, acts: Seq<Action>, i: int)
    requires 0 <= i < acts.len(),
    ensures hsteps(h, acts.take(i + 1)) == hstep(hsteps(h, acts.take(i)), acts[i]),
{
    assert(acts.take(i + 1).drop_last() =~= acts.take(i));
}

/// The model's part of `hsteps` is `apply_all`.
pub proof fn lemma_hsteps_view(h: HView, acts: Seq<Action>)
    requires in_slice_w(acts),
    ensures hsteps(h, acts).0 == qa::apply_all(h.0, acts_view_w(acts)),
    decreases acts.len(),
{
    if acts.len() > 0 {
        let d = acts.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies #[trigger] act_view_w(d[i]) is Some by {
            assert(d[i] == acts[i]);
        }
        lemma_hsteps_view(h, d);
        assert(acts_view_w(acts).drop_last() =~= acts_view_w(d));
        assert(act_view_w(acts[acts.len() - 1]) is Some);
    }
}

/// A state that agrees with another on the compared part names the same operations, takes the same premises, and
/// refines the same plans.
pub proof fn lemma_same_hview(c: ClusterState, s: ClusterState, o: ConsensusOperations, op: qm::Op, acts: Seq<Action>)
    requires hview(c) == hview(s),
    ensures
        op_view(c, o) == op_view(s, o),
        premises(c, op) == premises(s, op),
        refines(c, op, acts) == refines(s, op, acts),
        // [QD12-5] and in the wide scope
        op_view_w(c, o) == op_view_w(s, o),
        premises_w(c, op) == premises_w(s, op),
        refines_w(c, op, acts) == refines_w(s, op, acts),
{
    assert(forall|name: Seq<char>| resolve(c, name) == resolve(s, name));
}

// ---------------------------------------------------------------------------------------------
// [QD5a-3] Operations the model does not see
// ---------------------------------------------------------------------------------------------

/// Every action is `Local`: the model sees none of them.
pub open spec fn all_local(acts: Seq<Action>) -> bool {
    forall|i: int| 0 <= i < acts.len() ==> #[trigger] act_view(acts[i]) == Some(qa::Act::Local)
}

/// Local actions are in the slice and change nothing the model sees; so does any prefix of them.
pub proof fn lemma_all_local(s: m::CState, acts: Seq<Action>, k: int)
    requires all_local(acts), 0 <= k <= acts.len(),
    ensures in_slice(acts), in_slice(acts.take(k)), qa::apply_all(s, acts_view(acts.take(k))) == s,
    decreases k,
{
    assert forall|i: int| 0 <= i < acts.take(k).len() implies #[trigger] act_view(acts.take(k)[i]) is Some by {
        assert(acts.take(k)[i] == acts[i]);
    }
    if k > 0 {
        lemma_all_local(s, acts, k - 1);
        assert(acts.take(k).drop_last() =~= acts.take(k - 1));
        assert(acts_view(acts.take(k)).drop_last() =~= acts_view(acts.take(k - 1)));
        assert(act_view(acts[k - 1]) == Some(qa::Act::Local));
        assert(acts.take(k)[k - 1] == acts[k - 1]);
    }
}

/// Collection-metadata operations whose plans are all local: aliases, payload indexes, named vectors, a collection's
/// configuration (an update with no replica change), `Nop`.
pub open spec fn meta_local_op(o: CollectionMetaOperations) -> bool {
    o is Nop || o is ChangeAliases || o is CreatePayloadIndex || o is DropPayloadIndex || o is CreateNamedVector
        || o is DeleteNamedVector || (o is UpdateCollection && o->UpdateCollection_0.shard_replica_changes is None)
}

/// One more local action, an `UpdateCollectionConfig`.
pub proof fn lemma_local_push(before: Seq<Action>, after: Seq<Action>, a: Action)
    requires all_local(before), after == before.push(a), a is UpdateCollectionConfig,
    ensures all_local(after),
{
    assert forall|j: int| 0 <= j < after.len() implies #[trigger] act_view(after[j]) == Some(qa::Act::Local) by {
        if j < before.len() { assert(after[j] == before[j]); }
    }
}

/// Committed operations whose plans are all local: those, and the peers' metadata, the cluster's metadata and the
/// quota.
pub open spec fn local_op(o: ConsensusOperations) -> bool {
    match o {
        ConsensusOperations::CollectionMeta(mo) => meta_local_op(*mo),
        ConsensusOperations::UpdatePeerMetadata { .. } | ConsensusOperations::UpdateClusterMetadata { .. }
        | ConsensusOperations::SetQuotaConfig(..) => true,
        _ => false,
    }
}

// ---------------------------------------------------------------------------------------------
// [QD5c-3] The compared part, action by action
// ---------------------------------------------------------------------------------------------

/// The aliases after the actions (only `UpdateAliases` changes them).
pub open spec fn aliases_after(al: Map<String, CollectionId>, acts: Seq<Action>) -> Map<String, CollectionId>
    decreases acts.len(),
{
    if acts.len() == 0 { al } else { alias_step(aliases_after(al, acts.drop_last()), acts.last()) }
}

/// The peers' metadata after the actions (only `SetPeerMetadata` changes it).
pub open spec fn metadata_after(md: Map<PeerId, PeerMetadata>, acts: Seq<Action>) -> Map<PeerId, PeerMetadata>
    decreases acts.len(),
{
    if acts.len() == 0 { md } else { metadata_step(metadata_after(md, acts.drop_last()), acts.last()) }
}

/// [QT19] What `plan_change_aliases` (trusted) returns: a function of the aliases, the collections' names and the
/// operation.
pub uninterp spec fn spec_plan_change_aliases(aliases: Map<String, CollectionId>, names: Set<String>,
    op: ChangeAliasesOperation) -> StorageResult<Vec<Action>>;

/// `hsteps`, part by part.
pub proof fn lemma_hsteps_parts(h: HView, acts: Seq<Action>)
    ensures
        hsteps(h, acts).1 == aliases_after(h.1, acts),
        hsteps(h, acts).2 == h.2,
        hsteps(h, acts).3 == metadata_after(h.3, acts),
    decreases acts.len(),
{
    if acts.len() > 0 {
        lemma_hsteps_parts(h, acts.drop_last());
    }
}

/// Actions that touch neither the aliases nor the peers leave both folds where they were.
pub proof fn lemma_after_keeps(al: Map<String, CollectionId>, md: Map<PeerId, PeerMetadata>, acts: Seq<Action>)
    requires forall|i: int| 0 <= i < acts.len() ==> !(#[trigger] acts[i] is UpdateAliases || acts[i] is SetPeerMetadata),
    ensures aliases_after(al, acts) == al, metadata_after(md, acts) == md,
    decreases acts.len(),
{
    if acts.len() > 0 {
        let d = acts.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies !(#[trigger] d[i] is UpdateAliases || d[i] is SetPeerMetadata) by {
            assert(d[i] == acts[i]);
        }
        lemma_after_keeps(al, md, d);
        assert(!(acts[acts.len() - 1] is UpdateAliases || acts[acts.len() - 1] is SetPeerMetadata));
    }
}

} // verus!
