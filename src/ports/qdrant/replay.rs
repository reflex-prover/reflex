//! [QD4-2] P1, replay safety, at the code (roadmap.md QD4, spec.md §3). Qdrant's own property test
//! `replay_after_crash_converges` (`consensus_state_machine/tests/replay.rs`), verified for every input of the first
//! slice: plan an operation, execute its actions up to a crash, plan it again on the state the crash left, and execute
//! the replay. The replay reaches the state the uncrashed plan reaches, or it is rejected and the crash had reached
//! that state already. States are compared through the view (`couple.rs`). Port-owned.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::protocol::Qdrant::types as m;
use crate::protocol::Qdrant::actions as qa;
use crate::ports::qdrant::couple::*;
use crate::ports::qdrant::csm::action::Action;
use crate::ports::qdrant::csm::state::ClusterState;
use crate::ports::qdrant::csm::NodeContext;
use crate::ports::qdrant::support_specs::{str_key, dist_view};
use crate::ports::qdrant::ops::UpdateCollectionOperation;
use crate::ports::qdrant::deps::*;
use crate::ports::qdrant::ops::*;

verus! {

// ---------------------------------------------------------------------------------------------
// The actions that change the model's state
// ---------------------------------------------------------------------------------------------

/// The actions that change the model's state, in order (the `Local` ones dropped).
pub open spec fn strip(acts: Seq<qa::Act>) -> Seq<qa::Act>
    decreases acts.len(),
{
    if acts.len() == 0 {
        Seq::empty()
    } else if acts.last() is Local {
        strip(acts.drop_last())
    } else {
        strip(acts.drop_last()).push(acts.last())
    }
}

/// Dropping the `Local` actions changes nothing the model sees.
pub proof fn lemma_strip_apply(s: m::CState, acts: Seq<qa::Act>)
    ensures qa::apply_all(s, acts) == qa::apply_all(s, strip(acts)),
    decreases acts.len(),
{
    if acts.len() > 0 {
        lemma_strip_apply(s, acts.drop_last());
        if !(acts.last() is Local) {
            lemma_apply_all_push(s, strip(acts.drop_last()), acts.last());
        }
    }
}

/// One more action.
pub proof fn lemma_strip_push(acts: Seq<qa::Act>, a: qa::Act)
    ensures strip(acts.push(a)) == if a is Local { strip(acts) } else { strip(acts).push(a) },
{
    assert(acts.push(a).drop_last() =~= acts);
}

/// The state-changing actions of a prefix are a prefix of the state-changing actions.
pub proof fn lemma_strip_prefix(acts: Seq<qa::Act>, k: int)
    requires 0 <= k <= acts.len(),
    ensures
        strip(acts.take(k)).len() <= strip(acts).len(),
        strip(acts.take(k)) == strip(acts).take(strip(acts.take(k)).len() as int),
    decreases acts.len(),
{
    if k == acts.len() {
        assert(acts.take(k) =~= acts);
        assert(strip(acts).take(strip(acts).len() as int) =~= strip(acts));
    } else {
        assert(acts.take(k) =~= acts.drop_last().take(k));
        lemma_strip_prefix(acts.drop_last(), k);
        let a = strip(acts.drop_last());
        let p = strip(acts.take(k));
        if !(acts.last() is Local) {
            assert(a.push(acts.last()).take(p.len() as int) =~= a.take(p.len() as int));
        }
    }
}

/// The view of a prefix is the prefix of the view.
pub proof fn lemma_acts_view_take(acts: Seq<Action>, k: int)
    requires 0 <= k <= acts.len(),
    ensures acts_view(acts.take(k)) == acts_view(acts).take(k),
{
    assert(acts_view(acts.take(k)) =~= acts_view(acts).take(k));
}

/// A pushed action, seen through `strip`.
pub proof fn lemma_pushed_strip(before: Seq<Action>, after: Seq<Action>, a: Action)
    requires after == before.push(a), act_view(a) is Some,
    ensures
        strip(acts_view(after))
            == if act_view(a).unwrap() is Local { strip(acts_view(before)) } else { strip(acts_view(before)).push(act_view(a).unwrap()) },
{
    assert(acts_view(after) =~= acts_view(before).push(act_view(a).unwrap()));
    lemma_strip_push(acts_view(before), act_view(a).unwrap());
}

/// No action of the sequence touches the aliases or the peers.
pub open spec fn keeps_aliases_and_peers(acts: Seq<Action>) -> bool {
    forall|i: int| 0 <= i < acts.len() ==> !(#[trigger] acts[i] is UpdateAliases || acts[i] is AddPeer
        || acts[i] is RemovePeer || acts[i] is SetPeerMetadata)
}

/// One more action that touches neither the aliases nor the peers.
pub proof fn lemma_keeps_push(before: Seq<Action>, after: Seq<Action>, a: Action)
    requires
        after == before.push(a), keeps_aliases_and_peers(before),
        !(a is UpdateAliases || a is AddPeer || a is RemovePeer || a is SetPeerMetadata),
    ensures keeps_aliases_and_peers(after),
{
    assert forall|i: int| 0 <= i < after.len() implies !(#[trigger] after[i] is UpdateAliases || after[i] is AddPeer
        || after[i] is RemovePeer || after[i] is SetPeerMetadata) by {
        if i < before.len() { assert(after[i] == before[i]); }
    }
}

/// [QD13-3] Appended actions that touch neither the aliases nor the peers.
pub proof fn lemma_keeps_extend(before: Seq<Action>, more: Seq<Action>)
    requires keeps_aliases_and_peers(before), keeps_aliases_and_peers(more),
    ensures keeps_aliases_and_peers(before + more),
{
    let after = before + more;
    assert forall|i: int| 0 <= i < after.len() implies !(#[trigger] after[i] is UpdateAliases || after[i] is AddPeer
        || after[i] is RemovePeer || after[i] is SetPeerMetadata) by {
        if i < before.len() { assert(after[i] == before[i]); } else { assert(after[i] == more[i - before.len()]); }
    }
}

// ---------------------------------------------------------------------------------------------
// A transfer start, on the view
// ---------------------------------------------------------------------------------------------

/// A replica state Qdrant counts as part of a transfer (`ReplicaState::is_partial_or_recovery`).
pub open spec fn partial_like(r: m::RState) -> bool {
    !(r is Active || r is Dead || r is Initializing || r is Listener)
}

/// The destination is not in a transfer state: absent, or `Active`, `Dead`, `Initializing` or `Listener`.
pub open spec fn dest_free(coll: m::Coll, t: m::Transfer) -> bool {
    !(coll.shards[t.shard].contains_key(t.to) && partial_like(coll.shards[t.shard][t.to]))
}

/// When Qdrant accepts the start of an ordinary transfer (`resolve_collection`, `validate_transfer`), on the view.
pub open spec fn start_accepts(s: m::CState, c: m::CId, t: m::Transfer) -> bool {
    let coll = s.collections[c];
    &&& s.collections.contains_key(c)
    &&& coll.shards.contains_key(t.shard)
    &&& s.peers.contains(t.from) && s.peers.contains(t.to)
    &&& coll.shards[t.shard].contains_key(t.from) && coll.shards[t.shard][t.from].active()
    &&& m::has_key(coll, t.key()) ==> dest_free(coll, t)
    &&& forall|u: m::Transfer| #[trigger] coll.transfers.contains(u) && u.key() != t.key() && u.shard == t.shard
        ==> !(u.from == t.from || u.to == t.from || u.from == t.to || u.to == t.to)
}

/// A start's state-changing actions: the transfer registered, then its destination in the running state.
pub open spec fn start_acts(c: m::CId, t: m::Transfer) -> Seq<qa::Act> {
    seq![
        qa::Act::RegisterTransfer { c, t },
        qa::Act::SetReplicaState { c, shard: t.shard, peer: t.to, st: t.running_state() },
    ]
}

/// Premise L9 (findings.md): the destination is not in a transfer state when the start is planned.
pub open spec fn l9_free(s: m::CState, c: m::CId, t: m::Transfer) -> bool {
    dest_free(s.collections[c], t)
}

/// P1 for a start, on the view: after the first `j` state-changing actions, the replay is accepted and reaches the
/// goal, or it is rejected and the goal was reached.
pub proof fn lemma_start_replay(s: m::CState, c: m::CId, t: m::Transfer, j: int)
    requires start_accepts(s, c, t), l9_free(s, c, t), 0 <= j <= 2,
    ensures ({
        let mid = qa::apply_all(s, start_acts(c, t).take(j));
        let goal = qa::apply_all(s, start_acts(c, t));
        if start_accepts(mid, c, t) {
            qa::apply_all(mid, start_acts(c, t)) == goal && replay_shaped(s, start_acts(c, t), j, start_acts(c, t)) // [QD5a-2]
        } else {
            mid == goal
        }
    }),
{
    let acts = start_acts(c, t);
    let r = acts[0];
    let st = acts[1];
    let coll = s.collections[c];
    let s1 = qa::apply(s, r);
    let coll1 = m::Coll { transfers: coll.transfers.insert(t), ..coll };
    assert(s1 == qa::on_coll(s, c, coll1));
    let s2 = qa::apply(s1, st);
    lemma_acts_two(s, acts);
    lemma_acts_two(s1, acts);
    if j == 0 {
        assert(acts.take(0) =~= Seq::<qa::Act>::empty());
        lemma_shaped_none(s, acts, 0); // [QD5a-2]
        assert(Seq::<qa::Act>::empty() + acts.skip(0) =~= acts);
    } else if j == 1 {
        assert(acts.take(1) =~= Seq::<qa::Act>::empty().push(r));
        lemma_apply_all_push(s, Seq::<qa::Act>::empty(), r);
        // the replay is accepted: the name is registered, and the destination is still free
        assert(s1.collections[c] == coll1);
        assert forall|u: m::Transfer| #[trigger] coll1.transfers.contains(u) && u.key() != t.key() && u.shard == t.shard
            implies !(u.from == t.from || u.to == t.from || u.from == t.to || u.to == t.to) by {
            assert(coll.transfers.contains(u));
        }
        assert(start_accepts(s1, c, t));
        // registering it again changes nothing
        assert(coll1.transfers.insert(t) =~= coll1.transfers);
        lemma_on_coll_same(s1, c);
        assert(qa::apply(s1, r) == s1);
        lemma_shaped_one(s, acts, 1, r); // [QD5a-2]
        assert(seq![r] + acts.skip(1) =~= acts);
    } else {
        assert(acts.take(2) =~= acts);
        // at the goal the destination is in its running state, so the replay is rejected
        let coll2 = s2.collections[c];
        assert(coll2.transfers.contains(t));
        assert(coll2.shards[t.shard][t.to] == t.running_state());
        assert(!start_accepts(s2, c, t));
    }
}

/// A two-action sequence, applied.
pub proof fn lemma_acts_two(s: m::CState, acts: Seq<qa::Act>)
    requires acts.len() == 2,
    ensures qa::apply_all(s, acts) == qa::apply(qa::apply(s, acts[0]), acts[1]),
{
    assert(acts.drop_last() =~= Seq::<qa::Act>::empty().push(acts[0]));
    lemma_apply_all_push(s, Seq::<qa::Act>::empty(), acts[0]);
}

/// The transfer a `Start` carries.
pub open spec fn start_of(op: ShardTransferOperations) -> Option<ShardTransfer> {
    match op {
        ShardTransferOperations::Start(t) => Some(t),
        _ => None,
    }
}

/// `ReplicaState::is_partial_or_recovery`.
pub open spec fn partial_or_recovery(r: ReplicaState) -> bool {
    !(r is Active || r is Dead || r is Initializing || r is Listener)
}

/// When `validate_transfer` accepts an ordinary transfer, on the collection's state.
pub open spec fn validate_ok(t: ShardTransfer, peers: Map<PeerId, Uri>, st: State) -> bool {
    &&& st.shards@.contains_key(t.shard_id)
    &&& peers.contains_key(t.from) && peers.contains_key(t.to)
    &&& st.shards@[t.shard_id].replicas@.contains_key(t.from)
    &&& (st.shards@[t.shard_id].replicas@[t.from] is Active || st.shards@[t.shard_id].replicas@[t.from] is ReshardingScaleDown)
    &&& ((exists|e: ShardTransfer| #[trigger] st.transfers@.contains(e) && spec_key(e) == spec_key(t))
            && st.shards@[t.shard_id].replicas@.contains_key(t.to)
        ==> !partial_or_recovery(st.shards@[t.shard_id].replicas@[t.to]))
    &&& forall|e: ShardTransfer| #[trigger] st.transfers@.contains(e) ==> !crate::ports::qdrant::support_specs::conflicts(e, t)
}

/// `validate_transfer`'s acceptance is `start_accepts` on the view.
pub proof fn lemma_validate_view(st: State, peers: Map<PeerId, Uri>, t: ShardTransfer, s: m::CState, c: m::CId)
    requires
        coll_gate(st), ordinary(t),
        s.collections.contains_key(c), s.collections[c] == coll_view(st), s.peers == peers.dom(),
    ensures validate_ok(t, peers, st) <==> start_accepts(s, c, transfer_view(t)),
{
    let coll = coll_view(st);
    let tv = transfer_view(t);
    let registered = exists|e: ShardTransfer| #[trigger] st.transfers@.contains(e) && spec_key(e) == spec_key(t);
    if registered {
        let e = choose|e: ShardTransfer| #[trigger] st.transfers@.contains(e) && spec_key(e) == spec_key(t);
        lemma_transfer_in_view(st, e);
        assert(coll.transfers.contains(transfer_view(e)) && transfer_view(e).key() == tv.key());
    }
    if m::has_key(coll, tv.key()) {
        let x = choose|x: m::Transfer| #[trigger] coll.transfers.contains(x) && x.key() == tv.key();
        lemma_view_pre(st.transfers@, x);
        let e = view_pre(st.transfers@, x);
        assert(ordinary(e));
        assert(spec_key(e) == spec_key(t));
    }
    assert(registered == m::has_key(coll, tv.key()));
    let conflict_free = forall|e: ShardTransfer| #[trigger] st.transfers@.contains(e)
        ==> !crate::ports::qdrant::support_specs::conflicts(e, t);
    let view_free = forall|u: m::Transfer| #[trigger] coll.transfers.contains(u) && u.key() != tv.key() && u.shard == tv.shard
        ==> !(u.from == tv.from || u.to == tv.from || u.from == tv.to || u.to == tv.to);
    if conflict_free {
        assert forall|u: m::Transfer| #[trigger] coll.transfers.contains(u) && u.key() != tv.key() && u.shard == tv.shard
            implies !(u.from == tv.from || u.to == tv.from || u.from == tv.to || u.to == tv.to) by {
            lemma_view_pre(st.transfers@, u);
            let e = view_pre(st.transfers@, u);
            assert(!crate::ports::qdrant::support_specs::conflicts(e, t));
        }
    }
    if view_free {
        assert forall|e: ShardTransfer| #[trigger] st.transfers@.contains(e)
            implies !crate::ports::qdrant::support_specs::conflicts(e, t) by {
            lemma_transfer_in_view(st, e);
            assert(ordinary(e));
            if spec_key(e) != spec_key(t) && e.shard_id == t.shard_id {
                assert(transfer_view(e).key() != tv.key());
            }
        }
    }
    assert(conflict_free == view_free);
}

/// [QD13-3] When Qdrant accepts the start of an ordinary transfer with moves registered: as `start_accepts`, and no
/// move out of the transfer's shard shares a peer with it (`validate_transfer`'s conflict check looks at every
/// registered transfer of the shard).
pub open spec fn start_accepts_w(s: m::CState, c: m::CId, t: m::Transfer) -> bool {
    &&& start_accepts(s, c, t)
    &&& forall|w: m::Move| #[trigger] s.collections[c].moves.contains(w) && w.shard == t.shard
        ==> !(w.from == t.from || w.to == t.from || w.from == t.to || w.to == t.to)
}

/// [QD13-3] `validate_transfer`'s acceptance of an ordinary transfer is `start_accepts_w` on the view, with moves
/// registered.
pub proof fn lemma_validate_view_w(st: State, peers: Map<PeerId, Uri>, t: ShardTransfer, s: m::CState, c: m::CId)
    requires
        coll_gate_w(st), ordinary(t),
        s.collections.contains_key(c), s.collections[c] == coll_view(st), s.peers == peers.dom(),
    ensures validate_ok(t, peers, st) <==> start_accepts_w(s, c, transfer_view(t)),
{
    let coll = coll_view(st);
    let tv = transfer_view(t);
    let registered = exists|e: ShardTransfer| #[trigger] st.transfers@.contains(e) && spec_key(e) == spec_key(t);
    lemma_registered_key(st, spec_key(t));
    assert(key_view(spec_key(t)) == tv.key());
    assert(registered == m::has_key(coll, tv.key()));
    let conflict_free = forall|e: ShardTransfer| #[trigger] st.transfers@.contains(e)
        ==> !crate::ports::qdrant::support_specs::conflicts(e, t);
    let view_free = (forall|u: m::Transfer| #[trigger] coll.transfers.contains(u) && u.key() != tv.key() && u.shard == tv.shard
            ==> !(u.from == tv.from || u.to == tv.from || u.from == tv.to || u.to == tv.to))
        && (forall|w: m::Move| #[trigger] coll.moves.contains(w) && w.shard == tv.shard
            ==> !(w.from == tv.from || w.to == tv.from || w.from == tv.to || w.to == tv.to));
    if conflict_free {
        assert forall|u: m::Transfer| #[trigger] coll.transfers.contains(u) && u.key() != tv.key() && u.shard == tv.shard
            implies !(u.from == tv.from || u.to == tv.from || u.from == tv.to || u.to == tv.to) by {
            lemma_view_pre(st.transfers@, u);
            let e = view_pre(st.transfers@, u);
            assert(!crate::ports::qdrant::support_specs::conflicts(e, t));
        }
        assert forall|w: m::Move| #[trigger] coll.moves.contains(w) && w.shard == tv.shard
            implies !(w.from == tv.from || w.to == tv.from || w.from == tv.to || w.to == tv.to) by {
            crate::ports::qdrant::reshard::lemma_move_pre(st.transfers@, w);
            let e = crate::ports::qdrant::reshard::move_pre(st.transfers@, w);
            assert(!crate::ports::qdrant::support_specs::conflicts(e, t));
            assert(spec_key(e) != spec_key(t));
        }
    }
    if view_free {
        assert forall|e: ShardTransfer| #[trigger] st.transfers@.contains(e)
            implies !crate::ports::qdrant::support_specs::conflicts(e, t) by {
            if ordinary(e) {
                lemma_transfer_in_view(st, e);
                if spec_key(e) != spec_key(t) && e.shard_id == t.shard_id {
                    assert(transfer_view(e).key() != tv.key());
                }
            } else {
                assert(rmove(e));
                crate::ports::qdrant::reshard::lemma_move_in_view(st, e);
            }
        }
    }
    assert(conflict_free == view_free);
}

/// [QD13-3] When Qdrant accepts a transfer operation, on the view, with moves registered.
pub open spec fn transfer_accepts_w(s: m::CState, c: m::CId, op: ShardTransferOperations) -> bool {
    match op {
        ShardTransferOperations::Start(t) => start_accepts_w(s, c, transfer_view(t)),
        _ => transfer_accepts(s, c, op),
    }
}

// ---------------------------------------------------------------------------------------------
// Finish and abort, on the view
// ---------------------------------------------------------------------------------------------

/// The transfer's destination holds a replica, and the caller does not remove it itself.
pub open spec fn dest_present(coll: m::Coll, t: m::Transfer, skip: Option<(m::ShardId, m::PeerId)>) -> bool {
    coll.shards.contains_key(t.shard) && coll.shards[t.shard].contains_key(t.to) && skip != Some((t.shard, t.to))
}

/// An abort's state-changing actions (`plan_abort_transfer_record`): the destination's copy discarded, then the
/// record removed.
pub open spec fn abort_acts(coll: m::Coll, c: m::CId, t: m::Transfer, skip: Option<(m::ShardId, m::PeerId)>) -> Seq<qa::Act> {
    let discard = if dest_present(coll, t, skip) {
        if t.sync {
            seq![qa::Act::SetReplicaState { c, shard: t.shard, peer: t.to, st: m::RState::Dead }]
        } else {
            seq![qa::Act::RemoveReplica { c, shard: t.shard, peer: t.to }]
        }
    } else {
        Seq::empty()
    };
    discard.push(qa::Act::UnregisterTransfer { c, k: t.key() })
}

/// A finish's state-changing actions (`plan_finish_transfer`, an ordinary transfer): the destination `Active`, for a
/// move the source removed, then the record removed.
pub open spec fn finish_acts(coll: m::Coll, c: m::CId, t: m::Transfer) -> Seq<qa::Act> {
    let dest = dest_present(coll, t, None);
    let a1 = if dest { seq![qa::Act::SetReplicaState { c, shard: t.shard, peer: t.to, st: m::RState::Active }] } else { Seq::empty() };
    let a2 = if !t.sync && dest { a1.push(qa::Act::RemoveReplica { c, shard: t.shard, peer: t.from }) } else { a1 };
    a2.push(qa::Act::UnregisterTransfer { c, k: t.key() })
}

/// When Qdrant accepts a finish or an abort: the collection exists, and a transfer of that name is registered.
pub open spec fn named_accepts(s: m::CState, c: m::CId, k: m::TKey) -> bool {
    s.collections.contains_key(c) && m::has_key(s.collections[c], k)
}

/// The transfer operations P1 covers: a start or a finish of an ordinary transfer, an abort by an ordinary name.
pub open spec fn transfer_in_scope(op: ShardTransferOperations) -> bool {
    match op {
        ShardTransferOperations::Start(t) => ordinary(t),
        ShardTransferOperations::Finish(t) => ordinary(t),
        ShardTransferOperations::Abort { transfer, reason: _ } => transfer.to_shard_id is None,
        _ => false,
    }
}

/// When Qdrant accepts a transfer operation, on the view.
pub open spec fn transfer_accepts(s: m::CState, c: m::CId, op: ShardTransferOperations) -> bool {
    match op {
        ShardTransferOperations::Start(t) => start_accepts(s, c, transfer_view(t)),
        ShardTransferOperations::Finish(t) => named_accepts(s, c, transfer_view(t).key()),
        ShardTransferOperations::Abort { transfer, reason: _ } => named_accepts(s, c, key_view(transfer)),
        _ => false,
    }
}

/// What an accepted transfer operation does, on the view (its state-changing actions).
pub open spec fn transfer_acts(s: m::CState, c: m::CId, op: ShardTransferOperations) -> Seq<qa::Act> {
    match op {
        ShardTransferOperations::Start(t) => start_acts(c, transfer_view(t)),
        ShardTransferOperations::Finish(t) => finish_acts(s.collections[c], c, transfer_view(t)),
        ShardTransferOperations::Abort { transfer, reason: _ } =>
            abort_acts(s.collections[c], c, crate::protocol::Qdrant::model::transfer_of(s.collections[c], key_view(transfer)), None),
        _ => Seq::empty(),
    }
}

/// An abort reads the registered transfer of its name, which needs one per name.
pub open spec fn transfers_ok_for(s: m::CState, c: m::CId, op: ShardTransferOperations) -> bool {
    op is Abort && s.collections.contains_key(c) ==> crate::protocol::Qdrant::safety::coll_transfers_ok(s.collections[c])
}

/// P2 gives a collection's transfers.
pub proof fn lemma_inv_coll(s: m::CState, c: m::CId)
    requires crate::protocol::Qdrant::safety::inv(s),
    ensures s.collections.contains_key(c) ==> crate::protocol::Qdrant::safety::coll_transfers_ok(s.collections[c]),
{
}

/// Splitting a plan at a crash point.
pub proof fn lemma_split(s: m::CState, acts: Seq<qa::Act>, j: int)
    requires 0 <= j <= acts.len(),
    ensures qa::apply_all(s, acts) == qa::apply_all(qa::apply_all(s, acts.take(j)), acts.skip(j)),
{
    assert(acts =~= acts.take(j) + acts.skip(j));
    lemma_apply_all_append(s, acts.take(j), acts.skip(j));
}

/// A replay whose plan is a prefix that changes nothing at the crash state, then the rest of the original plan,
/// reaches the goal.
pub proof fn lemma_replay_suffix(s: m::CState, acts: Seq<qa::Act>, j: int, pre: Seq<qa::Act>)
    requires
        0 <= j <= acts.len(),
        qa::apply_all(qa::apply_all(s, acts.take(j)), pre) == qa::apply_all(s, acts.take(j)),
    ensures qa::apply_all(qa::apply_all(s, acts.take(j)), pre + acts.skip(j)) == qa::apply_all(s, acts),
{
    lemma_split(s, acts, j);
    lemma_apply_all_append(qa::apply_all(s, acts.take(j)), pre, acts.skip(j));
}

// ---------------------------------------------------------------------------------------------
// [QD5a-2] P1 on the trajectory: a replay is a prefix that changes nothing, then the rest of the plan
// ---------------------------------------------------------------------------------------------

/// Every prefix of `pre` changes nothing at `x`.
pub open spec fn idle(x: m::CState, pre: Seq<qa::Act>) -> bool {
    forall|k: int| 0 <= k <= pre.len() ==> #[trigger] qa::apply_all(x, pre.take(k)) == x
}

/// The replay `again`, planned after the first `j` state-changing actions `acts` from `s`: a prefix that changes
/// nothing there, then the rest of `acts`. Every prefix of the replay lands on the original trajectory, so a crash
/// during the replay leaves a state an earlier crash could have left (`lemma_shaped_prefix`).
pub open spec fn replay_shaped(s: m::CState, acts: Seq<qa::Act>, j: int, again: Seq<qa::Act>) -> bool {
    exists|pre: Seq<qa::Act>| #[trigger] idle(qa::apply_all(s, acts.take(j)), pre) && again == pre + acts.skip(j)
}

/// `x` is on the trajectory of `acts` from `s`.
pub open spec fn traj_point(s: m::CState, acts: Seq<qa::Act>, x: m::CState) -> bool {
    exists|k: int| 0 <= k <= acts.len() && #[trigger] qa::apply_all(s, acts.take(k)) == x
}

/// A replay of that shape reaches the goal, and its prefixes stay on the trajectory.
pub proof fn lemma_shaped(s: m::CState, acts: Seq<qa::Act>, j: int, pre: Seq<qa::Act>)
    requires 0 <= j <= acts.len(), idle(qa::apply_all(s, acts.take(j)), pre),
    ensures
        replay_shaped(s, acts, j, pre + acts.skip(j)),
        qa::apply_all(qa::apply_all(s, acts.take(j)), pre + acts.skip(j)) == qa::apply_all(s, acts),
{
    assert(pre.take(pre.len() as int) =~= pre);
    assert(qa::apply_all(qa::apply_all(s, acts.take(j)), pre.take(pre.len() as int)) == qa::apply_all(s, acts.take(j)));
    lemma_replay_suffix(s, acts, j, pre);
}

/// Nothing first.
pub proof fn lemma_shaped_none(s: m::CState, acts: Seq<qa::Act>, j: int)
    requires 0 <= j <= acts.len(),
    ensures
        replay_shaped(s, acts, j, Seq::<qa::Act>::empty() + acts.skip(j)),
        qa::apply_all(qa::apply_all(s, acts.take(j)), Seq::<qa::Act>::empty() + acts.skip(j)) == qa::apply_all(s, acts),
{
    let x = qa::apply_all(s, acts.take(j));
    let pre = Seq::<qa::Act>::empty();
    assert forall|k: int| 0 <= k <= pre.len() implies #[trigger] qa::apply_all(x, pre.take(k)) == x by {
        assert(pre.take(k) =~= pre);
    }
    lemma_shaped(s, acts, j, pre);
}

/// One action that changes nothing first.
pub proof fn lemma_shaped_one(s: m::CState, acts: Seq<qa::Act>, j: int, a: qa::Act)
    requires 0 <= j <= acts.len(), qa::apply(qa::apply_all(s, acts.take(j)), a) == qa::apply_all(s, acts.take(j)),
    ensures
        replay_shaped(s, acts, j, seq![a] + acts.skip(j)),
        qa::apply_all(qa::apply_all(s, acts.take(j)), seq![a] + acts.skip(j)) == qa::apply_all(s, acts),
{
    let x = qa::apply_all(s, acts.take(j));
    let pre = seq![a];
    assert forall|k: int| 0 <= k <= pre.len() implies #[trigger] qa::apply_all(x, pre.take(k)) == x by {
        if k == 0 { assert(pre.take(k) =~= Seq::<qa::Act>::empty()); } else { assert(pre.take(k) =~= pre); lemma_one(x, a); }
    }
    lemma_shaped(s, acts, j, pre);
}

/// Two actions that change nothing first.
pub proof fn lemma_shaped_two(s: m::CState, acts: Seq<qa::Act>, j: int, a: qa::Act, b: qa::Act)
    requires
        0 <= j <= acts.len(),
        qa::apply(qa::apply_all(s, acts.take(j)), a) == qa::apply_all(s, acts.take(j)),
        qa::apply(qa::apply_all(s, acts.take(j)), b) == qa::apply_all(s, acts.take(j)),
    ensures
        replay_shaped(s, acts, j, seq![a, b] + acts.skip(j)),
        qa::apply_all(qa::apply_all(s, acts.take(j)), seq![a, b] + acts.skip(j)) == qa::apply_all(s, acts),
{
    let x = qa::apply_all(s, acts.take(j));
    let pre = seq![a, b];
    assert forall|k: int| 0 <= k <= pre.len() implies #[trigger] qa::apply_all(x, pre.take(k)) == x by {
        if k == 0 {
            assert(pre.take(k) =~= Seq::<qa::Act>::empty());
        } else if k == 1 {
            assert(pre.take(k) =~= seq![a]);
            lemma_one(x, a);
        } else {
            assert(pre.take(k) =~= pre);
            lemma_two(x, a, b);
        }
    }
    lemma_shaped(s, acts, j, pre);
}

/// A crash during a replay of that shape leaves a state on the original trajectory.
pub proof fn lemma_shaped_prefix(s: m::CState, acts: Seq<qa::Act>, j: int, again: Seq<qa::Act>, k: int)
    requires 0 <= j <= acts.len(), replay_shaped(s, acts, j, again), 0 <= k <= again.len(),
    ensures traj_point(s, acts, qa::apply_all(qa::apply_all(s, acts.take(j)), again.take(k))),
{
    let x = qa::apply_all(s, acts.take(j));
    let pre = choose|pre: Seq<qa::Act>| #[trigger] idle(x, pre) && again == pre + acts.skip(j);
    if k <= pre.len() {
        assert(again.take(k) =~= pre.take(k));
        assert(qa::apply_all(x, pre.take(k)) == x);
        assert(0 <= j <= acts.len() && qa::apply_all(s, acts.take(j)) == qa::apply_all(x, again.take(k)));
    } else {
        let n = k - pre.len();
        assert(again.take(k) =~= pre + acts.skip(j).take(n));
        lemma_apply_all_append(x, pre, acts.skip(j).take(n));
        assert(pre.take(pre.len() as int) =~= pre);
        assert(qa::apply_all(x, pre) == x);
        assert(acts.take(j + n) =~= acts.take(j) + acts.skip(j).take(n));
        lemma_apply_all_append(s, acts.take(j), acts.skip(j).take(n));
        assert(qa::apply_all(s, acts.take(j + n)) == qa::apply_all(x, again.take(k)));
    }
}

/// The start of the trajectory, and its end.
pub proof fn lemma_traj_ends(s: m::CState, acts: Seq<qa::Act>)
    ensures traj_point(s, acts, s), traj_point(s, acts, qa::apply_all(s, acts)),
{
    assert(acts.take(0) =~= Seq::<qa::Act>::empty());
    assert(qa::apply_all(s, acts.take(0)) == s);
    assert(acts.take(acts.len() as int) =~= acts);
    assert(qa::apply_all(s, acts.take(acts.len() as int)) == qa::apply_all(s, acts));
}

/// The prefix after one more action.
pub proof fn lemma_take_next(s: m::CState, acts: Seq<qa::Act>, j: int)
    requires 0 <= j < acts.len(),
    ensures qa::apply_all(s, acts.take(j + 1)) == qa::apply(qa::apply_all(s, acts.take(j)), acts[j]),
{
    assert(acts.take(j + 1) =~= acts.take(j).push(acts[j]));
    lemma_apply_all_push(s, acts.take(j), acts[j]);
}

/// Applying one action that changes nothing, as a sequence.
pub proof fn lemma_one(s: m::CState, a: qa::Act)
    ensures qa::apply_all(s, seq![a]) == qa::apply(s, a),
{
    assert(seq![a] =~= Seq::<qa::Act>::empty().push(a));
    lemma_apply_all_push(s, Seq::<qa::Act>::empty(), a);
}

pub proof fn lemma_two(s: m::CState, a: qa::Act, b: qa::Act)
    ensures qa::apply_all(s, seq![a, b]) == qa::apply(qa::apply(s, a), b),
{
    assert(seq![a, b] =~= seq![a].push(b));
    lemma_apply_all_push(s, seq![a], b);
    lemma_one(s, a);
}

/// Setting a replica to the state it has changes nothing.
pub proof fn lemma_set_same(s: m::CState, c: m::CId, shard: m::ShardId, peer: m::PeerId, st: m::RState)
    requires
        s.collections.contains_key(c), s.collections[c].shards.contains_key(shard),
        s.collections[c].shards[shard].contains_key(peer), s.collections[c].shards[shard][peer] == st,
    ensures qa::apply(s, qa::Act::SetReplicaState { c, shard, peer, st }) == s,
{
    let coll = s.collections[c];
    assert(coll.shards[shard].insert(peer, st) =~= coll.shards[shard]);
    assert(coll.shards.insert(shard, coll.shards[shard]) =~= coll.shards);
    lemma_on_coll_same(s, c);
}

/// Removing a replica that is not there changes nothing.
pub proof fn lemma_remove_absent(s: m::CState, c: m::CId, shard: m::ShardId, peer: m::PeerId)
    requires
        s.collections.contains_key(c), s.collections[c].shards.contains_key(shard),
        !s.collections[c].shards[shard].contains_key(peer),
    ensures qa::apply(s, qa::Act::RemoveReplica { c, shard, peer }) == s,
{
    let coll = s.collections[c];
    assert(coll.shards[shard].remove(peer) =~= coll.shards[shard]);
    assert(coll.shards.insert(shard, coll.shards[shard]) =~= coll.shards);
    lemma_on_coll_same(s, c);
}

/// P1 for a finish, on the view.
pub proof fn lemma_finish_replay(s: m::CState, c: m::CId, t: m::Transfer, j: int)
    requires
        named_accepts(s, c, t.key()), crate::protocol::Qdrant::safety::coll_transfers_ok(s.collections[c]),
        0 <= j <= finish_acts(s.collections[c], c, t).len(),
    ensures ({
        let acts = finish_acts(s.collections[c], c, t);
        let mid = qa::apply_all(s, acts.take(j));
        let goal = qa::apply_all(s, acts);
        if named_accepts(mid, c, t.key()) {
            qa::apply_all(mid, finish_acts(mid.collections[c], c, t)) == goal
                && replay_shaped(s, acts, j, finish_acts(mid.collections[c], c, t)) // [QD5a-2]
        } else {
            mid == goal
        }
    }),
{
    let coll = s.collections[c];
    let x = choose|x: m::Transfer| #[trigger] coll.transfers.contains(x) && x.key() == t.key();
    assert(x.from != x.to);
    let acts = finish_acts(coll, c, t);
    let dest = dest_present(coll, t, None);
    let a = qa::Act::SetReplicaState { c, shard: t.shard, peer: t.to, st: m::RState::Active };
    let r = qa::Act::RemoveReplica { c, shard: t.shard, peer: t.from };
    let u = qa::Act::UnregisterTransfer { c, k: t.key() };
    let mid = qa::apply_all(s, acts.take(j));
    if j == 0 {
        assert(acts.take(0) =~= Seq::<qa::Act>::empty());
        assert(Seq::<qa::Act>::empty() + acts.skip(0) =~= acts);
        lemma_shaped_none(s, acts, 0);
    } else if j == acts.len() {
        assert(acts.take(j) =~= acts);
        // the goal has no record of the name
        let before = acts.drop_last();
        assert(before.push(u) =~= acts);
        lemma_apply_all_push(s, before, u);
        let b = qa::apply_all(s, before);
        if dest && t.sync {
            assert(before =~= seq![a]);
            lemma_one(s, a);
        } else if dest {
            assert(before =~= seq![a, r]);
            lemma_two(s, a, r);
        } else {
            assert(before =~= Seq::<qa::Act>::empty());
        }
        assert(b.collections.contains_key(c));
        let g = qa::apply(b, u);
        if m::has_key(g.collections[c], t.key()) {
            let y = choose|y: m::Transfer| #[trigger] g.collections[c].transfers.contains(y) && y.key() == t.key();
            assert(b.collections[c].transfers.filter(|z: m::Transfer| z.key() != t.key()).contains(y));
        }
    } else if dest && t.sync {
        // acts = [a, u], j = 1
        assert(acts =~= seq![a, u]);
        assert(acts.take(1) =~= seq![a]);
        lemma_one(s, a);
        let m1 = qa::apply(s, a);
        assert(m1.collections[c].transfers == coll.transfers);
        assert(m::has_key(m1.collections[c], t.key()));
        assert(finish_acts(m1.collections[c], c, t) =~= seq![a] + acts.skip(1));
        lemma_set_same(m1, c, t.shard, t.to, m::RState::Active);
        lemma_one(m1, a);
        lemma_shaped_one(s, acts, 1, a);
    } else if dest {
        // acts = [a, r, u], j = 1 or 2
        assert(acts =~= seq![a, r, u]);
        lemma_one(s, a);
        let m1 = qa::apply(s, a);
        let m2 = qa::apply(m1, r);
        assert(m1.collections[c].transfers == coll.transfers);
        assert(m2.collections[c].transfers == coll.transfers);
        if j == 1 {
            assert(acts.take(1) =~= seq![a]);
            assert(m::has_key(m1.collections[c], t.key()));
            assert(finish_acts(m1.collections[c], c, t) =~= seq![a] + acts.skip(1));
            lemma_set_same(m1, c, t.shard, t.to, m::RState::Active);
            lemma_one(m1, a);
            lemma_shaped_one(s, acts, 1, a);
        } else {
            assert(acts.take(2) =~= seq![a, r]);
            lemma_two(s, a, r);
            assert(m::has_key(m2.collections[c], t.key()));
            assert(finish_acts(m2.collections[c], c, t) =~= seq![a, r] + acts.skip(2));
            lemma_set_same(m2, c, t.shard, t.to, m::RState::Active);
            lemma_remove_absent(m2, c, t.shard, t.from);
            lemma_two(m2, a, r);
            lemma_shaped_two(s, acts, 2, a, r);
        }
    }
}

/// P1 for an abort, on the view.
pub proof fn lemma_abort_replay(s: m::CState, c: m::CId, k: m::TKey, j: int)
    requires
        named_accepts(s, c, k), crate::protocol::Qdrant::safety::coll_transfers_ok(s.collections[c]),
        0 <= j <= abort_acts(s.collections[c], c, crate::protocol::Qdrant::model::transfer_of(s.collections[c], k), None).len(),
    ensures ({
        let acts = abort_acts(s.collections[c], c, crate::protocol::Qdrant::model::transfer_of(s.collections[c], k), None);
        let mid = qa::apply_all(s, acts.take(j));
        let goal = qa::apply_all(s, acts);
        &&& mid.collections.contains_key(c) ==> crate::protocol::Qdrant::safety::coll_transfers_ok(mid.collections[c])
        &&& if named_accepts(mid, c, k) {
            qa::apply_all(mid, abort_acts(mid.collections[c], c, crate::protocol::Qdrant::model::transfer_of(mid.collections[c], k), None)) == goal
                && replay_shaped(s, acts, j, // [QD5a-2]
                    abort_acts(mid.collections[c], c, crate::protocol::Qdrant::model::transfer_of(mid.collections[c], k), None))
        } else {
            mid == goal
        }
    }),
{
    let coll = s.collections[c];
    let t = crate::protocol::Qdrant::model::transfer_of(coll, k);
    assert(t.key() == k);
    let acts = abort_acts(coll, c, t, None);
    let u = qa::Act::UnregisterTransfer { c, k };
    let mid = qa::apply_all(s, acts.take(j));
    if j == 0 {
        assert(acts.take(0) =~= Seq::<qa::Act>::empty());
        assert(Seq::<qa::Act>::empty() + acts.skip(0) =~= acts);
        lemma_shaped_none(s, acts, 0);
    } else if j == acts.len() {
        assert(acts.take(j) =~= acts);
        let before = acts.drop_last();
        assert(before.push(u) =~= acts);
        lemma_apply_all_push(s, before, u);
        let b = qa::apply_all(s, before);
        if dest_present(coll, t, None) {
            assert(before =~= seq![acts[0]]);
            lemma_one(s, acts[0]);
        } else {
            assert(before =~= Seq::<qa::Act>::empty());
        }
        assert(b.collections.contains_key(c));
        assert(b.collections[c].transfers == coll.transfers);
        assert(b.collections[c].shards.dom() =~= coll.shards.dom());
        let g = qa::apply(b, u);
        let gc = g.collections[c];
        assert(gc.shards.dom() =~= coll.shards.dom());
        assert(gc.transfers.subset_of(coll.transfers));
        crate::protocol::Qdrant::p2::lemma_transfers_ok_sub(coll, gc);
        if m::has_key(gc, k) {
            let y = choose|y: m::Transfer| #[trigger] gc.transfers.contains(y) && y.key() == k;
            assert(b.collections[c].transfers.filter(|z: m::Transfer| z.key() != k).contains(y));
        }
    } else {
        // j = 1: the destination's copy discarded, the record still there
        let d = acts[0];
        assert(acts.take(1) =~= seq![d]);
        lemma_one(s, d);
        let m1 = qa::apply(s, d);
        assert(m1.collections[c].transfers == coll.transfers);
        assert(m1.collections[c].shards.dom() =~= coll.shards.dom());
        crate::protocol::Qdrant::p2::lemma_transfers_ok_sub(coll, m1.collections[c]);
        assert(m::has_key(m1.collections[c], k));
        if t.sync {
            assert(abort_acts(m1.collections[c], c, t, None) =~= seq![d] + acts.skip(1));
            lemma_set_same(m1, c, t.shard, t.to, m::RState::Dead);
            lemma_one(m1, d);
            lemma_shaped_one(s, acts, 1, d);
        } else {
            assert(abort_acts(m1.collections[c], c, t, None) =~= Seq::<qa::Act>::empty() + acts.skip(1));
            assert(qa::apply_all(m1, Seq::<qa::Act>::empty()) == m1);
            lemma_shaped_none(s, acts, 1);
        }
    }
}

/// P1 for the transfer operations, on the view.
pub proof fn lemma_transfer_replay(s: m::CState, c: m::CId, op: ShardTransferOperations, j: int)
    requires
        transfer_in_scope(op), transfer_accepts(s, c, op), crate::protocol::Qdrant::safety::inv(s),
        start_of(op) is Some ==> l9_free(s, c, transfer_view(start_of(op).unwrap())),
        0 <= j <= transfer_acts(s, c, op).len(),
    ensures ({
        let acts = transfer_acts(s, c, op);
        let mid = qa::apply_all(s, acts.take(j));
        let goal = qa::apply_all(s, acts);
        &&& transfers_ok_for(mid, c, op)
        &&& if transfer_accepts(mid, c, op) {
            qa::apply_all(mid, transfer_acts(mid, c, op)) == goal && replay_shaped(s, acts, j, transfer_acts(mid, c, op)) // [QD5a-2]
        } else {
            mid == goal
        }
    }),
{
    lemma_inv_coll(s, c);
    match op {
        ShardTransferOperations::Start(t) => lemma_start_replay(s, c, transfer_view(t), j),
        ShardTransferOperations::Finish(t) => lemma_finish_replay(s, c, transfer_view(t), j),
        ShardTransferOperations::Abort { transfer, reason: _ } => lemma_abort_replay(s, c, key_view(transfer), j),
        _ => {},
    }
}

// ---------------------------------------------------------------------------------------------
// Create and delete
// ---------------------------------------------------------------------------------------------

/// When Qdrant accepts a collection's creation (`plan_create_collection`): a function of the state, the node's
/// context and the operation.
pub open spec fn create_accepts(s: ClusterState, ctx: NodeContext, op: CreateCollectionOperation) -> bool {
    &&& !s.collections@.contains_key(op.collection_name)
    &&& (ctx.max_collections is Some ==> s.collections@.len() < ctx.max_collections.unwrap())
    &&& !s.aliases.0@.contains_key(op.collection_name)
    &&& crate::ports::qdrant::csm::spec_collection_config(crate::ports::qdrant::csm::ctx_shared(ctx), op.create_collection,
            op.distribution.unwrap().distribution@.len() as usize) is Ok
}

/// A creation's state-changing action.
pub open spec fn create_acts(op: CreateCollectionOperation) -> Seq<qa::Act> {
    seq![qa::Act::CreateCollection {
        c: op.collection_name@,
        coll: crate::protocol::Qdrant::model::new_coll(dist_view(op.distribution.unwrap().distribution@), create_auto(op)),
    }]
}

/// A one-action plan that creates collection `name` with state `st`, seen through the view.
pub proof fn lemma_create_acts(name: String, st: State, coll: m::Coll)
    requires coll_gate(st), coll_view(st) == coll,
    ensures
        forall|acts: Seq<Action>| #![trigger strip(acts_view(acts))] #![trigger in_slice(acts)]
            acts.len() == 1 && creates(acts[0], name@, st) ==> in_slice(acts)
                && strip(acts_view(acts)) == seq![qa::Act::CreateCollection { c: name@, coll }],
{
    assert forall|acts: Seq<Action>| #![trigger strip(acts_view(acts))] #![trigger in_slice(acts)]
        acts.len() == 1 && creates(acts[0], name@, st) implies in_slice(acts)
            && strip(acts_view(acts)) == seq![qa::Act::CreateCollection { c: name@, coll }] by {
        assert(acts =~= Seq::<Action>::empty().push(acts[0]));
        assert(acts_view(acts) =~= Seq::<qa::Act>::empty().push(act_view(acts[0]).unwrap()));
        lemma_strip_push(Seq::<qa::Act>::empty(), act_view(acts[0]).unwrap());
        assert(acts_view(acts).drop_last() =~= Seq::<qa::Act>::empty());
    }
}

/// Dropping a collection twice is dropping it once.
pub proof fn lemma_delete_replay(s: m::CState, c: m::CId, j: int)
    requires 0 <= j <= 1,
    ensures ({
        let acts = seq![qa::Act::DropCollection { c }];
        qa::apply_all(qa::apply_all(s, acts.take(j)), acts) == qa::apply_all(s, acts)
            && replay_shaped(s, acts, j, acts) // [QD5a-2]
    }),
{
    let d = qa::Act::DropCollection { c };
    let acts = seq![d];
    lemma_one(s, d);
    let g = qa::apply(s, d);
    lemma_one(g, d);
    assert(g.collections.remove(c) =~= g.collections);
    if j == 0 {
        assert(acts.take(0) =~= Seq::<qa::Act>::empty());
        lemma_shaped_none(s, acts, 0); // [QD5a-2]
        assert(Seq::<qa::Act>::empty() + acts.skip(0) =~= acts);
    } else {
        assert(acts.take(1) =~= acts);
        assert(qa::apply(g, d) == g);
        lemma_shaped_one(s, acts, 1, d); // [QD5a-2]
        assert(seq![d] + acts.skip(1) =~= acts);
    }
}

// ---------------------------------------------------------------------------------------------
// A replica's state, on the view
// ---------------------------------------------------------------------------------------------

/// A replica Qdrant counts as active (`ReplicaState::is_active`), on the code's replicas.
pub open spec fn code_active(m: Map<PeerId, ReplicaState>, q: PeerId) -> bool {
    m.contains_key(q) && (m[q] is Active || m[q] is ReshardingScaleDown)
}

/// `is_last_source_of_truth`: no replica is active and this one is `Initializing` or `Listener`, or this one is the
/// only active replica.
pub open spec fn last_source_code(m: Map<PeerId, ReplicaState>, p: PeerId) -> bool {
    ((forall|q: PeerId| !#[trigger] code_active(m, q)) && m.contains_key(p) && (m[p] is Initializing || m[p] is Listener))
        || (code_active(m, p) && forall|q: PeerId| #[trigger] code_active(m, q) ==> q == p)
}

/// The same, on the view.
pub open spec fn last_source(r: m::Replicas, p: m::PeerId) -> bool {
    ((forall|q: m::PeerId| #![trigger r[q]] !(r.contains_key(q) && r[q].active())) && r.contains_key(p) && r[p].founding())
        || (r.contains_key(p) && r[p].active() && forall|q: m::PeerId| #![trigger r[q]] r.contains_key(q) && r[q].active() ==> q == p)
}

pub proof fn lemma_last_source_view(mm: Map<PeerId, ReplicaState>, p: PeerId)
    ensures last_source_code(mm, p) == last_source(replicas_view(mm), p),
{
    let r = replicas_view(mm);
    let a1 = forall|q: PeerId| !#[trigger] code_active(mm, q);
    let b1 = forall|q: m::PeerId| #![trigger r[q]] !(r.contains_key(q) && r[q].active());
    if a1 {
        assert forall|q: m::PeerId| #![trigger r[q]] !(r.contains_key(q) && r[q].active()) by {
            assert(!code_active(mm, q));
        }
    }
    if b1 {
        assert forall|q: PeerId| !#[trigger] code_active(mm, q) by {
            assert(!(r.contains_key(q) && r[q].active()));
        }
    }
    let a2 = forall|q: PeerId| #[trigger] code_active(mm, q) ==> q == p;
    let b2 = forall|q: m::PeerId| #![trigger r[q]] r.contains_key(q) && r[q].active() ==> q == p;
    if a2 {
        assert forall|q: m::PeerId| #![trigger r[q]] r.contains_key(q) && r[q].active() implies q == p by {
            assert(code_active(mm, q));
        }
    }
    if b2 {
        assert forall|q: PeerId| #[trigger] code_active(mm, q) implies q == p by {
            assert(r.contains_key(q) && r[q].active());
        }
    }
    assert(a1 == b1 && a2 == b2);
    assert(code_active(mm, p) == (r.contains_key(p) && r[p].active()));
}

/// When Qdrant accepts a replica-state change (`plan_set_shard_replica_state`), on the view.
pub open spec fn set_accepts(s: m::CState, c: m::CId, shard: m::ShardId, peer: m::PeerId, st: m::RState, from: Option<m::RState>) -> bool {
    let coll = s.collections[c];
    let r = coll.shards[shard];
    &&& s.collections.contains_key(c)
    &&& coll.shards.contains_key(shard)
    &&& s.peers.contains(peer) || r.contains_key(peer)
    &&& from is Some ==> r.contains_key(peer) && r[peer] == from.unwrap()
    &&& !(last_source(r, peer) && !st.active())
}

/// [QD13-3b] When Qdrant accepts a replica-state change with a resharding in progress: as `set_accepts`, and if the
/// change deactivates a replica in a resharding state, the abort of the resharding must be accepted.
pub open spec fn set_accepts_w(s: m::CState, c: m::CId, shard: m::ShardId, peer: m::PeerId, st: m::RState, from: Option<m::RState>) -> bool {
    &&& set_accepts(s, c, shard, peer, st, from)
    &&& crate::protocol::Qdrant::model::deactivates_resharding(s.collections[c], shard, peer, st) ==> stage_ok(s.collections[c])
}

/// [QD13-3b] The scope of P3 for a deactivation with moves registered: the replica takes part in no move, or only in
/// moves of the resharding its deactivation aborts first. (Where it takes part in other moves, whether Qdrant accepts
/// the deactivation depends on the order of the names and on how many records one name has, which the view does not
/// keep: lead L12.)
pub open spec fn dead_plain(s: m::CState, c: m::CId, shard: m::ShardId, peer: m::PeerId) -> bool {
    s.collections.contains_key(c) ==> mv_untouched(s.collections[c], shard, peer) || touch_related(s.collections[c], shard, peer)
}

/// A deactivation first aborts the transfer the replica takes part in.
pub open spec fn set_aborts(coll: m::Coll, shard: m::ShardId, peer: m::PeerId, st: m::RState) -> bool {
    st is Dead && crate::protocol::Qdrant::model::involved(coll, shard, peer)
}

/// A replica-state change's state-changing actions: the abort, for a deactivation, then the replica's new state.
pub open spec fn set_acts(s: m::CState, c: m::CId, shard: m::ShardId, peer: m::PeerId, st: m::RState) -> Seq<qa::Act> {
    let coll = s.collections[c];
    let abort = if set_aborts(coll, shard, peer, st) {
        abort_acts(coll, c, crate::protocol::Qdrant::model::involving(coll, shard, peer), None)
    } else {
        Seq::empty()
    };
    abort.push(qa::Act::SetReplicaState { c, shard, peer, st })
}

/// The shard's replicas once the abort has discarded the transfer's destination.
pub open spec fn discarded(coll: m::Coll, shard: m::ShardId, peer: m::PeerId) -> m::Replicas {
    crate::protocol::Qdrant::model::discard_dest(coll, crate::protocol::Qdrant::model::involving(coll, shard, peer), None).shards[shard]
}

/// Premise E1c (findings.md): when a deactivation's abort discards a replica, the replay's checks of the deactivated
/// replica (it exists or its peer does; it has `from`'s state) still pass.
pub open spec fn e1c_free(s: m::CState, c: m::CId, shard: m::ShardId, peer: m::PeerId, st: m::RState, from: Option<m::RState>) -> bool {
    let coll = s.collections[c];
    let r1 = discarded(coll, shard, peer);
    set_aborts(coll, shard, peer, st) ==>
        (s.peers.contains(peer) || r1.contains_key(peer)) && (from is Some ==> r1.contains_key(peer) && r1[peer] == from.unwrap())
}

/// Premise E1b (findings.md): when a deactivation's abort discards a replica, the replica is still not the shard's
/// last source of truth.
pub open spec fn e1b_free(s: m::CState, c: m::CId, shard: m::ShardId, peer: m::PeerId, st: m::RState) -> bool {
    let coll = s.collections[c];
    set_aborts(coll, shard, peer, st) ==> !(last_source(discarded(coll, shard, peer), peer) && !st.active())
}

/// [QD12-4] The action leaves every collection's resharding record alone (and creates no collection).
pub open spec fn keeps_resharding(a: qa::Act) -> bool {
    !(a is SetResharding || a is SetStage || a is CreateCollection)
}

/// [QD12-4] Such actions change no collection's resharding record.
pub proof fn lemma_frame_resharding(s: m::CState, acts: Seq<qa::Act>, c: m::CId)
    requires forall|i: int| 0 <= i < acts.len() ==> keeps_resharding(#[trigger] acts[i]),
    ensures ({
        let t = qa::apply_all(s, acts);
        t.collections.contains_key(c) ==> s.collections.contains_key(c) && t.collections[c].resharding == s.collections[c].resharding
    }),
    decreases acts.len(),
{
    if acts.len() > 0 {
        lemma_frame_resharding(s, acts.drop_last(), c);
        assert(keeps_resharding(acts[acts.len() - 1]));
        match acts[acts.len() - 1] { // [QD19] several shards put: the closed form
            qa::Act::PutShards { c: x, shards, key } => {
                if qa::apply_all(s, acts.drop_last()).collections.contains_key(x) { lemma_put_shards(qa::apply_all(s, acts.drop_last()).collections[x], shards, key); }
            },
            _ => {},
        }
    }
}

/// [QD12-4] A replica-state change's actions leave the resharding record alone: quiet before, quiet at every crash
/// point.
pub proof fn lemma_set_quiet(s: m::CState, c: m::CId, shard: m::ShardId, peer: m::PeerId, st: m::RState, j: int)
    requires 0 <= j <= set_acts(s, c, shard, peer, st).len(), quiet_for(s, c, st),
    ensures quiet_for(qa::apply_all(s, set_acts(s, c, shard, peer, st).take(j)), c, st),
{
    let acts = set_acts(s, c, shard, peer, st);
    let coll = s.collections[c];
    assert forall|i: int| 0 <= i < acts.take(j).len() implies keeps_resharding(#[trigger] acts.take(j)[i]) by {
        assert(acts.take(j)[i] == acts[i]);
        if set_aborts(coll, shard, peer, st) {
            let ab = abort_acts(coll, c, crate::protocol::Qdrant::model::involving(coll, shard, peer), None);
            if i < ab.len() { assert(acts[i] == ab[i]); }
        }
    }
    lemma_frame_resharding(s, acts.take(j), c);
}

/// A collection's transfers are well formed, if it exists.
pub open spec fn coll_ok(s: m::CState, c: m::CId) -> bool {
    s.collections.contains_key(c) ==> crate::protocol::Qdrant::safety::coll_transfers_ok(s.collections[c])
}

/// P1 for a replica-state change, on the view.
pub proof fn lemma_set_replay(s: m::CState, c: m::CId, shard: m::ShardId, peer: m::PeerId, st: m::RState, from: Option<m::RState>, j: int)
    requires
        set_accepts(s, c, shard, peer, st, from), coll_ok(s, c),
        e1b_free(s, c, shard, peer, st), e1c_free(s, c, shard, peer, st, from),
        0 <= j <= set_acts(s, c, shard, peer, st).len(),
    ensures ({
        let acts = set_acts(s, c, shard, peer, st);
        let mid = qa::apply_all(s, acts.take(j));
        let goal = qa::apply_all(s, acts);
        &&& coll_ok(mid, c)
        &&& quiet_for(s, c, st) ==> quiet_for(mid, c, st) // [QD12-4]
        &&& if set_accepts(mid, c, shard, peer, st, from) {
            qa::apply_all(mid, set_acts(mid, c, shard, peer, st)) == goal
                && replay_shaped(s, acts, j, set_acts(mid, c, shard, peer, st)) // [QD5a-2]
        } else {
            mid == goal
        }
    }),
{
    let coll = s.collections[c];
    let acts = set_acts(s, c, shard, peer, st);
    let sa = qa::Act::SetReplicaState { c, shard, peer, st };
    let mid = qa::apply_all(s, acts.take(j));
    if quiet_for(s, c, st) { lemma_set_quiet(s, c, shard, peer, st, j); } // [QD12-4]
    if j == 0 {
        assert(acts.take(0) =~= Seq::<qa::Act>::empty());
        assert(Seq::<qa::Act>::empty() + acts.skip(0) =~= acts);
        lemma_shaped_none(s, acts, 0);
        return;
    }
    if !set_aborts(coll, shard, peer, st) {
        // acts = [sa], j = 1: the goal
        assert(acts =~= seq![sa]);
        assert(acts.take(1) =~= acts);
        lemma_one(s, sa);
        let g = qa::apply(s, sa);
        assert(g.collections[c].transfers == coll.transfers);
        assert(g.collections[c].shards.dom() =~= coll.shards.dom());
        crate::protocol::Qdrant::p2::lemma_transfers_ok_sub(coll, g.collections[c]);
        assert(set_acts(g, c, shard, peer, st) =~= seq![sa]);
        lemma_set_same(g, c, shard, peer, st);
        lemma_one(g, sa);
        lemma_shaped_one(s, acts, 1, sa); // [QD5a-2]
        assert(seq![sa] + acts.skip(1) =~= seq![sa]);
        return;
    }
    // a deactivation that aborts the transfer t the replica takes part in
    let t = crate::protocol::Qdrant::model::involving(coll, shard, peer);
    assert(coll.transfers.contains(t) && t.involves(shard, peer));
    let u = qa::Act::UnregisterTransfer { c, k: t.key() };
    let present = dest_present(coll, t, None);
    let r1 = discarded(coll, shard, peer);
    // the state after the discard
    let m1 = if present { qa::apply(s, acts[0]) } else { s };
    if present {
        assert(acts.take(1) =~= seq![acts[0]]);
        lemma_one(s, acts[0]);
    }
    assert(m1.collections.contains_key(c));
    let c1 = m1.collections[c];
    assert(c1.transfers == coll.transfers);
    assert(c1.shards.dom() =~= coll.shards.dom());
    assert(c1.shards[shard] == r1);
    assert(crate::protocol::Qdrant::model::involving(c1, shard, peer) == t);
    // after the unregistration
    let m2 = qa::apply(m1, u);
    let c2 = m2.collections[c];
    assert(c2.shards == c1.shards);
    assert(c2.transfers.subset_of(coll.transfers));
    crate::protocol::Qdrant::p2::lemma_transfers_ok_sub(coll, c1);
    crate::protocol::Qdrant::p2::lemma_transfers_ok_sub(coll, c2);
    if crate::protocol::Qdrant::model::involved(c2, shard, peer) {
        let y = choose|y: m::Transfer| #[trigger] c2.transfers.contains(y) && y.involves(shard, peer);
        assert(coll.transfers.contains(y));
        lemma_involving_unique(coll, y, t, shard, peer);
    }
    let goal = qa::apply(m2, sa);
    let k = if present { 2int } else { 1int };
    assert(acts.len() == k + 1);
    assert(acts[k - 1] == u && acts[k] == sa);
    if present {
        assert(acts.take(2) =~= seq![acts[0], u]);
        lemma_two(s, acts[0], u);
        assert(acts =~= seq![acts[0], u, sa]);
        assert(seq![acts[0], u, sa].drop_last() =~= seq![acts[0], u]);
        lemma_apply_all_push(s, seq![acts[0], u], sa);
    } else {
        assert(acts.take(1) =~= seq![u]);
        lemma_one(s, u);
        assert(acts =~= seq![u, sa]);
        lemma_two(s, u, sa);
    }
    assert(qa::apply_all(s, acts) == goal);
    let cg = goal.collections[c];
    assert(cg.transfers == c2.transfers);
    assert(cg.shards.dom() =~= coll.shards.dom());
    crate::protocol::Qdrant::p2::lemma_transfers_ok_sub(coll, cg);
    if j == k + 1 {
        // at the goal: a replay sets the same state again
        assert(acts.take(j) =~= acts);
        if set_accepts(goal, c, shard, peer, st, from) {
            assert(!crate::protocol::Qdrant::model::involved(cg, shard, peer)) by {
                if crate::protocol::Qdrant::model::involved(cg, shard, peer) {
                    let y = choose|y: m::Transfer| #[trigger] cg.transfers.contains(y) && y.involves(shard, peer);
                    assert(c2.transfers.contains(y));
                }
            }
            assert(set_acts(goal, c, shard, peer, st) =~= seq![sa]);
            lemma_set_same(goal, c, shard, peer, st);
            lemma_one(goal, sa);
            lemma_shaped_one(s, acts, j, sa); // [QD5a-2]
            assert(seq![sa] + acts.skip(j) =~= seq![sa]);
        }
    } else if j == k {
        // after the unregistration: the replay only sets the state
        assert(acts.take(k) =~= acts.take(k));
        assert(set_acts(m2, c, shard, peer, st) =~= Seq::<qa::Act>::empty() + acts.skip(k));
        assert(qa::apply_all(m2, Seq::<qa::Act>::empty()) == m2);
        if present {
            assert(acts.take(2) =~= seq![acts[0], u]);
        } else {
            assert(acts.take(1) =~= seq![u]);
        }
        lemma_shaped_none(s, acts, k);
    } else {
        // j = 1 with a discard: after it, the replay aborts again
        assert(present && j == 1);
        assert(acts.take(1) =~= seq![acts[0]]);
        if t.sync {
            assert(set_acts(m1, c, shard, peer, st) =~= seq![acts[0]] + acts.skip(1));
            lemma_set_same(m1, c, t.shard, t.to, m::RState::Dead);
            lemma_one(m1, acts[0]);
            lemma_shaped_one(s, acts, 1, acts[0]);
        } else {
            assert(set_acts(m1, c, shard, peer, st) =~= Seq::<qa::Act>::empty() + acts.skip(1));
            assert(qa::apply_all(m1, Seq::<qa::Act>::empty()) == m1);
            lemma_shaped_none(s, acts, 1);
        }
    }
}

// ---------------------------------------------------------------------------------------------
// A replica removal, on the view
// ---------------------------------------------------------------------------------------------

/// When Qdrant accepts one replica removal (`plan_replica_changes`), on the view.
pub open spec fn remove_accepts(s: m::CState, c: m::CId, shard: m::ShardId, peer: m::PeerId) -> bool {
    let coll = s.collections[c];
    let r = coll.shards[shard];
    &&& s.collections.contains_key(c)
    &&& coll.shards.contains_key(shard)
    &&& r.contains_key(peer)
    &&& !(r.len() == 1 || last_source(r, peer))
}

/// [QD13-3b] The resharding in progress, if any, can still be aborted (readers do not use the new ring yet).
pub open spec fn stage_ok(coll: m::Coll) -> bool {
    coll.resharding is Some ==> coll.resharding.unwrap().stage.rank() < 1
}

/// [QD13-3b] When Qdrant accepts one replica removal, with moves registered: as `remove_accepts`, and if the replica
/// takes part in a move, the abort of that move must be accepted (it aborts the resharding in progress).
pub open spec fn remove_accepts_w(s: m::CState, c: m::CId, shard: m::ShardId, peer: m::PeerId) -> bool {
    &&& remove_accepts(s, c, shard, peer)
    &&& crate::protocol::Qdrant::model::touched(s.collections[c], shard, peer) ==> stage_ok(s.collections[c])
}

/// A removal's state-changing actions: the abort of the transfer the replica takes part in (leaving the replica to
/// the removal), then the removal.
pub open spec fn remove_acts(s: m::CState, c: m::CId, shard: m::ShardId, peer: m::PeerId) -> Seq<qa::Act> {
    let coll = s.collections[c];
    let abort = if crate::protocol::Qdrant::model::involved(coll, shard, peer) {
        abort_acts(coll, c, crate::protocol::Qdrant::model::involving(coll, shard, peer), Some((shard, peer)))
    } else {
        Seq::empty()
    };
    abort.push(qa::Act::RemoveReplica { c, shard, peer })
}

/// Premise E1 (findings.md, #10894): when the removal's abort discards a replica, the removed replica is still not
/// the shard's last source of truth, nor its only replica.
pub open spec fn e1_free(s: m::CState, c: m::CId, shard: m::ShardId, peer: m::PeerId) -> bool {
    let coll = s.collections[c];
    let r1 = crate::protocol::Qdrant::model::discard_dest(coll,
        crate::protocol::Qdrant::model::involving(coll, shard, peer), Some((shard, peer))).shards[shard];
    crate::protocol::Qdrant::model::involved(coll, shard, peer) ==> !(r1.len() == 1 || last_source(r1, peer))
}

/// P1 for one replica removal, on the view.
pub proof fn lemma_remove_replay(s: m::CState, c: m::CId, shard: m::ShardId, peer: m::PeerId, j: int)
    requires
        remove_accepts(s, c, shard, peer), coll_ok(s, c), e1_free(s, c, shard, peer),
        0 <= j <= remove_acts(s, c, shard, peer).len(),
    ensures ({
        let acts = remove_acts(s, c, shard, peer);
        let mid = qa::apply_all(s, acts.take(j));
        let goal = qa::apply_all(s, acts);
        &&& coll_ok(mid, c)
        &&& if remove_accepts(mid, c, shard, peer) {
            qa::apply_all(mid, remove_acts(mid, c, shard, peer)) == goal
                && replay_shaped(s, acts, j, remove_acts(mid, c, shard, peer)) // [QD5a-2]
        } else {
            mid == goal
        }
    }),
{
    let coll = s.collections[c];
    let acts = remove_acts(s, c, shard, peer);
    let rm = qa::Act::RemoveReplica { c, shard, peer };
    let skip = Some((shard, peer));
    if j == 0 {
        assert(acts.take(0) =~= Seq::<qa::Act>::empty());
        assert(Seq::<qa::Act>::empty() + acts.skip(0) =~= acts);
        lemma_shaped_none(s, acts, 0);
        return;
    }
    if !crate::protocol::Qdrant::model::involved(coll, shard, peer) {
        assert(acts =~= seq![rm]);
        assert(acts.take(1) =~= acts);
        lemma_one(s, rm);
        let g = qa::apply(s, rm);
        assert(g.collections[c].transfers == coll.transfers);
        assert(g.collections[c].shards.dom() =~= coll.shards.dom());
        crate::protocol::Qdrant::p2::lemma_transfers_ok_sub(coll, g.collections[c]);
        assert(!g.collections[c].shards[shard].contains_key(peer));
        return;
    }
    let t = crate::protocol::Qdrant::model::involving(coll, shard, peer);
    assert(coll.transfers.contains(t) && t.involves(shard, peer));
    let u = qa::Act::UnregisterTransfer { c, k: t.key() };
    let present = dest_present(coll, t, skip);
    let r1 = crate::protocol::Qdrant::model::discard_dest(coll, t, skip).shards[shard];
    let m1 = if present { qa::apply(s, acts[0]) } else { s };
    if present {
        assert(acts.take(1) =~= seq![acts[0]]);
        lemma_one(s, acts[0]);
    }
    let c1 = m1.collections[c];
    assert(m1.collections.contains_key(c));
    assert(c1.transfers == coll.transfers);
    assert(c1.shards.dom() =~= coll.shards.dom());
    assert(c1.shards[shard] == r1);
    assert(crate::protocol::Qdrant::model::involving(c1, shard, peer) == t);
    let m2 = qa::apply(m1, u);
    let c2 = m2.collections[c];
    assert(c2.shards == c1.shards);
    assert(c2.transfers.subset_of(coll.transfers));
    crate::protocol::Qdrant::p2::lemma_transfers_ok_sub(coll, c1);
    crate::protocol::Qdrant::p2::lemma_transfers_ok_sub(coll, c2);
    if crate::protocol::Qdrant::model::involved(c2, shard, peer) {
        let y = choose|y: m::Transfer| #[trigger] c2.transfers.contains(y) && y.involves(shard, peer);
        assert(coll.transfers.contains(y));
        lemma_involving_unique(coll, y, t, shard, peer);
    }
    let goal = qa::apply(m2, rm);
    let k = if present { 2int } else { 1int };
    if present {
        assert(acts =~= seq![acts[0], u, rm]);
        assert(acts.take(2) =~= seq![acts[0], u]);
        lemma_two(s, acts[0], u);
        assert(seq![acts[0], u, rm].drop_last() =~= seq![acts[0], u]);
        lemma_apply_all_push(s, seq![acts[0], u], rm);
    } else {
        assert(acts =~= seq![u, rm]);
        assert(acts.take(1) =~= seq![u]);
        lemma_one(s, u);
        lemma_two(s, u, rm);
    }
    assert(qa::apply_all(s, acts) == goal);
    let cg = goal.collections[c];
    assert(cg.transfers == c2.transfers);
    assert(cg.shards.dom() =~= coll.shards.dom());
    crate::protocol::Qdrant::p2::lemma_transfers_ok_sub(coll, cg);
    if j == k + 1 {
        assert(acts.take(j) =~= acts);
        assert(!cg.shards[shard].contains_key(peer));
    } else if j == k {
        assert(remove_acts(m2, c, shard, peer) =~= Seq::<qa::Act>::empty() + acts.skip(k));
        assert(qa::apply_all(m2, Seq::<qa::Act>::empty()) == m2);
        lemma_shaped_none(s, acts, k);
    } else {
        assert(present && j == 1);
        if t.sync {
            assert(remove_acts(m1, c, shard, peer) =~= seq![acts[0]] + acts.skip(1));
            lemma_set_same(m1, c, t.shard, t.to, m::RState::Dead);
            lemma_one(m1, acts[0]);
            lemma_shaped_one(s, acts, 1, acts[0]);
        } else {
            assert(remove_acts(m1, c, shard, peer) =~= Seq::<qa::Act>::empty() + acts.skip(1));
            assert(qa::apply_all(m1, Seq::<qa::Act>::empty()) == m1);
            lemma_shaped_none(s, acts, 1);
        }
    }
}

// ---------------------------------------------------------------------------------------------
// The test, verified
// ---------------------------------------------------------------------------------------------

/// Apply the first `n` actions (`ClusterState::apply_action`, as storage executes them).
#[verifier::deprecated_postcondition_mut_ref_style(false)]
pub fn apply_prefix(state: &mut ClusterState, actions: &Vec<Action>, n: usize)
    requires n <= actions.len(),
    ensures
        gate(*old(state)) && in_slice(actions@) ==> gate(*final(state))
            && view(*final(state)) == qa::apply_all(view(*old(state)), acts_view(actions@.take(n as int))),
        keeps_aliases_and_peers(actions@) ==> final(state).aliases == old(state).aliases
            && final(state).peer_address_by_id == old(state).peer_address_by_id
            && final(state).peer_metadata_by_id == old(state).peer_metadata_by_id,
        n == 0 ==> *final(state) == *old(state),
{
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n <= actions.len(),
            i == 0 ==> *state == *old(state),
            gate(*old(state)) && in_slice(actions@) ==> gate(*state)
                && view(*state) == qa::apply_all(view(*old(state)), acts_view(actions@.take(i as int))),
            keeps_aliases_and_peers(actions@) ==> state.aliases == old(state).aliases
                && state.peer_address_by_id == old(state).peer_address_by_id
                && state.peer_metadata_by_id == old(state).peer_metadata_by_id,
        decreases n - i,
    {
        proof {
            if gate(*old(state)) && in_slice(actions@) {
                assert(act_view(actions@[i as int]) is Some);
                lemma_acts_take(view(*old(state)), actions@, i as int);
            }
        }
        state.apply_action(&actions[i]);
        i += 1;
    }
}

/// `replay_after_crash_converges` for the transfer operations of the first slice (start, finish, abort): every crash
/// point, every input of the slice that satisfies P2, under premise L9 for a start. States are compared through the
/// view.
pub fn replay_transfer(
    state: &ClusterState,
    context: &NodeContext,
    name: &str,
    operation: &ShardTransferOperations,
    crash_after: usize,
)
    requires
        gate(*state), crate::protocol::Qdrant::safety::inv(view(*state)), context.is_distributed,
        transfer_in_scope(*operation),
        start_of(*operation) is Some ==> l9_free(view(*state), resolve(*state, name@)@, transfer_view(start_of(*operation).unwrap())),
{
    let ghost c = resolve(*state, name@)@;
    let ghost s0 = view(*state);
    proof { lemma_inv_coll(s0, c); }
    let Ok(actions) = state.plan_transfer(context, name, operation) else {
        return;
    };
    let mut goal = state.clone();
    apply_prefix(&mut goal, &actions, actions.len());
    if crash_after > actions.len() {
        return;
    }
    let mut crashed = state.clone();
    apply_prefix(&mut crashed, &actions, crash_after);
    let ghost at_crash = view(crashed);
    proof {
        let a = acts_view(actions@);
        assert(actions@.take(actions@.len() as int) =~= actions@);
        lemma_acts_view_take(actions@, crash_after as int);
        lemma_strip_prefix(a, crash_after as int);
        lemma_strip_apply(s0, a.take(crash_after as int));
        lemma_strip_apply(s0, a);
        let j = strip(a.take(crash_after as int)).len() as int;
        lemma_transfer_replay(s0, c, *operation, j);
        assert(resolve(crashed, name@) == resolve(*state, name@));
    }
    match crashed.plan_transfer(context, name, operation) {
        Ok(again) => {
            apply_prefix(&mut crashed, &again, again.len());
            proof {
                assert(again@.take(again@.len() as int) =~= again@);
                lemma_strip_apply(at_crash, acts_view(again@));
            }
            assert(view(crashed) == view(goal));
        },
        Err(_) => {
            assert(at_crash == view(goal));
        },
    }
}

/// `replay_after_crash_converges` for `DeleteCollection`: every crash point, every input of the first slice.
pub fn replay_delete(state: &ClusterState, op: &DeleteCollectionOperation, crash_after: usize)
    requires gate(*state),
{
    let ghost s0 = view(*state);
    let actions = state.plan_delete_collection(op);
    let mut goal = state.clone();
    apply_prefix(&mut goal, &actions, actions.len());
    if crash_after > actions.len() {
        return;
    }
    let mut crashed = state.clone();
    apply_prefix(&mut crashed, &actions, crash_after);
    let ghost at_crash = view(crashed);
    proof {
        let a = acts_view(actions@);
        assert(actions@.take(actions@.len() as int) =~= actions@);
        lemma_acts_view_take(actions@, crash_after as int);
        lemma_strip_prefix(a, crash_after as int);
        lemma_strip_apply(s0, a.take(crash_after as int));
        lemma_strip_apply(s0, a);
        lemma_delete_replay(s0, op.0@, strip(a.take(crash_after as int)).len() as int);
    }
    let again = crashed.plan_delete_collection(op);
    apply_prefix(&mut crashed, &again, again.len());
    proof {
        assert(again@.take(again@.len() as int) =~= again@);
        lemma_strip_apply(at_crash, acts_view(again@));
    }
    assert(view(crashed) == view(goal));
}

/// `replay_after_crash_converges` for `CreateCollection` with a distribution: every crash point, every input of the
/// first slice.
pub fn replay_create(state: &ClusterState, context: &NodeContext, op: &CreateCollectionOperation, crash_after: usize)
    requires gate(*state), op.distribution is Some,
{
    let ghost s0 = view(*state);
    let Ok(actions) = state.plan_create_collection(context, op) else {
        return;
    };
    let mut goal = state.clone();
    apply_prefix(&mut goal, &actions, actions.len());
    if crash_after > actions.len() {
        return;
    }
    let mut crashed = state.clone();
    apply_prefix(&mut crashed, &actions, crash_after);
    let ghost at_crash = view(crashed);
    proof {
        assert(actions@.take(actions@.len() as int) =~= actions@);
        lemma_strip_apply(s0, acts_view(actions@));
        if crash_after == 1 {
            assert(actions@.take(1) =~= actions@);
            lemma_collections_view(crashed.collections@, op.collection_name);
            lemma_collections_view(state.collections@, op.collection_name);
        }
    }
    match crashed.plan_create_collection(context, op) {
        Ok(again) => {
            apply_prefix(&mut crashed, &again, again.len());
            proof {
                assert(again@.take(again@.len() as int) =~= again@);
                lemma_strip_apply(at_crash, acts_view(again@));
            }
            assert(view(crashed) == view(goal));
        },
        Err(_) => {
            assert(at_crash == view(goal));
        },
    }
}

/// `replay_after_crash_converges` for `SetShardReplicaState`: every crash point, every input of the first slice
/// that satisfies P2, under premises E1b and E1c.
pub fn replay_set_state(state: &ClusterState, context: &NodeContext, op: &SetShardReplicaState, crash_after: usize)
    requires
        gate(*state), crate::protocol::Qdrant::safety::inv(view(*state)),
        e1b_free(view(*state), resolve(*state, op.collection_name@)@, op.shard_id, op.peer_id, rstate_view(op.state)),
        e1c_free(view(*state), resolve(*state, op.collection_name@)@, op.shard_id, op.peer_id, rstate_view(op.state),
            opt_rstate_view(op.from_state)),
        // [QD12-4] no resharding in progress when the replica is deactivated
        quiet_for(view(*state), resolve(*state, op.collection_name@)@, rstate_view(op.state)),
{
    let ghost c = resolve(*state, op.collection_name@)@;
    let ghost s0 = view(*state);
    proof { lemma_inv_coll(s0, c); }
    let Ok(actions) = state.plan_set_shard_replica_state(context, op) else {
        return;
    };
    let mut goal = state.clone();
    apply_prefix(&mut goal, &actions, actions.len());
    if crash_after > actions.len() {
        return;
    }
    let mut crashed = state.clone();
    apply_prefix(&mut crashed, &actions, crash_after);
    let ghost at_crash = view(crashed);
    proof {
        let a = acts_view(actions@);
        assert(actions@.take(actions@.len() as int) =~= actions@);
        lemma_acts_view_take(actions@, crash_after as int);
        lemma_strip_prefix(a, crash_after as int);
        lemma_strip_apply(s0, a.take(crash_after as int));
        lemma_strip_apply(s0, a);
        let j = strip(a.take(crash_after as int)).len() as int;
        lemma_set_replay(s0, c, op.shard_id, op.peer_id, rstate_view(op.state), opt_rstate_view(op.from_state), j);
        assert(resolve(crashed, op.collection_name@) == resolve(*state, op.collection_name@));
    }
    match crashed.plan_set_shard_replica_state(context, op) {
        Ok(again) => {
            apply_prefix(&mut crashed, &again, again.len());
            proof {
                assert(again@.take(again@.len() as int) =~= again@);
                lemma_strip_apply(at_crash, acts_view(again@));
            }
            assert(view(crashed) == view(goal));
        },
        Err(_) => {
            assert(at_crash == view(goal));
        },
    }
}

/// `replay_after_crash_converges` for `UpdateCollection` with one replica removal and no configuration change: every
/// crash point, every input of the first slice that satisfies P2, with the cancellation fix, under premise E1.
pub fn replay_update(state: &ClusterState, context: &NodeContext, op: &UpdateCollectionOperation, crash_after: usize)
    requires
        gate(*state), crate::protocol::Qdrant::safety::inv(view(*state)), cancellation_fixed(*state),
        crate::ports::qdrant::csm::action::update_is_empty(op.update_collection), update_op_view(*state, *op) is Some,
        e1_free(view(*state), resolve(*state, op.collection_name@)@,
            change_shard(op.shard_replica_changes.unwrap()@[0]), change_peer(op.shard_replica_changes.unwrap()@[0])),
{
    let ghost c = resolve(*state, op.collection_name@)@;
    let ghost s0 = view(*state);
    let ghost shard = change_shard(op.shard_replica_changes.unwrap()@[0]);
    let ghost peer = change_peer(op.shard_replica_changes.unwrap()@[0]);
    proof { lemma_inv_coll(s0, c); }
    let Ok(actions) = state.plan_update_collection(context, op) else {
        return;
    };
    let mut goal = state.clone();
    apply_prefix(&mut goal, &actions, actions.len());
    if crash_after > actions.len() {
        return;
    }
    let mut crashed = state.clone();
    apply_prefix(&mut crashed, &actions, crash_after);
    let ghost at_crash = view(crashed);
    proof {
        let a = acts_view(actions@);
        assert(actions@.take(actions@.len() as int) =~= actions@);
        lemma_acts_view_take(actions@, crash_after as int);
        lemma_strip_prefix(a, crash_after as int);
        lemma_strip_apply(s0, a.take(crash_after as int));
        lemma_strip_apply(s0, a);
        let j = strip(a.take(crash_after as int)).len() as int;
        lemma_remove_replay(s0, c, shard, peer, j);
        assert(resolve(crashed, op.collection_name@) == resolve(*state, op.collection_name@));
    }
    match crashed.plan_update_collection(context, op) {
        Ok(again) => {
            apply_prefix(&mut crashed, &again, again.len());
            proof {
                assert(again@.take(again@.len() as int) =~= again@);
                lemma_strip_apply(at_crash, acts_view(again@));
            }
            assert(view(crashed) == view(goal));
        },
        Err(_) => {
            assert(at_crash == view(goal));
        },
    }
}

// ---------------------------------------------------------------------------------------------
// [QD5a-2] P1 for a committed operation, as the machine's `plan` sees it
// ---------------------------------------------------------------------------------------------

/// The collection-metadata operations P1 covers (the seven of QD4-2), and what each needs of the state it is planned
/// on, at any state of the slice.
pub open spec fn meta_p1_scope(s: ClusterState, ctx: NodeContext, o: CollectionMetaOperations) -> bool {
    // [QD12-5] no move is registered (the first slice's proofs assume ordinary transfers only)
    calm(view(s)) && match o {
        CollectionMetaOperations::TransferShard(name, op) =>
            ctx.is_distributed && transfer_in_scope(op) && transfers_ok_for(view(s), resolve(s, name@)@, op),
        CollectionMetaOperations::SetShardReplicaState(op) => coll_ok(view(s), resolve(s, op.collection_name@)@)
            && quiet_for(view(s), resolve(s, op.collection_name@)@, rstate_view(op.state)), // [QD12-4]
        CollectionMetaOperations::UpdateCollection(op) =>
            coll_ok(view(s), resolve(s, op.collection_name@)@) && cancellation_fixed(s)
                && crate::ports::qdrant::csm::action::update_is_empty(op.update_collection)
                && update_op_view(s, op) is Some,
        CollectionMetaOperations::CreateCollection(op) => op.distribution is Some,
        CollectionMetaOperations::DeleteCollection(op) => true,
        _ => false,
    }
}

/// When the plan accepts the operation.
pub open spec fn meta_p1_accepts(s: ClusterState, ctx: NodeContext, o: CollectionMetaOperations) -> bool {
    match o {
        CollectionMetaOperations::TransferShard(name, op) => transfer_accepts(view(s), resolve(s, name@)@, op),
        CollectionMetaOperations::SetShardReplicaState(op) =>
            set_accepts(view(s), resolve(s, op.collection_name@)@, op.shard_id, op.peer_id, rstate_view(op.state),
                opt_rstate_view(op.from_state)),
        CollectionMetaOperations::UpdateCollection(op) =>
            remove_accepts(view(s), resolve(s, op.collection_name@)@, change_shard(op.shard_replica_changes.unwrap()@[0]),
                change_peer(op.shard_replica_changes.unwrap()@[0])),
        CollectionMetaOperations::CreateCollection(op) => create_accepts(s, ctx, op),
        CollectionMetaOperations::DeleteCollection(op) => true,
        _ => false,
    }
}

/// An accepted plan's state-changing actions.
pub open spec fn meta_p1_acts(s: ClusterState, o: CollectionMetaOperations) -> Seq<qa::Act> {
    match o {
        CollectionMetaOperations::TransferShard(name, op) => transfer_acts(view(s), resolve(s, name@)@, op),
        CollectionMetaOperations::SetShardReplicaState(op) =>
            set_acts(view(s), resolve(s, op.collection_name@)@, op.shard_id, op.peer_id, rstate_view(op.state)),
        CollectionMetaOperations::UpdateCollection(op) =>
            remove_acts(view(s), resolve(s, op.collection_name@)@, change_shard(op.shard_replica_changes.unwrap()@[0]),
                change_peer(op.shard_replica_changes.unwrap()@[0])),
        CollectionMetaOperations::CreateCollection(op) => create_acts(op),
        CollectionMetaOperations::DeleteCollection(op) => seq![qa::Act::DropCollection { c: op.0@ }],
        _ => Seq::empty(),
    }
}

/// The premises P1 takes on the state of the first attempt (QD4-2): P2's invariant, L9 for a start, E1b and E1c for
/// a replica-state change, E1 for a removal.
pub open spec fn meta_p1_premises(s: ClusterState, o: CollectionMetaOperations) -> bool {
    &&& crate::protocol::Qdrant::safety::inv(view(s))
    &&& match o {
        CollectionMetaOperations::TransferShard(name, op) =>
            start_of(op) is Some ==> l9_free(view(s), resolve(s, name@)@, transfer_view(start_of(op).unwrap())),
        CollectionMetaOperations::SetShardReplicaState(op) =>
            e1b_free(view(s), resolve(s, op.collection_name@)@, op.shard_id, op.peer_id, rstate_view(op.state))
            && e1c_free(view(s), resolve(s, op.collection_name@)@, op.shard_id, op.peer_id, rstate_view(op.state),
                opt_rstate_view(op.from_state)),
        CollectionMetaOperations::UpdateCollection(op) =>
            e1_free(view(s), resolve(s, op.collection_name@)@, change_shard(op.shard_replica_changes.unwrap()@[0]),
                change_peer(op.shard_replica_changes.unwrap()@[0])),
        _ => true,
    }
}

/// The same for a committed operation (only collection-metadata operations are covered).
/// [QD13-3] The first slice's operations P3 covers with moves registered or a resharding in progress (P1's scope asks
/// for neither): an ordinary transfer's start, finish and abort, a replica-state change, a proposer-placed creation,
/// a deletion, a replica removal.
pub open spec fn meta_w_scope(s: ClusterState, o: CollectionMetaOperations) -> bool {
    match o {
        CollectionMetaOperations::TransferShard(_, op) => transfer_in_scope(op),
        // [QD13-3b] a deactivation: of a replica in no move, or only in moves of the resharding it aborts first
        CollectionMetaOperations::SetShardReplicaState(op) => rstate_view(op.state) is Dead
            ==> dead_plain(view(s), resolve(s, op.collection_name@)@, op.shard_id, op.peer_id),
        CollectionMetaOperations::CreateCollection(op) => op.distribution is Some,
        CollectionMetaOperations::DeleteCollection(_) => true,
        // [QD13-3b] one replica removal with no configuration change
        CollectionMetaOperations::UpdateCollection(op) =>
            crate::ports::qdrant::csm::action::update_is_empty(op.update_collection)
                && op.shard_replica_changes is Some && op.shard_replica_changes.unwrap()@.len() == 1,
        _ => false,
    }
}

/// [QD13-3] When the plan accepts such an operation, with moves registered.
pub open spec fn meta_w_accepts(s: ClusterState, ctx: NodeContext, o: CollectionMetaOperations) -> bool {
    match o {
        CollectionMetaOperations::TransferShard(name, op) =>
            ctx.is_distributed && transfer_accepts_w(view(s), resolve(s, name@)@, op),
        CollectionMetaOperations::UpdateCollection(op) =>
            remove_accepts_w(view(s), resolve(s, op.collection_name@)@, change_shard(op.shard_replica_changes.unwrap()@[0]),
                change_peer(op.shard_replica_changes.unwrap()@[0])),
        CollectionMetaOperations::SetShardReplicaState(op) =>
            set_accepts_w(view(s), resolve(s, op.collection_name@)@, op.shard_id, op.peer_id, rstate_view(op.state),
                opt_rstate_view(op.from_state)),
        _ => meta_p1_accepts(s, ctx, o),
    }
}

/// [QD13-3] Two states that agree on the compared part agree on that acceptance.
pub proof fn lemma_w_same_hview(c: ClusterState, s: ClusterState, ctx: NodeContext, o: CollectionMetaOperations)
    requires hview(c) == hview(s),
    ensures meta_w_accepts(c, ctx, o) == meta_w_accepts(s, ctx, o), meta_w_scope(c, o) == meta_w_scope(s, o),
{
    assert(forall|name: Seq<char>| resolve(c, name) == resolve(s, name));
    lemma_p1_same_hview(c, s, ctx, ConsensusOperations::CollectionMeta(Box::new(o)));
    lemma_view_names(c, s);
}

pub open spec fn p1_scope(s: ClusterState, ctx: NodeContext, o: ConsensusOperations) -> bool {
    match o { ConsensusOperations::CollectionMeta(mo) => meta_p1_scope(s, ctx, *mo), _ => false }
}

/// [QD12-5] The action registers no move and creates no collection with moves.
pub open spec fn calm_act(a: qa::Act) -> bool {
    match a {
        qa::Act::RegisterMove { .. } => false,
        qa::Act::CreateCollection { c: _, coll } => coll.moves == Set::<m::Move>::empty(),
        _ => true,
    }
}

/// [QD12-5] Such actions keep the state calm.
pub proof fn lemma_calm_apply(s: m::CState, acts: Seq<qa::Act>)
    requires calm(s), forall|i: int| 0 <= i < acts.len() ==> calm_act(#[trigger] acts[i]),
    ensures calm(qa::apply_all(s, acts)),
    decreases acts.len(),
{
    if acts.len() > 0 {
        lemma_calm_apply(s, acts.drop_last());
        let u = qa::apply_all(s, acts.drop_last());
        let a = acts[acts.len() - 1];
        assert(calm_act(a));
        let t = qa::apply(u, a);
        match a { // [QD19] several shards put: the closed form
            qa::Act::PutShards { c: x, shards, key } => {
                if u.collections.contains_key(x) { lemma_put_shards(u.collections[x], shards, key); }
            },
            _ => {},
        }
        assert forall|c: m::CId| #![trigger t.collections[c]] t.collections.contains_key(c)
            implies t.collections[c].moves == Set::<m::Move>::empty() by {
            if u.collections.contains_key(c) { assert(u.collections[c].moves == Set::<m::Move>::empty()); }
            if t.collections[c].moves != u.collections[c].moves {
                assert(t.collections[c].moves =~= Set::<m::Move>::empty());
            }
        }
    }
}

/// [QD12-5] P1's state-changing actions are calm.
pub proof fn lemma_p1_acts_calm(s: ClusterState, o: ConsensusOperations)
    ensures forall|i: int| 0 <= i < p1_acts(s, o).len() ==> calm_act(#[trigger] p1_acts(s, o)[i]),
{
    let acts = p1_acts(s, o);
    assert forall|i: int| 0 <= i < acts.len() implies calm_act(#[trigger] acts[i]) by {
        let a = acts[i];
        assert(!(a is RegisterMove));
        if a is CreateCollection {
            assert(a->CreateCollection_coll.moves == Set::<m::Move>::empty());
        }
    }
}

pub open spec fn p1_accepts(s: ClusterState, ctx: NodeContext, o: ConsensusOperations) -> bool {
    match o { ConsensusOperations::CollectionMeta(mo) => meta_p1_accepts(s, ctx, *mo), _ => false }
}

pub open spec fn p1_acts(s: ClusterState, o: ConsensusOperations) -> Seq<qa::Act> {
    match o { ConsensusOperations::CollectionMeta(mo) => meta_p1_acts(s, *mo), _ => Seq::empty() }
}

pub open spec fn p1_premises(s: ClusterState, o: ConsensusOperations) -> bool {
    match o { ConsensusOperations::CollectionMeta(mo) => meta_p1_premises(s, *mo), _ => false }
}

/// A deletion (it may drop aliases; P1 for it reads neither the aliases nor the peers).
pub open spec fn p1_deletes(o: ConsensusOperations) -> bool {
    match o { ConsensusOperations::CollectionMeta(mo) => *mo is DeleteCollection, _ => false }
}

/// An accepted plan leaves the aliases and the peers alone, except a deletion's.
pub open spec fn p1_keeps(o: ConsensusOperations, acts: Seq<Action>) -> bool {
    p1_deletes(o) || keeps_aliases_and_peers(acts)
}

/// A later attempt's state keeps what P1 reads besides the view: the aliases (names resolve the same) and the peers
/// (the cancellation fix still holds).
pub open spec fn p1_kept(s0: ClusterState, s: ClusterState, o: ConsensusOperations) -> bool {
    p1_deletes(o) || (s.aliases.0@ == s0.aliases.0@ && s.peer_address_by_id@ == s0.peer_address_by_id@
        && s.peer_metadata_by_id@ == s0.peer_metadata_by_id@)
}

/// Where one successful attempt from `s` leads, on the view (a rejected operation changes nothing).
pub open spec fn p1_goal(s: ClusterState, ctx: NodeContext, o: ConsensusOperations) -> m::CState {
    if p1_accepts(s, ctx, o) { qa::apply_all(view(s), p1_acts(s, o)) } else { view(s) }
}

/// Two states with the same view hold the same collection names.
pub proof fn lemma_view_names(a: ClusterState, b: ClusterState)
    requires view(a) == view(b),
    ensures a.collections@.dom() == b.collections@.dom(), a.collections@.len() == b.collections@.len(),
{
    assert forall|k: String| a.collections@.contains_key(k) <==> b.collections@.contains_key(k) by {
        lemma_collections_view(a.collections@, k);
        lemma_collections_view(b.collections@, k);
    }
    assert(a.collections@.dom() =~= b.collections@.dom());
}

/// P1 for a committed operation, from a crash after the first `j` state-changing actions of the first attempt's plan:
/// the operation is still in scope; a replay is accepted, reaches the goal, and has the trajectory shape; or it is
/// rejected, and the crash had reached the goal.
pub proof fn lemma_p1_retry(s0: ClusterState, x: ClusterState, ctx: NodeContext, o: ConsensusOperations, j: int)
    requires
        p1_scope(s0, ctx, o), p1_premises(s0, o), p1_accepts(s0, ctx, o),
        0 <= j <= p1_acts(s0, o).len(),
        view(x) == qa::apply_all(view(s0), p1_acts(s0, o).take(j)),
        p1_kept(s0, x, o),
    ensures
        p1_scope(x, ctx, o),
        p1_accepts(x, ctx, o) ==> qa::apply_all(view(x), p1_acts(x, o)) == p1_goal(s0, ctx, o)
            && replay_shaped(view(s0), p1_acts(s0, o), j, p1_acts(x, o)),
        !p1_accepts(x, ctx, o) ==> view(x) == p1_goal(s0, ctx, o),
{
    if !(o is CollectionMeta) { return; }
    let mo = o->CollectionMeta_0;
    // [QD12-5] the crash point is calm
    lemma_p1_acts_calm(s0, o);
    lemma_calm_apply(view(s0), p1_acts(s0, o).take(j));
    match *mo {
        CollectionMetaOperations::TransferShard(name, op) => {
            assert(resolve(x, name@) == resolve(s0, name@));
            lemma_transfer_replay(view(s0), resolve(s0, name@)@, op, j);
        },
        CollectionMetaOperations::SetShardReplicaState(op) => {
            assert(resolve(x, op.collection_name@) == resolve(s0, op.collection_name@));
            lemma_set_replay(view(s0), resolve(s0, op.collection_name@)@, op.shard_id, op.peer_id, rstate_view(op.state),
                opt_rstate_view(op.from_state), j);
        },
        CollectionMetaOperations::UpdateCollection(op) => {
            assert(resolve(x, op.collection_name@) == resolve(s0, op.collection_name@));
            let ch = op.shard_replica_changes.unwrap()@[0];
            lemma_remove_replay(view(s0), resolve(s0, op.collection_name@)@, change_shard(ch), change_peer(ch), j);
        },
        CollectionMetaOperations::CreateCollection(op) => {
            let a = create_acts(op);
            if j == 0 {
                assert(a.take(0) =~= Seq::<qa::Act>::empty());
                lemma_view_names(x, s0);
                lemma_shaped_none(view(s0), a, 0);
                assert(Seq::<qa::Act>::empty() + a.skip(0) =~= a);
            } else {
                assert(a.take(1) =~= a);
                lemma_one(view(s0), a[0]);
                lemma_collections_view(x.collections@, op.collection_name);
                assert(view(x).collections.contains_key(op.collection_name@));
            }
        },
        CollectionMetaOperations::DeleteCollection(op) => {
            lemma_delete_replay(view(s0), op.0@, j);
        },
        _ => {},
    }
}

/// [QD5a-2] Two states that agree on the compared part (`hview`) agree on P1's scope, acceptance and actions.
pub proof fn lemma_p1_same_hview(c: ClusterState, s: ClusterState, ctx: NodeContext, o: ConsensusOperations)
    requires hview(c) == hview(s),
    ensures
        p1_scope(c, ctx, o) == p1_scope(s, ctx, o),
        p1_accepts(c, ctx, o) == p1_accepts(s, ctx, o),
        p1_acts(c, o) == p1_acts(s, o),
{
    assert(forall|name: Seq<char>| resolve(c, name) == resolve(s, name));
    assert(cancellation_fixed(c) == cancellation_fixed(s));
    lemma_view_names(c, s);
}

/// [QD5a-2] Actions that touch neither the aliases nor the peers leave them as they were on the compared part.
pub proof fn lemma_hsteps_keeps(h: HView, acts: Seq<Action>)
    requires keeps_aliases_and_peers(acts),
    ensures hsteps(h, acts).1 == h.1, hsteps(h, acts).2 == h.2, hsteps(h, acts).3 == h.3,
    decreases acts.len(),
{
    if acts.len() > 0 {
        let d = acts.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies !(#[trigger] d[i] is UpdateAliases || d[i] is AddPeer
            || d[i] is RemovePeer || d[i] is SetPeerMetadata) by {
            assert(d[i] == acts[i]);
        }
        lemma_hsteps_keeps(h, d);
        assert(!(acts[acts.len() - 1] is UpdateAliases || acts[acts.len() - 1] is SetPeerMetadata));
    }
}

/// [QD5a-2] A storage state the first `k` actions of a plan lead to, seen through P1: on the trajectory of the plan's
/// state-changing actions, with the aliases and peers kept.
pub proof fn lemma_crash_point(s0: ClusterState, s1: ClusterState, acts: Seq<Action>, k: int, o: ConsensusOperations)
    requires in_slice_w(acts), 0 <= k <= acts.len(), hview(s1) == hsteps(hview(s0), acts.take(k)), p1_keeps(o, acts),
    ensures
        traj_point(view(s0), strip(acts_view_w(acts)), view(s1)),
        p1_kept(s0, s1, o),
        k == acts.len() ==> view(s1) == qa::apply_all(view(s0), strip(acts_view_w(acts))),
{
    let t = acts.take(k);
    assert forall|i: int| 0 <= i < t.len() implies #[trigger] act_view_w(t[i]) is Some by {
        assert(t[i] == acts[i]);
    }
    lemma_hsteps_view(hview(s0), t);
    assert(acts_view_w(acts.take(k)) =~= acts_view_w(acts).take(k)); // [QD12-5] in the wide scope
    let a = acts_view_w(acts);
    lemma_strip_apply(view(s0), a.take(k));
    lemma_strip_prefix(a, k);
    let n = strip(a.take(k)).len() as int;
    assert(qa::apply_all(view(s0), strip(a).take(n)) == view(s1));
    if !p1_deletes(o) {
        assert forall|i: int| 0 <= i < t.len() implies !(#[trigger] t[i] is UpdateAliases || t[i] is AddPeer
            || t[i] is RemovePeer || t[i] is SetPeerMetadata) by {
            assert(t[i] == acts[i]);
        }
        lemma_hsteps_keeps(hview(s0), t);
    }
    if k == acts.len() {
        assert(t =~= acts);
        lemma_strip_apply(view(s0), a);
    }
}

} // verus!
