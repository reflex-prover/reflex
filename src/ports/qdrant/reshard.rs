//! [QD12-3] Resharding in the coupling (docs/ghost-log/qdrant/roadmap.md §13): what a resharding plan must do, the
//! premises its refinement takes, and the lemmas the five plans share. Port-owned.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::protocol::Qdrant::types as m;
use crate::protocol::Qdrant::actions as qa;
use crate::protocol::Qdrant::model as qm;
use crate::protocol::Qdrant::safety as qs;
use crate::ports::qdrant::csm::action::Action;
use crate::ports::qdrant::deps::*;
use crate::ports::qdrant::csm::state::ClusterState;
use crate::ports::qdrant::support_specs::{skey_id, skey_of, uuid_id, uuid_of};
use crate::ports::qdrant::couple::*;
use crate::ports::qdrant::ops::ReshardingOperation;

verus! {

// ---------------------------------------------------------------------------------------------
// Operations, premises, the refinement statement
// ---------------------------------------------------------------------------------------------

/// The plan refines the model's resharding step on collection `c`: its actions are in the scope, the model accepts
/// the operation, and the actions lead where the model's step does.
pub open spec fn rs_refines(s: ClusterState, c: String, op: qm::Op, acts: Seq<Action>) -> bool {
    let coll = coll_view(s.collections@[c]);
    &&& in_slice_w(acts)
    &&& qm::resharding_step(coll, op) is Some
    &&& qa::apply_all(view(s), acts_view_w(acts)) == qa::on_coll(view(s), c@, qm::resharding_step(coll, op).unwrap())
}

/// No action registers or unregisters a transfer.
pub open spec fn no_transfer_acts(acts: Seq<Action>) -> bool {
    forall|i: int| 0 <= i < acts.len() ==> !(#[trigger] acts[i] is RegisterTransfer || acts[i] is UnregisterTransfer)
}

/// Actions in the wide scope that touch no transfer are in the narrow one, with the same view.
pub proof fn lemma_narrow(acts: Seq<Action>)
    requires in_slice_w(acts), no_transfer_acts(acts),
    ensures in_slice(acts), acts_view(acts) == acts_view_w(acts),
{
    assert forall|i: int| 0 <= i < acts.len() implies #[trigger] act_view(acts[i]) == act_view_w(acts[i]) by {
        assert(!(acts[i] is RegisterTransfer || acts[i] is UnregisterTransfer));
    }
    assert forall|i: int| 0 <= i < acts.len() implies #[trigger] act_view(acts[i]) is Some by {
        assert(act_view_w(acts[i]) is Some);
    }
    assert(acts_view(acts) =~= acts_view_w(acts));
}

// ---------------------------------------------------------------------------------------------
// [QD12-5] The abort's loop over the related transfers
// ---------------------------------------------------------------------------------------------

/// `ShardTransfer::is_related_to_resharding`.
pub open spec fn code_related(t: ShardTransfer, key: ReshardKey) -> bool {
    &&& t.method == Some(ShardTransferMethod::ReshardingStreamRecords)
    &&& match key.direction {
        ReshardingDirection::Up => t.to_shard_id == Some(key.shard_id),
        ReshardingDirection::Down => t.shard_id == key.shard_id,
    }
}

/// The move the abort leaves registered: the skipped transfer, if it is a move.
pub open spec fn keep_view(skip: Option<ShardTransferKey>) -> Option<m::Move> {
    match skip {
        Some(k) => if k.to_shard_id is Some { Some(mkey_view(k)) } else { None },
        None => None,
    }
}

/// What `related_transfers` returns (its filter and sort are trusted to list exactly these): the registered
/// transfers related to the resharding, but the skipped one; every such name appears.
pub open spec fn related_listing(ts: Set<ShardTransfer>, key: ReshardKey, skip: Option<ShardTransferKey>, list: Seq<ShardTransfer>) -> bool {
    &&& forall|i: int| 0 <= i < list.len() ==> ts.contains(#[trigger] list[i]) && code_related(list[i], key)
            && Some(spec_key(list[i])) != skip
    &&& forall|t: ShardTransfer| #[trigger] ts.contains(t) && code_related(t, key) && Some(spec_key(t)) != skip
            ==> exists|i: int| 0 <= i < list.len() && spec_key(#[trigger] list[i]) == spec_key(t)
}

pub open spec fn mseq(list: Seq<ShardTransfer>) -> Seq<m::Move> {
    list.map_values(|t: ShardTransfer| move_view(t))
}

/// The moves the first `n` listed transfers name.
pub open spec fn done(list: Seq<ShardTransfer>, n: int) -> Set<m::Move> {
    mseq(list).take(n).to_set()
}

/// The collection with the moves in `d` unregistered.
pub open spec fn without(coll: m::Coll, d: Set<m::Move>) -> m::Coll {
    m::Coll { moves: coll.moves.filter(|mv: m::Move| !d.contains(mv)), ..coll }
}

/// Nothing unregistered yet.
pub proof fn lemma_without_none(coll: m::Coll, list: Seq<ShardTransfer>)
    ensures without(coll, done(list, 0)) == coll,
{
    let t0 = mseq(list).take(0);
    assert forall|x: m::Move| !done(list, 0).contains(x) by {
        if done(list, 0).contains(x) {
            let i = choose|i: int| 0 <= i < t0.len() && #[trigger] t0[i] == x;
        }
    }
    assert(without(coll, done(list, 0)).moves =~= coll.moves);
}

/// One more move unregistered.
pub proof fn lemma_without_next(coll: m::Coll, list: Seq<ShardTransfer>, n: int)
    requires 0 <= n < list.len(),
    ensures ({
        let c1 = without(coll, done(list, n));
        m::Coll { moves: c1.moves.remove(move_view(list[n])), ..c1 } == without(coll, done(list, n + 1))
    }),
{
    lemma_take_set(mseq(list), n + 1);
    let c1 = without(coll, done(list, n));
    assert(mseq(list)[n] == move_view(list[n]));
    assert(c1.moves.remove(move_view(list[n])) =~= without(coll, done(list, n + 1)).moves);
}

/// A registered move whose view is `x`.
pub open spec fn move_pre(ts: Set<ShardTransfer>, x: m::Move) -> ShardTransfer {
    choose|e: ShardTransfer| #[trigger] ts.contains(e) && rmove(e) && move_view(e) == x
}

pub proof fn lemma_move_pre(ts: Set<ShardTransfer>, x: m::Move)
    requires moves_view(ts).contains(x),
    ensures ts.contains(move_pre(ts, x)), rmove(move_pre(ts, x)), move_view(move_pre(ts, x)) == x,
{
    let f = ts.filter(|t: ShardTransfer| rmove(t));
    let e = choose|e: ShardTransfer| #[trigger] f.contains(e) && move_view(e) == x;
    assert(ts.contains(e) && rmove(e) && move_view(e) == x);
}

/// The name of the registered move whose view is `x`.
pub open spec fn mkey_of(ts: Set<ShardTransfer>, x: m::Move) -> ShardTransferKey {
    spec_key(move_pre(ts, x))
}

/// The whole list unregistered: the model's `unrelated`.
pub proof fn lemma_related_all(st: State, key: ReshardKey, skip: Option<ShardTransferKey>, list: Seq<ShardTransfer>)
    requires coll_gate_w(st), related_listing(st.transfers@, key, skip, list),
    ensures
        without(coll_view(st), done(list, list.len() as int)).moves
            == qm::unrelated(coll_view(st), rkey_view(key), keep_view(skip)).moves,
{
    let coll = coll_view(st);
    let kv = rkey_view(key);
    let n = list.len() as int;
    let ms = mseq(list);
    assert(ms.take(n) =~= ms);
    let d = done(list, n);
    let l = without(coll, d).moves;
    let r = qm::unrelated(coll, kv, keep_view(skip)).moves;
    assert forall|mv: m::Move| l.contains(mv) == r.contains(mv) by {
        if coll.moves.contains(mv) {
            if d.contains(mv) {
                let j = choose|j: int| 0 <= j < ms.len() && #[trigger] ms[j] == mv;
                let t = list[j];
                assert(st.transfers@.contains(t) && code_related(t, key) && Some(spec_key(t)) != skip);
                assert(rmove(t));
                assert(m::related(mv, kv));
                assert(Some(mv) != keep_view(skip));
            } else if m::related(mv, kv) && Some(mv) != keep_view(skip) {
                lemma_move_pre(st.transfers@, mv);
                let t = move_pre(st.transfers@, mv);
                assert(code_related(t, key));
                assert(Some(spec_key(t)) != skip);
                let i = choose|i: int| 0 <= i < list.len() && spec_key(#[trigger] list[i]) == spec_key(t);
                assert(st.transfers@.contains(list[i]) && code_related(list[i], key));
                assert(rmove(list[i]));
                assert(ms[i] == mv);
                assert(ms.contains(mv));
            }
        }
    }
    assert(l =~= r);
}

// ---------------------------------------------------------------------------------------------
// [QD12-5] Operations on a move
// ---------------------------------------------------------------------------------------------

/// The plan refines the model's step on a move of collection `c`.
pub open spec fn mv_refines(s: ClusterState, c: String, op: qm::Op, acts: Seq<Action>) -> bool {
    let coll = coll_view(s.collections@[c]);
    &&& in_slice_w(acts)
    &&& qm::move_step(coll, op) is Some
    &&& qa::apply_all(view(s), acts_view_w(acts)) == qa::on_coll(view(s), c@, qm::move_step(coll, op).unwrap())
}

/// An operation on a move of an existing collection: the collection's step is the model's step.
pub proof fn lemma_mv_refines(s: ClusterState, c: String, op: qm::Op, acts: Seq<Action>)
    requires
        s.collections@.contains_key(c),
        op is StartMove || op is FinishMove || op is AbortMove,
        qm::op_coll(op) == c@,
        mv_refines(s, c, op, acts),
    ensures refines_w(s, op, acts),
{
    lemma_view_coll(s, c);
}

/// A registered move is in the view.
pub proof fn lemma_move_in_view(st: State, t: ShardTransfer)
    requires st.transfers@.contains(t), rmove(t),
    ensures coll_view(st).moves.contains(move_view(t)), move_view(t) == mkey_view(spec_key(t)),
{
    assert(st.transfers@.filter(|x: ShardTransfer| rmove(x)).contains(t));
    assert(moves_view(st.transfers@).contains(move_view(t)));
}

// ---------------------------------------------------------------------------------------------
// [QD12-5g] The moves of a deactivated or removed replica, aborted one by one
// [QD12-5h] and its ordinary transfer, wherever its name falls in the list
// ---------------------------------------------------------------------------------------------

/// One of the first `n` listed names is move `mv`'s.
pub open spec fn named(keys: Seq<ShardTransferKey>, n: int, mv: m::Move) -> bool {
    exists|j: int| 0 <= j < n && (#[trigger] keys[j]).to_shard_id is Some && mkey_view(keys[j]) == mv
}

/// One of the first `n` listed names is a move's.
pub open spec fn any_move(keys: Seq<ShardTransferKey>, n: int) -> bool {
    exists|j: int| 0 <= j < n && (#[trigger] keys[j]).to_shard_id is Some
}

/// One of the first `n` listed names is an ordinary transfer's.
pub open spec fn ord_done(keys: Seq<ShardTransferKey>, n: int) -> bool {
    exists|j: int| 0 <= j < n && (#[trigger] keys[j]).to_shard_id is None
}

/// What the abort of the first listed move leaves but the moves: the resharding in progress is aborted with it.
pub open spec fn touch_base(coll: m::Coll) -> m::Coll {
    if coll.resharding is Some {
        match qm::abort_resharding(coll, None) {
            Some(c1) => c1,
            None => coll,
        }
    } else {
        coll
    }
}

/// The collection after the aborts of the moves among the first `n` listed names.
pub open spec fn aborted_n(coll: m::Coll, keys: Seq<ShardTransferKey>, n: int) -> m::Coll {
    if !any_move(keys, n) {
        coll
    } else {
        let b = touch_base(coll);
        m::Coll { moves: b.moves.filter(|mv: m::Move| !named(keys, n, mv)), ..b }
    }
}

/// The collection after the aborts of the first `n` listed names: the moves', and the ordinary transfer's (named
/// `tk`) if its name is among them.
pub open spec fn mixed_n(coll: m::Coll, keys: Seq<ShardTransferKey>, n: int, tk: m::TKey, skip: Option<(ShardId, PeerId)>) -> m::Coll {
    let y = aborted_n(coll, keys, n);
    if ord_done(keys, n) { qm::abort(y, tk, skip) } else { y }
}

/// The name of the ordinary transfer the replica takes part in.
pub open spec fn ord_key(coll: m::Coll, shard: ShardId, peer: PeerId) -> m::TKey {
    qm::involving(coll, shard, peer).key()
}

/// The list names the moves the replica takes part in, all of them, and the ordinary transfer it takes part in,
/// if any.
pub open spec fn touch_listing(coll: m::Coll, shard: ShardId, peer: PeerId, keys: Seq<ShardTransferKey>) -> bool {
    &&& forall|j: int| 0 <= j < keys.len() && (#[trigger] keys[j]).to_shard_id is Some
        ==> coll.moves.contains(mkey_view(keys[j])) && qm::touches(mkey_view(keys[j]), shard, peer)
    &&& forall|j: int| 0 <= j < keys.len() && (#[trigger] keys[j]).to_shard_id is None
        ==> qm::involved(coll, shard, peer) && key_view(keys[j]) == ord_key(coll, shard, peer)
    &&& forall|mv: m::Move| #![trigger coll.moves.contains(mv)] coll.moves.contains(mv) && qm::touches(mv, shard, peer)
        ==> named(keys, keys.len() as int, mv)
    &&& qm::involved(coll, shard, peer) ==> ord_done(keys, keys.len() as int)
}

/// A listed name is a move the replica takes part in, or the ordinary transfer it takes part in.
pub open spec fn listed_ok(coll: m::Coll, shard: ShardId, peer: PeerId, k: ShardTransferKey) -> bool {
    &&& k.to_shard_id is Some ==> coll.moves.contains(mkey_view(k)) && qm::touches(mkey_view(k), shard, peer)
    &&& k.to_shard_id is None ==> qm::involved(coll, shard, peer) && key_view(k) == ord_key(coll, shard, peer)
}

/// The listing, from its parts.
pub proof fn lemma_listing(coll: m::Coll, shard: ShardId, peer: PeerId, keys: Seq<ShardTransferKey>)
    requires
        forall|j: int| 0 <= j < keys.len() ==> listed_ok(coll, shard, peer, #[trigger] keys[j]),
        forall|mv: m::Move| #![trigger coll.moves.contains(mv)] coll.moves.contains(mv) && qm::touches(mv, shard, peer)
            ==> named(keys, keys.len() as int, mv),
        qm::involved(coll, shard, peer) ==> exists|j: int| 0 <= j < keys.len() && (#[trigger] keys[j]).to_shard_id is None,
    ensures touch_listing(coll, shard, peer, keys),
{
}

/// One more name: what is known of the first `n + 1` from the first `n`.
pub proof fn lemma_one_more(keys: Seq<ShardTransferKey>, n: int)
    requires 0 <= n < keys.len(),
    ensures
        keys[n].to_shard_id is Some ==> any_move(keys, n + 1) && (ord_done(keys, n + 1) <==> ord_done(keys, n))
            && forall|x: m::Move| named(keys, n + 1, x) <==> (named(keys, n, x) || x == mkey_view(keys[n])),
        keys[n].to_shard_id is None ==> ord_done(keys, n + 1) && (any_move(keys, n + 1) <==> any_move(keys, n))
            && forall|x: m::Move| named(keys, n + 1, x) <==> named(keys, n, x),
        !any_move(keys, n) ==> forall|x: m::Move| !named(keys, n, x),
{
    if any_move(keys, n) {
        let j = choose|j: int| 0 <= j < n && (#[trigger] keys[j]).to_shard_id is Some;
        assert(0 <= j < n + 1);
    }
    if ord_done(keys, n) {
        let j = choose|j: int| 0 <= j < n && (#[trigger] keys[j]).to_shard_id is None;
        assert(0 <= j < n + 1);
    }
    if any_move(keys, n + 1) && keys[n].to_shard_id is None {
        let j = choose|j: int| 0 <= j < n + 1 && (#[trigger] keys[j]).to_shard_id is Some;
        assert(0 <= j < n);
    }
    if ord_done(keys, n + 1) && keys[n].to_shard_id is Some {
        let j = choose|j: int| 0 <= j < n + 1 && (#[trigger] keys[j]).to_shard_id is None;
        assert(0 <= j < n);
    }
    assert(keys[n] == keys[n]);
    assert forall|x: m::Move| (named(keys, n + 1, x) <==> (named(keys, n, x) || (keys[n].to_shard_id is Some && x == mkey_view(keys[n])))) by {
        if named(keys, n, x) {
            let j = choose|j: int| 0 <= j < n && (#[trigger] keys[j]).to_shard_id is Some && mkey_view(keys[j]) == x;
            assert(0 <= j < n + 1);
        }
        if named(keys, n + 1, x) {
            let j = choose|j: int| 0 <= j < n + 1 && (#[trigger] keys[j]).to_shard_id is Some && mkey_view(keys[j]) == x;
            if j < n { assert(named(keys, n, x)); }
        }
    }
    if !any_move(keys, n) {
        assert forall|x: m::Move| !named(keys, n, x) by {
            if named(keys, n, x) {
                let j = choose|j: int| 0 <= j < n && (#[trigger] keys[j]).to_shard_id is Some && mkey_view(keys[j]) == x;
            }
        }
    }
}

/// What the aborts so far left satisfies what the next abort's contract asks: P2's clauses on transfers and on the
/// resharding, and the abort's premise (R2) if a resharding is still in progress.
pub proof fn lemma_mixed_wf(coll: m::Coll, shard: ShardId, peer: PeerId, keys: Seq<ShardTransferKey>, n: int, skip: Option<(ShardId, PeerId)>)
    requires
        crate::protocol::Qdrant::p2::coll_inv(coll),
        crate::protocol::Qdrant::p2::coll_inv(aborted_n(coll, keys, n)),
        any_move(keys, n) ==> aborted_n(coll, keys, n).resharding is None,
        coll.resharding is Some ==> abort_wf(coll, coll.resharding.unwrap().k),
        coll.resharding is Some && any_move(keys, n) ==> qm::abort_resharding(coll, None) is Some,
    ensures ({
        let cur = mixed_n(coll, keys, n, ord_key(coll, shard, peer), skip);
        &&& qs::coll_resharding_ok(cur)
        &&& qs::coll_transfers_ok(cur)
        &&& cur.resharding == aborted_n(coll, keys, n).resharding
        &&& cur.moves == aborted_n(coll, keys, n).moves
        &&& !ord_done(keys, n) ==> cur.transfers == coll.transfers
        &&& cur.resharding is Some ==> abort_wf(cur, cur.resharding.unwrap().k)
    }),
{
    let y = aborted_n(coll, keys, n);
    let cur = mixed_n(coll, keys, n, ord_key(coll, shard, peer), skip);
    assert(cur.shards.dom() =~= y.shards.dom());
    if coll.resharding is Some && any_move(keys, n) {
        crate::protocol::Qdrant::p2::lemma_abort_resharding(coll, None);
    }
    if cur.resharding is Some {
        let k = cur.resharding.unwrap().k;
        assert(y == coll);
        if k.dir is Up {
            assert forall|x: m::Transfer| #[trigger] qm::unrelated(cur, k, None).transfers.contains(x) implies x.shard != k.shard by {
                assert(qm::unrelated(coll, k, None).transfers.contains(x));
            }
            assert forall|mv: m::Move| #[trigger] qm::unrelated(cur, k, None).moves.contains(mv)
                implies !(mv.shard == k.shard || mv.to_shard == k.shard) by {
                assert(qm::unrelated(coll, k, None).moves.contains(mv));
            }
        }
    }
}

/// The abort of the next listed move, from what the aborts before it left (the name is still registered there, and
/// the abort was accepted).
pub proof fn lemma_touch_step(coll: m::Coll, c: m::CId, shard: ShardId, peer: PeerId, keys: Seq<ShardTransferKey>, n: int, skip: Option<(ShardId, PeerId)>)
    requires
        crate::protocol::Qdrant::p2::coll_inv(coll),
        0 <= n < keys.len(),
        keys[n].to_shard_id is Some,
        ord_done(keys, n) ==> qm::involved(coll, shard, peer),
        mixed_n(coll, keys, n, ord_key(coll, shard, peer), skip).moves.contains(mkey_view(keys[n])),
        qm::move_step(mixed_n(coll, keys, n, ord_key(coll, shard, peer), skip), qm::Op::AbortMove { c, mv: mkey_view(keys[n]) }) is Some,
        coll.resharding is Some ==> abort_wf(coll, coll.resharding.unwrap().k),
        coll.resharding is Some && any_move(keys, n) ==> qm::abort_resharding(coll, None) is Some,
    ensures
        qm::move_step(mixed_n(coll, keys, n, ord_key(coll, shard, peer), skip), qm::Op::AbortMove { c, mv: mkey_view(keys[n]) })
            == Some(mixed_n(coll, keys, n + 1, ord_key(coll, shard, peer), skip)),
        any_move(keys, n + 1),
        aborted_n(coll, keys, n + 1).resharding is None,
        crate::protocol::Qdrant::p2::coll_inv(aborted_n(coll, keys, n + 1)),
        coll.resharding is Some ==> qm::abort_resharding(coll, None) is Some,
{
    let tk = ord_key(coll, shard, peer);
    let mv = mkey_view(keys[n]);
    let y = aborted_n(coll, keys, n);
    let cur = mixed_n(coll, keys, n, tk, skip);
    let y1 = aborted_n(coll, keys, n + 1);
    let nxt = mixed_n(coll, keys, n + 1, tk, skip);
    let b = touch_base(coll);
    lemma_one_more(keys, n);
    if ord_done(keys, n) {
        let t = qm::involving(coll, shard, peer);
        assert(coll.transfers.contains(t) && t.key() == tk);
        assert(coll.transfers.contains(qm::transfer_of(coll, tk)) && qm::transfer_of(coll, tk).key() == tk);
    }
    if coll.resharding is Some && !any_move(keys, n) {
        // the first move: the resharding's abort is accepted from `coll` as it is from `cur`
        assert(y == coll);
        let r = coll.resharding.unwrap();
        assert(cur.resharding == coll.resharding);
        assert(qm::abort_resharding(cur, None) is Some);
        assert(r.stage.rank() < m::Stage::ReadCommitted.rank());
        assert(qm::abort_resharding(coll, None) is Some);
        if ord_done(keys, n) {
            crate::protocol::Qdrant::p2::lemma_abort_commutes(coll, tk, skip);
        }
    }
    if coll.resharding is Some {
        crate::protocol::Qdrant::p2::lemma_abort_resharding(coll, None);
    }
    assert(b.resharding is None);
    assert(crate::protocol::Qdrant::p2::coll_inv(b));
    assert(y1.moves.subset_of(b.moves));
    crate::protocol::Qdrant::p2::lemma_fewer_moves(b, y1);
    if !any_move(keys, n) {
        assert(b.moves.remove(mv) =~= y1.moves);
    } else {
        assert(y.moves.remove(mv) =~= y1.moves);
    }
    if ord_done(keys, n) {
        // the transfer's abort reads neither the moves nor the resharding
        assert(qm::transfer_of(b, tk) == qm::transfer_of(coll, tk));
        assert(qm::transfer_of(y1, tk) == qm::transfer_of(coll, tk));
        assert(qm::transfer_of(y, tk) == qm::transfer_of(coll, tk));
        assert(nxt.moves =~= y1.moves);
    }
}

/// A listed move's name that is registered no more (an abort before it unregistered the move) is passed over:
/// nothing changes. (The removal passes it over; the deactivation rejects the operation.)
pub proof fn lemma_touch_skip(coll: m::Coll, keys: Seq<ShardTransferKey>, n: int, tk: m::TKey, skip: Option<(ShardId, PeerId)>)
    requires
        0 <= n < keys.len(),
        keys[n].to_shard_id is Some,
        any_move(keys, n),
        !aborted_n(coll, keys, n).moves.contains(mkey_view(keys[n])),
    ensures mixed_n(coll, keys, n + 1, tk, skip) == mixed_n(coll, keys, n, tk, skip),
{
    lemma_one_more(keys, n);
    assert(aborted_n(coll, keys, n + 1).moves =~= aborted_n(coll, keys, n).moves);
}

/// The abort of the listed ordinary transfer, from what the aborts before it left.
pub proof fn lemma_ord_step(coll: m::Coll, keys: Seq<ShardTransferKey>, n: int, tk: m::TKey, skip: Option<(ShardId, PeerId)>)
    requires
        0 <= n < keys.len(),
        keys[n].to_shard_id is None,
    ensures
        aborted_n(coll, keys, n + 1) == aborted_n(coll, keys, n),
        any_move(keys, n + 1) <==> any_move(keys, n),
        ord_done(keys, n + 1),
        !ord_done(keys, n) ==> mixed_n(coll, keys, n + 1, tk, skip) == qm::abort(mixed_n(coll, keys, n, tk, skip), tk, skip),
        ord_done(keys, n) ==> mixed_n(coll, keys, n + 1, tk, skip) == mixed_n(coll, keys, n, tk, skip),
{
    lemma_one_more(keys, n);
    assert(aborted_n(coll, keys, n + 1).moves =~= aborted_n(coll, keys, n).moves);
}

/// Once the ordinary transfer is aborted, its name is registered no more.
pub proof fn lemma_ord_gone(coll: m::Coll, keys: Seq<ShardTransferKey>, n: int, tk: m::TKey, skip: Option<(ShardId, PeerId)>)
    requires ord_done(keys, n),
    ensures forall|x: m::Transfer| #[trigger] mixed_n(coll, keys, n, tk, skip).transfers.contains(x) ==> x.key() != tk,
{
}

/// All the listed names aborted: the model's `abort_touching`, then its abort of the ordinary transfer.
pub proof fn lemma_touch_all(coll: m::Coll, shard: ShardId, peer: PeerId, keys: Seq<ShardTransferKey>, skip: Option<(ShardId, PeerId)>)
    requires
        crate::protocol::Qdrant::p2::coll_inv(coll),
        touch_listing(coll, shard, peer, keys),
        coll.resharding is Some ==> abort_wf(coll, coll.resharding.unwrap().k),
        coll.resharding is Some && any_move(keys, keys.len() as int) ==> qm::abort_resharding(coll, None) is Some,
    ensures ({
        let c2 = aborted_n(coll, keys, keys.len() as int);
        &&& qm::abort_touching(coll, shard, peer) == Some(c2)
        &&& c2.transfers == coll.transfers
        &&& mixed_n(coll, keys, keys.len() as int, ord_key(coll, shard, peer), skip) == qm::abort_involving(c2, shard, peer, skip)
        &&& qm::involved(coll, shard, peer) ==> c2.shards.contains_key(shard)
    }),
{
    let b = touch_base(coll);
    let n = keys.len() as int;
    let c2 = aborted_n(coll, keys, n);
    if any_move(keys, n) {
        let j = choose|j: int| 0 <= j < n && (#[trigger] keys[j]).to_shard_id is Some;
        assert(coll.moves.contains(mkey_view(keys[j])) && qm::touches(mkey_view(keys[j]), shard, peer));
        assert(qm::touched(coll, shard, peer));
        if coll.resharding is Some {
            crate::protocol::Qdrant::p2::lemma_abort_resharding(coll, None);
        }
        assert forall|mv: m::Move| #![trigger named(keys, n, mv)] #![trigger qm::touches(mv, shard, peer)] b.moves.contains(mv) implies (named(keys, n, mv) <==> qm::touches(mv, shard, peer)) by {
            assert(coll.moves.contains(mv));
            if named(keys, n, mv) {
                let j = choose|j: int| 0 <= j < n && (#[trigger] keys[j]).to_shard_id is Some && mkey_view(keys[j]) == mv;
            }
        }
        assert(c2.moves =~= qm::untouched(b, shard, peer).moves);
    } else {
        if qm::touched(coll, shard, peer) {
            let mv = qm::touching(coll, shard, peer);
            assert(coll.moves.contains(mv));
            assert(named(keys, n, mv));
            let j = choose|j: int| 0 <= j < n && (#[trigger] keys[j]).to_shard_id is Some && mkey_view(keys[j]) == mv;
            assert(false);
        }
    }
    if qm::involved(coll, shard, peer) {
        let t = qm::involving(coll, shard, peer);
        assert(coll.transfers.contains(t) && t.involves(shard, peer));
        assert(c2.transfers.contains(t));
        // one transfer takes the replica part: the model's choice in `c2` is `t`
        let u = qm::involving(c2, shard, peer);
        assert(c2.transfers.contains(u) && u.involves(shard, peer));
        lemma_involving_unique(coll, t, u, shard, peer);
        // the abort of a scale-up drops a shard no transfer names
        if coll.resharding is Some && any_move(keys, n) {
            let k = coll.resharding.unwrap().k;
            assert(qm::unrelated(coll, k, None).transfers.contains(t));
        }
    } else {
        assert(!qm::involved(c2, shard, peer));
        if ord_done(keys, n) {
            let j = choose|j: int| 0 <= j < n && (#[trigger] keys[j]).to_shard_id is None;
            assert(false);
        }
    }
}

/// A move's abort is under its premise where no resharding is in progress, or where the resharding's abort is
/// (R2).
pub proof fn lemma_abort_move_free(s: m::CState, c: m::CId, mv: m::Move)
    requires
        s.collections[c].resharding is Some ==> abort_wf(s.collections[c], s.collections[c].resharding.unwrap().k),
    ensures rs_free(s, qm::Op::AbortMove { c, mv }),
{
    reveal(rs_free);
}

/// Node-local actions, then the move's unregistration (what the abort of a move's record plans).
pub open spec fn unreg_shape(acts: Seq<Action>, c: Seq<char>, mv: m::Move) -> bool {
    &&& acts.len() >= 1
    &&& act_view_w(acts.last()) == Some(qa::Act::UnregisterMove { c, mv })
    &&& forall|i: int| 0 <= i < acts.len() - 1 ==> #[trigger] act_view_w(acts[i]) == Some(qa::Act::Local)
}

/// Only driver stops and proxy reverts (node-local actions).
pub open spec fn stop_or_revert(acts: Seq<Action>) -> bool {
    forall|i: int| 0 <= i < acts.len() ==> (#[trigger] acts[i] is StopTransferDriver || acts[i] is RevertProxyShard)
}

/// Local actions change nothing.
pub proof fn lemma_local_prefix(s: m::CState, v: Seq<qa::Act>, n: int)
    requires 0 <= n <= v.len(), forall|i: int| 0 <= i < n ==> #[trigger] v[i] == qa::Act::Local,
    ensures qa::apply_all(s, v.take(n)) == s,
    decreases n,
{
    if n > 0 {
        lemma_local_prefix(s, v, n - 1);
        assert(v.take(n).drop_last() =~= v.take(n - 1));
        assert(v.take(n).last() == v[n - 1]);
    }
}

/// Such a list, applied after `before`: the move is unregistered, nothing else changes.
pub proof fn lemma_unreg_shape(g0: m::CState, c: m::CId, cur: m::Coll, before: Seq<Action>, acts: Seq<Action>, mv: m::Move)
    requires
        unreg_shape(acts, c, mv),
        in_slice_w(before),
        qa::apply_all(g0, acts_view_w(before)) == qa::on_coll(g0, c, cur),
    ensures
        in_slice_w(before + acts),
        qa::apply_all(g0, acts_view_w(before + acts)) == qa::on_coll(g0, c, m::Coll { moves: cur.moves.remove(mv), ..cur }),
{
    let v = acts_view_w(acts);
    let n = acts.len() as int;
    assert forall|i: int| 0 <= i < acts.len() implies #[trigger] act_view_w(acts[i]) is Some by {
        if i < n - 1 {} else { assert(acts[i] == acts.last()); }
    }
    lemma_extended2(g0, before, acts);
    let s1 = qa::on_coll(g0, c, cur);
    assert forall|i: int| 0 <= i < n - 1 implies #[trigger] v[i] == qa::Act::Local by {
        assert(act_view_w(acts[i]) == Some(qa::Act::Local));
    }
    lemma_local_prefix(s1, v, n - 1);
    assert(v =~= v.take(n - 1).push(v[n - 1]));
    lemma_apply_all_push(s1, v.take(n - 1), v[n - 1]);
    lemma_coll_apply(g0, c, cur, v[n - 1]);
}

/// The abort that keeps move `mv` registered and the plain abort differ in `mv` only.
pub proof fn lemma_keep_remove(coll: m::Coll, skip: Option<(ShardId, PeerId)>, mv: m::Move)
    requires coll.resharding is Some, qm::abort_resharding_keep(coll, skip, Some(mv)) is Some,
    ensures
        qm::abort_resharding(coll, skip) is Some,
        ({
            let a = qm::abort_resharding_keep(coll, skip, Some(mv)).unwrap();
            let b = qm::abort_resharding(coll, skip).unwrap();
            m::Coll { moves: a.moves.remove(mv), ..a } == m::Coll { moves: b.moves.remove(mv), ..b }
        }),
{
    let k = coll.resharding.unwrap().k;
    let c1 = qm::unrelated(coll, k, Some(mv));
    let c0 = qm::unrelated(coll, k, None);
    assert(c1.moves.remove(mv) =~= c0.moves.remove(mv));
    assert forall|sh: ShardId| m::belongs(c1, sh, k.key) == m::belongs(c0, sh, k.key) by {}
    match k.dir {
        m::Dir::Up => {},
        m::Dir::Down => {
            assert(qm::restore(c1, k, skip).shards =~= qm::restore(c0, k, skip).shards);
        },
    }
}

/// The abort of resharding `k` in collection `c`, as the plans call it (`skip`: a replica the caller deactivates
/// anyway): if `k` is in progress, the model's abort; otherwise nothing.
pub open spec fn abort_refines(s: ClusterState, c: String, k: m::RKey, skip: Option<(ShardId, PeerId)>, keep: Option<m::Move>,
    acts: Seq<Action>) -> bool {
    let coll = coll_view(s.collections@[c]);
    let want = if coll.resharding is Some && coll.resharding.unwrap().k == k {
        qm::abort_resharding_keep(coll, skip, keep)
    } else {
        Some(coll)
    };
    &&& in_slice_w(acts)
    &&& want is Some
    &&& qa::apply_all(view(s), acts_view_w(acts)) == qa::on_coll(view(s), c@, want.unwrap())
}

/// A resharding operation on an existing collection: the collection's step is the model's step.
pub proof fn lemma_rs_refines(s: ClusterState, c: String, op: ReshardingOperation, acts: Seq<Action>)
    requires
        s.collections@.contains_key(c),
        rs_refines(s, c, rs_op_view(c@, op), acts),
    ensures refines_w(s, rs_op_view(c@, op), acts),
{
    lemma_view_coll(s, c);
}

// ---------------------------------------------------------------------------------------------
// [QD12-6] When the plans accept
// ---------------------------------------------------------------------------------------------

/// The shards on `key`'s ring.
pub open spec fn ring(coll: m::Coll, key: Option<m::SKey>) -> Set<ShardId> {
    match key {
        Some(k) => if coll.keys.contains_key(k) { coll.keys[k] } else { Set::empty() },
        None => coll.shards.dom().filter(|sh: ShardId| m::belongs(coll, sh, None)),
    }
}

/// `shard_ids_for_key`'s result as a set: the shards listed under the key, or, for no key, those listed under none.
pub open spec fn code_ring(st: State, key: Option<ShardKey>) -> Set<ShardId> {
    match key {
        Some(k) => crate::ports::qdrant::support_specs::listed_under(st.shards_key_mapping.shard_key_to_shard_ids@, k),
        None => st.shards@.dom().filter(|sh: ShardId| code_belongs(st, sh, None)),
    }
}

pub proof fn lemma_ring(st: State, key: Option<ShardKey>)
    ensures code_ring(st, key) == ring(coll_view(st), opt_key_view(key)),
{
    let coll = coll_view(st);
    match key {
        Some(k) => { lemma_keys_view(st.shards_key_mapping.shard_key_to_shard_ids@, k); },
        None => {
            assert forall|sh: ShardId| code_ring(st, key).contains(sh) == ring(coll, None).contains(sh) by {
                lemma_belongs(st, sh, None);
            }
            assert(code_ring(st, key) =~= ring(coll, None));
        },
    }
}

/// When Qdrant accepts a resharding operation on a collection (the plans' checks, on the view).
pub open spec fn rs_coll_accepts(coll: m::Coll, op: qm::Op) -> bool {
    match op {
        qm::Op::StartResharding { c: _, k } => {
            &&& coll.auto == (k.key is None)
            &&& k.key is Some ==> coll.keys.contains_key(k.key.unwrap())
            &&& coll.resharding is Some ==> coll.resharding.unwrap().k == k
            &&& coll.resharding is None && k.dir is Down ==> ring(coll, k.key).len() > 1 && coll.shards.contains_key(k.shard)
        },
        qm::Op::CommitRead { c: _, k } => coll.resharding is Some ==> coll.resharding.unwrap().k == k,
        qm::Op::CommitWrite { c: _, k } =>
            coll.resharding is Some ==> coll.resharding.unwrap().k == k && coll.resharding.unwrap().stage.rank() >= 1,
        qm::Op::FinishResharding { c: _, k } =>
            coll.resharding is Some ==> coll.resharding.unwrap().k == k && coll.resharding.unwrap().stage is WriteCommitted,
        qm::Op::AbortResharding { c: _, k } =>
            coll.resharding is Some && coll.resharding.unwrap().k == k ==> coll.resharding.unwrap().stage.rank() < 1,
        _ => false,
    }
}

/// When the machine accepts a resharding operation: a distributed deployment, the collection exists, and the plan's
/// checks pass.
pub open spec fn rs_accepts(v: m::CState, distributed: bool, op: qm::Op) -> bool {
    distributed && v.collections.contains_key(qm::op_coll(op)) && rs_coll_accepts(v.collections[qm::op_coll(op)], op)
}

// ---------------------------------------------------------------------------------------------
// [QD13-1] P3 for the operations on a move: when Qdrant accepts one, on the view
// ---------------------------------------------------------------------------------------------

/// A shard is listed under one key at most (P2's `coll_keys_ok`, on the code's mapping).
pub open spec fn keys_unique(st: State) -> bool {
    let km = st.shards_key_mapping.shard_key_to_shard_ids@;
    forall|k: ShardKey, j: ShardKey, sh: ShardId| #![trigger km[k]@.contains(sh), km[j]@.contains(sh)]
        km.contains_key(k) && km.contains_key(j) && km[k]@.contains(sh) && km[j]@.contains(sh) ==> k == j
}

pub proof fn lemma_keys_unique(st: State)
    requires qs::coll_keys_ok(coll_view(st)),
    ensures keys_unique(st),
{
    broadcast use crate::ports::qdrant::support_specs::axiom_skey;
    let km = st.shards_key_mapping.shard_key_to_shard_ids@;
    let coll = coll_view(st);
    assert forall|k: ShardKey, j: ShardKey, sh: ShardId| #![trigger km[k]@.contains(sh), km[j]@.contains(sh)]
        km.contains_key(k) && km.contains_key(j) && km[k]@.contains(sh) && km[j]@.contains(sh) implies k == j by {
        lemma_keys_view(km, k);
        lemma_keys_view(km, j);
        assert(coll.keys[skey_id(k)].contains(sh) && coll.keys[skey_id(j)].contains(sh));
        assert(skey_id(k) == skey_id(j));
        assert(skey_of(skey_id(k)) == k && skey_of(skey_id(j)) == j);
    }
}

/// Two shards are listed under the same key, or both under none (`validate_transfer`'s `source_key == target_key`).
pub open spec fn same_key(st: State, a: ShardId, b: ShardId) -> bool {
    let km = st.shards_key_mapping.shard_key_to_shard_ids@;
    forall|k: ShardKey| #![trigger km[k]] km.contains_key(k) ==> (km[k]@.contains(a) <==> km[k]@.contains(b))
}

/// When `validate_transfer` accepts a move, on the collection's state.
pub open spec fn validate_mv_ok(t: ShardTransfer, peers: Map<PeerId, Uri>, st: State) -> bool {
    let to_shard = t.to_shard_id.unwrap();
    &&& st.shards@.contains_key(t.shard_id)
    &&& peers.contains_key(t.from) && peers.contains_key(t.to)
    &&& st.shards@[t.shard_id].replicas@.contains_key(t.from)
    &&& (st.shards@[t.shard_id].replicas@[t.from] is Active || st.shards@[t.shard_id].replicas@[t.from] is ReshardingScaleDown)
    &&& st.shards@.contains_key(to_shard)
    &&& ((exists|e: ShardTransfer| #[trigger] st.transfers@.contains(e) && spec_key(e) == spec_key(t))
            && st.shards@[to_shard].replicas@.contains_key(t.to)
        ==> !crate::ports::qdrant::replay::partial_or_recovery(st.shards@[to_shard].replicas@[t.to]))
    &&& forall|e: ShardTransfer| #[trigger] st.transfers@.contains(e) ==> !crate::ports::qdrant::support_specs::conflicts(e, t)
    &&& t.shard_id != to_shard
    &&& !(st.shards@[to_shard].replicas@.contains_key(t.to) && st.shards@[to_shard].replicas@[t.to] is Dead)
    &&& same_key(st, t.shard_id, to_shard)
}

/// When Qdrant accepts the start of a move on a collection (`validate_transfer`, then the resharding in progress
/// gives the destination's state), on the view.
pub open spec fn mv_start_accepts(coll: m::Coll, peers: Set<PeerId>, mv: m::Move) -> bool {
    &&& coll.shards.contains_key(mv.shard)
    &&& peers.contains(mv.from) && peers.contains(mv.to)
    &&& coll.shards[mv.shard].contains_key(mv.from) && coll.shards[mv.shard][mv.from].active()
    &&& coll.shards.contains_key(mv.to_shard)
    &&& coll.moves.contains(mv) && coll.shards[mv.to_shard].contains_key(mv.to)
        ==> !crate::ports::qdrant::replay::partial_like(coll.shards[mv.to_shard][mv.to])
    &&& forall|u: m::Transfer| #[trigger] coll.transfers.contains(u) && u.shard == mv.shard
        ==> !(u.from == mv.from || u.to == mv.from || u.from == mv.to || u.to == mv.to)
    &&& forall|w: m::Move| #[trigger] coll.moves.contains(w) && w != mv && w.shard == mv.shard
        ==> !(w.from == mv.from || w.to == mv.from || w.from == mv.to || w.to == mv.to)
    &&& mv.shard != mv.to_shard
    &&& !(coll.shards[mv.to_shard].contains_key(mv.to) && coll.shards[mv.to_shard][mv.to] is Dead)
    &&& forall|i: m::SKey| #![trigger coll.keys[i]] coll.keys.contains_key(i)
        ==> (coll.keys[i].contains(mv.shard) <==> coll.keys[i].contains(mv.to_shard))
    &&& coll.resharding is Some
}

/// When Qdrant accepts an operation on a move of a collection.
pub open spec fn mv_coll_accepts(coll: m::Coll, peers: Set<PeerId>, op: qm::Op) -> bool {
    match op {
        qm::Op::StartMove { c: _, mv } => mv_start_accepts(coll, peers, mv),
        // the name is registered
        qm::Op::FinishMove { c: _, mv } => coll.moves.contains(mv),
        // the name is registered, and the resharding in progress can still be aborted
        qm::Op::AbortMove { c: _, mv } =>
            coll.moves.contains(mv) && (coll.resharding is Some ==> coll.resharding.unwrap().stage.rank() < 1),
        _ => false,
    }
}

/// When the machine accepts an operation on a move: a distributed deployment, the collection exists, and the plan's
/// checks pass.
pub open spec fn mv_accepts(v: m::CState, distributed: bool, op: qm::Op) -> bool {
    distributed && v.collections.contains_key(qm::op_coll(op)) && mv_coll_accepts(v.collections[qm::op_coll(op)], v.peers, op)
}

/// A move's name is registered exactly when the move is in the view.
pub proof fn lemma_move_registered(st: State, k: ShardTransferKey)
    requires coll_gate_w(st), k.to_shard_id is Some,
    ensures (exists|e: ShardTransfer| #[trigger] st.transfers@.contains(e) && spec_key(e) == k)
        <==> coll_view(st).moves.contains(mkey_view(k)),
{
    if exists|e: ShardTransfer| #[trigger] st.transfers@.contains(e) && spec_key(e) == k {
        let e = choose|e: ShardTransfer| #[trigger] st.transfers@.contains(e) && spec_key(e) == k;
        assert(rmove(e));
        lemma_move_in_view(st, e);
    }
    if coll_view(st).moves.contains(mkey_view(k)) {
        lemma_move_pre(st.transfers@, mkey_view(k));
        let e = move_pre(st.transfers@, mkey_view(k));
        lemma_move_in_view(st, e);
        assert(spec_key(e) == k);
    }
}

/// `validate_transfer`'s acceptance of a move, with the resharding in progress, is `mv_start_accepts` on the view.
pub proof fn lemma_validate_mv_view(st: State, peers: Map<PeerId, Uri>, t: ShardTransfer)
    requires coll_gate_w(st), rmove(t),
    ensures (validate_mv_ok(t, peers, st) && st.resharding is Some)
        <==> mv_start_accepts(coll_view(st), peers.dom(), move_view(t)),
{
    broadcast use crate::ports::qdrant::support_specs::axiom_skey;
    let coll = coll_view(st);
    let mv = move_view(t);
    let km = st.shards_key_mapping.shard_key_to_shard_ids@;
    lemma_move_registered(st, spec_key(t));
    assert(mkey_view(spec_key(t)) == mv);
    // the conflicts
    let conflict_free = forall|e: ShardTransfer| #[trigger] st.transfers@.contains(e)
        ==> !crate::ports::qdrant::support_specs::conflicts(e, t);
    let view_free = (forall|u: m::Transfer| #[trigger] coll.transfers.contains(u) && u.shard == mv.shard
            ==> !(u.from == mv.from || u.to == mv.from || u.from == mv.to || u.to == mv.to))
        && (forall|w: m::Move| #[trigger] coll.moves.contains(w) && w != mv && w.shard == mv.shard
            ==> !(w.from == mv.from || w.to == mv.from || w.from == mv.to || w.to == mv.to));
    if conflict_free {
        assert forall|u: m::Transfer| #[trigger] coll.transfers.contains(u) && u.shard == mv.shard
            implies !(u.from == mv.from || u.to == mv.from || u.from == mv.to || u.to == mv.to) by {
            lemma_view_pre(st.transfers@, u);
            let e = view_pre(st.transfers@, u);
            assert(!crate::ports::qdrant::support_specs::conflicts(e, t));
            assert(spec_key(e) != spec_key(t));
        }
        assert forall|w: m::Move| #[trigger] coll.moves.contains(w) && w != mv && w.shard == mv.shard
            implies !(w.from == mv.from || w.to == mv.from || w.from == mv.to || w.to == mv.to) by {
            lemma_move_pre(st.transfers@, w);
            let e = move_pre(st.transfers@, w);
            assert(!crate::ports::qdrant::support_specs::conflicts(e, t));
            assert(spec_key(e) != spec_key(t));
        }
    }
    if view_free {
        assert forall|e: ShardTransfer| #[trigger] st.transfers@.contains(e)
            implies !crate::ports::qdrant::support_specs::conflicts(e, t) by {
            if ordinary(e) {
                lemma_transfer_in_view(st, e);
            } else {
                assert(rmove(e));
                lemma_move_in_view(st, e);
                if spec_key(e) != spec_key(t) { assert(move_view(e) != mv); }
            }
        }
    }
    assert(conflict_free == view_free);
    // the keys
    let code_same = same_key(st, t.shard_id, t.to_shard_id.unwrap());
    let view_same = forall|i: m::SKey| #![trigger coll.keys[i]] coll.keys.contains_key(i)
        ==> (coll.keys[i].contains(mv.shard) <==> coll.keys[i].contains(mv.to_shard));
    if code_same {
        assert forall|i: m::SKey| #![trigger coll.keys[i]] coll.keys.contains_key(i)
            implies (coll.keys[i].contains(mv.shard) <==> coll.keys[i].contains(mv.to_shard)) by {
            let x = choose|x: ShardKey| km.dom().contains(x) && #[trigger] skey_id(x) == i;
            lemma_keys_view(km, x);
            assert(km.contains_key(x) && km[x] == km[x]);
        }
    }
    if view_same {
        assert forall|k: ShardKey| #![trigger km[k]] km.contains_key(k)
            implies (km[k]@.contains(t.shard_id) <==> km[k]@.contains(t.to_shard_id.unwrap())) by {
            lemma_keys_view(km, k);
            assert(coll.keys.contains_key(skey_id(k)) && coll.keys[skey_id(k)] == km[k]@);
        }
    }
    assert(code_same == view_same);
    // the replicas
    if st.shards@.contains_key(t.shard_id) {
        assert(coll.shards[mv.shard].dom() =~= st.shards@[t.shard_id].replicas@.dom());
    }
    if st.shards@.contains_key(t.to_shard_id.unwrap()) {
        assert(coll.shards[mv.to_shard].dom() =~= st.shards@[t.to_shard_id.unwrap()].replicas@.dom());
    }
}

// ---------------------------------------------------------------------------------------------
// Identifiers
// ---------------------------------------------------------------------------------------------

/// Two resharding keys with the same view are the same key.
pub proof fn lemma_rkey_view(a: ReshardKey, b: ReshardKey)
    ensures (rkey_view(a) == rkey_view(b)) == (a == b),
{
    broadcast use crate::ports::qdrant::support_specs::axiom_skey, crate::ports::qdrant::support_specs::axiom_uuid;
    if rkey_view(a) == rkey_view(b) {
        assert(uuid_of(uuid_id(a.uuid)) == a.uuid && uuid_of(uuid_id(b.uuid)) == b.uuid);
        assert(a.direction == b.direction);
        match (a.shard_key, b.shard_key) {
            (Some(x), Some(y)) => { assert(skey_of(skey_id(x)) == x && skey_of(skey_id(y)) == y); },
            _ => {},
        }
    }
}

/// `shard_belongs_to_key`: the shard is listed under the key, or, for no key, under none.
pub open spec fn code_belongs(st: State, sh: ShardId, key: Option<ShardKey>) -> bool {
    let km = st.shards_key_mapping.shard_key_to_shard_ids@;
    match key {
        Some(k) => km.contains_key(k) && km[k]@.contains(sh),
        None => forall|k: ShardKey| #![trigger km[k]] km.contains_key(k) ==> !km[k]@.contains(sh),
    }
}

pub proof fn lemma_belongs(st: State, sh: ShardId, key: Option<ShardKey>)
    ensures code_belongs(st, sh, key) == m::belongs(coll_view(st), sh, opt_key_view(key)),
{
    broadcast use crate::ports::qdrant::support_specs::axiom_skey;
    let km = st.shards_key_mapping.shard_key_to_shard_ids@;
    let coll = coll_view(st);
    match key {
        Some(k) => { lemma_keys_view(km, k); },
        None => {
            if code_belongs(st, sh, key) {
                assert forall|i: m::SKey| #![trigger coll.keys[i]] coll.keys.contains_key(i)
                    implies !coll.keys[i].contains(sh) by {
                    let x = choose|x: ShardKey| km.dom().contains(x) && #[trigger] skey_id(x) == i;
                    lemma_keys_view(km, x);
                    assert(!km[x]@.contains(sh));
                }
            }
            if m::belongs(coll, sh, None) {
                assert forall|k: ShardKey| #![trigger km[k]] km.contains_key(k) implies !km[k]@.contains(sh) by {
                    lemma_keys_view(km, k);
                    assert(coll.keys.contains_key(skey_id(k)));
                    assert(!coll.keys[skey_id(k)].contains(sh));
                }
            }
        },
    }
}

// ---------------------------------------------------------------------------------------------
// One action at a time, on one collection
// ---------------------------------------------------------------------------------------------

/// What one model action does to the collection it names.
pub open spec fn coll_apply(coll: m::Coll, a: qa::Act) -> m::Coll {
    match a {
        qa::Act::SetReplicaState { c: _, shard, peer, st } =>
            if coll.shards.contains_key(shard) { qm::set_replica(coll, shard, peer, st) } else { coll },
        qa::Act::RemoveReplica { c: _, shard, peer } =>
            if coll.shards.contains_key(shard) { qm::drop_replica(coll, shard, peer) } else { coll },
        qa::Act::RegisterTransfer { c: _, t } => m::Coll { transfers: coll.transfers.insert(t), ..coll },
        qa::Act::UnregisterTransfer { c: _, k } =>
            m::Coll { transfers: coll.transfers.filter(|x: m::Transfer| x.key() != k), ..coll },
        qa::Act::PutShard { c: _, shard, r, key } => qm::put_shard(coll, shard, r, key),
        qa::Act::Unlist { c: _, shard, key } => qm::unlist(coll, shard, key),
        qa::Act::DropShard { c: _, shard } => m::Coll { shards: coll.shards.remove(shard), ..coll },
        qa::Act::SetResharding { c: _, r } => m::Coll { resharding: r, ..coll },
        qa::Act::SetStage { c: _, stage } =>
            if coll.resharding is Some {
                m::Coll { resharding: Some(m::Reshard { stage, ..coll.resharding.unwrap() }), ..coll }
            } else { coll },
        qa::Act::RegisterMove { c: _, mv } => m::Coll { moves: coll.moves.insert(mv), ..coll },
        qa::Act::UnregisterMove { c: _, mv } => m::Coll { moves: coll.moves.remove(mv), ..coll },
        qa::Act::PutShards { c: _, shards, key } => qa::put_shards(coll, shards, key), // [QD19]
        qa::Act::RemoveKey { c: _, key } => qm::remove_key(coll, key), // [QD19]
        _ => coll,
    }
}

/// The action changes collection `c` only (or nothing).
pub open spec fn act_on(a: qa::Act, c: m::CId) -> bool {
    match a {
        qa::Act::CreateCollection { .. } | qa::Act::DropCollection { .. } => false,
        qa::Act::SetReplicaState { c: x, .. } | qa::Act::RemoveReplica { c: x, .. } | qa::Act::RegisterTransfer { c: x, .. }
        | qa::Act::UnregisterTransfer { c: x, .. } | qa::Act::PutShard { c: x, .. } | qa::Act::Unlist { c: x, .. }
        | qa::Act::DropShard { c: x, .. } | qa::Act::SetResharding { c: x, .. } | qa::Act::SetStage { c: x, .. }
        | qa::Act::RegisterMove { c: x, .. } | qa::Act::UnregisterMove { c: x, .. }
        | qa::Act::PutShards { c: x, .. } | qa::Act::RemoveKey { c: x, .. } => x == c,
        qa::Act::AddPeer { .. } | qa::Act::RemovePeer { .. } => false, // [QD19] they change the peers
        qa::Act::Local => true,
    }
}

pub proof fn lemma_coll_apply(g0: m::CState, c: m::CId, cur: m::Coll, a: qa::Act)
    requires act_on(a, c),
    ensures qa::apply(qa::on_coll(g0, c, cur), a) == qa::on_coll(g0, c, coll_apply(cur, a)),
{
    let g = qa::on_coll(g0, c, cur);
    assert(g.collections.contains_key(c) && g.collections[c] == cur);
    lemma_on_coll_twice(g0, c, cur, coll_apply(cur, a));
}

/// No actions yet: the collection is as it was.
pub proof fn lemma_start2(g0: m::CState, c: m::CId, acts: Seq<Action>)
    requires acts.len() == 0, g0.collections.contains_key(c),
    ensures in_slice_w(acts), qa::apply_all(g0, acts_view_w(acts)) == qa::on_coll(g0, c, g0.collections[c]),
{
    assert(acts_view_w(acts).len() == 0);
    lemma_on_coll_same(g0, c);
}

/// One pushed action (`Vec::push`'s postcondition) on collection `c`, in the model.
pub proof fn lemma_step2(g0: m::CState, c: m::CId, cur: m::Coll, before: Seq<Action>, after: Seq<Action>, a: Action)
    requires
        after == before.push(a),
        act_view_w(a) is Some,
        act_on(act_view_w(a).unwrap(), c),
        in_slice_w(before),
        qa::apply_all(g0, acts_view_w(before)) == qa::on_coll(g0, c, cur),
    ensures
        in_slice_w(after),
        qa::apply_all(g0, acts_view_w(after)) == qa::on_coll(g0, c, coll_apply(cur, act_view_w(a).unwrap())),
{
    assert(acts_view_w(after) =~= acts_view_w(before).push(act_view_w(a).unwrap()));
    lemma_apply_all_push(g0, acts_view_w(before), act_view_w(a).unwrap());
    lemma_coll_apply(g0, c, cur, act_view_w(a).unwrap());
    assert forall|i: int| 0 <= i < after.len() implies #[trigger] act_view_w(after[i]) is Some by {
        if i < before.len() { assert(after[i] == before[i]); }
    }
}

// ---------------------------------------------------------------------------------------------
// [QD17] P1 for resharding, by the trajectory: every crash point of a plan is a state from which the replay is fine
// ---------------------------------------------------------------------------------------------

/// What an accepted resharding plan does to its collection, as a function of the view alone: the code's effect at
/// any state, the states a crash leaves among them. Where the refinement's premises hold it is the model's step
/// (`rs_refines`); elsewhere it can do more (a start onto a shard that exists, L10: what a replay of a start needs).
/// The abort is not covered yet.
pub open spec fn rs_eff(coll: m::Coll, op: qm::Op) -> m::Coll {
    match op {
        qm::Op::StartResharding { c: _, k } => {
            let c1 = if k.dir is Up && !coll.shards.contains_key(k.shard) { qm::add_shard(coll, k.shard, k.peer, k.key) } else { coll };
            if coll.resharding is None { m::Coll { resharding: Some(m::Reshard { k, stage: m::Stage::Migrating }), ..c1 } } else { c1 }
        },
        qm::Op::CommitRead { .. } | qm::Op::CommitWrite { .. } => qm::resharding_step(coll, op).unwrap(),
        qm::Op::FinishResharding { c: _, k } => {
            if coll.resharding is None {
                coll
            } else {
                let c1 = if k.dir is Down { qm::drop_shard(coll, k.shard, k.key) } else { coll };
                m::Coll { resharding: None, ..c1 }
            }
        },
        qm::Op::AbortResharding { c: _, k } => {
            if coll.resharding is Some && coll.resharding.unwrap().k == k { abort_eff(coll, k) } else { coll }
        },
        _ => coll,
    }
}

/// [QD17-2] What the abort of resharding `k` does: its moves unregistered, a scale-up's new shard dropped or a
/// scale-down's replicas given back, the resharding's state cleared. The model's abort without its guard (R2).
pub open spec fn abort_eff(coll: m::Coll, k: m::RKey) -> m::Coll {
    abort_keep_eff(coll, k, None, None)
}

/// [QD17-3] The same with move `keep` left registered (the abort of a move aborts the resharding first and
/// unregisters the move itself); [QD17-4b] and with replica `skip` not given back (a deactivation deactivates it).
pub open spec fn abort_keep_eff(coll: m::Coll, k: m::RKey, skip: Option<(ShardId, PeerId)>, keep: Option<m::Move>) -> m::Coll {
    let c0 = qm::unrelated(coll, k, keep);
    let c1 = match k.dir {
        m::Dir::Up => qm::drop_shard(c0, k.shard, k.key),
        m::Dir::Down => qm::restore(c0, k, skip),
    };
    m::Coll { resharding: None, ..c1 }
}

/// What a plan's effect is stated under, beside the scope: for the abort, that the resharding's key fits the
/// sharding method (a clause of P2 no action of an abort touches); nothing for the others.
pub open spec fn rs_pre(coll: m::Coll, op: qm::Op) -> bool {
    match op {
        qm::Op::AbortResharding { c: _, k } => k.key is Some ==> !coll.auto,
        _ => true,
    }
}

/// The plan does what `rs_eff` says, on collection `c` only.
pub open spec fn rs_does(s: ClusterState, c: String, op: qm::Op, acts: Seq<Action>) -> bool {
    &&& in_slice_w(acts)
    &&& qa::apply_all(view(s), acts_view_w(acts)) == qa::on_coll(view(s), c@, rs_eff(coll_view(s.collections@[c]), op))
}

/// The resharding operations whose plans carry the trajectory (`rs_traj`).
pub open spec fn rs_p1_op(op: qm::Op) -> bool {
    op is StartResharding || op is CommitRead || op is CommitWrite || op is FinishResharding || op is AbortResharding
}

/// A replay of `op` from collection `x` is fine against `goal`: accepted, it leads to the goal; rejected, the goal
/// was reached already.
pub open spec fn rs_replay_ok(x: m::Coll, op: qm::Op, goal: m::Coll) -> bool {
    if rs_coll_accepts(x, op) { rs_eff(x, op) == goal } else { x == goal }
}

/// Dropping a shard that is half dropped already (off its key's list, or gone) ends where dropping it whole does.
pub proof fn lemma_drop_again(coll: m::Coll, sh: ShardId, key: Option<m::SKey>, unlisted: bool, dropped: bool)
    requires unlisted ==> key is Some,
    ensures ({
        let c1 = if unlisted { qm::unlist(coll, sh, key.unwrap()) } else { coll };
        let x = if dropped { m::Coll { shards: c1.shards.remove(sh), ..c1 } } else { c1 };
        qm::drop_shard(x, sh, key) == qm::drop_shard(coll, sh, key)
    }),
{
    let c1 = if unlisted { qm::unlist(coll, sh, key.unwrap()) } else { coll };
    let x = if dropped { m::Coll { shards: c1.shards.remove(sh), ..c1 } } else { c1 };
    let a = qm::drop_shard(x, sh, key);
    let b = qm::drop_shard(coll, sh, key);
    assert(a.shards =~= b.shards);
    match key {
        Some(k) => {
            if coll.keys.contains_key(k) {
                assert(coll.keys[k].remove(sh).remove(sh) =~= coll.keys[k].remove(sh));
                assert(a.keys =~= b.keys);
            }
        },
        None => {},
    }
}

/// Crash point `k` of the actions `acts` from `g0`: only collection `c` moved, and it satisfies `p`.
pub open spec fn pt(g0: m::CState, c: m::CId, acts: Seq<Action>, k: int, p: spec_fn(m::Coll) -> bool) -> bool {
    let g = qa::apply_all(g0, acts_view_w(acts.take(k)));
    g == qa::on_coll(g0, c, g.collections[c]) && p(g.collections[c])
}

/// Every crash point of `acts` satisfies `p`.
pub open spec fn traj_by(g0: m::CState, c: m::CId, acts: Seq<Action>, p: spec_fn(m::Coll) -> bool) -> bool {
    forall|k: int| 0 <= k <= acts.len() ==> #[trigger] pt(g0, c, acts, k, p)
}

/// A state from which the replay of `op` is fine against `goal`, and where the plan's effect is stated.
pub open spec fn rs_good(op: qm::Op, goal: m::Coll) -> spec_fn(m::Coll) -> bool {
    |x: m::Coll| rs_replay_ok(x, op, goal) && rs_pre(x, op)
}

/// Crash point `k` of the plan is fine.
pub open spec fn rs_point(g0: m::CState, c: m::CId, op: qm::Op, goal: m::Coll, acts: Seq<Action>, k: int) -> bool {
    pt(g0, c, acts, k, rs_good(op, goal))
}

/// Every crash point of the plan is fine (P1 for this plan, on the model).
pub open spec fn rs_traj(g0: m::CState, c: m::CId, op: qm::Op, goal: m::Coll, acts: Seq<Action>) -> bool {
    traj_by(g0, c, acts, rs_good(op, goal))
}

pub proof fn lemma_by_start(g0: m::CState, c: m::CId, acts: Seq<Action>, p: spec_fn(m::Coll) -> bool)
    requires acts.len() == 0, g0.collections.contains_key(c), p(g0.collections[c]),
    ensures traj_by(g0, c, acts, p),
{
    assert forall|k: int| 0 <= k <= acts.len() implies #[trigger] pt(g0, c, acts, k, p) by {
        assert(acts.take(k) =~= acts);
        assert(acts_view_w(acts).len() == 0);
        lemma_on_coll_same(g0, c);
    }
}

pub proof fn lemma_by_push(g0: m::CState, c: m::CId, p: spec_fn(m::Coll) -> bool, cur: m::Coll, before: Seq<Action>, after: Seq<Action>, a: Action)
    requires
        after == before.push(a),
        traj_by(g0, c, before, p),
        qa::apply_all(g0, acts_view_w(after)) == qa::on_coll(g0, c, cur),
        p(cur),
    ensures traj_by(g0, c, after, p),
{
    assert forall|k: int| 0 <= k <= after.len() implies #[trigger] pt(g0, c, after, k, p) by {
        if k <= before.len() {
            assert(after.take(k) =~= before.take(k));
            assert(pt(g0, c, before, k, p));
        } else {
            assert(after.take(k) =~= after);
            assert(qa::on_coll(g0, c, cur).collections[c] == cur);
        }
    }
}

/// A list appended: its crash points, taken from the state the actions before lead to, are crash points of the whole.
pub proof fn lemma_by_append(g0: m::CState, c: m::CId, p: spec_fn(m::Coll) -> bool, cur: m::Coll, before: Seq<Action>, more: Seq<Action>)
    requires
        traj_by(g0, c, before, p),
        qa::apply_all(g0, acts_view_w(before)) == qa::on_coll(g0, c, cur),
        traj_by(qa::on_coll(g0, c, cur), c, more, p),
    ensures traj_by(g0, c, before + more, p),
{
    let all = before + more;
    let g1 = qa::on_coll(g0, c, cur);
    assert forall|k: int| 0 <= k <= all.len() implies #[trigger] pt(g0, c, all, k, p) by {
        if k <= before.len() {
            assert(all.take(k) =~= before.take(k));
            assert(pt(g0, c, before, k, p));
        } else {
            let j = k - before.len();
            assert(all.take(k) =~= before + more.take(j));
            lemma_extended2(g0, before, more.take(j));
            assert(pt(g1, c, more, j, p));
            let g = qa::apply_all(g1, acts_view_w(more.take(j)));
            lemma_on_coll_twice(g0, c, cur, g.collections[c]);
        }
    }
}

/// A weaker property of the crash points.
pub proof fn lemma_by_weaken(g0: m::CState, c: m::CId, acts: Seq<Action>, p: spec_fn(m::Coll) -> bool, q: spec_fn(m::Coll) -> bool)
    requires traj_by(g0, c, acts, p), forall|x: m::Coll| #[trigger] p(x) ==> q(x),
    ensures traj_by(g0, c, acts, q),
{
    assert forall|k: int| 0 <= k <= acts.len() implies #[trigger] pt(g0, c, acts, k, q) by {
        assert(pt(g0, c, acts, k, p));
    }
}

/// No action yet: the start state is a crash point.
pub proof fn lemma_traj_start(g0: m::CState, c: m::CId, op: qm::Op, goal: m::Coll, acts: Seq<Action>)
    requires acts.len() == 0, g0.collections.contains_key(c), rs_replay_ok(g0.collections[c], op, goal), rs_pre(g0.collections[c], op),
    ensures rs_traj(g0, c, op, goal, acts),
{
    lemma_by_start(g0, c, acts, rs_good(op, goal));
}

/// One pushed action: the state after it is a crash point too.
pub proof fn lemma_traj_push(g0: m::CState, c: m::CId, op: qm::Op, goal: m::Coll, cur: m::Coll, before: Seq<Action>, after: Seq<Action>, a: Action)
    requires
        after == before.push(a),
        rs_traj(g0, c, op, goal, before),
        qa::apply_all(g0, acts_view_w(after)) == qa::on_coll(g0, c, cur),
        rs_replay_ok(cur, op, goal), rs_pre(cur, op),
    ensures rs_traj(g0, c, op, goal, after),
{
    lemma_by_push(g0, c, rs_good(op, goal), cur, before, after, a);
}

// ---------------------------------------------------------------------------------------------
// [QD17-2] The abort, again: from a state an abort left half done, the abort ends where it would have
// ---------------------------------------------------------------------------------------------

/// A shard half dropped: off its key's list (`u`), gone (`d`).
pub open spec fn part_drop(coll: m::Coll, sh: ShardId, key: Option<m::SKey>, u: bool, d: bool) -> m::Coll {
    let c1 = if u && key is Some { qm::unlist(coll, sh, key.unwrap()) } else { coll };
    if d { m::Coll { shards: c1.shards.remove(sh), ..c1 } } else { c1 }
}

/// The crash points of the drop of a shard.
pub open spec fn drop_part(coll: m::Coll, sh: ShardId, key: Option<m::SKey>) -> spec_fn(m::Coll) -> bool {
    |x: m::Coll| exists|u: bool, d: bool| x == #[trigger] part_drop(coll, sh, key, u, d)
}

/// `x` is `coll` with some of resharding `k`'s moves unregistered and nothing else of the moves changed.
pub open spec fn moves_between(coll: m::Coll, x: m::Coll, k: m::RKey) -> bool {
    &&& forall|mv: m::Move| #[trigger] x.moves.contains(mv) ==> coll.moves.contains(mv)
    &&& forall|mv: m::Move| #[trigger] coll.moves.contains(mv) && !m::related(mv, k) ==> x.moves.contains(mv)
}

/// A state the abort of scale-up `k` can leave half done: the new shard half dropped, some of the moves unregistered.
pub open spec fn up_mid(coll: m::Coll, x: m::Coll, k: m::RKey) -> bool {
    &&& x.resharding == coll.resharding && x.auto == coll.auto && x.transfers == coll.transfers
    &&& moves_between(coll, x, k)
    &&& exists|u: bool, d: bool| #![trigger part_drop(coll, k.shard, k.key, u, d)]
            x.shards == part_drop(coll, k.shard, k.key, u, d).shards && x.keys == part_drop(coll, k.shard, k.key, u, d).keys
}

/// A state the abort of scale-down `k` can leave half done: some replicas given back, some of the moves unregistered.
pub open spec fn down_mid(coll: m::Coll, x: m::Coll, k: m::RKey) -> bool {
    &&& x.resharding == coll.resharding && x.auto == coll.auto && x.transfers == coll.transfers && x.keys == coll.keys
    &&& moves_between(coll, x, k)
    &&& x.shards.dom() == coll.shards.dom()
    &&& forall|sh: ShardId| #[trigger] coll.shards.contains_key(sh) ==> x.shards[sh].dom() == coll.shards[sh].dom()
    &&& forall|sh: ShardId, p: PeerId| #![trigger x.shards[sh][p]] coll.shards.contains_key(sh) && coll.shards[sh].contains_key(p) ==> {
            ||| x.shards[sh][p] == coll.shards[sh][p]
            ||| sh != k.shard && m::belongs(coll, sh, k.key) && coll.shards[sh][p].resharding() && x.shards[sh][p] is Active
        }
}

/// From a half-done abort of a scale-up, the abort ends where the whole abort does.
pub proof fn lemma_up_again(coll: m::Coll, x: m::Coll, k: m::RKey)
    requires k.dir is Up, up_mid(coll, x, k),
    ensures abort_eff(x, k) == abort_eff(coll, k),
{
    let (u, d) = choose|u: bool, d: bool| #![trigger part_drop(coll, k.shard, k.key, u, d)]
        x.shards == part_drop(coll, k.shard, k.key, u, d).shards && x.keys == part_drop(coll, k.shard, k.key, u, d).keys;
    let a = abort_eff(x, k);
    let b = abort_eff(coll, k);
    assert(a.moves =~= b.moves);
    assert(a.shards =~= b.shards);
    match k.key {
        Some(key) => {
            if coll.keys.contains_key(key) {
                assert(coll.keys[key].remove(k.shard).remove(k.shard) =~= coll.keys[key].remove(k.shard));
            }
            assert(a.keys =~= b.keys);
        },
        None => {},
    }
}

/// From a half-done abort of a scale-down, the abort ends where the whole abort does.
pub proof fn lemma_down_again(coll: m::Coll, x: m::Coll, k: m::RKey)
    requires k.dir is Down, down_mid(coll, x, k),
    ensures abort_eff(x, k) == abort_eff(coll, k),
{
    let a = abort_eff(x, k);
    let b = abort_eff(coll, k);
    assert(a.moves =~= b.moves);
    let cx = qm::unrelated(x, k, None);
    let cc = qm::unrelated(coll, k, None);
    assert forall|sh: ShardId| m::belongs(cx, sh, k.key) == m::belongs(cc, sh, k.key) by {}
    assert forall|sh: ShardId| #[trigger] a.shards.contains_key(sh) implies a.shards[sh] =~= b.shards[sh] by {
        assert forall|p: PeerId| #[trigger] coll.shards[sh].contains_key(p) implies a.shards[sh][p] == b.shards[sh][p] by {
            let _ = x.shards[sh][p];
        }
    }
    assert(a.shards =~= b.shards);
}

/// The abort's premises on the collection it starts from: resharding `k` in progress, not yet committed (what
/// Qdrant accepts), its key fitting the sharding method.
pub open spec fn abort_live(coll: m::Coll, k: m::RKey) -> bool {
    &&& coll.resharding is Some && coll.resharding.unwrap().k == k && coll.resharding.unwrap().stage.rank() < 1
    &&& k.key is Some ==> !coll.auto
}

/// A half-done abort with more of the resharding's moves unregistered is a half-done abort.
pub proof fn lemma_mid_without(coll: m::Coll, x: m::Coll, k: m::RKey, d: Set<m::Move>)
    requires forall|mv: m::Move| #[trigger] d.contains(mv) ==> m::related(mv, k),
    ensures
        up_mid(coll, x, k) ==> up_mid(coll, without(x, d), k),
        down_mid(coll, x, k) ==> down_mid(coll, without(x, d), k),
{
    let y = without(x, d);
    if up_mid(coll, x, k) {
        let (u, dd) = choose|u: bool, dd: bool| #![trigger part_drop(coll, k.shard, k.key, u, dd)]
            x.shards == part_drop(coll, k.shard, k.key, u, dd).shards && x.keys == part_drop(coll, k.shard, k.key, u, dd).keys;
        assert(y.shards == part_drop(coll, k.shard, k.key, u, dd).shards && y.keys == part_drop(coll, k.shard, k.key, u, dd).keys);
    }
}

/// A half-done abort is a crash point from which the replay of the abort is fine.
pub proof fn lemma_mid_good(coll: m::Coll, x: m::Coll, k: m::RKey, c: m::CId)
    requires
        abort_live(coll, k),
        (k.dir is Up && up_mid(coll, x, k)) || (k.dir is Down && down_mid(coll, x, k)),
    ensures rs_good(qm::Op::AbortResharding { c, k }, abort_eff(coll, k))(x),
{
    if k.dir is Up { lemma_up_again(coll, x, k); } else { lemma_down_again(coll, x, k); }
}

/// The shard dropped, whole or half, is a half-done abort of the scale-up.
pub proof fn lemma_drop_mid(coll: m::Coll, k: m::RKey, u: bool, d: bool)
    ensures up_mid(coll, part_drop(coll, k.shard, k.key, u, d), k),
        qm::drop_shard(coll, k.shard, k.key) == part_drop(coll, k.shard, k.key, true, true),
{
    let x = part_drop(coll, k.shard, k.key, u, d);
    assert(x.shards == part_drop(coll, k.shard, k.key, u, d).shards && x.keys == part_drop(coll, k.shard, k.key, u, d).keys);
}

/// The crash points of the drop are crash points of the abort of the scale-up.
pub proof fn lemma_drop_traj_good(g0: m::CState, c: m::CId, coll: m::Coll, k: m::RKey, skip: Option<(ShardId, PeerId)>, keep: Option<m::Move>, acts: Seq<Action>)
    requires k.dir is Up, traj_by(g0, c, acts, drop_part(coll, k.shard, k.key)),
    ensures traj_by(g0, c, acts, abort_pt(coll, k, skip, keep)),
{
    let p = drop_part(coll, k.shard, k.key);
    let q = abort_pt(coll, k, skip, keep);
    assert forall|x: m::Coll| #[trigger] p(x) implies q(x) by {
        let (u, d) = choose|u: bool, d: bool| x == #[trigger] part_drop(coll, k.shard, k.key, u, d);
        lemma_drop_mid(coll, k, u, d);
    }
    lemma_by_weaken(g0, c, acts, p, q);
}

/// The replicas given back, all of them, is a half-done abort of the scale-down.
pub proof fn lemma_restored_mid(coll: m::Coll, k: m::RKey, skip: Option<(ShardId, PeerId)>)
    ensures down_mid(coll, qm::restore(coll, k, skip), k), unrestored(coll, qm::restore(coll, k, skip), skip),
{
    let x = qm::restore(coll, k, skip);
    assert forall|sh: ShardId, p: PeerId| #![trigger x.shards[sh][p]] coll.shards.contains_key(sh) && coll.shards[sh].contains_key(p) implies ({
        ||| x.shards[sh][p] == coll.shards[sh][p]
        ||| sh != k.shard && m::belongs(coll, sh, k.key) && coll.shards[sh][p].resharding() && x.shards[sh][p] is Active
    }) by {}
}

/// The moves the first `n` listed transfers name are the resharding's.
pub proof fn lemma_done_related(ts: Set<ShardTransfer>, key: ReshardKey, skip: Option<ShardTransferKey>, list: Seq<ShardTransfer>, n: int)
    requires related_listing(ts, key, skip, list), 0 <= n <= list.len(),
    ensures forall|mv: m::Move| #[trigger] done(list, n).contains(mv) ==> m::related(mv, rkey_view(key)),
{
    assert forall|mv: m::Move| #[trigger] done(list, n).contains(mv) implies m::related(mv, rkey_view(key)) by {
        let t0 = mseq(list).take(n);
        let i = choose|i: int| 0 <= i < t0.len() && #[trigger] t0[i] == mv;
        assert(t0[i] == move_view(list[i]));
        assert(code_related(list[i], key));
    }
}

/// The first `n` replicas of the restore's list given back is a half-done abort of the scale-down.
pub proof fn lemma_restore_mid(st: State, c: Seq<char>, key: ReshardKey, skip: Option<(ShardId, PeerId)>, list: Seq<Action>, n: int)
    requires restore_listing(st, c, key, skip, list), 0 <= n <= list.len(),
    ensures
        down_mid(coll_view(st), activated(coll_view(st), listed(list, n)), rkey_view(key)),
        unrestored(coll_view(st), activated(coll_view(st), listed(list, n)), skip),
{
    if skip is Some && listed(list, n).contains(skip.unwrap()) { // the replica left out is not listed
        let ps = pairs(list).take(n);
        let i = choose|i: int| 0 <= i < ps.len() && #[trigger] ps[i] == skip.unwrap();
        assert(ps[i] == pair_of(list[i]));
        assert(gives_back(st, c, key, skip, list[i]));
        let (sh2, p2) = choose|sh2: ShardId, p2: PeerId| #[trigger] activates(list[i], c, sh2, p2)
            && restorable(st, key, skip, sh2, p2);
        assert(false);
    }
    let coll = coll_view(st);
    let x = activated(coll, listed(list, n));
    let k = rkey_view(key);
    assert forall|sh: ShardId, p: PeerId| #![trigger x.shards[sh][p]] coll.shards.contains_key(sh) && coll.shards[sh].contains_key(p) implies ({
        ||| x.shards[sh][p] == coll.shards[sh][p]
        ||| sh != k.shard && m::belongs(coll, sh, k.key) && coll.shards[sh][p].resharding() && x.shards[sh][p] is Active
    }) by {
        if listed(list, n).contains((sh, p)) {
            let ps = pairs(list).take(n);
            let i = choose|i: int| 0 <= i < ps.len() && #[trigger] ps[i] == (sh, p);
            assert(ps[i] == pair_of(list[i]));
            assert(gives_back(st, c, key, skip, list[i]));
            let (sh2, p2) = choose|sh2: ShardId, p2: PeerId| #[trigger] activates(list[i], c, sh2, p2)
                && restorable(st, key, skip, sh2, p2);
            assert(sh2 == sh && p2 == p);
            lemma_belongs(st, sh, key.shard_key);
            lemma_resharding_state(st.shards@[sh].replicas@[p]);
        }
    }
}

/// The crash points of the restore's list are crash points of the abort of the scale-down.
pub proof fn lemma_restore_traj(g0: m::CState, c: m::CId, st: State, key: ReshardKey, skip: Option<(ShardId, PeerId)>, keep: Option<m::Move>, list: Seq<Action>)
    requires restore_listing(st, c, key, skip, list), rkey_view(key).dir is Down,
    ensures traj_by(qa::on_coll(g0, c, coll_view(st)), c, list, abort_pt(coll_view(st), rkey_view(key), skip, keep)),
{
    let coll = coll_view(st);
    let k = rkey_view(key);
    let g1 = qa::on_coll(g0, c, coll);
    let q = abort_pt(coll, k, skip, keep);
    assert forall|n: int| 0 <= n <= list.len() implies #[trigger] pt(g1, c, list, n, q) by {
        lemma_restore_prefix(g0, c, st, key, skip, list, n);
        let x = activated(coll, listed(list, n));
        lemma_restore_mid(st, c, key, skip, list, n);
        lemma_on_coll_twice(g0, c, coll, x);
        assert(qa::on_coll(g0, c, x).collections[c] == x);
    }
}

// ---------------------------------------------------------------------------------------------
// [QD17-3] The crash points of the abort, with a move left registered or none
// ---------------------------------------------------------------------------------------------

/// A state the abort of `k` can leave half done.
pub open spec fn abort_mid(coll: m::Coll, x: m::Coll, k: m::RKey) -> bool {
    (k.dir is Up && up_mid(coll, x, k)) || (k.dir is Down && down_mid(coll, x, k))
}

/// The move the abort leaves registered is registered still.
pub open spec fn kept(coll: m::Coll, x: m::Coll, keep: Option<m::Move>) -> bool {
    keep is Some && coll.moves.contains(keep.unwrap()) ==> x.moves.contains(keep.unwrap())
}

/// The crash points of the abort of `k` that leaves `keep` registered: a half-done abort with `keep` registered
/// still, or the abort done.
pub open spec fn abort_pt(coll: m::Coll, k: m::RKey, skip: Option<(ShardId, PeerId)>, keep: Option<m::Move>) -> spec_fn(m::Coll) -> bool {
    |x: m::Coll| x == abort_keep_eff(coll, k, skip, keep)
        || (abort_mid(coll, x, k) && kept(coll, x, keep) && unrestored(coll, x, skip))
}

/// [QD17-4b] The replica the abort does not give back is as it was (where its shard still exists).
pub open spec fn unrestored(coll: m::Coll, x: m::Coll, skip: Option<(ShardId, PeerId)>) -> bool {
    skip is Some && coll.shards.contains_key(skip.unwrap().0) && coll.shards[skip.unwrap().0].contains_key(skip.unwrap().1)
        && x.shards.contains_key(skip.unwrap().0)
        ==> x.shards[skip.unwrap().0].contains_key(skip.unwrap().1)
            && x.shards[skip.unwrap().0][skip.unwrap().1] == coll.shards[skip.unwrap().0][skip.unwrap().1]
}

/// [QD17-4b] From a half-done abort that left `skip` as it was, the abort that does not give `skip` back ends where
/// the whole one does.
pub proof fn lemma_again_skip(coll: m::Coll, x: m::Coll, k: m::RKey, skip: Option<(ShardId, PeerId)>)
    requires abort_mid(coll, x, k), unrestored(coll, x, skip),
    ensures abort_keep_eff(x, k, skip, None) == abort_keep_eff(coll, k, skip, None),
{
    if k.dir is Up {
        lemma_up_again(coll, x, k);
    } else {
        let a = abort_keep_eff(x, k, skip, None);
        let b = abort_keep_eff(coll, k, skip, None);
        assert(a.moves =~= b.moves);
        let cx = qm::unrelated(x, k, None);
        let cc = qm::unrelated(coll, k, None);
        assert forall|sh: ShardId| m::belongs(cx, sh, k.key) == m::belongs(cc, sh, k.key) by {}
        assert forall|sh: ShardId| #[trigger] a.shards.contains_key(sh) implies a.shards[sh] =~= b.shards[sh] by {
            assert forall|p: PeerId| #[trigger] coll.shards[sh].contains_key(p) implies a.shards[sh][p] == b.shards[sh][p] by {
                let _ = x.shards[sh][p];
            }
        }
        assert(a.shards =~= b.shards);
    }
}

/// The start state is a half-done abort.
pub proof fn lemma_mid_self(coll: m::Coll, k: m::RKey)
    ensures abort_mid(coll, coll, k),
{
    assert(coll.shards == part_drop(coll, k.shard, k.key, false, false).shards && coll.keys == part_drop(coll, k.shard, k.key, false, false).keys);
}

/// The listed transfers are moves other than the one left registered: unregistering them leaves it.
pub proof fn lemma_done_keeps(ts: Set<ShardTransfer>, key: ReshardKey, skip: Option<ShardTransferKey>, list: Seq<ShardTransfer>, n: int,
    x: m::Coll, coll: m::Coll)
    requires
        related_listing(ts, key, skip, list), 0 <= n <= list.len(),
        forall|i: int| 0 <= i < list.len() ==> rmove(#[trigger] list[i]),
        kept(coll, x, keep_view(skip)),
    ensures kept(coll, without(x, done(list, n)), keep_view(skip)),
{
    if keep_view(skip) is Some {
        let mv = keep_view(skip).unwrap();
        if done(list, n).contains(mv) {
            let t0 = mseq(list).take(n);
            let i = choose|i: int| 0 <= i < t0.len() && #[trigger] t0[i] == mv;
            assert(t0[i] == move_view(list[i]));
            assert(rmove(list[i]));
            assert(Some(spec_key(list[i])) != skip);
            assert(spec_key(list[i]) == skip.unwrap());
        }
    }
}

/// With no move left registered, the crash points of the abort are fine for its replay.
pub proof fn lemma_pt_traj_good(g0: m::CState, c: m::CId, coll: m::Coll, k: m::RKey, acts: Seq<Action>)
    requires abort_live(coll, k), traj_by(g0, c, acts, abort_pt(coll, k, None, None)),
    ensures rs_traj(g0, c, qm::Op::AbortResharding { c, k }, abort_eff(coll, k), acts),
{
    let p = abort_pt(coll, k, None, None);
    let q = rs_good(qm::Op::AbortResharding { c, k }, abort_eff(coll, k));
    assert forall|x: m::Coll| #[trigger] p(x) implies q(x) by {
        if x != abort_eff(coll, k) { lemma_mid_good(coll, x, k, c); }
    }
    lemma_by_weaken(g0, c, acts, p, q);
}

/// A move's record applied after `before`: its crash points are the state before it, then the move unregistered.
pub proof fn lemma_unreg_traj(g0: m::CState, c: m::CId, cur: m::Coll, before: Seq<Action>, acts: Seq<Action>, mv: m::Move,
    p: spec_fn(m::Coll) -> bool)
    requires
        unreg_shape(acts, c, mv),
        in_slice_w(before),
        qa::apply_all(g0, acts_view_w(before)) == qa::on_coll(g0, c, cur),
        traj_by(g0, c, before, p),
        p(cur), p(m::Coll { moves: cur.moves.remove(mv), ..cur }),
    ensures traj_by(g0, c, before + acts, p),
{
    let all = before + acts;
    let s1 = qa::on_coll(g0, c, cur);
    let n = acts.len() as int;
    assert forall|k: int| 0 <= k <= all.len() implies #[trigger] pt(g0, c, all, k, p) by {
        if k <= before.len() {
            assert(all.take(k) =~= before.take(k));
            assert(pt(g0, c, before, k, p));
        } else {
            let j = k - before.len();
            assert(all.take(k) =~= before + acts.take(j));
            if j < n {
                let v = acts_view_w(acts.take(j));
                lemma_extended2(g0, before, acts.take(j));
                assert forall|i: int| 0 <= i < j implies #[trigger] v[i] == qa::Act::Local by {
                    assert(acts.take(j)[i] == acts[i]);
                    assert(act_view_w(acts[i]) == Some(qa::Act::Local));
                }
                lemma_local_prefix(s1, v, j);
                assert(v.take(j) =~= v);
                assert(s1.collections[c] == cur);
                lemma_on_coll_twice(g0, c, cur, cur);
            } else {
                assert(acts.take(j) =~= acts);
                lemma_unreg_shape(g0, c, cur, before, acts, mv);
                let y = m::Coll { moves: cur.moves.remove(mv), ..cur };
                assert(qa::on_coll(g0, c, y).collections[c] == y);
                lemma_on_coll_twice(g0, c, y, y);
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------
// [QD17-3] P1 for the operations on a move
// ---------------------------------------------------------------------------------------------

/// A shard is listed under one key at most (the half of P2's `coll_keys_ok` that reads the keys alone, so that it
/// holds at every crash point of an operation that leaves the keys).
pub open spec fn keys_single(coll: m::Coll) -> bool {
    forall|k: m::SKey, j: m::SKey, sh: ShardId| #![trigger coll.keys[k].contains(sh), coll.keys[j].contains(sh)]
        coll.keys.contains_key(k) && coll.keys.contains_key(j) && coll.keys[k].contains(sh) && coll.keys[j].contains(sh)
            ==> k == j
}

pub proof fn lemma_keys_unique2(st: State)
    requires keys_single(coll_view(st)),
    ensures keys_unique(st),
{
    broadcast use crate::ports::qdrant::support_specs::axiom_skey;
    let km = st.shards_key_mapping.shard_key_to_shard_ids@;
    let coll = coll_view(st);
    assert forall|k: ShardKey, j: ShardKey, sh: ShardId| #![trigger km[k]@.contains(sh), km[j]@.contains(sh)]
        km.contains_key(k) && km.contains_key(j) && km[k]@.contains(sh) && km[j]@.contains(sh) implies k == j by {
        lemma_keys_view(km, k);
        lemma_keys_view(km, j);
        assert(coll.keys[skey_id(k)].contains(sh) && coll.keys[skey_id(j)].contains(sh));
        assert(skey_id(k) == skey_id(j));
        assert(skey_of(skey_id(k)) == k && skey_of(skey_id(j)) == j);
    }
}

/// What an accepted operation on a move does to its collection, at any state of the scope (the model's step
/// without its guard). The abort of a move aborts the resharding in progress, if any, then unregisters the move.
pub open spec fn mv_eff(coll: m::Coll, op: qm::Op) -> m::Coll {
    match op {
        qm::Op::StartMove { c: _, mv } => qm::start_move_after(coll, mv),
        qm::Op::FinishMove { c: _, mv } => qm::finish_move_after(coll, mv),
        qm::Op::AbortMove { c: _, mv } => mv_abort_eff(coll, mv),
        _ => coll,
    }
}

/// What the abort of move `mv` does: the resharding in progress, if any, aborted; the move unregistered.
pub open spec fn mv_abort_eff(coll: m::Coll, mv: m::Move) -> m::Coll {
    let c1 = match coll.resharding {
        Some(r) => abort_eff(coll, r.k),
        None => coll,
    };
    m::Coll { moves: c1.moves.remove(mv), ..c1 }
}

/// [QD17-4c] The crash points of the abort of move `mv`, as they are (a deactivation that aborts the move reads
/// them): those of the resharding's abort that leaves the move, or the start where no resharding is in progress;
/// then the move unregistered.
pub open spec fn mv_abort_pt(coll: m::Coll, mv: m::Move) -> spec_fn(m::Coll) -> bool {
    |x: m::Coll| x == mv_abort_eff(coll, mv) || match coll.resharding {
        Some(r) => abort_pt(coll, r.k, None, Some(mv))(x),
        None => x == coll,
    }
}

/// [QD17-4c] The abort of a move, from what the resharding's abort left: the move unregistered.
pub proof fn lemma_mv_abort_eff(coll: m::Coll, mv: m::Move)
    ensures
        coll.resharding is None ==> mv_abort_eff(coll, mv) == (m::Coll { moves: coll.moves.remove(mv), ..coll }),
        coll.resharding is Some ==> ({
            let a = abort_keep_eff(coll, coll.resharding.unwrap().k, None, Some(mv));
            mv_abort_eff(coll, mv) == (m::Coll { moves: a.moves.remove(mv), ..a })
        }),
{
    if coll.resharding is Some {
        let k = coll.resharding.unwrap().k;
        let c1 = qm::unrelated(coll, k, Some(mv));
        let c0 = qm::unrelated(coll, k, None);
        assert(c1.moves.remove(mv) =~= c0.moves.remove(mv));
        assert forall|sh: ShardId| m::belongs(c1, sh, k.key) == m::belongs(c0, sh, k.key) by {}
        if k.dir is Down { assert(qm::restore(c1, k, None).shards =~= qm::restore(c0, k, None).shards); }
    }
}

/// [QD17-4c] The crash points of the resharding's abort that leaves the move are crash points of the move's abort.
pub proof fn lemma_mv_abort_raw(g0: m::CState, c: m::CId, coll: m::Coll, mv: m::Move, acts: Seq<Action>)
    requires coll.resharding is Some, traj_by(g0, c, acts, abort_pt(coll, coll.resharding.unwrap().k, None, Some(mv))),
    ensures traj_by(g0, c, acts, mv_abort_pt(coll, mv)),
{
    let p = abort_pt(coll, coll.resharding.unwrap().k, None, Some(mv));
    let q = mv_abort_pt(coll, mv);
    assert forall|x: m::Coll| #[trigger] p(x) implies q(x) by {}
    lemma_by_weaken(g0, c, acts, p, q);
}

pub open spec fn mv_does(s: ClusterState, c: String, op: qm::Op, acts: Seq<Action>) -> bool {
    &&& in_slice_w(acts)
    &&& qa::apply_all(view(s), acts_view_w(acts)) == qa::on_coll(view(s), c@, mv_eff(coll_view(s.collections@[c]), op))
}

/// The operations on a move whose plans carry the trajectory.
pub open spec fn mv_p1_op(op: qm::Op) -> bool {
    op is StartMove || op is FinishMove || op is AbortMove
}

/// The premise of P1 for an operation on a move. A shard under one key (what the acceptance on the view reads).
/// For a start: the destination replica, if it is in a transfer state, is in this resharding's (QD16: not in the
/// state another transfer gave it; L9's premise for a move). For an abort: the key of the resharding in progress
/// fits the sharding method (what the resharding's own abort asks, `rs_pre`).
pub open spec fn mv_pre(coll: m::Coll, op: qm::Op) -> bool {
    &&& keys_single(coll)
    &&& match op {
        qm::Op::StartMove { c: _, mv } =>
            coll.shards.contains_key(mv.to_shard) && coll.shards[mv.to_shard].contains_key(mv.to)
                && crate::ports::qdrant::replay::partial_like(coll.shards[mv.to_shard][mv.to])
                ==> coll.shards[mv.to_shard][mv.to] == qm::move_state(coll),
        qm::Op::AbortMove { .. } => coll.resharding is Some && coll.resharding.unwrap().k.key is Some ==> !coll.auto,
        _ => true,
    }
}

pub open spec fn mv_replay_ok(x: m::Coll, peers: Set<PeerId>, op: qm::Op, goal: m::Coll) -> bool {
    if mv_coll_accepts(x, peers, op) { mv_eff(x, op) == goal } else { x == goal }
}

pub open spec fn mv_good(peers: Set<PeerId>, op: qm::Op, goal: m::Coll) -> spec_fn(m::Coll) -> bool {
    |x: m::Coll| mv_replay_ok(x, peers, op, goal) && mv_pre(x, op)
}

/// Every crash point of the plan of an operation on a move is fine.
pub open spec fn mv_traj(g0: m::CState, c: m::CId, peers: Set<PeerId>, op: qm::Op, goal: m::Coll, acts: Seq<Action>) -> bool {
    traj_by(g0, c, acts, mv_good(peers, op, goal))
}

/// The collection with move `mv` registered and nothing else done.
pub open spec fn registered(coll: m::Coll, mv: m::Move) -> m::Coll {
    m::Coll { moves: coll.moves.insert(mv), ..coll }
}

/// The three states a start of a move passes: the start, the move registered, the destination set.
pub proof fn lemma_start_move_points(coll: m::Coll, peers: Set<PeerId>, mv: m::Move, c: m::CId)
    requires mv_start_accepts(coll, peers, mv), mv_pre(coll, qm::Op::StartMove { c, mv }),
    ensures ({
        let op = qm::Op::StartMove { c, mv };
        let q = mv_good(peers, op, mv_eff(coll, op));
        &&& q(coll) && q(registered(coll, mv)) && q(mv_eff(coll, op))
        &&& mv_eff(coll, op) == qm::set_replica(registered(coll, mv), mv.to_shard, mv.to, qm::move_state(coll))
    }),
{
    let op = qm::Op::StartMove { c, mv };
    let goal = qm::start_move_after(coll, mv);
    let x1 = registered(coll, mv);
    let ms = qm::move_state(coll);
    // the move registered: the replay sets the destination, or it is rejected and the destination is set already
    assert(qm::start_move_after(x1, mv).moves =~= goal.moves);
    assert(qm::start_move_after(x1, mv) == goal);
    if !mv_start_accepts(x1, peers, mv) {
        assert(coll.shards[mv.to_shard].contains_key(mv.to));
        assert(coll.shards[mv.to_shard][mv.to] == ms);
        assert(coll.shards[mv.to_shard].insert(mv.to, ms) =~= coll.shards[mv.to_shard]);
        assert(qm::set_replica(coll, mv.to_shard, mv.to, ms).shards =~= coll.shards);
        assert(x1 == goal);
    }
    // the goal: a replay does the same again
    assert(qm::start_move_after(goal, mv).moves =~= goal.moves);
    assert(qm::move_state(goal) == ms);
    assert(goal.shards[mv.to_shard].insert(mv.to, ms) =~= goal.shards[mv.to_shard]);
    assert(goal.shards.insert(mv.to_shard, goal.shards[mv.to_shard]) =~= goal.shards);
    assert(qm::start_move_after(goal, mv).shards =~= goal.shards);
    assert(qm::start_move_after(goal, mv) == goal);
    assert(goal == qm::set_replica(x1, mv.to_shard, mv.to, ms));
}

/// The collection with the destination replica of a finishing move set, if it exists, and nothing else done.
pub open spec fn landed(coll: m::Coll, mv: m::Move) -> m::Coll {
    if coll.shards.contains_key(mv.to_shard) && coll.shards[mv.to_shard].contains_key(mv.to) {
        qm::set_replica(coll, mv.to_shard, mv.to, qm::move_state(coll))
    } else {
        coll
    }
}

/// The three states a finish of a move passes: the start, the destination set, the move unregistered.
pub proof fn lemma_finish_move_points(coll: m::Coll, peers: Set<PeerId>, mv: m::Move, c: m::CId)
    requires coll.moves.contains(mv), keys_single(coll),
    ensures ({
        let op = qm::Op::FinishMove { c, mv };
        let q = mv_good(peers, op, mv_eff(coll, op));
        &&& q(coll) && q(landed(coll, mv)) && q(mv_eff(coll, op))
        &&& mv_eff(coll, op) == m::Coll { moves: landed(coll, mv).moves.remove(mv), ..landed(coll, mv) }
    }),
{
    let goal = qm::finish_move_after(coll, mv);
    let x1 = landed(coll, mv);
    let ms = qm::move_state(coll);
    assert(qm::move_state(x1) == ms);
    if coll.shards.contains_key(mv.to_shard) && coll.shards[mv.to_shard].contains_key(mv.to) {
        assert(x1.shards[mv.to_shard].insert(mv.to, ms) =~= x1.shards[mv.to_shard]);
        assert(x1.shards.insert(mv.to_shard, x1.shards[mv.to_shard]) =~= x1.shards);
    }
    assert(qm::finish_move_after(x1, mv).shards =~= goal.shards);
    assert(qm::finish_move_after(x1, mv) == goal);
}

/// A shard taken off a key's list: still under one key at most.
pub proof fn lemma_single_unlist(coll: m::Coll, sh: ShardId, key: m::SKey)
    requires keys_single(coll),
    ensures keys_single(qm::unlist(coll, sh, key)),
{
    let x = qm::unlist(coll, sh, key);
    assert forall|k: m::SKey, j: m::SKey, s: ShardId| #![trigger x.keys[k].contains(s), x.keys[j].contains(s)]
        x.keys.contains_key(k) && x.keys.contains_key(j) && x.keys[k].contains(s) && x.keys[j].contains(s) implies k == j by {
        assert(coll.keys[k].contains(s) && coll.keys[j].contains(s));
    }
}

/// A half-done abort keeps a shard under one key at most; so does the abort done.
pub proof fn lemma_single_mid(coll: m::Coll, x: m::Coll, k: m::RKey, skip: Option<(ShardId, PeerId)>, keep: Option<m::Move>)
    requires keys_single(coll), abort_pt(coll, k, skip, keep)(x),
    ensures keys_single(x),
{
    if k.key is Some { lemma_single_unlist(coll, k.shard, k.key.unwrap()); }
    if x == abort_keep_eff(coll, k, skip, keep) {
        assert(x.keys == if k.dir is Up && k.key is Some { qm::unlist(coll, k.shard, k.key.unwrap()).keys } else { coll.keys });
    } else if k.dir is Up {
        let (u, d) = choose|u: bool, d: bool| #![trigger part_drop(coll, k.shard, k.key, u, d)]
            x.shards == part_drop(coll, k.shard, k.key, u, d).shards && x.keys == part_drop(coll, k.shard, k.key, u, d).keys;
        assert(x.keys == if u && k.key is Some { qm::unlist(coll, k.shard, k.key.unwrap()).keys } else { coll.keys });
    }
}

/// The abort of a registered move with no resharding in progress: its two states.
pub proof fn lemma_abort_move_plain(coll: m::Coll, peers: Set<PeerId>, mv: m::Move, c: m::CId)
    requires coll.moves.contains(mv), coll.resharding is None, keys_single(coll),
    ensures ({
        let op = qm::Op::AbortMove { c, mv };
        let q = mv_good(peers, op, mv_eff(coll, op));
        q(coll) && q(mv_eff(coll, op)) && mv_eff(coll, op) == m::Coll { moves: coll.moves.remove(mv), ..coll }
    }),
{
    let goal = m::Coll { moves: coll.moves.remove(mv), ..coll };
    assert(goal.moves.remove(mv) =~= goal.moves);
}

/// The abort of a registered move with resharding `k` in progress: the crash points of the resharding's abort that
/// leaves the move, then the move unregistered, are states from which the replay of the move's abort is fine.
pub proof fn lemma_abort_move_traj(g0: m::CState, c: m::CId, coll: m::Coll, peers: Set<PeerId>, mv: m::Move, acts: Seq<Action>)
    requires
        coll.moves.contains(mv), coll.resharding is Some, abort_live(coll, coll.resharding.unwrap().k), keys_single(coll),
        traj_by(g0, c, acts, abort_pt(coll, coll.resharding.unwrap().k, None, Some(mv))),
    ensures ({
        let op = qm::Op::AbortMove { c, mv };
        let goal = mv_eff(coll, op);
        let a = abort_keep_eff(coll, coll.resharding.unwrap().k, None, Some(mv));
        &&& traj_by(g0, c, acts, mv_good(peers, op, goal))
        &&& mv_good(peers, op, goal)(a) && mv_good(peers, op, goal)(goal)
        &&& goal == m::Coll { moves: a.moves.remove(mv), ..a }
    }),
{
    let k = coll.resharding.unwrap().k;
    let op = qm::Op::AbortMove { c, mv };
    let goal = mv_eff(coll, op);
    let a = abort_keep_eff(coll, k, None, Some(mv));
    let b = abort_eff(coll, k);
    let p = abort_pt(coll, k, None, Some(mv));
    let q = mv_good(peers, op, goal);
    // the two aborts differ in the move only
    let c1 = qm::unrelated(coll, k, Some(mv));
    let c0 = qm::unrelated(coll, k, None);
    assert(c1.moves.remove(mv) =~= c0.moves.remove(mv));
    assert forall|sh: ShardId| m::belongs(c1, sh, k.key) == m::belongs(c0, sh, k.key) by {}
    if k.dir is Down { assert(qm::restore(c1, k, None).shards =~= qm::restore(c0, k, None).shards); }
    assert(goal == m::Coll { moves: a.moves.remove(mv), ..a });
    assert(goal.moves.remove(mv) =~= goal.moves);
    lemma_single_mid(coll, a, k, None, Some(mv));
    assert(a.moves.contains(mv));
    assert(q(a));
    assert(keys_single(goal));
    assert(q(goal));
    assert forall|x: m::Coll| #[trigger] p(x) implies q(x) by {
        lemma_single_mid(coll, x, k, None, Some(mv));
        if x != a {
            if k.dir is Up { lemma_up_again(coll, x, k); } else { lemma_down_again(coll, x, k); }
        }
    }
    lemma_by_weaken(g0, c, acts, p, q);
}

// ---------------------------------------------------------------------------------------------
// [QD17-4] P1 for a replica-state change, with moves registered
// ---------------------------------------------------------------------------------------------

/// The first premise, for the whole collection: no ordinary transfer is registered (beside the resharding and the
/// moves this scope is about; without them the first slice's proof applies).
pub open spec fn no_transfers(coll: m::Coll) -> bool {
    forall|t: m::Transfer| !#[trigger] coll.transfers.contains(t)
}

/// [QD17-4b] A deactivation at a missing shard that the resharding in progress names: Qdrant aborts the resharding.
pub open spec fn set_missing(coll: m::Coll, shard: ShardId, st: m::RState) -> bool {
    st is Dead && !coll.shards.contains_key(shard) && coll.resharding is Some && coll.resharding.unwrap().k.shard == shard
}

/// The key of the resharding in progress fits the sharding method (`rs_pre` for its abort).
pub open spec fn fit(coll: m::Coll) -> bool {
    coll.resharding is Some && coll.resharding.unwrap().k.key is Some ==> !coll.auto
}

/// [QD17-4c] The replica takes part in exactly one registered move, which its deactivation aborts (with the
/// resharding in progress, whose key fits); and that abort does not drop the replica's shard (the second premise,
/// for a deactivation: the shard is not the one a scale-up fills; lead L14).
pub open spec fn set_one(coll: m::Coll, shard: ShardId, peer: PeerId) -> bool {
    &&& qm::touched(coll, shard, peer)
    &&& forall|mv: m::Move| #![trigger coll.moves.contains(mv)] coll.moves.contains(mv) && qm::touches(mv, shard, peer)
            ==> mv == qm::touching(coll, shard, peer)
    &&& fit(coll)
    &&& !(coll.resharding is Some && coll.resharding.unwrap().k.dir is Up && coll.resharding.unwrap().k.shard == shard)
}

/// [QD17-4c] Where the proof needs the cancellation fix on every peer (`cancellation_fixed`): a deactivation that
/// does not abort the resharding first, of a replica some move names in one of the three ways Qdrant's two filters
/// read. With the fix the filter lists the moves the replica takes part in; without it, others.
pub open spec fn set_needs_fix(coll: m::Coll, shard: ShardId, peer: PeerId, st: m::RState) -> bool {
    st is Dead && coll.shards.contains_key(shard) && !qm::deactivates_resharding(coll, shard, peer, st)
        && !mv_untouched(coll, shard, peer)
}

/// The premise of P1 for a replica-state change in this scope: no ordinary transfer; and for a deactivation, by
/// what it aborts first. At a missing shard the resharding names: the resharding, whose key fits. Of a replica in a
/// resharding state with a resharding in progress: the resharding, whose key fits, and the replica's moves are the
/// resharding's (`touch_related`: the abort unregisters them). Otherwise the replica takes part in no move and
/// nothing is aborted, or in one move, which is aborted (`set_one`).
pub open spec fn set_pre(coll: m::Coll, shard: ShardId, peer: PeerId, st: m::RState) -> bool {
    &&& no_transfers(coll)
    &&& st is Dead ==> {
        if !coll.shards.contains_key(shard) {
            set_missing(coll, shard, st) ==> fit(coll)
        } else if qm::deactivates_resharding(coll, shard, peer, st) {
            fit(coll) && touch_related(coll, shard, peer)
        } else {
            !qm::touched(coll, shard, peer) || set_one(coll, shard, peer)
        }
    }
}

/// What an accepted change does to its collection, under the premise.
pub open spec fn set_eff(coll: m::Coll, shard: ShardId, peer: PeerId, st: m::RState) -> m::Coll {
    if !coll.shards.contains_key(shard) {
        if set_missing(coll, shard, st) { abort_eff(coll, coll.resharding.unwrap().k) } else { coll }
    } else if qm::deactivates_resharding(coll, shard, peer, st) {
        let a = abort_keep_eff(coll, coll.resharding.unwrap().k, Some((shard, peer)), None);
        if a.shards.contains_key(shard) { qm::set_replica(a, shard, peer, st) } else { a }
    } else if st is Dead && qm::touched(coll, shard, peer) {
        qm::set_replica(mv_abort_eff(coll, qm::touching(coll, shard, peer)), shard, peer, st)
    } else {
        qm::set_replica(coll, shard, peer, st)
    }
}

/// When Qdrant accepts the change, under the premise.
pub open spec fn set_sure(s: m::CState, c: m::CId, shard: ShardId, peer: PeerId, st: m::RState, from: Option<m::RState>) -> bool {
    let coll = s.collections[c];
    if !coll.shards.contains_key(shard) {
        s.collections.contains_key(c) && set_missing(coll, shard, st) && crate::ports::qdrant::replay::stage_ok(coll)
    } else {
        &&& crate::ports::qdrant::replay::set_accepts_w(s, c, shard, peer, st, from)
        // the abort of the replica's move aborts the resharding in progress
        &&& st is Dead && !qm::deactivates_resharding(coll, shard, peer, st) && qm::touched(coll, shard, peer)
                ==> crate::ports::qdrant::replay::stage_ok(coll)
    }
}

/// A crash point of a replica-state change from which the replay is fine: the plan's effect from it is the goal,
/// and it is the goal already or the plan is accepted there.
pub open spec fn set_good(g0: m::CState, c: m::CId, shard: ShardId, peer: PeerId, st: m::RState, from: Option<m::RState>,
    fixed: bool, goal: m::Coll) -> spec_fn(m::Coll) -> bool {
    |x: m::Coll| set_pre(x, shard, peer, st) && set_eff(x, shard, peer, st) == goal
        && (x == goal || set_sure(qa::on_coll(g0, c, x), c, shard, peer, st, from))
        && (set_needs_fix(x, shard, peer, st) ==> fixed)
}

/// The two states of a change that aborts nothing: the start, the replica's state set.
pub proof fn lemma_set_points(g0: m::CState, c: m::CId, coll: m::Coll, shard: ShardId, peer: PeerId, st: m::RState, from: Option<m::RState>,
    fixed: bool)
    requires
        g0.collections.contains_key(c), g0.collections[c] == coll,
        set_pre(coll, shard, peer, st),
        coll.shards.contains_key(shard), !qm::deactivates_resharding(coll, shard, peer, st),
        !(st is Dead && qm::touched(coll, shard, peer)),
        set_needs_fix(coll, shard, peer, st) ==> fixed,
        set_sure(g0, c, shard, peer, st, from),
    ensures ({
        let goal = set_eff(coll, shard, peer, st);
        let q = set_good(g0, c, shard, peer, st, from, fixed, goal);
        q(coll) && q(goal)
    }),
{
    let goal = set_eff(coll, shard, peer, st);
    lemma_on_coll_same(g0, c);
    assert(goal.shards[shard].insert(peer, st) =~= goal.shards[shard]);
    assert(goal.shards.insert(shard, goal.shards[shard]) =~= goal.shards);
    assert(qm::set_replica(goal, shard, peer, st) == goal);
    assert(goal.moves == coll.moves);
    if st is Dead {
        assert(!qm::touched(goal, shard, peer)) by {
            if qm::touched(goal, shard, peer) {
                let mv = choose|mv: m::Move| #![trigger goal.moves.contains(mv)] goal.moves.contains(mv) && qm::touches(mv, shard, peer);
                assert(coll.moves.contains(mv));
            }
        }
    }
}

/// [QD17-4d] Another replica of the shard is active.
pub open spec fn other_active(r: m::Replicas, p: PeerId) -> bool {
    exists|q: PeerId| #![trigger r[q]] r.contains_key(q) && r[q].active() && q != p
}

/// [QD17-4b] A replica that is not the last source of truth is not one after other replicas turned active; [QD17-4d]
/// nor after it turned active itself, where it was active already (a scale-down's state) or another replica is.
pub proof fn lemma_not_last(r: m::Replicas, r2: m::Replicas, p: PeerId)
    requires
        !crate::ports::qdrant::replay::last_source(r, p),
        r2.dom() == r.dom(), r.contains_key(p),
        r2[p] == r[p] || (r2[p] is Active && (r[p].active() || other_active(r, p))),
        forall|q: PeerId| #![trigger r2[q]] r.contains_key(q) ==> r2[q] == r[q] || r2[q] is Active,
    ensures !crate::ports::qdrant::replay::last_source(r2, p),
{
    if crate::ports::qdrant::replay::last_source(r2, p) {
        if r2[p] != r[p] {
            // `p` is active in `r2`; another active replica in `r`
            let q = choose|q: PeerId| #![trigger r[q]] r.contains_key(q) && r[q].active() && q != p;
            let _ = r2[q];
            assert(r2.contains_key(q) && r2[q].active());
        } else if r[p].active() {
            // another active replica in `r`
            let q = choose|q: PeerId| #![trigger r[q]] r.contains_key(q) && r[q].active() && q != p;
            let _ = r2[q];
            assert(r2.contains_key(q) && r2[q].active());
        } else {
            // `p` is founding and `r` has an active replica
            let q = choose|q: PeerId| #![trigger r[q]] r.contains_key(q) && r[q].active();
            let _ = r2[q];
            assert(r2.contains_key(q) && r2[q].active());
        }
        assert(false);
    }
}

/// [QD17-4d] Another active replica stays one after replicas turned active.
pub proof fn lemma_other_active(r: m::Replicas, r2: m::Replicas, p: PeerId)
    requires
        other_active(r, p), r2.dom() == r.dom(),
        forall|q: PeerId| #![trigger r2[q]] r.contains_key(q) ==> r2[q] == r[q] || r2[q] is Active,
    ensures other_active(r2, p),
{
    let q = choose|q: PeerId| #![trigger r[q]] r.contains_key(q) && r[q].active() && q != p;
    let _ = r2[q];
    assert(r2.contains_key(q) && r2[q].active() && q != p);
}

/// [QD17-4b] The deactivation at a missing shard: the crash points of the resharding's abort are good.
pub proof fn lemma_set_missing_traj(g0: m::CState, c: m::CId, coll: m::Coll, shard: ShardId, peer: PeerId, st: m::RState,
    from: Option<m::RState>, fixed: bool, acts: Seq<Action>)
    requires
        g0.collections.contains_key(c), g0.collections[c] == coll,
        set_pre(coll, shard, peer, st), set_missing(coll, shard, st),
        abort_live(coll, coll.resharding.unwrap().k),
        traj_by(g0, c, acts, abort_pt(coll, coll.resharding.unwrap().k, None, None)),
    ensures
        set_eff(coll, shard, peer, st) == abort_eff(coll, coll.resharding.unwrap().k),
        traj_by(g0, c, acts, set_good(g0, c, shard, peer, st, from, fixed, set_eff(coll, shard, peer, st))),
{
    let k = coll.resharding.unwrap().k;
    let goal = abort_eff(coll, k);
    let p = abort_pt(coll, k, None, None);
    let q = set_good(g0, c, shard, peer, st, from, fixed, goal);
    assert forall|x: m::Coll| #[trigger] p(x) implies q(x) by {
        if x != goal {
            if k.dir is Up {
                lemma_up_again(coll, x, k);
                let (u, d) = choose|u: bool, d: bool| #![trigger part_drop(coll, k.shard, k.key, u, d)]
                    x.shards == part_drop(coll, k.shard, k.key, u, d).shards && x.keys == part_drop(coll, k.shard, k.key, u, d).keys;
            } else {
                lemma_down_again(coll, x, k);
            }
            assert(!x.shards.contains_key(shard));
            assert(qa::on_coll(g0, c, x).collections[c] == x);
        }
    }
    lemma_by_weaken(g0, c, acts, p, q);
}

/// [QD17-4b] The deactivation of a replica in a resharding state: the crash points of the resharding's abort that
/// does not give the replica back are good; so is the goal; and what the abort leaves, where the shard is still
/// there, has no move of the replica.
pub proof fn lemma_set_abort_traj(g0: m::CState, c: m::CId, coll: m::Coll, shard: ShardId, peer: PeerId, st: m::RState,
    from: Option<m::RState>, fixed: bool, acts: Seq<Action>)
    requires
        g0.collections.contains_key(c), g0.collections[c] == coll,
        set_pre(coll, shard, peer, st), coll.shards.contains_key(shard),
        qm::deactivates_resharding(coll, shard, peer, st),
        abort_live(coll, coll.resharding.unwrap().k),
        set_sure(g0, c, shard, peer, st, from),
        traj_by(g0, c, acts, abort_pt(coll, coll.resharding.unwrap().k, Some((shard, peer)), None)),
    ensures ({
        let a = abort_keep_eff(coll, coll.resharding.unwrap().k, Some((shard, peer)), None);
        let goal = set_eff(coll, shard, peer, st);
        let q = set_good(g0, c, shard, peer, st, from, fixed, goal);
        &&& traj_by(g0, c, acts, q) && q(goal)
        &&& no_transfers(a) && mv_untouched(a, shard, peer)
        &&& goal == if a.shards.contains_key(shard) { qm::set_replica(a, shard, peer, st) } else { a }
    }),
{
    let k = coll.resharding.unwrap().k;
    let skip = Some((shard, peer));
    let a = abort_keep_eff(coll, k, skip, None);
    let goal = set_eff(coll, shard, peer, st);
    let p = abort_pt(coll, k, skip, None);
    let q = set_good(g0, c, shard, peer, st, from, fixed, goal);
    let r = coll.shards[shard];
    lemma_on_coll_same(g0, c);
    assert(!crate::ports::qdrant::replay::last_source(r, peer));
    // what the abort leaves: no move of the replica
    assert forall|mv: m::Move| #![trigger a.moves.contains(mv)] a.moves.contains(mv) implies
        !((mv.from == peer && mv.shard == shard) || (mv.to == peer && mv.to_shard == shard) || (mv.shard == shard && mv.to == peer)) by {
        assert(coll.moves.contains(mv));
    }
    assert(!qm::touched(a, shard, peer)) by {
        if qm::touched(a, shard, peer) {
            let mv = choose|mv: m::Move| #![trigger a.moves.contains(mv)] a.moves.contains(mv) && qm::touches(mv, shard, peer);
        }
    }
    // the goal
    if a.shards.contains_key(shard) {
        assert(goal.moves == a.moves);
        assert(!qm::touched(goal, shard, peer)) by {
            if qm::touched(goal, shard, peer) {
                let mv = choose|mv: m::Move| #![trigger goal.moves.contains(mv)] goal.moves.contains(mv) && qm::touches(mv, shard, peer);
                assert(a.moves.contains(mv));
            }
        }
        assert(goal.shards[shard].insert(peer, st) =~= goal.shards[shard]);
        assert(goal.shards.insert(shard, goal.shards[shard]) =~= goal.shards);
        assert(qm::set_replica(goal, shard, peer, st) == goal);
    }
    assert(q(goal));
    assert forall|x: m::Coll| #[trigger] p(x) implies q(x) by {
        let sx = qa::on_coll(g0, c, x);
        assert(sx.collections[c] == x && sx.peers == g0.peers);
        if x == a {
            if a.shards.contains_key(shard) {
                assert(a.shards[shard].dom() == r.dom());
                lemma_not_last(r, a.shards[shard], peer);
            }
        } else if x.shards.contains_key(shard) {
            lemma_again_skip(coll, x, k, skip);
            if k.dir is Up {
                let (u, d) = choose|u: bool, d: bool| #![trigger part_drop(coll, k.shard, k.key, u, d)]
                    x.shards == part_drop(coll, k.shard, k.key, u, d).shards && x.keys == part_drop(coll, k.shard, k.key, u, d).keys;
                assert(x.shards[shard] == r);
            } else {
                assert forall|q2: PeerId| #![trigger x.shards[shard][q2]] r.contains_key(q2) implies
                    x.shards[shard][q2] == r[q2] || x.shards[shard][q2] is Active by {}
                lemma_not_last(r, x.shards[shard], peer);
            }
            assert(touch_related(x, shard, peer));
        } else {
            // the abort of a scale-up dropped the replica's shard
            lemma_again_skip(coll, x, k, skip);
            assert(k.dir is Up && k.shard == shard) by {
                if k.dir is Up {
                    let (u, d) = choose|u: bool, d: bool| #![trigger part_drop(coll, k.shard, k.key, u, d)]
                        x.shards == part_drop(coll, k.shard, k.key, u, d).shards && x.keys == part_drop(coll, k.shard, k.key, u, d).keys;
                }
            }
            lemma_up_again(coll, x, k);
        }
    }
    lemma_by_weaken(g0, c, acts, p, q);
}

/// [QD17-4c] No ordinary transfer and no move of the replica: Qdrant's filter lists nothing. With the fix the filter
/// reads the moves the replica takes part in; without it, any of the three ways counts.
pub proof fn lemma_none_listed(st: State, shard: ShardId, peer: PeerId, fixed: bool, list: Seq<ShardTransferKey>)
    requires
        coll_gate_w(st), no_transfers(coll_view(st)),
        mv_untouched(coll_view(st), shard, peer) || (fixed && !qm::touched(coll_view(st), shard, peer)),
        forall|i: int| #![trigger list[i]] 0 <= i < list.len() ==> crate::ports::qdrant::support_specs::replica_key(st.transfers@, list[i], peer, shard, fixed),
    ensures list.len() == 0,
{
    if list.len() > 0 {
        let t = choose|t: ShardTransfer| #[trigger] st.transfers@.contains(t) && spec_key(t) == list[0]
            && crate::ports::qdrant::support_specs::replica_filter(t, peer, shard, fixed);
        if ordinary(t) {
            lemma_transfer_in_view(st, t);
        } else {
            assert(rmove(t));
            lemma_move_in_view(st, t);
            assert(coll_view(st).moves.contains(move_view(t)));
            if fixed { assert(qm::touches(move_view(t), shard, peer)); }
        }
        assert(false);
    }
}

/// [QD17-4c] No ordinary transfer: two listed transfers of one name are one (what the trusted listing needs to list
/// each name once).
pub proof fn lemma_names_once(st: State, shard: ShardId, peer: PeerId, fixed: bool)
    requires coll_gate_w(st), no_transfers(coll_view(st)),
    ensures
        forall|t1: ShardTransfer, t2: ShardTransfer| #![trigger st.transfers@.contains(t1), st.transfers@.contains(t2)]
            st.transfers@.contains(t1) && st.transfers@.contains(t2)
                && crate::ports::qdrant::support_specs::replica_filter(t1, peer, shard, fixed) && crate::ports::qdrant::support_specs::replica_filter(t2, peer, shard, fixed)
                && spec_key(t1) == spec_key(t2) ==> t1 == t2,
{
    assert forall|t1: ShardTransfer, t2: ShardTransfer| #![trigger st.transfers@.contains(t1), st.transfers@.contains(t2)]
        st.transfers@.contains(t1) && st.transfers@.contains(t2)
            && crate::ports::qdrant::support_specs::replica_filter(t1, peer, shard, fixed) && crate::ports::qdrant::support_specs::replica_filter(t2, peer, shard, fixed)
            && spec_key(t1) == spec_key(t2) implies t1 == t2 by {
        if ordinary(t1) { lemma_transfer_in_view(st, t1); }
        if ordinary(t2) { lemma_transfer_in_view(st, t2); }
        lemma_move_name(t1, t2);
    }
}

/// [QD17-4c] No ordinary transfer and the replica in one move, with the fix: the filter lists that move's name, once.
pub proof fn lemma_one_listed(st: State, shard: ShardId, peer: PeerId, list: Seq<ShardTransferKey>)
    requires
        coll_gate_w(st), no_transfers(coll_view(st)), set_one(coll_view(st), shard, peer),
        forall|i: int| #![trigger list[i]] 0 <= i < list.len() ==> crate::ports::qdrant::support_specs::replica_key(st.transfers@, list[i], peer, shard, true),
        forall|t: ShardTransfer| #[trigger] st.transfers@.contains(t) && crate::ports::qdrant::support_specs::replica_filter(t, peer, shard, true)
            ==> list.contains(spec_key(t)),
        list.no_duplicates(),
    ensures
        list.len() == 1, list[0].to_shard_id is Some,
        mkey_view(list[0]) == qm::touching(coll_view(st), shard, peer),
        exists|t: ShardTransfer| #[trigger] st.transfers@.contains(t) && spec_key(t) == list[0],
{
    let coll = coll_view(st);
    let mv = qm::touching(coll, shard, peer);
    lemma_move_pre(st.transfers@, mv);
    let tm = move_pre(st.transfers@, mv);
    lemma_move_in_view(st, tm);
    assert(crate::ports::qdrant::support_specs::replica_filter(tm, peer, shard, true));
    assert(list.contains(spec_key(tm)));
    assert forall|i: int| 0 <= i < list.len() implies #[trigger] list[i] == spec_key(tm) by {
        let t = choose|t: ShardTransfer| #[trigger] st.transfers@.contains(t) && spec_key(t) == list[i]
            && crate::ports::qdrant::support_specs::replica_filter(t, peer, shard, true);
        if ordinary(t) {
            lemma_transfer_in_view(st, t);
            assert(false);
        }
        assert(rmove(t));
        lemma_move_in_view(st, t);
        assert(qm::touches(move_view(t), shard, peer));
        assert(move_view(t) == mv);
    }
    if list.len() > 1 {
        assert(list[0] == list[1]);
        assert(false);
    }
}

/// [QD17-4c] The deactivation of a replica in one move: the crash points of the move's abort are good; so is the
/// goal; what the abort leaves has the shard and no move of the replica.
pub proof fn lemma_set_move_traj(g0: m::CState, c: m::CId, coll: m::Coll, shard: ShardId, peer: PeerId, st: m::RState,
    from: Option<m::RState>, acts: Seq<Action>)
    requires
        g0.collections.contains_key(c), g0.collections[c] == coll, st is Dead,
        set_pre(coll, shard, peer, st), coll.shards.contains_key(shard),
        !qm::deactivates_resharding(coll, shard, peer, st), set_one(coll, shard, peer),
        coll.resharding is Some ==> abort_live(coll, coll.resharding.unwrap().k),
        set_sure(g0, c, shard, peer, st, from),
        traj_by(g0, c, acts, mv_abort_pt(coll, qm::touching(coll, shard, peer))),
    ensures ({
        let c1 = mv_abort_eff(coll, qm::touching(coll, shard, peer));
        let goal = set_eff(coll, shard, peer, st);
        let q = set_good(g0, c, shard, peer, st, from, true, goal);
        &&& traj_by(g0, c, acts, q) && q(goal)
        &&& c1.shards.contains_key(shard) && goal == qm::set_replica(c1, shard, peer, st)
    }),
{
    let mv = qm::touching(coll, shard, peer);
    let c1 = mv_abort_eff(coll, mv);
    let goal = set_eff(coll, shard, peer, st);
    let p = mv_abort_pt(coll, mv);
    let q = set_good(g0, c, shard, peer, st, from, true, goal);
    let r = coll.shards[shard];
    lemma_on_coll_same(g0, c);
    lemma_mv_abort_eff(coll, mv);
    assert(coll.moves.contains(mv) && qm::touches(mv, shard, peer));
    assert(!crate::ports::qdrant::replay::last_source(r, peer));
    // a collection whose moves are among `coll`'s, with `mv` among them: the replica is in that one move
    assert forall|x: m::Coll| x.moves.contains(mv) && (forall|w: m::Move| #[trigger] x.moves.contains(w) ==> coll.moves.contains(w))
        implies qm::touched(x, shard, peer) && #[trigger] qm::touching(x, shard, peer) == mv by {
        let w = qm::touching(x, shard, peer);
        assert(x.moves.contains(w) && qm::touches(w, shard, peer));
    }
    // a collection whose moves are among `coll`'s, without `mv`: the replica is in no move
    assert forall|x: m::Coll| !x.moves.contains(mv) && (forall|w: m::Move| #[trigger] x.moves.contains(w) ==> coll.moves.contains(w))
        implies !#[trigger] qm::touched(x, shard, peer) by {
        if qm::touched(x, shard, peer) {
            let w = choose|w: m::Move| #![trigger x.moves.contains(w)] x.moves.contains(w) && qm::touches(w, shard, peer);
            assert(coll.moves.contains(w));
        }
    }
    // the shard's replicas after the abort: as they were, or turned active; the replica itself as it was
    assert(c1.shards.contains_key(shard));
    assert(c1.shards[shard].dom() == r.dom());
    assert forall|q2: PeerId| #![trigger c1.shards[shard][q2]] r.contains_key(q2) implies
        c1.shards[shard][q2] == r[q2] || c1.shards[shard][q2] is Active by {}
    if r.contains_key(peer) { lemma_not_last(r, c1.shards[shard], peer); }
    assert(!qm::touched(c1, shard, peer));
    assert(goal == qm::set_replica(c1, shard, peer, st));
    assert(goal.moves == c1.moves);
    assert(!qm::touched(goal, shard, peer));
    assert(goal.shards[shard].insert(peer, st) =~= goal.shards[shard]);
    assert(goal.shards.insert(shard, goal.shards[shard]) =~= goal.shards);
    assert(qm::set_replica(goal, shard, peer, st) == goal);
    assert(q(goal));
    assert forall|x: m::Coll| #[trigger] p(x) implies q(x) by {
        let sx = qa::on_coll(g0, c, x);
        assert(sx.collections[c] == x && sx.peers == g0.peers);
        if x == c1 {
        } else if coll.resharding is None {
            assert(x == coll);
        } else {
            let k = coll.resharding.unwrap().k;
            let a = abort_keep_eff(coll, k, None, Some(mv));
            if x == a {
                assert(a.moves.contains(mv));
                assert(a.shards == c1.shards);
                assert(mv_abort_eff(a, mv) == c1);
            } else {
                if k.dir is Up {
                    lemma_up_again(coll, x, k);
                    let (u, d) = choose|u: bool, d: bool| #![trigger part_drop(coll, k.shard, k.key, u, d)]
                        x.shards == part_drop(coll, k.shard, k.key, u, d).shards && x.keys == part_drop(coll, k.shard, k.key, u, d).keys;
                    assert(x.shards.contains_key(shard) && x.shards[shard] == r);
                } else {
                    lemma_down_again(coll, x, k);
                    assert forall|q2: PeerId| #![trigger x.shards[shard][q2]] r.contains_key(q2) implies
                        x.shards[shard][q2] == r[q2] || x.shards[shard][q2] is Active by {}
                    if r.contains_key(peer) { lemma_not_last(r, x.shards[shard], peer); }
                }
                assert(x.moves.contains(mv));
                assert(mv_abort_eff(x, mv) == c1);
            }
        }
    }
    lemma_by_weaken(g0, c, acts, p, q);
}

// ---------------------------------------------------------------------------------------------
// [QD17-4d] The removal of a replica, with moves registered
// ---------------------------------------------------------------------------------------------

/// The abort of the resharding in progress does not make the replica its shard's last source of truth: the replica
/// is in no resharding state (the abort leaves it), or it is active (a scale-down's state: it stays active), or
/// another replica of the shard is active. (Only a replica in a scale-up's state outside the shard the scale-up
/// fills, in a shard with no active replica, fails this: a state P2 excludes.)
pub open spec fn rm_stable(coll: m::Coll, shard: ShardId, peer: PeerId) -> bool {
    qm::deactivates_resharding(coll, shard, peer, m::RState::Dead) && !coll.shards[shard][peer].active()
        ==> other_active(coll.shards[shard], peer)
}

/// The premise of P1 for one replica removal in this scope: no ordinary transfer; the replica takes part in no
/// move, or in one, which the removal aborts (`set_one`: with the resharding in progress, whose key fits; and the
/// replica's shard is not the one a scale-up fills, the second premise: L13), and that abort does not make the
/// replica the last source of truth (`rm_stable`).
pub open spec fn rm_pre(coll: m::Coll, shard: ShardId, peer: PeerId) -> bool {
    &&& no_transfers(coll)
    &&& qm::touched(coll, shard, peer) ==> set_one(coll, shard, peer) && rm_stable(coll, shard, peer)
}

/// What an accepted removal does to its collection, under the premise.
pub open spec fn rm_eff(coll: m::Coll, shard: ShardId, peer: PeerId) -> m::Coll {
    let c1 = if qm::touched(coll, shard, peer) { mv_abort_eff(coll, qm::touching(coll, shard, peer)) } else { coll };
    qm::drop_replica(c1, shard, peer)
}

/// A crash point of a removal from which the replay is fine: it is the goal (the replay is rejected or does
/// nothing more), or the plan is accepted there and its effect from it is the goal.
pub open spec fn rm_good(g0: m::CState, c: m::CId, shard: ShardId, peer: PeerId, goal: m::Coll) -> spec_fn(m::Coll) -> bool {
    |x: m::Coll| rm_pre(x, shard, peer) && (x == goal
        || (rm_eff(x, shard, peer) == goal && crate::ports::qdrant::replay::remove_accepts_w(qa::on_coll(g0, c, x), c, shard, peer)))
}

/// The two states of a removal that aborts nothing: the start, the replica removed.
pub proof fn lemma_rm_points(g0: m::CState, c: m::CId, coll: m::Coll, shard: ShardId, peer: PeerId)
    requires
        g0.collections.contains_key(c), g0.collections[c] == coll,
        rm_pre(coll, shard, peer), !qm::touched(coll, shard, peer),
        crate::ports::qdrant::replay::remove_accepts_w(g0, c, shard, peer),
    ensures ({
        let goal = rm_eff(coll, shard, peer);
        let q = rm_good(g0, c, shard, peer, goal);
        q(coll) && q(goal)
    }),
{
    let goal = rm_eff(coll, shard, peer);
    lemma_on_coll_same(g0, c);
    assert(goal.moves == coll.moves);
    assert(!qm::touched(goal, shard, peer)) by {
        if qm::touched(goal, shard, peer) {
            let mv = choose|mv: m::Move| #![trigger goal.moves.contains(mv)] goal.moves.contains(mv) && qm::touches(mv, shard, peer);
            assert(coll.moves.contains(mv));
        }
    }
}

/// No ordinary transfer and the replica in one move, with the fix: every listed name is that move's (the removal's
/// listing may repeat a name; its loop passes over a name that is registered no more).
pub proof fn lemma_rm_listed(st: State, shard: ShardId, peer: PeerId, list: Seq<ShardTransferKey>)
    requires
        coll_gate_w(st), no_transfers(coll_view(st)), set_one(coll_view(st), shard, peer),
        forall|i: int| #![trigger list[i]] 0 <= i < list.len() ==> crate::ports::qdrant::support_specs::replica_key(st.transfers@, list[i], peer, shard, true),
        forall|t: ShardTransfer| #[trigger] st.transfers@.contains(t) && crate::ports::qdrant::support_specs::replica_filter(t, peer, shard, true)
            ==> list.contains(spec_key(t)),
    ensures
        list.len() >= 1,
        forall|i: int| 0 <= i < list.len() ==> (#[trigger] list[i]).to_shard_id is Some
            && mkey_view(list[i]) == qm::touching(coll_view(st), shard, peer),
        exists|t: ShardTransfer| #[trigger] st.transfers@.contains(t) && spec_key(t) == list[0],
{
    let coll = coll_view(st);
    let mv = qm::touching(coll, shard, peer);
    lemma_move_pre(st.transfers@, mv);
    let tm = move_pre(st.transfers@, mv);
    lemma_move_in_view(st, tm);
    assert(crate::ports::qdrant::support_specs::replica_filter(tm, peer, shard, true));
    assert(list.contains(spec_key(tm)));
    assert forall|i: int| 0 <= i < list.len() implies (#[trigger] list[i]).to_shard_id is Some && mkey_view(list[i]) == mv by {
        let t = choose|t: ShardTransfer| #[trigger] st.transfers@.contains(t) && spec_key(t) == list[i]
            && crate::ports::qdrant::support_specs::replica_filter(t, peer, shard, true);
        if ordinary(t) {
            lemma_transfer_in_view(st, t);
            assert(false);
        }
        assert(rmove(t));
        lemma_move_in_view(st, t);
        assert(qm::touches(move_view(t), shard, peer));
        assert(move_view(t) == mv);
    }
    let t0 = choose|t: ShardTransfer| #[trigger] st.transfers@.contains(t) && spec_key(t) == list[0]
        && crate::ports::qdrant::support_specs::replica_filter(t, peer, shard, true);
    assert(st.transfers@.contains(t0) && spec_key(t0) == list[0]);
}

/// The removal of a replica in one move: the crash points of the move's abort are good; so is the goal; what the
/// abort leaves has the shard.
pub proof fn lemma_rm_move_traj(g0: m::CState, c: m::CId, coll: m::Coll, shard: ShardId, peer: PeerId, acts: Seq<Action>)
    requires
        g0.collections.contains_key(c), g0.collections[c] == coll,
        rm_pre(coll, shard, peer), qm::touched(coll, shard, peer),
        coll.resharding is Some ==> abort_live(coll, coll.resharding.unwrap().k),
        crate::ports::qdrant::replay::remove_accepts_w(g0, c, shard, peer),
        traj_by(g0, c, acts, mv_abort_pt(coll, qm::touching(coll, shard, peer))),
    ensures ({
        let c1 = mv_abort_eff(coll, qm::touching(coll, shard, peer));
        let goal = rm_eff(coll, shard, peer);
        let q = rm_good(g0, c, shard, peer, goal);
        &&& traj_by(g0, c, acts, q) && q(goal)
        &&& c1.shards.contains_key(shard) && goal == qm::drop_replica(c1, shard, peer)
    }),
{
    let mv = qm::touching(coll, shard, peer);
    let c1 = mv_abort_eff(coll, mv);
    let goal = rm_eff(coll, shard, peer);
    let p = mv_abort_pt(coll, mv);
    let q = rm_good(g0, c, shard, peer, goal);
    let r = coll.shards[shard];
    lemma_on_coll_same(g0, c);
    lemma_mv_abort_eff(coll, mv);
    assert(coll.moves.contains(mv) && qm::touches(mv, shard, peer));
    // a collection whose moves are among `coll`'s, with `mv` among them: the replica is in that one move
    assert forall|x: m::Coll| x.moves.contains(mv) && (forall|w: m::Move| #[trigger] x.moves.contains(w) ==> coll.moves.contains(w))
        implies qm::touched(x, shard, peer) && #[trigger] qm::touching(x, shard, peer) == mv by {
        let w = qm::touching(x, shard, peer);
        assert(x.moves.contains(w) && qm::touches(w, shard, peer));
    }
    // a collection whose moves are among `coll`'s, without `mv`: the replica is in no move
    assert forall|x: m::Coll| !x.moves.contains(mv) && (forall|w: m::Move| #[trigger] x.moves.contains(w) ==> coll.moves.contains(w))
        implies !#[trigger] qm::touched(x, shard, peer) by {
        if qm::touched(x, shard, peer) {
            let w = choose|w: m::Move| #![trigger x.moves.contains(w)] x.moves.contains(w) && qm::touches(w, shard, peer);
            assert(coll.moves.contains(w));
        }
    }
    // the shard's replicas after the abort: as they were, or turned active; the replica itself as it was
    assert(c1.shards.contains_key(shard));
    assert(c1.shards[shard].dom() == r.dom());
    assert forall|q2: PeerId| #![trigger c1.shards[shard][q2]] r.contains_key(q2) implies
        c1.shards[shard][q2] == r[q2] || c1.shards[shard][q2] is Active by {}
    lemma_not_last(r, c1.shards[shard], peer);
    assert(!qm::touched(c1, shard, peer));
    assert(goal == qm::drop_replica(c1, shard, peer));
    assert(goal.moves == c1.moves);
    assert(!qm::touched(goal, shard, peer));
    assert(q(goal));
    assert forall|x: m::Coll| #[trigger] p(x) implies q(x) by {
        let sx = qa::on_coll(g0, c, x);
        assert(sx.collections.contains_key(c) && sx.collections[c] == x);
        if x == c1 {
        } else if coll.resharding is None {
            assert(x == coll);
        } else {
            let k = coll.resharding.unwrap().k;
            let a = abort_keep_eff(coll, k, None, Some(mv));
            if x == a {
                assert(a.moves.contains(mv));
                assert(a.shards == c1.shards);
                assert(mv_abort_eff(a, mv) == c1);
            } else {
                if k.dir is Up {
                    lemma_up_again(coll, x, k);
                    let (u, d) = choose|u: bool, d: bool| #![trigger part_drop(coll, k.shard, k.key, u, d)]
                        x.shards == part_drop(coll, k.shard, k.key, u, d).shards && x.keys == part_drop(coll, k.shard, k.key, u, d).keys;
                    assert(x.shards.contains_key(shard) && x.shards[shard] == r);
                } else {
                    lemma_down_again(coll, x, k);
                    assert(x.shards[shard].dom() == r.dom());
                    assert forall|q2: PeerId| #![trigger x.shards[shard][q2]] r.contains_key(q2) implies
                        x.shards[shard][q2] == r[q2] || x.shards[shard][q2] is Active by {}
                    lemma_not_last(r, x.shards[shard], peer);
                    if qm::deactivates_resharding(x, shard, peer, m::RState::Dead) && !x.shards[shard][peer].active() {
                        assert(x.shards[shard][peer] == r[peer]);
                        lemma_other_active(r, x.shards[shard], peer);
                    }
                }
                assert(x.moves.contains(mv));
                assert(mv_abort_eff(x, mv) == c1);
            }
        }
    }
    lemma_by_weaken(g0, c, acts, p, q);
}

// ---------------------------------------------------------------------------------------------
// The abort of a scale-down: the replicas given back
// ---------------------------------------------------------------------------------------------

/// A replica the abort of scale-down `key` gives back: in a resharding state, in another shard of the key's ring.
pub open spec fn restorable(st: State, key: ReshardKey, skip: Option<(ShardId, PeerId)>, sh: ShardId, p: PeerId) -> bool {
    &&& st.shards@.contains_key(sh)
    &&& code_belongs(st, sh, key.shard_key)
    &&& sh != key.shard_id
    &&& st.shards@[sh].replicas@.contains_key(p)
    &&& (st.shards@[sh].replicas@[p] is Resharding || st.shards@[sh].replicas@[p] is ReshardingScaleDown)
    &&& skip != Some((sh, p))
}

/// The action sets replica `(sh, p)` of collection `c` active.
pub open spec fn activates(a: Action, c: Seq<char>, sh: ShardId, p: PeerId) -> bool {
    match a {
        Action::SetReplicaState { collection, shard_id, peer_id, state } =>
            collection@ == c && shard_id == sh && peer_id == p && state is Active,
        _ => false,
    }
}

/// The action activates a replica to give back.
pub open spec fn gives_back(st: State, c: Seq<char>, key: ReshardKey, skip: Option<(ShardId, PeerId)>, a: Action) -> bool {
    exists|sh: ShardId, p: PeerId| #[trigger] activates(a, c, sh, p) && restorable(st, key, skip, sh, p)
}

/// What `plan_restore_resharding_replicas` returns (its loops over the hash maps are trusted to list exactly
/// these, in some order): one activation for every replica to give back, and nothing else.
pub open spec fn restore_listing(st: State, c: Seq<char>, key: ReshardKey, skip: Option<(ShardId, PeerId)>, list: Seq<Action>) -> bool {
    &&& forall|i: int| 0 <= i < list.len() ==> gives_back(st, c, key, skip, #[trigger] list[i])
    &&& forall|sh: ShardId, p: PeerId| #[trigger] restorable(st, key, skip, sh, p)
            ==> exists|i: int| 0 <= i < list.len() && #[trigger] activates(list[i], c, sh, p)
}

/// The collection with the replicas in `set` active.
pub open spec fn activated(coll: m::Coll, set: Set<(ShardId, PeerId)>) -> m::Coll {
    m::Coll {
        shards: Map::new(
            coll.shards.dom(),
            |sh: ShardId| Map::new(
                coll.shards[sh].dom(),
                |p: PeerId| if set.contains((sh, p)) { m::RState::Active } else { coll.shards[sh][p] },
            ),
        ),
        ..coll
    }
}

/// The replica an action names (meaningful for `SetReplicaState`).
pub open spec fn pair_of(a: Action) -> (ShardId, PeerId) {
    match a {
        Action::SetReplicaState { collection: _, shard_id, peer_id, state: _ } => (shard_id, peer_id),
        _ => (0, 0),
    }
}

pub open spec fn pairs(list: Seq<Action>) -> Seq<(ShardId, PeerId)> {
    list.map_values(|a: Action| pair_of(a))
}

/// The replicas the first `n` actions of the list activate.
pub open spec fn listed(list: Seq<Action>, n: int) -> Set<(ShardId, PeerId)> {
    pairs(list).take(n).to_set()
}

/// The first `n` elements as a set: the first `n - 1`, and the `n`-th.
pub proof fn lemma_take_set<A>(s: Seq<A>, n: int)
    requires 0 < n <= s.len(),
    ensures s.take(n).to_set() == s.take(n - 1).to_set().insert(s[n - 1]),
{
    let tn = s.take(n);
    let tm = s.take(n - 1);
    let last = s[n - 1];
    let l = tn.to_set();
    let r = tm.to_set().insert(last);
    assert forall|x: A| l.contains(x) == r.contains(x) by {
        if l.contains(x) {
            let i = choose|i: int| 0 <= i < tn.len() && #[trigger] tn[i] == x;
            if i < n - 1 {
                assert(tm[i] == x);
                assert(tm.contains(x));
            }
        }
        if tm.to_set().contains(x) {
            let i = choose|i: int| 0 <= i < tm.len() && #[trigger] tm[i] == x;
            assert(tn[i] == x);
            assert(tn.contains(x));
        }
        if x == last {
            assert(tn[n - 1] == x);
            assert(tn.contains(x));
        }
    }
    assert(l =~= r);
}

/// The first `n` actions of the list, applied: their replicas are active, nothing else changed.
pub proof fn lemma_restore_prefix(g0: m::CState, c: m::CId, st: State, key: ReshardKey, skip: Option<(ShardId, PeerId)>,
    list: Seq<Action>, n: int)
    requires
        restore_listing(st, c, key, skip, list),
        0 <= n <= list.len(),
    ensures
        in_slice_w(list.take(n)),
        qa::apply_all(qa::on_coll(g0, c, coll_view(st)), acts_view_w(list.take(n)))
            == qa::on_coll(g0, c, activated(coll_view(st), listed(list, n))),
    decreases n,
{
    let coll = coll_view(st);
    let g1 = qa::on_coll(g0, c, coll);
    if n == 0 {
        assert(acts_view_w(list.take(0)).len() == 0);
        assert(listed(list, 0) =~= Set::<(ShardId, PeerId)>::empty()) by {
            assert(pairs(list).take(0).len() == 0);
            assert forall|x: (ShardId, PeerId)| !listed(list, 0).contains(x) by {
                if listed(list, 0).contains(x) {
                    let t0 = pairs(list).take(0);
                    let i = choose|i: int| 0 <= i < t0.len() && #[trigger] t0[i] == x;
                }
            }
        }
        assert forall|sh: ShardId| #[trigger] coll.shards.contains_key(sh)
            implies activated(coll, listed(list, 0)).shards[sh] == coll.shards[sh] by {
            assert(activated(coll, listed(list, 0)).shards[sh] =~= coll.shards[sh]);
        }
        assert(activated(coll, listed(list, 0)).shards =~= coll.shards);
    } else {
        lemma_restore_prefix(g0, c, st, key, skip, list, n - 1);
        let a = list[n - 1];
        assert(gives_back(st, c, key, skip, list[n - 1]));
        let (sh, p) = choose|sh: ShardId, p: PeerId| #[trigger] activates(a, c, sh, p) && restorable(st, key, skip, sh, p);
        let before = list.take(n - 1);
        let after = list.take(n);
        assert(after =~= before.push(a));
        let s0 = listed(list, n - 1);
        let s1 = listed(list, n);
        let cur = activated(coll, s0);
        let act = act_view_w(a).unwrap();
        assert(act == qa::Act::SetReplicaState { c, shard: sh, peer: p, st: m::RState::Active });
        // the list so far, applied from `g1`
        assert(acts_view_w(after) =~= acts_view_w(before).push(act));
        lemma_apply_all_push(g1, acts_view_w(before), act);
        lemma_coll_apply(g0, c, cur, act);
        assert forall|i: int| 0 <= i < after.len() implies #[trigger] act_view_w(after[i]) is Some by {
            if i < before.len() { assert(after[i] == before[i]); }
        }
        // one more replica active
        assert(cur.shards.contains_key(sh) && cur.shards[sh].contains_key(p));
        lemma_take_set(pairs(list), n);
        assert(pairs(list)[n - 1] == (sh, p));
        assert(s1 == s0.insert((sh, p)));
        let l = qm::set_replica(cur, sh, p, m::RState::Active);
        let r = activated(coll, s1);
        assert forall|x: ShardId| #[trigger] l.shards.contains_key(x) implies l.shards[x] == r.shards[x] by {
            assert forall|q: PeerId| #[trigger] l.shards[x].contains_key(q) implies l.shards[x][q] == r.shards[x][q] by {
                assert(s1.contains((x, q)) == (s0.contains((x, q)) || (x, q) == (sh, p)));
            }
            assert(l.shards[x] =~= r.shards[x]);
        }
        assert(l.shards =~= r.shards);
        assert(l == r);
    }
}

/// The model's replica state is a resharding one exactly when the code's is.
pub proof fn lemma_resharding_state(r: ReplicaState)
    ensures rstate_view(r).resharding() == (r is Resharding || r is ReshardingScaleDown),
{
}

/// The whole list, applied: the model's restore.
pub proof fn lemma_restore_all(g0: m::CState, c: m::CId, st: State, key: ReshardKey, skip: Option<(ShardId, PeerId)>,
    list: Seq<Action>)
    requires restore_listing(st, c, key, skip, list),
    ensures
        in_slice_w(list),
        qa::apply_all(qa::on_coll(g0, c, coll_view(st)), acts_view_w(list))
            == qa::on_coll(g0, c, qm::restore(coll_view(st), rkey_view(key), skip)),
{
    let coll = coll_view(st);
    let n = list.len() as int;
    lemma_restore_prefix(g0, c, st, key, skip, list, n);
    assert(list.take(n) =~= list);
    assert(pairs(list).take(n) =~= pairs(list));
    let set = listed(list, n);
    let l = activated(coll, set);
    let r = qm::restore(coll, rkey_view(key), skip);
    assert forall|sh: ShardId| #[trigger] l.shards.contains_key(sh) implies l.shards[sh] == r.shards[sh] by {
        lemma_belongs(st, sh, key.shard_key);
        assert forall|p: PeerId| #[trigger] l.shards[sh].contains_key(p) implies l.shards[sh][p] == r.shards[sh][p] by {
            let rs = st.shards@[sh].replicas@[p];
            lemma_resharding_state(rs);
            if set.contains((sh, p)) {
                let ps = pairs(list);
                let i = choose|i: int| 0 <= i < ps.len() && #[trigger] ps[i] == (sh, p);
                assert(gives_back(st, c, key, skip, list[i]));
                let (sh2, p2) = choose|sh2: ShardId, p2: PeerId| #[trigger] activates(list[i], c, sh2, p2)
                    && restorable(st, key, skip, sh2, p2);
                assert(sh2 == sh && p2 == p);
            } else if restorable(st, key, skip, sh, p) {
                let i = choose|i: int| 0 <= i < list.len() && #[trigger] activates(list[i], c, sh, p);
                assert(pairs(list)[i] == (sh, p));
                assert(pairs(list).contains((sh, p)));
            }
        }
        assert(l.shards[sh] =~= r.shards[sh]);
    }
    assert(l.shards =~= r.shards);
    assert(l == r);
}

/// One listed peer: the model's one-replica map.
pub proof fn lemma_uniform_one(p: PeerId, st: ReplicaState)
    ensures uniform(seq![p], st) == Map::<PeerId, m::RState>::empty().insert(p, rstate_view(st)),
{
    let sq = seq![p];
    assert(sq.to_set().contains(p)) by { assert(sq[0] == p); assert(sq.contains(sq[0])); }
    assert forall|x: PeerId| sq.to_set().contains(x) implies x == p by {
        let j = choose|j: int| 0 <= j < sq.len() && #[trigger] sq[j] == x;
    }
    assert(uniform(sq, st) =~= Map::<PeerId, m::RState>::empty().insert(p, rstate_view(st)));
}

/// The stages' order is the model's.
pub proof fn lemma_stage_rank(s: ReshardingStage)
    ensures stage_view(s).rank() == crate::ports::qdrant::support_specs::stage_rank(s),
{
}

/// A shard dropped as the code does it (off its key's list if it is listed; dropped if it exists) is the model's
/// dropped shard.
pub proof fn lemma_drop_shard_code(st: State, sh: ShardId, key: Option<ShardKey>, cur: m::Coll, unlisted: bool, dropped: bool)
    requires
        unlisted == (key is Some && st.shards_key_mapping.shard_key_to_shard_ids@.contains_key(key.unwrap())
            && st.shards_key_mapping.shard_key_to_shard_ids@[key.unwrap()]@.contains(sh)),
        dropped == st.shards@.contains_key(sh),
        cur == ({
            let coll = coll_view(st);
            let c1 = if unlisted { qm::unlist(coll, sh, skey_id(key.unwrap())) } else { coll };
            if dropped { m::Coll { shards: c1.shards.remove(sh), ..c1 } } else { c1 }
        }),
    ensures cur == qm::drop_shard(coll_view(st), sh, opt_key_view(key)),
{
    let coll = coll_view(st);
    let km = st.shards_key_mapping.shard_key_to_shard_ids@;
    let want = qm::drop_shard(coll, sh, opt_key_view(key));
    match key {
        Some(k) => {
            lemma_keys_view(km, k);
            if !unlisted && km.contains_key(k) {
                assert(coll.keys[skey_id(k)].remove(sh) =~= coll.keys[skey_id(k)]);
                assert(coll.keys.insert(skey_id(k), coll.keys[skey_id(k)]) =~= coll.keys);
            }
        },
        None => {},
    }
    assert(cur.keys == want.keys);
    assert(cur.shards =~= want.shards);
}

/// Appended actions: the model applies them after the others (as `lemma_extended`, in the wider scope).
pub proof fn lemma_extended2(s: m::CState, before: Seq<Action>, more: Seq<Action>)
    ensures
        in_slice_w(before) && in_slice_w(more) ==> in_slice_w(before + more),
        qa::apply_all(s, acts_view_w(before + more)) == qa::apply_all(qa::apply_all(s, acts_view_w(before)), acts_view_w(more)),
{
    assert(acts_view_w(before + more) =~= acts_view_w(before) + acts_view_w(more));
    lemma_apply_all_append(s, acts_view_w(before), acts_view_w(more));
    if in_slice_w(before) && in_slice_w(more) {
        assert forall|i: int| 0 <= i < (before + more).len() implies #[trigger] act_view_w((before + more)[i]) is Some by {
            if i < before.len() { assert((before + more)[i] == before[i]); } else { assert((before + more)[i] == more[i - before.len()]); }
        }
    }
}

} // verus!
