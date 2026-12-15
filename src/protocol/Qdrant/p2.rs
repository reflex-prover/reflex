//! [QD4-1] P2 for every operation of the first slice (roadmap.md §3, spec.md §3): from a state where every shard has
//! a source of truth and the transfers are well formed, every operation, accepted or rejected, leaves such a state.
//! The guarded operations (abort, deactivate, remove) keep the sources by their guard (decision S1); a start keeps
//! the source active and registers a transfer that shares no peer with another of its shard; a finish activates the
//! destination before a move drops the source.
use vstd::prelude::*;
use super::types::*;
use super::model::*;
use super::safety::*;

verus! {

/// Every shard of the collection has a source of truth, but the one a running scale-up is filling.
pub open spec fn coll_sources_ok(coll: Coll) -> bool {
    forall|sh: ShardId| #[trigger] coll.shards.contains_key(sh) ==> has_source(coll.shards[sh]) || filling(coll, sh)
}

/// P2 of one collection.
pub open spec fn coll_inv(coll: Coll) -> bool {
    coll_sources_ok(coll) && coll_transfers_ok(coll) && coll_keys_ok(coll) && coll_resharding_ok(coll)
        && coll_moves_ok(coll)
}

/// P2 of the cluster is P2 of each collection.
pub proof fn lemma_inv_colls(s: CState)
    ensures inv(s) <==> forall|c: CId| #[trigger] s.collections.contains_key(c) ==> coll_inv(s.collections[c]),
{
    if inv(s) {
        assert forall|c: CId| #[trigger] s.collections.contains_key(c) implies coll_inv(s.collections[c]) by {
            assert(coll_transfers_ok(s.collections[c]));
            assert(coll_keys_ok(s.collections[c]) && coll_resharding_ok(s.collections[c])
                && coll_moves_ok(s.collections[c]));
            assert forall|sh: ShardId| #[trigger] s.collections[c].shards.contains_key(sh)
                implies has_source(s.collections[c].shards[sh]) || filling(s.collections[c], sh) by {
                assert(has_source(s.collections[c].shards[sh]) || filling(s.collections[c], sh));
            }
        }
    }
    if forall|c: CId| #[trigger] s.collections.contains_key(c) ==> coll_inv(s.collections[c]) {
        assert forall|c: CId, sh: ShardId| #![trigger s.collections[c].shards[sh]]
            s.collections.contains_key(c) && s.collections[c].shards.contains_key(sh)
            implies has_source(s.collections[c].shards[sh]) || filling(s.collections[c], sh) by {
            assert(coll_inv(s.collections[c]));
        }
        assert forall|c: CId| #![trigger s.collections[c]] s.collections.contains_key(c)
            implies coll_transfers_ok(s.collections[c]) && coll_keys_ok(s.collections[c])
                && coll_resharding_ok(s.collections[c]) && coll_moves_ok(s.collections[c]) by {
            assert(coll_inv(s.collections[c]));
        }
    }
}

/// Replacing one collection by one that satisfies P2 keeps P2.
pub proof fn lemma_inv_on_coll(s: CState, c: CId, coll: Coll)
    requires inv(s), coll_inv(coll),
    ensures inv(CState { collections: s.collections.insert(c, coll), ..s }),
{
    let s2 = CState { collections: s.collections.insert(c, coll), ..s };
    lemma_inv_colls(s);
    assert forall|c2: CId| #[trigger] s2.collections.contains_key(c2) implies coll_inv(s2.collections[c2]) by {
        if c2 != c {
            assert(s.collections.contains_key(c2));
        }
    }
    lemma_inv_colls(s2);
}

/// [QD12] The operations of the first slice change replicas and transfers only: the shards, the shard keys and the
/// resharding stay.
pub open spec fn frame(coll: Coll, after: Coll) -> bool {
    after.shards.dom() == coll.shards.dom() && after.keys == coll.keys && after.resharding == coll.resharding
        && after.auto == coll.auto && after.moves == coll.moves
}

/// Fewer transfers over the same shards stay well formed.
pub proof fn lemma_transfers_ok_sub(coll: Coll, coll2: Coll)
    requires
        coll_transfers_ok(coll),
        coll2.shards.dom() == coll.shards.dom(),
        coll2.transfers.subset_of(coll.transfers),
    ensures coll_transfers_ok(coll2),
{
    assert forall|t: Transfer| #[trigger] coll2.transfers.contains(t)
        implies coll2.shards.contains_key(t.shard) && t.from != t.to by {
        assert(coll.transfers.contains(t));
    }
    assert forall|t: Transfer, u: Transfer| #[trigger] coll2.transfers.contains(t) && #[trigger] coll2.transfers.contains(u)
        && t != u && t.shard == u.shard implies t.from != u.from && t.from != u.to && t.to != u.from && t.to != u.to by {
        assert(coll.transfers.contains(t) && coll.transfers.contains(u));
    }
}

/// Discarding a destination's copy keeps the shards and the transfers.
pub proof fn lemma_discard_dest_frame(coll: Coll, t: Transfer, skip: Option<(ShardId, PeerId)>)
    ensures
        frame(coll, discard_dest(coll, t, skip)),
        discard_dest(coll, t, skip).transfers == coll.transfers,
        forall|sh: ShardId| sh != t.shard ==> #[trigger] discard_dest(coll, t, skip).shards.contains_key(sh)
            ==> discard_dest(coll, t, skip).shards[sh] == coll.shards[sh],
{
    let d = discard_dest(coll, t, skip);
    if coll.shards.contains_key(t.shard) && coll.shards[t.shard].contains_key(t.to) && skip != Some((t.shard, t.to)) {
        assert(d.shards.dom() =~= coll.shards.dom());
    }
}

/// An abort keeps the shards and only removes transfers.
pub proof fn lemma_abort_frame(coll: Coll, k: TKey, skip: Option<(ShardId, PeerId)>)
    ensures
        frame(coll, abort(coll, k, skip)),
        abort(coll, k, skip).transfers.subset_of(coll.transfers),
{
    lemma_discard_dest_frame(coll, transfer_of(coll, k), skip);
}

/// Aborting what a replica takes part in keeps the shards and only removes transfers.
pub proof fn lemma_abort_involving_frame(coll: Coll, shard: ShardId, peer: PeerId, skip: Option<(ShardId, PeerId)>)
    ensures
        frame(coll, abort_involving(coll, shard, peer, skip)),
        abort_involving(coll, shard, peer, skip).transfers.subset_of(coll.transfers),
{
    if involved(coll, shard, peer) {
        lemma_abort_frame(coll, involving(coll, shard, peer).key(), skip);
    }
}

/// A guarded operation's result keeps P2 when its guard holds: the sources by the guard, the transfers because only
/// some are removed.
pub proof fn lemma_guarded(coll: Coll, after: Coll)
    requires
        coll_inv(coll),
        keeps_sources(coll, after),
        frame(coll, after),
        after.transfers.subset_of(coll.transfers),
    ensures coll_inv(after),
{
    assert forall|sh: ShardId| #[trigger] after.shards.contains_key(sh)
        implies has_source(after.shards[sh]) || filling(after, sh) by {
        assert(coll.shards.contains_key(sh));
    }
    lemma_transfers_ok_sub(coll, after);
    lemma_frame_keys(coll, after);
}

/// [QD12] The shard keys and the resharding stay well formed when nothing they speak of changes.
pub proof fn lemma_frame_keys(coll: Coll, after: Coll)
    requires coll_keys_ok(coll), coll_resharding_ok(coll), coll_moves_ok(coll), frame(coll, after),
    ensures coll_keys_ok(after), coll_resharding_ok(after), coll_moves_ok(after),
{
    assert forall|mv: Move| #![trigger after.moves.contains(mv)] after.moves.contains(mv)
        implies after.shards.contains_key(mv.shard) && after.shards.contains_key(mv.to_shard) by {
        assert(coll.moves.contains(mv));
        assert(coll.shards.contains_key(mv.shard) && coll.shards.contains_key(mv.to_shard));
    }
    assert forall|k: SKey, sh: ShardId| #![trigger after.keys[k].contains(sh)]
        after.keys.contains_key(k) && after.keys[k].contains(sh) implies after.shards.contains_key(sh) by {
        assert(coll.keys[k].contains(sh));
        assert(coll.shards.contains_key(sh));
    }
    if after.resharding is Some {
        let k = after.resharding.unwrap().k;
        assert(coll.shards.contains_key(k.shard));
        assert(belongs(coll, k.shard, k.key));
        assert(belongs(after, k.shard, k.key));
    }
}

/// A replica set to a state: the shards stay, the transfers stay.
pub proof fn lemma_set_replica_frame(coll: Coll, shard: ShardId, peer: PeerId, st: RState)
    requires coll.shards.contains_key(shard),
    ensures
        frame(coll, set_replica(coll, shard, peer, st)),
        set_replica(coll, shard, peer, st).transfers == coll.transfers,
{
    assert(set_replica(coll, shard, peer, st).shards.dom() =~= coll.shards.dom());
}

pub proof fn lemma_drop_replica_frame(coll: Coll, shard: ShardId, peer: PeerId)
    requires coll.shards.contains_key(shard),
    ensures
        frame(coll, drop_replica(coll, shard, peer)),
        drop_replica(coll, shard, peer).transfers == coll.transfers,
{
    assert(drop_replica(coll, shard, peer).shards.dom() =~= coll.shards.dom());
}

/// A start keeps P2: the source stays active, and the new transfer shares no peer with another of its shard.
pub proof fn lemma_start(s: CState, coll: Coll, c: CId, t: Transfer)
    requires coll_inv(coll), coll_step(s, coll, Op::StartTransfer { c, t }) is Some,
    ensures coll_inv(coll_step(s, coll, Op::StartTransfer { c, t }).unwrap()),
{
    let c1 = set_replica(coll, t.shard, t.to, t.running_state());
    let after = Coll { transfers: c1.transfers.insert(t), ..c1 };
    assert(coll_step(s, coll, Op::StartTransfer { c, t }).unwrap() == after);
    lemma_set_replica_frame(coll, t.shard, t.to, t.running_state());
    assert forall|sh: ShardId| #[trigger] after.shards.contains_key(sh)
        implies has_source(after.shards[sh]) || filling(after, sh) by {
        assert(coll.shards.contains_key(sh));
        if sh == t.shard {
            let r = after.shards[sh];
            assert(r.contains_key(t.from) && r[t.from].active());
        }
    }
    assert forall|x: Transfer| #[trigger] after.transfers.contains(x)
        implies after.shards.contains_key(x.shard) && x.from != x.to by {
        if x != t { assert(coll.transfers.contains(x)); }
    }
    assert forall|x: Transfer, u: Transfer| #[trigger] after.transfers.contains(x) && #[trigger] after.transfers.contains(u)
        && x != u && x.shard == u.shard implies x.from != u.from && x.from != u.to && x.to != u.from && x.to != u.to by {
        if x == t {
            assert(coll.transfers.contains(u));
            assert(!u.involves(t.shard, t.from) && !u.involves(t.shard, t.to));
        } else if u == t {
            assert(coll.transfers.contains(x));
            assert(!x.involves(t.shard, t.from) && !x.involves(t.shard, t.to));
        } else {
            assert(coll.transfers.contains(x) && coll.transfers.contains(u));
        }
    }
}

/// A finish keeps P2: the destination is active before a move drops the source.
pub proof fn lemma_finish(s: CState, coll: Coll, c: CId, t: Transfer)
    requires coll_inv(coll), coll_step(s, coll, Op::FinishTransfer { c, t }) is Some,
    ensures coll_inv(coll_step(s, coll, Op::FinishTransfer { c, t }).unwrap()),
{
    let x = choose|x: Transfer| #[trigger] coll.transfers.contains(x) && x.key() == t.key();
    assert(x.from != x.to);
    let dest = coll.shards.contains_key(t.shard) && coll.shards[t.shard].contains_key(t.to);
    let c1 = if dest { set_replica(coll, t.shard, t.to, RState::Active) } else { coll };
    let c2 = if !t.sync && dest { drop_replica(c1, t.shard, t.from) } else { c1 };
    let after = Coll { transfers: c2.transfers.filter(|y: Transfer| y.key() != t.key()), ..c2 };
    assert(coll_step(s, coll, Op::FinishTransfer { c, t }).unwrap() == after);
    if dest {
        lemma_set_replica_frame(coll, t.shard, t.to, RState::Active);
        if !t.sync { lemma_drop_replica_frame(c1, t.shard, t.from); }
    }
    assert forall|sh: ShardId| #[trigger] after.shards.contains_key(sh)
        implies has_source(after.shards[sh]) || filling(after, sh) by {
        assert(coll.shards.contains_key(sh));
        if dest && sh == t.shard {
            let r = after.shards[sh];
            assert(r.contains_key(t.to) && r[t.to].active());
        }
    }
    assert(after.transfers.subset_of(coll.transfers));
    lemma_transfers_ok_sub(coll, after);
}

// ---------------------------------------------------------------------------------------------
// [QD12] Resharding
// ---------------------------------------------------------------------------------------------

/// A scale-up's new shard: not listed under any key before, listed under its own after.
pub proof fn lemma_add_shard(coll: Coll, k: RKey)
    requires
        coll_inv(coll),
        coll.resharding is None,
        !coll.shards.contains_key(k.shard),
        k.key is Some ==> coll.keys.contains_key(k.key.unwrap()),
        coll.auto == (k.key is None),
    ensures
        coll_inv(Coll { resharding: Some(Reshard { k: RKey { dir: Dir::Up, ..k }, stage: Stage::Migrating }),
            ..add_shard(coll, k.shard, k.peer, k.key) }),
{
    let c1 = add_shard(coll, k.shard, k.peer, k.key);
    let after = Coll { resharding: Some(Reshard { k: RKey { dir: Dir::Up, ..k }, stage: Stage::Migrating }), ..c1 };
    assert forall|sh: ShardId| #[trigger] after.shards.contains_key(sh)
        implies has_source(after.shards[sh]) || filling(after, sh) by {
        if sh != k.shard {
            assert(coll.shards.contains_key(sh));
            assert(after.shards[sh] == coll.shards[sh]);
        }
    }
    assert forall|t: Transfer| #[trigger] after.transfers.contains(t)
        implies after.shards.contains_key(t.shard) && t.from != t.to by {
        assert(coll.transfers.contains(t));
    }
    assert forall|j: SKey, sh: ShardId| #![trigger after.keys[j].contains(sh)]
        after.keys.contains_key(j) && after.keys[j].contains(sh) implies after.shards.contains_key(sh) by {
        if sh != k.shard {
            assert(coll.keys.contains_key(j) && coll.keys[j].contains(sh));
        }
    }
    assert forall|i: SKey, j: SKey, sh: ShardId| #![trigger after.keys[i].contains(sh), after.keys[j].contains(sh)]
        after.keys.contains_key(i) && after.keys.contains_key(j) && after.keys[i].contains(sh)
            && after.keys[j].contains(sh) implies i == j by {
        if sh == k.shard {
            // the new shard is listed under its own key only: no key listed it before
            if k.key != Some(i) { assert(coll.keys[i].contains(sh)); }
            if k.key != Some(j) { assert(coll.keys[j].contains(sh)); }
        } else {
            assert(coll.keys.contains_key(i) && coll.keys[i].contains(sh));
            assert(coll.keys.contains_key(j) && coll.keys[j].contains(sh));
        }
    }
    match k.key {
        Some(j) => {},
        None => {
            assert forall|j: SKey| #![trigger after.keys[j]] after.keys.contains_key(j)
                implies !after.keys[j].contains(k.shard) by {
                if coll.keys[j].contains(k.shard) { assert(coll.shards.contains_key(k.shard)); }
            }
        },
    }
}

/// Dropping a shard no transfer names, off its key's list.
pub proof fn lemma_drop_shard(coll: Coll, sh: ShardId, key: Option<SKey>)
    requires
        coll_inv(coll),
        !names_shard(coll, sh),
        belongs(coll, sh, key),
        // no other shard is being filled
        forall|x: ShardId| filling(coll, x) ==> x == sh,
    ensures
        coll_inv(Coll { resharding: None, ..drop_shard(coll, sh, key) }),
{
    let after = Coll { resharding: None, ..drop_shard(coll, sh, key) };
    assert forall|x: ShardId| #[trigger] after.shards.contains_key(x)
        implies has_source(after.shards[x]) || filling(after, x) by {
        assert(coll.shards.contains_key(x));
        assert(after.shards[x] == coll.shards[x]);
    }
    assert forall|t: Transfer| #[trigger] after.transfers.contains(t)
        implies after.shards.contains_key(t.shard) && t.from != t.to by {
        assert(coll.transfers.contains(t));
    }
    assert forall|j: SKey, x: ShardId| #![trigger after.keys[j].contains(x)]
        after.keys.contains_key(j) && after.keys[j].contains(x) implies after.shards.contains_key(x) by {
        assert(coll.keys.contains_key(j) && coll.keys[j].contains(x));
        if x == sh {
            match key {
                Some(i) => { assert(coll.keys[i].contains(sh)); assert(i == j); },
                None => {},
            }
        }
    }
    assert forall|i: SKey, j: SKey, x: ShardId| #![trigger after.keys[i].contains(x), after.keys[j].contains(x)]
        after.keys.contains_key(i) && after.keys.contains_key(j) && after.keys[i].contains(x)
            && after.keys[j].contains(x) implies i == j by {
        assert(coll.keys.contains_key(i) && coll.keys[i].contains(x));
        assert(coll.keys.contains_key(j) && coll.keys[j].contains(x));
    }
}

/// An aborted scale-down: the restored replicas are active, nothing else changes.
pub proof fn lemma_restore(coll: Coll, k: RKey, skip: Option<(ShardId, PeerId)>)
    requires coll_inv(coll), coll.resharding is Some, coll.resharding.unwrap().k == k, k.dir is Down,
    ensures
        coll_inv(Coll { resharding: None, ..restore(coll, k, skip) }),
        restore(coll, k, skip).shards.dom() == coll.shards.dom(),
        restore(coll, k, skip).transfers == coll.transfers,
{
    let after = Coll { resharding: None, ..restore(coll, k, skip) };
    assert(after.shards.dom() =~= coll.shards.dom());
    assert forall|sh: ShardId| #[trigger] after.shards.contains_key(sh)
        implies has_source(after.shards[sh]) || filling(after, sh) by {
        assert(coll.shards.contains_key(sh));
        assert(has_source(coll.shards[sh]));
        let r = coll.shards[sh];
        if after.shards[sh] != r {
            let r2 = restored(r, sh, skip);
            if exists|p: PeerId| #![trigger r[p]] r.contains_key(p) && r[p].active() {
                let p = choose|p: PeerId| #![trigger r[p]] r.contains_key(p) && r[p].active();
                assert(r2.contains_key(p) && r2[p].active());
            } else {
                let p = choose|p: PeerId| #![trigger r[p]] r.contains_key(p) && r[p].founding();
                assert(r2.contains_key(p) && r2[p].founding());
            }
        }
    }
    assert forall|t: Transfer| #[trigger] after.transfers.contains(t)
        implies after.shards.contains_key(t.shard) && t.from != t.to by {
        assert(coll.transfers.contains(t));
    }
    assert forall|j: SKey, x: ShardId| #![trigger after.keys[j].contains(x)]
        after.keys.contains_key(j) && after.keys[j].contains(x) implies after.shards.contains_key(x) by {
        assert(coll.keys[j].contains(x));
        assert(coll.shards.contains_key(x));
    }
}

/// [QD12-5] Fewer moves keep P2.
pub proof fn lemma_fewer_moves(coll: Coll, c0: Coll)
    requires coll_inv(coll), c0 == (Coll { moves: c0.moves, ..coll }), c0.moves.subset_of(coll.moves),
    ensures coll_inv(c0),
{
    assert forall|mv: Move| #![trigger c0.moves.contains(mv)] c0.moves.contains(mv)
        implies c0.shards.contains_key(mv.shard) && c0.shards.contains_key(mv.to_shard) by {
        assert(coll.moves.contains(mv));
    }
    assert forall|sh: ShardId| #[trigger] c0.shards.contains_key(sh) implies has_source(c0.shards[sh]) || filling(c0, sh) by {
        assert(coll.shards.contains_key(sh));
    }
    if c0.resharding is Some {
        let k = c0.resharding.unwrap().k;
        assert(belongs(coll, k.shard, k.key));
        assert(belongs(c0, k.shard, k.key));
    }
}

/// The resharding in progress aborted: P2 holds, no resharding is in progress, the shards that stay have the sources
/// they had, the transfers are the same and no move is added.
pub proof fn lemma_abort_resharding(coll: Coll, skip: Option<(ShardId, PeerId)>)
    requires coll_inv(coll), coll.resharding is Some, abort_resharding(coll, skip) is Some,
    ensures ({
        let c1 = abort_resharding(coll, skip).unwrap();
        &&& coll_inv(c1)
        &&& c1.resharding is None
        &&& c1.transfers == coll.transfers
        &&& c1.moves.subset_of(coll.moves)
        &&& forall|sh: ShardId| #[trigger] c1.shards.contains_key(sh) ==> coll.shards.contains_key(sh)
        &&& forall|sh: ShardId| #[trigger] c1.shards.contains_key(sh) ==> has_source(c1.shards[sh])
    }),
{
    let r = coll.resharding.unwrap();
    let c0 = unrelated(coll, r.k, None);
    let c1 = abort_resharding(coll, skip).unwrap();
    lemma_fewer_moves(coll, c0);
    match r.k.dir {
        Dir::Up => { lemma_drop_shard(c0, r.k.shard, r.k.key); },
        Dir::Down => { lemma_restore(c0, r.k, skip); },
    }
    assert forall|sh: ShardId| #[trigger] c1.shards.contains_key(sh) implies has_source(c1.shards[sh]) by {
        assert(has_source(c1.shards[sh]) || filling(c1, sh));
    }
}

/// [QD12-5e] `mid` is what an abort (of a resharding, of a move, or none) left of `coll`: it satisfies P2, its
/// shards are `coll`'s, and each had a source of truth in `coll` unless `mid` is `coll`.
pub open spec fn aborted_to(coll: Coll, mid: Coll) -> bool {
    &&& coll_inv(mid)
    &&& forall|sh: ShardId| #[trigger] mid.shards.contains_key(sh) ==> coll.shards.contains_key(sh)
    &&& mid == coll || forall|sh: ShardId| #[trigger] mid.shards.contains_key(sh) ==> has_source(mid.shards[sh])
    &&& mid == coll || forall|sh: ShardId| #[trigger] mid.shards.contains_key(sh) ==> has_source(coll.shards[sh])
}

/// The abort of the move a replica takes part in.
pub proof fn lemma_abort_touching(coll: Coll, shard: ShardId, peer: PeerId)
    requires coll_inv(coll), abort_touching(coll, shard, peer) is Some,
    ensures aborted_to(coll, abort_touching(coll, shard, peer).unwrap()),
{
    let c2 = abort_touching(coll, shard, peer).unwrap();
    if touched(coll, shard, peer) {
        if coll.resharding is Some {
            lemma_abort_resharding(coll, None);
            let c1 = abort_resharding(coll, None).unwrap();
            lemma_fewer_moves(c1, c2);
            lemma_abort_sourced(coll, None);
        } else {
            lemma_fewer_moves(coll, c2);
            assert forall|sh: ShardId| #[trigger] c2.shards.contains_key(sh) implies has_source(c2.shards[sh]) by {
                assert(coll.shards.contains_key(sh));
                assert(has_source(coll.shards[sh]) || filling(coll, sh));
            }
        }
    }
}

/// The shards an aborted resharding leaves had a source of truth before it: only a scale-up's new shard had none,
/// and the abort dropped it.
pub proof fn lemma_abort_sourced(coll: Coll, skip: Option<(ShardId, PeerId)>)
    requires coll_inv(coll), coll.resharding is Some, abort_resharding(coll, skip) is Some,
    ensures
        forall|sh: ShardId| #[trigger] abort_resharding(coll, skip).unwrap().shards.contains_key(sh)
            ==> has_source(coll.shards[sh]),
{
    let c1 = abort_resharding(coll, skip).unwrap();
    assert forall|sh: ShardId| #[trigger] c1.shards.contains_key(sh) implies has_source(coll.shards[sh]) by {
        assert(coll.shards.contains_key(sh));
        assert(has_source(coll.shards[sh]) || filling(coll, sh));
    }
}

/// The guard on the whole operation is the guard on its last part.
pub proof fn lemma_guard_through(coll: Coll, mid: Coll, after: Coll)
    requires
        keeps_sources(coll, after),
        forall|sh: ShardId| #[trigger] mid.shards.contains_key(sh) ==> coll.shards.contains_key(sh),
        forall|sh: ShardId| #[trigger] mid.shards.contains_key(sh) ==> has_source(coll.shards[sh]) || mid.shards[sh] == coll.shards[sh],
    ensures keeps_sources(mid, after),
{
    assert forall|sh: ShardId| #![trigger after.shards.contains_key(sh)]
        mid.shards.contains_key(sh) && after.shards.contains_key(sh) && has_source(mid.shards[sh])
        implies has_source(after.shards[sh]) by {
        assert(coll.shards.contains_key(sh));
    }
}

/// [QD12-5] Every operation on a move keeps the collection's P2.
pub proof fn lemma_move_step(coll: Coll, op: Op)
    requires coll_inv(coll), move_step(coll, op) is Some,
    ensures coll_inv(move_step(coll, op).unwrap()),
{
    let after = move_step(coll, op).unwrap();
    match op {
        Op::StartMove { c: _, mv } => {
            let c1 = set_replica(coll, mv.to_shard, mv.to, move_state(coll));
            lemma_set_replica_frame(coll, mv.to_shard, mv.to, move_state(coll));
            assert(after.shards == c1.shards);
            assert(keeps_sources(coll, c1));
            lemma_guarded(coll, c1);
            lemma_more_moves(c1, after, mv);
        },
        Op::FinishMove { c: _, mv } => {
            let dest = coll.shards.contains_key(mv.to_shard) && coll.shards[mv.to_shard].contains_key(mv.to);
            let c1 = if dest { set_replica(coll, mv.to_shard, mv.to, move_state(coll)) } else { coll };
            if dest {
                lemma_set_replica_frame(coll, mv.to_shard, mv.to, move_state(coll));
                assert(after.shards == c1.shards);
                assert(keeps_sources(coll, c1));
                lemma_guarded(coll, c1);
            }
            lemma_fewer_moves(c1, after);
        },
        Op::AbortMove { c: _, mv } => {
            if coll.resharding is Some {
                lemma_abort_resharding(coll, None);
                lemma_fewer_moves(abort_resharding(coll, None).unwrap(), after);
            } else {
                lemma_fewer_moves(coll, after);
            }
        },
        _ => {},
    }
}

/// [QD12-5] One more move between two existing shards keeps P2.
pub proof fn lemma_more_moves(coll: Coll, after: Coll, mv: Move)
    requires
        coll_inv(coll), after == (Coll { moves: coll.moves.insert(mv), ..coll }),
        coll.shards.contains_key(mv.shard), coll.shards.contains_key(mv.to_shard),
    ensures coll_inv(after),
{
    assert forall|x: Move| #![trigger after.moves.contains(x)] after.moves.contains(x)
        implies after.shards.contains_key(x.shard) && after.shards.contains_key(x.to_shard) by {
        if x != mv { assert(coll.moves.contains(x)); }
    }
    assert forall|sh: ShardId| #[trigger] after.shards.contains_key(sh) implies has_source(after.shards[sh]) || filling(after, sh) by {
        assert(coll.shards.contains_key(sh));
    }
    if after.resharding is Some {
        let k = after.resharding.unwrap().k;
        assert(belongs(coll, k.shard, k.key));
        assert(belongs(after, k.shard, k.key));
    }
}

/// [QD12] Every resharding operation keeps the collection's P2.
pub proof fn lemma_resharding_step(coll: Coll, op: Op)
    requires coll_inv(coll), resharding_step(coll, op) is Some,
    ensures coll_inv(resharding_step(coll, op).unwrap()),
{
    let after = resharding_step(coll, op).unwrap();
    match op {
        Op::StartResharding { c: _, k } => {
            if coll.resharding is None {
                match k.dir {
                    Dir::Up => {
                        lemma_add_shard(coll, k);
                        assert(RKey { dir: Dir::Up, ..k } == k);
                    },
                    Dir::Down => {
                        lemma_frame_stage(coll, after);
                    },
                }
            }
        },
        Op::CommitRead { c: _, k } => { if coll.resharding is Some { lemma_frame_stage(coll, after); } },
        Op::CommitWrite { c: _, k } => { if coll.resharding is Some { lemma_frame_stage(coll, after); } },
        Op::FinishResharding { c: _, k } => {
            if coll.resharding is Some {
                match k.dir {
                    Dir::Up => {
                        assert forall|sh: ShardId| #[trigger] after.shards.contains_key(sh)
                            implies has_source(after.shards[sh]) || filling(after, sh) by {
                            assert(coll.shards.contains_key(sh));
                        }
                        assert forall|j: SKey, x: ShardId| #![trigger after.keys[j].contains(x)]
                            after.keys.contains_key(j) && after.keys[j].contains(x) implies after.shards.contains_key(x) by {
                            assert(coll.keys[j].contains(x));
                        }
                    },
                    Dir::Down => { lemma_drop_shard(coll, k.shard, k.key); },
                }
            }
        },
        Op::AbortResharding { c: _, k } => {
            if coll.resharding is Some && coll.resharding.unwrap().k == k {
                lemma_abort_resharding(coll, None);
            }
        },
        _ => {},
    }
}

/// A change of the resharding's record alone (a start of a scale-down, a commit): the shard it names stays on its
/// ring, and no shard starts being filled.
pub proof fn lemma_frame_stage(coll: Coll, after: Coll)
    requires
        coll_inv(coll),
        after.shards == coll.shards, after.transfers == coll.transfers, after.keys == coll.keys,
        after.auto == coll.auto, after.moves == coll.moves,
        after.resharding is Some,
        coll.auto == (after.resharding.unwrap().k.key is None),
        coll.shards.contains_key(after.resharding.unwrap().k.shard),
        belongs(coll, after.resharding.unwrap().k.shard, after.resharding.unwrap().k.key),
        // the same resharding as before, or a new scale-down: no shard starts or stops being filled
        coll.resharding is Some ==> coll.resharding.unwrap().k == after.resharding.unwrap().k,
        coll.resharding is None ==> after.resharding.unwrap().k.dir is Down,
    ensures coll_inv(after),
{
    assert forall|sh: ShardId| #[trigger] after.shards.contains_key(sh)
        implies has_source(after.shards[sh]) || filling(after, sh) by {
        assert(coll.shards.contains_key(sh));
    }
    assert forall|j: SKey, x: ShardId| #![trigger after.keys[j].contains(x)]
        after.keys.contains_key(j) && after.keys[j].contains(x) implies after.shards.contains_key(x) by {
        assert(coll.keys[j].contains(x));
    }
    let k = after.resharding.unwrap().k;
    assert(belongs(after, k.shard, k.key));
    assert forall|mv: Move| #![trigger after.moves.contains(mv)] after.moves.contains(mv)
        implies after.shards.contains_key(mv.shard) && after.shards.contains_key(mv.to_shard) by {
        assert(coll.moves.contains(mv));
    }
}

// ---------------------------------------------------------------------------------------------
// [QD19] Shard keys and peers
// ---------------------------------------------------------------------------------------------

/// [QD19] The resharding in progress aborted at any stage: as `lemma_abort_resharding` and `lemma_abort_sourced`.
pub proof fn lemma_abort_forced(coll: Coll)
    requires coll_inv(coll), coll.resharding is Some, abort_resharding_forced(coll) is Some,
    ensures ({
        let c1 = abort_resharding_forced(coll).unwrap();
        &&& coll_inv(c1)
        &&& c1.resharding is None
        &&& c1.auto == coll.auto
        &&& c1.transfers == coll.transfers
        &&& c1.moves.subset_of(coll.moves)
        &&& forall|sh: ShardId| #[trigger] c1.shards.contains_key(sh) ==> coll.shards.contains_key(sh)
        &&& forall|sh: ShardId| #[trigger] c1.shards.contains_key(sh) ==> has_source(c1.shards[sh])
        &&& forall|sh: ShardId| #[trigger] c1.shards.contains_key(sh) ==> has_source(coll.shards[sh])
    }),
{
    let r = coll.resharding.unwrap();
    let c0 = unrelated(coll, r.k, None);
    let c1 = abort_resharding_forced(coll).unwrap();
    lemma_fewer_moves(coll, c0);
    match r.k.dir {
        Dir::Up => { lemma_drop_shard(c0, r.k.shard, r.k.key); },
        Dir::Down => { lemma_restore(c0, r.k, None); },
    }
    assert forall|sh: ShardId| #[trigger] c1.shards.contains_key(sh) implies has_source(c1.shards[sh]) by {
        assert(has_source(c1.shards[sh]) || filling(c1, sh));
    }
    assert forall|sh: ShardId| #[trigger] c1.shards.contains_key(sh) implies has_source(coll.shards[sh]) by {
        assert(coll.shards.contains_key(sh));
        assert(has_source(coll.shards[sh]) || filling(coll, sh));
    }
}

/// [QD19] A new shard key keeps P2: its shards are new, each has a source of truth, and no other key lists them.
pub proof fn lemma_create_key(s: CState, coll: Coll, c: CId, key: SKey, shards: Map<ShardId, Set<PeerId>>, state: RState)
    requires coll_inv(coll), coll_step(s, coll, Op::CreateShardKey { c, key, shards, state }) is Some,
    ensures coll_inv(add_key(coll, key, shards, state)),
{
    let after = add_key(coll, key, shards, state);
    let ks = key_shards(shards, state);
    assert forall|sh: ShardId| #[trigger] after.shards.contains_key(sh)
        implies has_source(after.shards[sh]) || filling(after, sh) by {
        if shards.contains_key(sh) {
            assert(ks.contains_key(sh));
            assert(after.shards[sh] == ks[sh]);
            assert(shards[sh] != Set::<PeerId>::empty());
            let p = shards[sh].choose();
            if !shards[sh].contains(p) {
                assert(shards[sh] =~= Set::<PeerId>::empty());
            }
            assert(ks[sh].contains_key(p) && ks[sh][p] == state);
        } else {
            assert(!ks.contains_key(sh));
            assert(coll.shards.contains_key(sh));
            assert(after.shards[sh] == coll.shards[sh]);
            assert(has_source(coll.shards[sh]) || filling(coll, sh));
        }
    }
    assert forall|t: Transfer| #[trigger] after.transfers.contains(t)
        implies after.shards.contains_key(t.shard) && t.from != t.to by {
        assert(coll.transfers.contains(t));
        assert(coll.shards.contains_key(t.shard));
    }
    assert forall|j: SKey, sh: ShardId| #![trigger after.keys[j].contains(sh)]
        after.keys.contains_key(j) && after.keys[j].contains(sh) implies after.shards.contains_key(sh) by {
        if j == key {
            assert(shards.contains_key(sh));
            assert(ks.contains_key(sh));
        } else {
            assert(coll.keys.contains_key(j) && coll.keys[j].contains(sh));
            assert(coll.shards.contains_key(sh));
        }
    }
    assert forall|i: SKey, j: SKey, sh: ShardId| #![trigger after.keys[i].contains(sh), after.keys[j].contains(sh)]
        after.keys.contains_key(i) && after.keys.contains_key(j) && after.keys[i].contains(sh)
            && after.keys[j].contains(sh) implies i == j by {
        if i != key { assert(coll.keys.contains_key(i) && coll.keys[i].contains(sh)); assert(coll.shards.contains_key(sh)); }
        if j != key { assert(coll.keys.contains_key(j) && coll.keys[j].contains(sh)); assert(coll.shards.contains_key(sh)); }
        if i == key || j == key { assert(shards.contains_key(sh) ==> !coll.shards.contains_key(sh)); }
    }
    if after.resharding is Some {
        let k = after.resharding.unwrap().k;
        assert(coll.shards.contains_key(k.shard));
        assert(belongs(coll, k.shard, k.key));
        match k.key {
            Some(j) => { assert(j != key); assert(after.keys[j] == coll.keys[j]); },
            None => {
                assert forall|j: SKey| #![trigger after.keys[j]] after.keys.contains_key(j)
                    implies !after.keys[j].contains(k.shard) by {
                    if j == key {
                        if shards.contains_key(k.shard) { assert(!coll.shards.contains_key(k.shard)); }
                    } else {
                        assert(coll.keys.contains_key(j));
                        assert(!coll.keys[j].contains(k.shard));
                    }
                }
            },
        }
        assert(belongs(after, k.shard, k.key));
    }
    assert forall|mv: Move| #![trigger after.moves.contains(mv)] after.moves.contains(mv)
        implies after.shards.contains_key(mv.shard) && after.shards.contains_key(mv.to_shard) by {
        assert(coll.moves.contains(mv));
        assert(coll.shards.contains_key(mv.shard) && coll.shards.contains_key(mv.to_shard));
    }
}

/// [QD19] A key removed with its shards, none of them named by a transfer or a move, keeps P2. The resharding in
/// progress, if any, is on another key's ring.
pub proof fn lemma_remove_key(c1: Coll, key: SKey)
    requires
        coll_inv(c1), !c1.auto, key_unnamed(c1, key),
        c1.resharding is Some ==> c1.resharding.unwrap().k.key != Some(key),
    ensures coll_inv(remove_key(c1, key)),
{
    let after = remove_key(c1, key);
    if c1.keys.contains_key(key) {
        let gone = c1.keys[key];
        assert forall|sh: ShardId| #[trigger] after.shards.contains_key(sh)
            implies has_source(after.shards[sh]) || filling(after, sh) by {
            assert(c1.shards.contains_key(sh));
            assert(after.shards[sh] == c1.shards[sh]);
            assert(has_source(c1.shards[sh]) || filling(c1, sh));
        }
        assert forall|t: Transfer| #[trigger] after.transfers.contains(t)
            implies after.shards.contains_key(t.shard) && t.from != t.to by {
            assert(c1.transfers.contains(t));
            assert(c1.shards.contains_key(t.shard));
            if gone.contains(t.shard) {
                assert(c1.keys[key].contains(t.shard));
                assert(names_shard(c1, t.shard));
            }
        }
        assert forall|j: SKey, sh: ShardId| #![trigger after.keys[j].contains(sh)]
            after.keys.contains_key(j) && after.keys[j].contains(sh) implies after.shards.contains_key(sh) by {
            assert(c1.keys.contains_key(j) && c1.keys[j].contains(sh));
            assert(c1.shards.contains_key(sh));
            if gone.contains(sh) { assert(c1.keys[key].contains(sh)); assert(j == key); }
        }
        assert forall|i: SKey, j: SKey, sh: ShardId| #![trigger after.keys[i].contains(sh), after.keys[j].contains(sh)]
            after.keys.contains_key(i) && after.keys.contains_key(j) && after.keys[i].contains(sh)
                && after.keys[j].contains(sh) implies i == j by {
            assert(c1.keys.contains_key(i) && c1.keys[i].contains(sh));
            assert(c1.keys.contains_key(j) && c1.keys[j].contains(sh));
        }
        if after.resharding is Some {
            let k = after.resharding.unwrap().k;
            assert(c1.shards.contains_key(k.shard) && belongs(c1, k.shard, k.key));
            let j = k.key.unwrap();
            assert(c1.keys.contains_key(j) && c1.keys[j].contains(k.shard));
            if gone.contains(k.shard) { assert(c1.keys[key].contains(k.shard)); assert(j == key); }
            assert(after.keys.contains_key(j) && after.keys[j] == c1.keys[j]);
            assert(belongs(after, k.shard, k.key));
        }
        assert forall|mv: Move| #![trigger after.moves.contains(mv)] after.moves.contains(mv)
            implies after.shards.contains_key(mv.shard) && after.shards.contains_key(mv.to_shard) by {
            assert(c1.moves.contains(mv));
            assert(c1.shards.contains_key(mv.shard) && c1.shards.contains_key(mv.to_shard));
            if gone.contains(mv.shard) { assert(c1.keys[key].contains(mv.shard)); assert(names_shard(c1, mv.shard)); }
            if gone.contains(mv.to_shard) { assert(c1.keys[key].contains(mv.to_shard)); assert(names_shard(c1, mv.to_shard)); }
        }
    }
}

/// [QD19] Dropping a shard key keeps P2.
pub proof fn lemma_drop_key(s: CState, coll: Coll, c: CId, key: SKey)
    requires coll_inv(coll), coll_step(s, coll, Op::DropShardKey { c, key }) is Some,
    ensures coll_inv(coll_step(s, coll, Op::DropShardKey { c, key }).unwrap()),
{
    let c1 = key_aborted(coll, key).unwrap();
    if coll.resharding is Some && coll.resharding.unwrap().k.key == Some(key) {
        lemma_abort_forced(coll);
    }
    lemma_remove_key(c1, key);
}

/// [QD19] Fewer moves: those of one peer unregistered.
pub proof fn lemma_without_moves(coll: Coll, peer: PeerId)
    requires coll_inv(coll),
    ensures coll_inv(without_moves(coll, peer)),
{
    lemma_fewer_moves(coll, without_moves(coll, peer));
}

/// [QD19] The removal of a peer from one collection keeps the collection's P2: the aborts leave P2 and shards that
/// had a source of truth; what follows only changes replicas and removes transfers, and is guarded.
pub proof fn lemma_remove_peer(coll: Coll, peer: PeerId)
    requires coll_inv(coll), remove_peer_step(coll, peer) is Some,
    ensures coll_inv(remove_peer_step(coll, peer).unwrap()),
{
    let forced = coll.resharding is Some && coll.resharding.unwrap().k.peer == peer;
    let c1 = if forced { abort_resharding_forced(coll).unwrap() } else { coll };
    if forced { lemma_abort_forced(coll); }
    let c2 = if peer_moves(c1, peer) {
        if c1.resharding is Some {
            lemma_abort_resharding(c1, None);
            lemma_abort_sourced(c1, None);
            let x = abort_resharding(c1, None).unwrap();
            lemma_without_moves(x, peer);
            without_moves(x, peer)
        } else {
            lemma_without_moves(c1, peer);
            without_moves(c1, peer)
        }
    } else { c1 };
    let after = without_peer(c2, peer);
    assert(remove_peer_outcome(coll, peer) == Some(after));
    assert(coll_inv(c2));
    assert(after.shards.dom() =~= c2.shards.dom());
    assert(frame(c2, after));
    assert(after.transfers.subset_of(c2.transfers));
    assert forall|sh: ShardId| #[trigger] c2.shards.contains_key(sh) implies coll.shards.contains_key(sh)
        && (has_source(coll.shards[sh]) || c2.shards[sh] == coll.shards[sh]) by {
        if forced {
            assert(c1.shards.contains_key(sh));
        } else if c2 != coll {
            if c1.resharding is Some && peer_moves(c1, peer) {
                assert(abort_resharding(c1, None).unwrap().shards.contains_key(sh));
            }
        }
    }
    lemma_guard_through(coll, c2, after);
    lemma_guarded(c2, after);
}

/// Every operation on a collection keeps the collection's P2.
pub proof fn lemma_coll_step(s: CState, coll: Coll, op: Op)
    requires coll_inv(coll), coll_step(s, coll, op) is Some,
    ensures coll_inv(coll_step(s, coll, op).unwrap()),
{
    match op {
        Op::StartTransfer { c, t } => lemma_start(s, coll, c, t),
        Op::FinishTransfer { c, t } => lemma_finish(s, coll, c, t),
        Op::AbortTransfer { c: _, k } => {
            lemma_abort_frame(coll, k, None);
            lemma_guarded(coll, abort_after(coll, k));
        },
        Op::SetReplicaState { c: _, shard, peer, state, from: _ } => {
            // [QD12-4b] an abort of the resharding first, [QD12-5e] then of the move the replica takes part in: each
            // leaves a collection that satisfies P2, whose shards had a source before; the change itself is guarded
            let c1 = if deactivates_resharding(coll, shard, peer, state) {
                lemma_abort_resharding(coll, Some((shard, peer)));
                abort_resharding(coll, Some((shard, peer))).unwrap()
            } else { coll };
            let c2 = if state is Dead { lemma_abort_touching(c1, shard, peer); abort_touching(c1, shard, peer).unwrap() } else { c1 };
            if c2.shards.contains_key(shard) {
                let after = set_after(c2, shard, peer, state);
                let c3 = if state is Dead { abort_involving(c2, shard, peer, None) } else { c2 };
                if state is Dead { lemma_abort_involving_frame(c2, shard, peer, None); }
                lemma_set_replica_frame(c3, shard, peer, state);
                lemma_guard_through(coll, c2, after);
                lemma_guarded(c2, after);
            }
        },
        Op::RemoveReplica { c: _, shard, peer } => {
            lemma_abort_touching(coll, shard, peer);
            let c1 = abort_touching(coll, shard, peer).unwrap();
            if c1.shards.contains_key(shard) {
                let after = remove_after(c1, shard, peer);
                let c2 = abort_involving(c1, shard, peer, Some((shard, peer)));
                lemma_abort_involving_frame(c1, shard, peer, Some((shard, peer)));
                lemma_drop_replica_frame(c2, shard, peer);
                lemma_guard_through(coll, c1, after);
                lemma_guarded(c1, after);
            }
        },
        Op::StartResharding { .. } | Op::CommitRead { .. } | Op::CommitWrite { .. } | Op::FinishResharding { .. }
        | Op::AbortResharding { .. } => lemma_resharding_step(coll, op),
        Op::StartMove { .. } | Op::FinishMove { .. } | Op::AbortMove { .. } => lemma_move_step(coll, op),
        Op::CreateShardKey { c, key, shards, state } => lemma_create_key(s, coll, c, key, shards, state), // [QD19]
        Op::DropShardKey { c, key } => lemma_drop_key(s, coll, c, key), // [QD19]
        _ => {},
    }
}

/// A new collection keeps P2: every listed replica is a founding one, and every shard lists one.
pub proof fn lemma_new_coll(shards: Map<ShardId, Set<PeerId>>, auto: bool)
    requires forall|sh: ShardId| #[trigger] shards.contains_key(sh) ==> shards[sh] != Set::<PeerId>::empty(),
    ensures coll_inv(new_coll(shards, auto)),
{
    let coll = new_coll(shards, auto);
    assert forall|sh: ShardId| #[trigger] coll.shards.contains_key(sh) implies has_source(coll.shards[sh]) by {
        assert(shards[sh] != Set::<PeerId>::empty());
        let p = shards[sh].choose();
        if !shards[sh].contains(p) {
            assert(shards[sh] =~= Set::<PeerId>::empty());
        }
        assert(coll.shards[sh].contains_key(p) && coll.shards[sh][p].founding());
    }
}

/// P2 holds for every operation.
pub proof fn theorem_p2_step(s: CState, op: Op)
    requires inv(s),
    ensures inv(after(s, op)),
{
    lemma_inv_colls(s);
    match step(s, op) {
        None => {},
        Some(s2) => match op {
            Op::CreateCollection { c, shards, auto } => {
                lemma_new_coll(shards, auto);
                lemma_inv_on_coll(s, c, new_coll(shards, auto));
            },
            Op::DeleteCollection { c } => {
                lemma_inv_colls(s2);
            },
            // [QD19] the peers are no part of P2
            Op::AddPeer { peer } => {
                lemma_inv_colls(s2);
            },
            // [QD19] every collection keeps its own P2
            Op::RemovePeer { peer } => {
                assert forall|c: CId| #[trigger] s2.collections.contains_key(c) implies coll_inv(s2.collections[c]) by {
                    assert(s.collections.contains_key(c));
                    assert(remove_peer_step(s.collections[c], peer) is Some);
                    lemma_remove_peer(s.collections[c], peer);
                }
                lemma_inv_colls(s2);
            },
            _ => {
                let c = op_coll(op);
                assert(s.collections.contains_key(c));
                lemma_coll_step(s, s.collections[c], op);
                lemma_inv_on_coll(s, c, coll_step(s, s.collections[c], op).unwrap());
            },
        },
    }
}

/// P2 (`safety.rs`), proved.
pub proof fn theorem_p2()
    ensures p2(),
{
    assert forall|s: CState, op: Op| #![trigger after(s, op)] inv(s) implies inv(after(s, op)) by {
        theorem_p2_step(s, op);
    }
}

/// [QD12-5h] The abort of an ordinary transfer and the abort of a resharding commute: Qdrant aborts a replica's
/// transfers and moves in the order of their names, the model the moves first. (The abort of a scale-up drops a shard
/// no transfer names, so not the transfer's; an aborted scale-down gives back replicas in a resharding state, and
/// the transfer's destination ends `Dead` or gone either way.)
pub proof fn lemma_abort_commutes(coll: Coll, tk: TKey, skip: Option<(ShardId, PeerId)>)
    requires
        coll.resharding is Some,
        coll.transfers.contains(transfer_of(coll, tk)), transfer_of(coll, tk).key() == tk,
        abort_resharding(coll, None) is Some,
    ensures
        abort_resharding(abort(coll, tk, skip), None) == Some(abort(abort_resharding(coll, None).unwrap(), tk, skip)),
{
    let r = coll.resharding.unwrap();
    let t = transfer_of(coll, tk);
    let ca = abort(coll, tk, skip);
    let c1 = abort_resharding(coll, None).unwrap();
    assert(c1.transfers == coll.transfers);
    assert(transfer_of(c1, tk) == t);
    assert(unrelated(coll, r.k, None).transfers.contains(t));
    match r.k.dir {
        Dir::Up => {
            assert(t.shard != r.k.shard);
            assert(!names_shard(unrelated(ca, r.k, None), r.k.shard)) by {
                assert forall|x: Transfer| #[trigger] unrelated(ca, r.k, None).transfers.contains(x) implies x.shard != r.k.shard by {
                    assert(unrelated(coll, r.k, None).transfers.contains(x));
                }
                assert forall|mv: Move| #[trigger] unrelated(ca, r.k, None).moves.contains(mv) implies !(mv.shard == r.k.shard || mv.to_shard == r.k.shard) by {
                    assert(unrelated(coll, r.k, None).moves.contains(mv));
                }
            }
            let lhs = abort_resharding(ca, None).unwrap();
            let rhs = abort(c1, tk, skip);
            assert(lhs.shards =~= rhs.shards);
            assert(lhs.transfers =~= rhs.transfers);
            assert(lhs.moves =~= rhs.moves);
            assert(lhs.keys =~= rhs.keys);
        },
        Dir::Down => {
            let lhs = abort_resharding(ca, None).unwrap();
            let rhs = abort(c1, tk, skip);
            assert forall|sh: ShardId| lhs.shards.contains_key(sh) implies #[trigger] lhs.shards[sh] =~= rhs.shards[sh] by {}
            assert(lhs.shards =~= rhs.shards);
            assert(lhs.transfers =~= rhs.transfers);
            assert(lhs.moves =~= rhs.moves);
        },
    }
}

} // verus!
