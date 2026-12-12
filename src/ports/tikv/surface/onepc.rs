//! [1PC-3b] A one-phase write's history (roadmap §5, 1PC-3b). TiKV's one-phase prewrite keeps each key's lock pending
//! in memory with its computed minimum (`txn.locks_for_1pc`) and at the end writes every pending key's commit record at
//! the maximum of the minima (`handle_1pc_locks`): no lock ever reaches the store. The history certified here for such a
//! write is the spec's async commit with the store as the decider: a `PrewriteAsync{t, k, min}` per pending key, over a
//! *virtual* view holding the pending lock in async shape (`virt_lock`, its bytes `lock_enc`); `DecideAsync{t, c}` at
//! the store; a `ResolveCommit{t, k}` per pending key. Each virtual lock is put and then taken away again, so the view
//! at the end is the physical one: the commit records, and the long values as the prewrite wrote them.

use vstd::prelude::*;
use crate::protocol::TiKV::model::{Action, Read};
use crate::protocol::TiKV::ghost_log::{Proj, TCfg, TLabel, Entry, local_guard, local_apply, local_cert, replay, log_inv, fully_closed,
    action_seg, lemma_action_seg, is_env, primary_home};
use crate::protocol::TiKV::compose::tx_known;
use crate::ports::tikv::surface::codec::{kid, kof, is_encoded, lock_of, lock_enc, axiom_lock_enc, axiom_kid, axiom_with_ts, with_ts, enc_key,
    axiom_enc_dec};
use crate::ports::tikv::surface::views::{MvccView, lock_at, has_version, view_ok, write_matches, TTL_BOUND};
use crate::ports::tikv::surface::couple::{mine, lock_floor, is_data_lock, installs, rolls_back, couple, store_facts, lock_txn,
    lock_record_async_ok, prewrite_async_ev, prewrite_async_label, lemma_prewrite_async_cert, prewrite_view,
    commit_view, commit_ev, commit_action, commit_label, lemma_commit_cert, commit_record, decided_commit, fresh_installed, commit_marked};
use crate::ports::tikv::surface::segments::{lemma_prewrite_async_keeps_facts, lemma_commit_keeps_facts, lemma_kid_distinct};
use crate::ports::tikv::surface::compose_bridge::{decide_label, store_composed, begun, authorized, commit_evidence_at, run_wf, lemma_run_wf,
    lemma_ev_prewrite_async, lemma_store_segment, lemma_ev_commit, lemma_decide_composed};
use crate::ports::tikv::surface::store::store_inv;
use crate::ports::tikv::surface::couple::{view_after, apply_modify, has_min};
use crate::ports::tikv::surface::segments::{muts_hosted, floor_of, is_data_mutation, lemma_couple_lock_write, lemma_view_ok_lock_write};
use crate::ports::tikv::surface::abort::lemma_view_after_append;
use crate::ports::tikv::storage::txn::{prewrite_step_1pc, lock_shape_1pc, value_batch, pending_1pc, lock_type_of, long_value, too_large};
use crate::ports::tikv::storage::txn::commands::prewrite::{prewrite_chain_1pc, records_of_pending, fmax, permuted};
use crate::ports::tikv::surface::segments::{extends, lemma_extends_refl, lemma_extends_trans, lemma_action_seg_extends};
use crate::ports::tikv::storage::mvcc::Result as MvccResult;
use crate::ports::tikv::storage::kv::Modify;
use crate::ports::tikv::txn_types::{Mutation, OldValue};
use crate::ports::tikv::shims::engine_traits::{CF_WRITE, CF_DEFAULT};
use crate::ports::tikv::storage::txn::prewrite_facts;
use crate::ports::tikv::txn_types::{Key, Lock, TimeStamp};

verus! {

broadcast use {axiom_lock_enc, axiom_with_ts, crate::ports::tikv::surface::state_match::lemma_couple_format, crate::ports::hash_wf::group_tables_wf}; // group_tables_wf: [trusted, Verus 0.2026.12] see ports/hash_wf.rs

// ---------------------------------------------------------------------------------------------------------------
// the pending locks
// ---------------------------------------------------------------------------------------------------------------

/// The async-shaped stand-in of a pending one-phase lock: the same record but for the two flags.
pub open spec fn virt_lock(l: Lock) -> Lock { Lock { use_async_commit: true, use_one_pc: false, ..l } }

/// A pending lock's facts: what its prewrite step established at the snapshot `v` (the key unlocked, no version after
/// the start, no rollback of the transaction), the record's shape, and the client contracts the classic prewrite takes.
pub open spec fn pend_entry_ok(cfg: TCfg, i: int, v: MvccView, e: (Key, Lock, bool), start_ts: TimeStamp, primary: Seq<u8>) -> bool {
    let kb = e.0.0@;
    let t = start_ts.0 as int;
    &&& is_encoded(kb) && mine(cfg, i, kid(kb)) && cfg.c[t].keys.contains(kid(kb))
    &&& prewrite_facts(v, kb, start_ts)
    &&& e.1.ts == start_ts && e.1.primary@ == primary
    &&& lock_record_async_ok(virt_lock(e.1))
    &&& (is_data_lock(e.1) <==> cfg.c[t].data_keys.contains(kid(kb)))
    &&& lock_floor(e.1) >= cfg.c[t].initial_floor
    &&& !e.1.use_async_commit && e.1.secondaries@.len() == 0 // [1PC-3c] the record a fallback writes is classic
}

/// The pending locks: each with its facts, pairwise on distinct keys.
pub open spec fn pend_ok(cfg: TCfg, i: int, v: MvccView, pend: Seq<(Key, Lock, bool)>, start_ts: TimeStamp, primary: Seq<u8>) -> bool {
    &&& forall|j: int| 0 <= j < pend.len() ==> #[trigger] pend_entry_ok(cfg, i, v, pend[j], start_ts, primary)
    &&& distinct_keys(pend)
}

pub open spec fn distinct_keys(pend: Seq<(Key, Lock, bool)>) -> bool {
    forall|j1: int, j2: int| 0 <= j1 < pend.len() && 0 <= j2 < pend.len() && j1 != j2 ==> (#[trigger] pend[j1]).0.0@ != (#[trigger] pend[j2]).0.0@
}

/// `kb` is the key of one of the first `n` pending locks.
pub open spec fn key_among(pend: Seq<(Key, Lock, bool)>, n: int, kb: Seq<u8>) -> bool {
    exists|j: int| 0 <= j < n && (#[trigger] pend[j]).0.0@ == kb
}

/// The spec key `k` is the key of one of the first `n` pending locks.
pub open spec fn kid_among(pend: Seq<(Key, Lock, bool)>, n: int, k: int) -> bool {
    exists|j: int| 0 <= j < n && kid((#[trigger] pend[j]).0.0@) == k
}

// ---------------------------------------------------------------------------------------------------------------
// the virtual view and the prewrite segments
// ---------------------------------------------------------------------------------------------------------------

/// The view with the first `n` pending locks put, in async shape.
pub open spec fn virt_view(v: MvccView, pend: Seq<(Key, Lock, bool)>, n: int) -> MvccView
    decreases n,
{
    if n <= 0 { v } else { prewrite_view(virt_view(v, pend, n - 1), pend[n - 1].0.0@, lock_enc(virt_lock(pend[n - 1].1))) }
}

pub proof fn lemma_virt_view(v: MvccView, pend: Seq<(Key, Lock, bool)>, n: int)
    requires 0 <= n <= pend.len(), distinct_keys(pend),
    ensures
        virt_view(v, pend, n).write == v.write, virt_view(v, pend, n).default == v.default,
        forall|kb: Seq<u8>| !key_among(pend, n, kb) ==>
            (#[trigger] virt_view(v, pend, n).lock.dom().contains(kb) == v.lock.dom().contains(kb))
            && (v.lock.dom().contains(kb) ==> virt_view(v, pend, n).lock[kb] == v.lock[kb]),
        forall|j: int| 0 <= j < n ==> virt_view(v, pend, n).lock.dom().contains((#[trigger] pend[j]).0.0@)
            && virt_view(v, pend, n).lock[pend[j].0.0@] == lock_enc(virt_lock(pend[j].1)),
    decreases n,
{
    if n > 0 {
        lemma_virt_view(v, pend, n - 1);
        let w = virt_view(v, pend, n - 1);
        let kb0 = pend[n - 1].0.0@;
        assert forall|kb: Seq<u8>| !key_among(pend, n, kb) implies
            (#[trigger] virt_view(v, pend, n).lock.dom().contains(kb) == v.lock.dom().contains(kb))
            && (v.lock.dom().contains(kb) ==> virt_view(v, pend, n).lock[kb] == v.lock[kb]) by {
            assert(kb != kb0) by { if kb == kb0 { assert(key_among(pend, n, kb)); } }
            assert(!key_among(pend, n - 1, kb)) by {
                if key_among(pend, n - 1, kb) { let j = choose|j: int| 0 <= j < n - 1 && (#[trigger] pend[j]).0.0@ == kb; assert(key_among(pend, n, kb)); }
            }
        }
        assert forall|j: int| 0 <= j < n implies virt_view(v, pend, n).lock.dom().contains((#[trigger] pend[j]).0.0@)
            && virt_view(v, pend, n).lock[pend[j].0.0@] == lock_enc(virt_lock(pend[j].1)) by {
            if j < n - 1 { assert(pend[j].0.0@ != kb0); }
        }
    }
}

/// The label of a pending lock's prewrite: `PrewriteAsync` with the record's minimum, no fallback.
pub open spec fn virt_label(e: (Key, Lock, bool), t: int) -> TLabel { prewrite_async_label(kid(e.0.0@), t, lock_floor(e.1), false) }

/// The log after the first `n` pending locks' segments.
pub open spec fn onepc_plog(cfg: TCfg, log: Seq<Entry>, pend: Seq<(Key, Lock, bool)>, t: int, n: int) -> Seq<Entry>
    decreases n,
{
    if n <= 0 { log } else { action_seg(cfg, onepc_plog(cfg, log, pend, t, n - 1), virt_label(pend[n - 1], t)) }
}

/// What the prewrite segments keep: the store's facts, the Couple with the virtual view, the evidence fields as they
/// were, the pending keys locked by `t` with their minima, the other keys as they were.
pub open spec fn onepc_pinv(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, pend: Seq<(Key, Lock, bool)>, t: int, n: int) -> bool {
    let l2 = onepc_plog(cfg, log, pend, t, n);
    &&& log_inv(cfg, i, l2) && fully_closed(l2)
    &&& couple(cfg, i, virt_view(v, pend, n), replay(l2)) && view_ok(virt_view(v, pend, n)) && store_facts(cfg, i, replay(l2))
    &&& pinv_frame(replay(log), replay(l2))
    &&& pinv_pending(replay(l2), pend, t, n)
    &&& pinv_others(replay(log), replay(l2), pend, n)
    &&& pinv_pushed(replay(log), replay(l2), t)
}

/// The evidence fields as they were.
pub open spec fn pinv_frame(s0: Proj, s: Proj) -> bool {
    &&& s.installed == s0.installed && s.rollback == s0.rollback && s.fence == s0.fence
    &&& s.commits == s0.commits && s.aborted == s0.aborted && s.decided == s0.decided
    &&& s.commit_auth == s0.commit_auth && s.abort_auth == s0.abort_auth && s.reads == s0.reads
}

/// The first `n` pending keys locked by `t` with their minima.
pub open spec fn pinv_pending(s: Proj, pend: Seq<(Key, Lock, bool)>, t: int, n: int) -> bool {
    forall|j: int| 0 <= j < n ==> s.locks.dom().contains(kid((#[trigger] pend[j]).0.0@)) && s.locks[kid(pend[j].0.0@)] == t
        && s.mins.dom().contains(kid(pend[j].0.0@)) && s.mins[kid(pend[j].0.0@)] == lock_floor(pend[j].1)
}

/// The other keys' locks and minima as they were.
pub open spec fn pinv_others(s0: Proj, s: Proj, pend: Seq<(Key, Lock, bool)>, n: int) -> bool {
    forall|k: int| !kid_among(pend, n, k) ==> (#[trigger] s.locks.dom().contains(k) == s0.locks.dom().contains(k))
        && (s0.locks.dom().contains(k) ==> s.locks[k] == s0.locks[k])
        && (s.mins.dom().contains(k) == s0.mins.dom().contains(k)) && (s0.mins.dom().contains(k) ==> s.mins[k] == s0.mins[k])
}

/// The other transactions' pushed floors as they were.
pub open spec fn pinv_pushed(s0: Proj, s: Proj, t: int) -> bool {
    forall|t2: int| t2 != t ==> (#[trigger] s.pushed.dom().contains(t2) == s0.pushed.dom().contains(t2))
        && (s0.pushed.dom().contains(t2) ==> s.pushed[t2] == s0.pushed[t2])
}

/// The premises of the prewrite segments: the log certified with its view, the pending locks' facts, the transaction's
/// primary named by the request (the client contract), and the fence — every read the store recorded at a pending data
/// key is below that key's minimum (the concurrency manager's; the host's premise, as for the async prewrite).
pub open spec fn onepc_pre(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, pend: Seq<(Key, Lock, bool)>, start_ts: TimeStamp,
    primary: Seq<u8>) -> bool
{
    let t = start_ts.0 as int;
    &&& log_inv(cfg, i, log) && fully_closed(log)
    &&& view_ok(v) && couple(cfg, i, v, replay(log)) && store_facts(cfg, i, replay(log))
    &&& pend_ok(cfg, i, v, pend, start_ts, primary)
    &&& tx_known(cfg, t) && start_ts.0 > 0
    &&& kid(enc_key(primary)) == cfg.c[t].primary
    &&& forall|j: int, r: Read| 0 <= j < pend.len() && cfg.c[t].data_keys.contains(kid(pend[j].0.0@))
        && #[trigger] replay(log).reads.contains(r) && r.key == kid((#[trigger] pend[j]).0.0@) ==> lock_floor(pend[j].1) > r.ts
}

/// One pending lock's segment: `lemma_prewrite_async_cert` at the virtual view.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_onepc_pstep(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, pend: Seq<(Key, Lock, bool)>, start_ts: TimeStamp,
    primary: Seq<u8>, n: int)
    requires
        onepc_pre(cfg, i, log, v, pend, start_ts, primary),
        0 <= n < pend.len(),
        onepc_pinv(cfg, i, log, v, pend, start_ts.0 as int, n),
    ensures onepc_pinv(cfg, i, log, v, pend, start_ts.0 as int, n + 1),
{
    let t = start_ts.0 as int;
    let l = onepc_plog(cfg, log, pend, t, n);
    let s0 = replay(log);
    let s = replay(l);
    let w = virt_view(v, pend, n);
    let e = pend[n];
    let kb = e.0.0@;
    let k = kid(kb);
    let lk = virt_lock(e.1);
    let b = lock_enc(lk);
    assert(pend_entry_ok(cfg, i, v, e, start_ts, primary));
    lemma_virt_view(v, pend, n);
    lemma_virt_view(v, pend, n + 1);
    // the facts at the virtual view: the key unlocked (not one of the earlier pending keys), the versions the snapshot's
    assert(!key_among(pend, n, kb)) by {
        if key_among(pend, n, kb) { let j = choose|j: int| 0 <= j < n && (#[trigger] pend[j]).0.0@ == kb; assert(pend[j].0.0@ != pend[n].0.0@); }
    }
    assert(!w.lock.dom().contains(kb)) by { assert(lock_at(v, kb) is None); assert(view_ok(v)); if v.lock.dom().contains(kb) { assert(lock_of(v.lock[kb]) is Some); } }
    assert(lock_at(w, kb) is None);
    assert forall|c: int| #[trigger] has_version(w, kb, c) implies c <= start_ts.0 by { assert(has_version(v, kb, c)); }
    assert(rolls_back(w, kb, t) == rolls_back(v, kb, t));
    assert(lock_of(b) == Some(lk));
    assert(lock_floor(lk) == lock_floor(e.1));
    assert(is_data_lock(lk) == is_data_lock(e.1));
    // the lock on the primary names it (the client contract)
    axiom_enc_dec(primary);
    if k == cfg.c[t].primary {
        axiom_kid(kb);
        axiom_kid(enc_key(primary));
        assert(kb == enc_key(primary));
    }
    // the fence, at the segment's projection (the reads as they were)
    assert forall|r: Read| cfg.c[t].data_keys.contains(k) && #[trigger] s.reads.contains(r) && r.key == k implies lock_floor(lk) > r.ts by {
        assert(s0.reads.contains(r));
    }
    lemma_prewrite_async_cert(cfg, i, w, s, kb, lk, start_ts, b, false);
    let label = virt_label(e, t);
    let a = Action::PrewriteAsync { txn: t, key: k, min: lock_floor(lk) };
    let s_ = local_apply(cfg, s, prewrite_async_ev(false), a);
    assert(label == prewrite_async_label(k, t, lock_floor(lk), false));
    assert(local_cert(cfg, i, s, s_, label));
    lemma_prewrite_async_keeps_facts(cfg, i, s, k, t, lock_floor(lk), false);
    lemma_action_seg(cfg, i, l, label);
    let l2 = action_seg(cfg, l, label);
    assert(onepc_plog(cfg, log, pend, t, n + 1) == l2);
    assert(replay(l2) == s_);
    assert(virt_view(v, pend, n + 1) == prewrite_view(w, kb, b));
    assert(s_.decided == s.decided && s_.fence == s.fence);
    // the pending keys so far, and the other keys
    assert forall|j: int| 0 <= j < n + 1 implies s_.locks.dom().contains(kid((#[trigger] pend[j]).0.0@)) && s_.locks[kid(pend[j].0.0@)] == t
        && s_.mins.dom().contains(kid(pend[j].0.0@)) && s_.mins[kid(pend[j].0.0@)] == lock_floor(pend[j].1) by {
        if j < n {
            assert(pend[j].0.0@ != kb);
            assert(pend_entry_ok(cfg, i, v, pend[j], start_ts, primary));
            lemma_kid_distinct(pend[j].0.0@, kb);
        }
    }
    assert(pinv_others(s0, s_, pend, n + 1)) by { // [T4b] proved in place (the Couple's clauses in context hid the forall)
        assert forall|k2: int| !kid_among(pend, n + 1, k2) implies (#[trigger] s_.locks.dom().contains(k2) == s0.locks.dom().contains(k2))
            && (s0.locks.dom().contains(k2) ==> s_.locks[k2] == s0.locks[k2])
            && (s_.mins.dom().contains(k2) == s0.mins.dom().contains(k2)) && (s0.mins.dom().contains(k2) ==> s_.mins[k2] == s0.mins[k2]) by {
            assert(k2 != k) by { if k2 == k { assert(kid_among(pend, n + 1, k2)); } }
            assert(!kid_among(pend, n, k2)) by {
                if kid_among(pend, n, k2) { let j = choose|j: int| 0 <= j < n && kid((#[trigger] pend[j]).0.0@) == k2; assert(kid_among(pend, n + 1, k2)); }
            }
            assert(s.locks.dom().contains(k2) == s0.locks.dom().contains(k2));
        }
    }
    assert forall|t2: int| t2 != t implies (#[trigger] s_.pushed.dom().contains(t2) == s0.pushed.dom().contains(t2))
        && (s0.pushed.dom().contains(t2) ==> s_.pushed[t2] == s0.pushed[t2]) by {
        assert(s_.pushed.dom().contains(t2) == s.pushed.dom().contains(t2));
        assert(s.pushed.dom().contains(t2) == s0.pushed.dom().contains(t2));
    }
    // the invariant's conjuncts, one by one
    let s2 = replay(l2);
    let w2 = virt_view(v, pend, n + 1);
    assert(log_inv(cfg, i, l2) && fully_closed(l2));
    assert(couple(cfg, i, w2, s2) && view_ok(w2) && store_facts(cfg, i, s2));
    assert(s2.installed == s0.installed && s2.rollback == s0.rollback && s2.fence == s0.fence);
    assert(s2.commits == s0.commits && s2.aborted == s0.aborted && s2.decided == s0.decided);
    assert(s2.commit_auth == s0.commit_auth && s2.abort_auth == s0.abort_auth && s2.reads == s0.reads);
    assert(pinv_frame(s0, s2));
    assert(s2 == s_);
    assert forall|j: int| 0 <= j < n + 1 implies s2.locks.dom().contains(kid((#[trigger] pend[j]).0.0@)) && s2.locks[kid(pend[j].0.0@)] == t
        && s2.mins.dom().contains(kid(pend[j].0.0@)) && s2.mins[kid(pend[j].0.0@)] == lock_floor(pend[j].1) by {}
    assert forall|k2: int| !kid_among(pend, n + 1, k2) implies (#[trigger] s2.locks.dom().contains(k2) == s0.locks.dom().contains(k2))
        && (s0.locks.dom().contains(k2) ==> s2.locks[k2] == s0.locks[k2])
        && (s2.mins.dom().contains(k2) == s0.mins.dom().contains(k2)) && (s0.mins.dom().contains(k2) ==> s2.mins[k2] == s0.mins[k2]) by {
        assert(s_.locks.dom().contains(k2) == s0.locks.dom().contains(k2));
    }
    assert forall|t2: int| t2 != t implies (#[trigger] s2.pushed.dom().contains(t2) == s0.pushed.dom().contains(t2))
        && (s0.pushed.dom().contains(t2) ==> s2.pushed[t2] == s0.pushed[t2]) by {
        assert(s_.pushed.dom().contains(t2) == s0.pushed.dom().contains(t2));
    }
    assert(pinv_pending(s2, pend, t, n + 1));
    assert(pinv_others(s0, s2, pend, n + 1));
    assert(pinv_pushed(s0, s2, t)) by {
        assert forall|t2: int| t2 != t implies (#[trigger] s2.pushed.dom().contains(t2) == s0.pushed.dom().contains(t2))
            && (s0.pushed.dom().contains(t2) ==> s2.pushed[t2] == s0.pushed[t2]) by {
            assert(s_.pushed.dom().contains(t2) == s0.pushed.dom().contains(t2));
        }
    }
    assert(onepc_pinv(cfg, i, log, v, pend, t, n + 1));
}

/// The prewrite segments, folded.
pub proof fn lemma_onepc_prewrites(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, pend: Seq<(Key, Lock, bool)>, start_ts: TimeStamp,
    primary: Seq<u8>, n: int)
    requires onepc_pre(cfg, i, log, v, pend, start_ts, primary), 0 <= n <= pend.len(),
    ensures onepc_pinv(cfg, i, log, v, pend, start_ts.0 as int, n),
    decreases n,
{
    let t = start_ts.0 as int;
    if n == 0 {
        assert(onepc_plog(cfg, log, pend, t, 0) == log);
        assert(virt_view(v, pend, 0) == v);
    } else {
        lemma_onepc_prewrites(cfg, i, log, v, pend, start_ts, primary, n - 1);
        lemma_onepc_pstep(cfg, i, log, v, pend, start_ts, primary, n - 1);
    }
}

// ---------------------------------------------------------------------------------------------------------------
// the decision
// ---------------------------------------------------------------------------------------------------------------

/// The store decides `t` at `ts` (`DecideAsync`, the one-phase write's): `t` neither committed nor aborted, its primary
/// locked by it with a minimum; the view unchanged.
pub proof fn lemma_onepc_decide(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, t: int, ts: int)
    requires
        log_inv(cfg, i, log), fully_closed(log),
        view_ok(v), couple(cfg, i, v, replay(log)), store_facts(cfg, i, replay(log)),
        tx_known(cfg, t), 0 <= i < cfg.n, primary_home(cfg, t) == i,
        !replay(log).commits.dom().contains(t), !replay(log).aborted.contains(t),
        replay(log).locks.dom().contains(cfg.c[t].primary) && replay(log).locks[cfg.c[t].primary] == t
            && replay(log).mins.dom().contains(cfg.c[t].primary),
        // [DS-W4] the store's own check: the decision at or above its primary lock's minimum
        replay(log).lock_min.dom().contains(cfg.c[t].primary) && replay(log).lock_min[cfg.c[t].primary] <= ts,
    ensures
        log_inv(cfg, i, action_seg(cfg, log, decide_label(t, ts))), fully_closed(action_seg(cfg, log, decide_label(t, ts))),
        couple(cfg, i, v, replay(action_seg(cfg, log, decide_label(t, ts)))),
        store_facts(cfg, i, replay(action_seg(cfg, log, decide_label(t, ts)))),
        replay(action_seg(cfg, log, decide_label(t, ts))) == (Proj { commits: replay(log).commits.insert(t, ts),
            decided: replay(log).decided.insert(t, ts), commit_auth: replay(log).commit_auth.insert(t, ts), ..replay(log) }),
{
    let s = replay(log);
    let label = decide_label(t, ts);
    let a = Action::DecideAsync { txn: t, ts };
    assert(!is_env(cfg, i));
    assert(local_guard(cfg, i, s, label.ev, a));
    lemma_action_seg(cfg, i, log, label);
    let s_ = local_apply(cfg, s, label.ev, a);
    assert(s_ == (Proj { commits: s.commits.insert(t, ts), decided: s.decided.insert(t, ts), commit_auth: s.commit_auth.insert(t, ts), ..s }));
    assert(!s.commit_auth.dom().contains(t));
    assert(!s.installed.dom().contains((t, cfg.c[t].primary))); // a locked key is not installed for its locker (`store_facts`)
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i implies
        (#[trigger] s_.commits.dom().contains(t2) <==> s_.installed.dom().contains((t2, cfg.c[t2].primary)) || s_.decided.dom().contains(t2)) by {}
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && #[trigger] s_.commits.dom().contains(t2) && s_.installed.dom().contains((t2, cfg.c[t2].primary)) implies
        s_.commits[t2] == s_.installed[(t2, cfg.c[t2].primary)] by {
        if t2 == t { assert(!s.installed.dom().contains((t, cfg.c[t].primary))); }
    }
    assert forall|t2: int| #[trigger] s_.decided.dom().contains(t2) implies tx_known(cfg, t2) && (s_.installed.dom().contains((t2, cfg.c[t2].primary))
        || (s_.locks.dom().contains(cfg.c[t2].primary) && s_.locks[cfg.c[t2].primary] == t2 && s_.mins.dom().contains(cfg.c[t2].primary))) by {}
    assert(couple(cfg, i, v, s_));
    assert(store_facts(cfg, i, s_));
}

// ---------------------------------------------------------------------------------------------------------------
// the commits
// ---------------------------------------------------------------------------------------------------------------

/// The view after the first `n` pending keys' commits: the virtual lock gone, the record at `(kb, c)`.
pub open spec fn commit_virt_view(x: MvccView, pend: Seq<(Key, Lock, bool)>, recs: Seq<Seq<u8>>, c: int, n: int) -> MvccView
    decreases n,
{
    if n <= 0 { x } else { commit_view(commit_virt_view(x, pend, recs, c, n - 1), pend[n - 1].0.0@, c, recs[n - 1]) }
}

/// The log after the first `n` pending keys' commits.
pub open spec fn onepc_clog(cfg: TCfg, log: Seq<Entry>, pend: Seq<(Key, Lock, bool)>, t: int, c: int, n: int) -> Seq<Entry>
    decreases n,
{
    if n <= 0 { log } else {
        let l = onepc_clog(cfg, log, pend, t, c, n - 1);
        action_seg(cfg, l, commit_label(cfg, replay(l), kid(pend[n - 1].0.0@), t, c))
    }
}

/// The commit records written: each pending lock's `commit_record` at `c`.
pub open spec fn recs_ok(pend: Seq<(Key, Lock, bool)>, recs: Seq<Seq<u8>>, start_ts: TimeStamp, c: int) -> bool {
    &&& recs.len() == pend.len()
    &&& forall|j: int| 0 <= j < pend.len() ==> write_of_ok(#[trigger] recs[j], pend[j].1, start_ts, c)
}
pub open spec fn write_of_ok(b: Seq<u8>, l: Lock, start_ts: TimeStamp, c: int) -> bool {
    crate::ports::tikv::surface::codec::write_of(b) is Some
        && write_matches(crate::ports::tikv::surface::codec::write_of(b).unwrap(), commit_record(l, start_ts, c))
}

/// What the commits keep (`x` the view after the prewrites, `sd` the projection after the decision).
pub open spec fn onepc_cinv(cfg: TCfg, i: int, log: Seq<Entry>, x: MvccView, pend: Seq<(Key, Lock, bool)>, recs: Seq<Seq<u8>>,
    t: int, c: int, n: int) -> bool
{
    let l2 = onepc_clog(cfg, log, pend, t, c, n);
    let xn = commit_virt_view(x, pend, recs, c, n);
    &&& log_inv(cfg, i, l2) && fully_closed(l2)
    &&& couple(cfg, i, xn, replay(l2)) && view_ok(xn) && store_facts(cfg, i, replay(l2))
    &&& cinv_frame(replay(log), replay(l2), t, c)
    &&& cinv_locked(replay(l2), pend, t, n)
    &&& cinv_lock_view(x, xn, pend, n)
    &&& cinv_write_view(x, xn, pend, recs, c, n)
    &&& xn.default == x.default
    &&& cinv_others(replay(log), replay(l2), pend, n) // [1PC-4c]
}

/// [1PC-4c] The keys not yet committed keep their locks and minima.
pub open spec fn cinv_others(sd: Proj, s: Proj, pend: Seq<(Key, Lock, bool)>, n: int) -> bool {
    // (the trigger at the quantifier: inside the boolean `==` it is brittle, verus-gotchas)
    forall|k: int| #![trigger s.locks.dom().contains(k)] !kid_among(pend, n, k) ==> (s.locks.dom().contains(k) == sd.locks.dom().contains(k))
        && (sd.locks.dom().contains(k) ==> s.locks[k] == sd.locks[k])
        && (s.mins.dom().contains(k) == sd.mins.dom().contains(k)) && (sd.mins.dom().contains(k) ==> s.mins[k] == sd.mins[k])
}

/// [T4b] `cinv_others` across one pending key's commit (its lock and minimum gone), in a small context: the commit step's
/// context grew with the Couple's pessimistic clauses, and the solver stopped carrying the frame there. [MS-2] Its own
/// solver instance: the module's context made the final match flaky (every sub-assertion proved, the whole not).
#[verifier::spinoff_prover]
pub proof fn lemma_cinv_others_step(sd: Proj, s: Proj, s2: Proj, pend: Seq<(Key, Lock, bool)>, n: int, kp: int)
    requires cinv_others(sd, s, pend, n), 0 <= n < pend.len(), kp == kid(pend[n].0.0@),
        s2.locks == s.locks.remove(kp), s2.mins == s.mins.remove(kp),
    ensures cinv_others(sd, s2, pend, n + 1),
{
    assert forall|k2: int| #![trigger s2.locks.dom().contains(k2)] !kid_among(pend, n + 1, k2) implies (s2.locks.dom().contains(k2) == sd.locks.dom().contains(k2))
        && (sd.locks.dom().contains(k2) ==> s2.locks[k2] == sd.locks[k2])
        && (s2.mins.dom().contains(k2) == sd.mins.dom().contains(k2)) && (sd.mins.dom().contains(k2) ==> s2.mins[k2] == sd.mins[k2]) by {
        assert(k2 != kp) by { if k2 == kp { assert(kid_among(pend, n + 1, k2)); } }
        assert(!kid_among(pend, n, k2)) by {
            if kid_among(pend, n, k2) { let j = choose|j: int| 0 <= j < n && kid((#[trigger] pend[j]).0.0@) == k2; assert(kid_among(pend, n + 1, k2)); }
        }
        assert(s.locks.dom().contains(k2) == sd.locks.dom().contains(k2));
        assert(sd.locks.dom().contains(k2) ==> s.locks[k2] == sd.locks[k2]);
        assert(s.mins.dom().contains(k2) == sd.mins.dom().contains(k2));
        assert(sd.mins.dom().contains(k2) ==> s.mins[k2] == sd.mins[k2]);
        assert(s2.locks.dom().contains(k2) == s.locks.dom().contains(k2));
        assert(s2.mins.dom().contains(k2) == s.mins.dom().contains(k2));
        assert(s.locks.dom().contains(k2) ==> s2.locks[k2] == s.locks[k2]);
        assert(s.mins.dom().contains(k2) ==> s2.mins[k2] == s.mins[k2]);
    }
}

/// The decision stands; the abort side and the evidence fields as they were.
pub open spec fn cinv_frame(sd: Proj, s: Proj, t: int, c: int) -> bool {
    &&& s.decided == sd.decided && s.commits == sd.commits && s.commit_auth == sd.commit_auth
    &&& s.aborted == sd.aborted && s.abort_auth == sd.abort_auth && s.rollback == sd.rollback && s.fence == sd.fence
    &&& s.reads == sd.reads
    &&& s.decided.dom().contains(t) && s.decided[t] == c && s.commits.dom().contains(t) && s.commits[t] == c
    // [T4c-H3i] the commits install `t`'s records alone
    &&& forall|p: (int, int)| #[trigger] s.installed.dom().contains(p) && p.0 != t ==> sd.installed.dom().contains(p)
}

/// The pending keys not yet committed are still locked by `t`.
pub open spec fn cinv_locked(s: Proj, pend: Seq<(Key, Lock, bool)>, t: int, n: int) -> bool {
    forall|j: int| n <= j < pend.len() ==> s.locks.dom().contains(kid((#[trigger] pend[j]).0.0@)) && s.locks[kid(pend[j].0.0@)] == t
}

/// The lock map: the committed pending keys' virtual locks gone, the rest as after the prewrites.
pub open spec fn cinv_lock_view(x: MvccView, xn: MvccView, pend: Seq<(Key, Lock, bool)>, n: int) -> bool {
    &&& forall|kb: Seq<u8>| !key_among(pend, n, kb) ==> (#[trigger] xn.lock.dom().contains(kb) == x.lock.dom().contains(kb))
        && (x.lock.dom().contains(kb) ==> xn.lock[kb] == x.lock[kb])
    &&& forall|j: int| 0 <= j < n ==> !xn.lock.dom().contains((#[trigger] pend[j]).0.0@)
}

/// The write map: the committed pending keys' records at `c`, the rest as after the prewrites.
pub open spec fn cinv_write_view(x: MvccView, xn: MvccView, pend: Seq<(Key, Lock, bool)>, recs: Seq<Seq<u8>>, c: int, n: int) -> bool {
    &&& forall|p: Seq<u8>| !rec_among(pend, n, c, p) ==> (#[trigger] xn.write.dom().contains(p) == x.write.dom().contains(p))
        && (x.write.dom().contains(p) ==> xn.write[p] == x.write[p])
    &&& forall|j: int| 0 <= j < n ==> xn.write.dom().contains(with_ts((#[trigger] pend[j]).0.0@, c)) && xn.write[with_ts(pend[j].0.0@, c)] == recs[j]
}

/// `p` is the record position of one of the first `n` pending keys at `c`.
pub open spec fn rec_among(pend: Seq<(Key, Lock, bool)>, n: int, c: int, p: Seq<u8>) -> bool {
    exists|j: int| 0 <= j < n && with_ts((#[trigger] pend[j]).0.0@, c) == p
}

/// The premises of the commits: the pending locks at the view after the prewrites, the records, the decision's
/// timestamp above the start and every minimum.
pub open spec fn onepc_cpre(cfg: TCfg, i: int, v: MvccView, x: MvccView, pend: Seq<(Key, Lock, bool)>, recs: Seq<Seq<u8>>,
    start_ts: TimeStamp, primary: Seq<u8>, c: int) -> bool
{
    &&& pend_ok(cfg, i, v, pend, start_ts, primary)
    &&& x == virt_view(v, pend, pend.len() as int)
    &&& recs_ok(pend, recs, start_ts, c)
    &&& start_ts.0 < c <= u64::MAX
    &&& forall|j: int| 0 <= j < pend.len() ==> (#[trigger] pend[j]).1.min_commit_ts.0 <= c
}

/// One pending key's commit: `lemma_commit_cert` at the running view.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_onepc_cstep(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, x: MvccView, pend: Seq<(Key, Lock, bool)>,
    recs: Seq<Seq<u8>>, start_ts: TimeStamp, primary: Seq<u8>, c: int, n: int)
    requires
        onepc_cpre(cfg, i, v, x, pend, recs, start_ts, primary, c), tx_known(cfg, start_ts.0 as int),
        0 <= n < pend.len(),
        onepc_cinv(cfg, i, log, x, pend, recs, start_ts.0 as int, c, n),
    ensures onepc_cinv(cfg, i, log, x, pend, recs, start_ts.0 as int, c, n + 1),
{
    let t = start_ts.0 as int;
    let l = onepc_clog(cfg, log, pend, t, c, n);
    let sd = replay(log);
    let s = replay(l);
    let xn = commit_virt_view(x, pend, recs, c, n);
    let e = pend[n];
    let kb = e.0.0@;
    let k = kid(kb);
    let lk = virt_lock(e.1);
    let rec = recs[n];
    assert(pend_entry_ok(cfg, i, v, e, start_ts, primary));
    assert(write_of_ok(rec, e.1, start_ts, c));
    lemma_virt_view(v, pend, pend.len() as int);
    axiom_kid(kb);
    // the virtual lock still stands at the key (not one of the committed ones)
    assert(!key_among(pend, n, kb)) by {
        if key_among(pend, n, kb) { let j = choose|j: int| 0 <= j < n && (#[trigger] pend[j]).0.0@ == kb; assert(pend[j].0.0@ != pend[n].0.0@); }
    }
    assert(x.lock.dom().contains(kb) && x.lock[kb] == lock_enc(lk));
    assert(lock_at(xn, kb) == Some(lk));
    // no version at `c` on the key: the snapshot's are at or below the start, the records written so far are other keys'
    axiom_with_ts(kb, c);
    assert(!rec_among(pend, n, c, with_ts(kb, c))) by {
        if rec_among(pend, n, c, with_ts(kb, c)) {
            let j = choose|j: int| 0 <= j < n && with_ts((#[trigger] pend[j]).0.0@, c) == with_ts(kb, c);
            axiom_with_ts(pend[j].0.0@, c);
            assert(pend[j].0.0@ != pend[n].0.0@);
        }
    }
    assert(!has_version(xn, kb, c)) by {
        assert(xn.write.dom().contains(with_ts(kb, c)) == x.write.dom().contains(with_ts(kb, c)));
        assert(x.write == v.write);
        if has_version(v, kb, c) { assert(c <= start_ts.0); }
    }
    assert(fresh_installed(s, k, c)) by {
        assert forall|u: int| #[trigger] s.installed.dom().contains((u, k)) implies s.installed[(u, k)] != c by {
            if s.installed[(u, k)] == c {
                let c2 = choose|c2: int| #[trigger] installs(xn, kof(k), u, c2);
                assert(s.installed[(u, k)] == c2);
                assert(has_version(xn, kb, c));
            }
        }
    }
    assert(commit_marked(xn, kb, c));
    assert(decided_commit(s, t, c));
    assert(commit_record(lk, start_ts, c) == commit_record(e.1, start_ts, c));
    lemma_commit_cert(cfg, i, xn, s, kb, lk, start_ts, c, rec);
    let label = commit_label(cfg, s, k, t, c);
    let a = commit_action(cfg, s, k, t);
    assert(a == Action::ResolveCommit { txn: t, key: k });
    let s_ = local_apply(cfg, s, commit_ev(c), a);
    assert(cinv_locked(s, pend, t, n));
    assert(s.locks.dom().contains(k) && s.locks[k] == t);
    lemma_commit_keeps_facts(cfg, i, s, k, t, c);
    lemma_action_seg(cfg, i, l, label);
    let l2 = action_seg(cfg, l, label);
    assert(onepc_clog(cfg, log, pend, t, c, n + 1) == l2);
    let s2 = replay(l2);
    assert(s2 == s_);
    let x2 = commit_virt_view(x, pend, recs, c, n + 1);
    assert(x2 == commit_view(xn, kb, c, rec));
    // the invariant's pieces
    assert(cinv_frame(sd, s2, t, c));
    assert forall|j: int| n + 1 <= j < pend.len() implies s2.locks.dom().contains(kid((#[trigger] pend[j]).0.0@)) && s2.locks[kid(pend[j].0.0@)] == t by {
        assert(pend[j].0.0@ != kb);
        assert(pend_entry_ok(cfg, i, v, pend[j], start_ts, primary));
        lemma_kid_distinct(pend[j].0.0@, kb);
    }
    assert(cinv_locked(s2, pend, t, n + 1));
    assert forall|kb2: Seq<u8>| !key_among(pend, n + 1, kb2) implies (#[trigger] x2.lock.dom().contains(kb2) == x.lock.dom().contains(kb2))
        && (x.lock.dom().contains(kb2) ==> x2.lock[kb2] == x.lock[kb2]) by {
        assert(kb2 != kb) by { if kb2 == kb { assert(key_among(pend, n + 1, kb2)); } }
        assert(!key_among(pend, n, kb2)) by {
            if key_among(pend, n, kb2) { let j = choose|j: int| 0 <= j < n && (#[trigger] pend[j]).0.0@ == kb2; assert(key_among(pend, n + 1, kb2)); }
        }
    }
    assert forall|j: int| 0 <= j < n + 1 implies !x2.lock.dom().contains((#[trigger] pend[j]).0.0@) by {}
    assert(cinv_lock_view(x, x2, pend, n + 1));
    assert forall|p: Seq<u8>| !rec_among(pend, n + 1, c, p) implies (#[trigger] x2.write.dom().contains(p) == x.write.dom().contains(p))
        && (x.write.dom().contains(p) ==> x2.write[p] == x.write[p]) by {
        assert(p != with_ts(kb, c)) by { if p == with_ts(kb, c) { assert(rec_among(pend, n + 1, c, p)); } }
        assert(!rec_among(pend, n, c, p)) by {
            if rec_among(pend, n, c, p) { let j = choose|j: int| 0 <= j < n && with_ts((#[trigger] pend[j]).0.0@, c) == p; assert(rec_among(pend, n + 1, c, p)); }
        }
    }
    assert forall|j: int| 0 <= j < n + 1 implies x2.write.dom().contains(with_ts((#[trigger] pend[j]).0.0@, c)) && x2.write[with_ts(pend[j].0.0@, c)] == recs[j] by {
        if j < n {
            axiom_with_ts(pend[j].0.0@, c);
            assert(pend[j].0.0@ != kb);
            assert(with_ts(pend[j].0.0@, c) != with_ts(kb, c));
        }
    }
    assert(cinv_write_view(x, x2, pend, recs, c, n + 1));
    assert(cinv_others(replay(log), s, pend, n));
    assert(s2.locks == s.locks.remove(k) && s2.mins == s.mins.remove(k));
    lemma_cinv_others_step(replay(log), s, s2, pend, n, k); // [T4b] in a small context (the Couple's clauses hid the frame)
    assert(onepc_cinv(cfg, i, log, x, pend, recs, t, c, n + 1));
}

/// The commits, folded.
pub proof fn lemma_onepc_commits(cfg: TCfg, i: int, log: Seq<Entry>, v: MvccView, x: MvccView, pend: Seq<(Key, Lock, bool)>,
    recs: Seq<Seq<u8>>, start_ts: TimeStamp, primary: Seq<u8>, c: int, n: int)
    requires
        onepc_cpre(cfg, i, v, x, pend, recs, start_ts, primary, c), tx_known(cfg, start_ts.0 as int),
        0 <= n <= pend.len(),
        onepc_cinv(cfg, i, log, x, pend, recs, start_ts.0 as int, c, 0),
    ensures onepc_cinv(cfg, i, log, x, pend, recs, start_ts.0 as int, c, n),
    decreases n,
{
    if n > 0 {
        lemma_onepc_commits(cfg, i, log, v, x, pend, recs, start_ts, primary, c, n - 1);
        lemma_onepc_cstep(cfg, i, log, v, x, pend, recs, start_ts, primary, c, n - 1);
    }
}

// ---------------------------------------------------------------------------------------------------------------
// the composition
// ---------------------------------------------------------------------------------------------------------------

/// The transaction's own async lock at a secondary, at the snapshot: a duplicate step meets it and reports its minimum,
/// and the key keeps it (no segment; the decision counts it, a later resolve commits it).
pub open spec fn own_async_sec(cfg: TCfg, v: MvccView, kb: Seq<u8>, t: int) -> bool {
    &&& lock_at(v, kb) is Some && lock_txn(lock_at(v, kb).unwrap()) == t && lock_at(v, kb).unwrap().use_async_commit
    &&& kid(kb) != cfg.c[t].primary
}

/// [1PC-4] A one-phase transaction's primary carries no async record of its own: the hosts' invariant (an async prewrite
/// is never a one-phase transaction's, the client contract; a one-phase write leaves its primary committed, or classic
/// after a fallback).
pub open spec fn prim_not_async(cfg: TCfg, v: MvccView, t: int) -> bool {
    lock_at(v, kof(cfg.c[t].primary)) is Some && lock_txn(lock_at(v, kof(cfg.c[t].primary)).unwrap()) == t
        ==> !lock_at(v, kof(cfg.c[t].primary)).unwrap().use_async_commit
}

/// Every key of the transaction is pended, or holds the transaction's own async lock at a secondary (the client
/// contract: a one-phase request is the whole transaction).
pub open spec fn onepc_cover(cfg: TCfg, v: MvccView, pend: Seq<(Key, Lock, bool)>, t: int) -> bool {
    forall|k: int| #[trigger] cfg.c[t].keys.contains(k) ==> kid_among(pend, pend.len() as int, k) || own_async_sec(cfg, v, kof(k), t)
}

/// `c` is the maximum of the pending minima and the own async locks' minima.
pub open spec fn onepc_max(cfg: TCfg, v: MvccView, pend: Seq<(Key, Lock, bool)>, t: int, c: int) -> bool {
    &&& forall|j: int| 0 <= j < pend.len() ==> lock_floor((#[trigger] pend[j]).1) <= c
    &&& forall|k: int| #[trigger] cfg.c[t].keys.contains(k) && own_async_sec(cfg, v, kof(k), t) ==> lock_floor(lock_at(v, kof(k)).unwrap()) <= c
    &&& (exists|j: int| 0 <= j < pend.len() && lock_floor((#[trigger] pend[j]).1) == c)
        || (exists|k: int| #[trigger] cfg.c[t].keys.contains(k) && own_async_sec(cfg, v, kof(k), t) && lock_floor(lock_at(v, kof(k)).unwrap()) == c)
}

/// [1PC-4c] A step's locks frame: every lock with a minimum afterwards was there before with the same owner, or is
/// transaction `t`'s.
pub open spec fn locks_frame(s0: Proj, s1: Proj, t: int) -> bool {
    forall|k: int| #[trigger] s1.mins.dom().contains(k) && s1.locks.dom().contains(k) ==>
        (s0.mins.dom().contains(k) && s0.locks.dom().contains(k) && s1.locks[k] == s0.locks[k]) || s1.locks[k] == t
}

/// [1PC-4c] What a one-phase write without a fallback leaves of the projection: the abort side and the fences as they
/// were, the decision and the authority gaining `t` at `c`, the locks framed, the primary unlocked.
pub open spec fn onepc_end_frame(cfg: TCfg, s0: Proj, s1: Proj, t: int, c: int) -> bool {
    &&& s1.abort_auth == s0.abort_auth && s1.fence == s0.fence
    &&& !s0.commit_auth.dom().contains(t) && !s0.decided.dom().contains(t)
    &&& s1.commit_auth == s0.commit_auth.insert(t, c) && s1.decided == s0.decided.insert(t, c)
    &&& locks_frame(s0, s1, t)
    &&& !s1.locks.dom().contains(cfg.c[t].primary)
    // [T4c-H3i] the transaction frame: a commit and records of `t` alone, no abort
    &&& forall|t2: int| t2 != t && #[trigger] s1.commits.dom().contains(t2) ==> s0.commits.dom().contains(t2)
    &&& s1.aborted == s0.aborted
    &&& forall|p: (int, int)| p.0 != t && #[trigger] s1.installed.dom().contains(p) ==> s0.installed.dom().contains(p)
}

/// The store's segments, one per step.
pub open spec fn onepc_sched(sched: Seq<int>, n: int) -> Seq<int>
    decreases n,
{
    if n <= 0 { sched } else { onepc_sched(sched, n - 1).push(0) }
}

/// The history of a one-phase write without a fallback: the prewrites, the decision, the commits.
pub open spec fn onepc_dlog(cfg: TCfg, log: Seq<Entry>, pend: Seq<(Key, Lock, bool)>, t: int, c: int) -> Seq<Entry> {
    action_seg(cfg, onepc_plog(cfg, log, pend, t, pend.len() as int), decide_label(t, c))
}
pub open spec fn onepc_log(cfg: TCfg, log: Seq<Entry>, pend: Seq<(Key, Lock, bool)>, t: int, c: int) -> Seq<Entry> {
    onepc_clog(cfg, onepc_dlog(cfg, log, pend, t, c), pend, t, c, pend.len() as int)
}

/// The prewrite segments compose: each `PrewriteAsync` without a fallback, the transaction begun.
pub proof fn lemma_onepc_prewrites_composed(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, v: MvccView,
    pend: Seq<(Key, Lock, bool)>, start_ts: TimeStamp, primary: Seq<u8>, n: int)
    requires
        store_composed(cfg, si, log, env, others, sched), onepc_pre(cfg, si, log, v, pend, start_ts, primary), begun(env, start_ts.0 as int),
        0 <= n <= pend.len(),
    ensures store_composed(cfg, si, onepc_plog(cfg, log, pend, start_ts.0 as int, n), env, others, onepc_sched(sched, n)),
    decreases n,
{
    let t = start_ts.0 as int;
    if n > 0 {
        lemma_onepc_prewrites_composed(cfg, si, log, env, others, sched, v, pend, start_ts, primary, n - 1);
        lemma_onepc_prewrites(cfg, si, log, v, pend, start_ts, primary, n);
        let l = onepc_plog(cfg, log, pend, t, n - 1);
        let sc = onepc_sched(sched, n - 1);
        let e = pend[n - 1];
        lemma_ev_prewrite_async(cfg, si, l, env, others, sc, kid(e.0.0@), t, lock_floor(e.1), false, 0);
        lemma_store_segment(cfg, si, l, env, others, sc, virt_label(e, t));
    }
}

/// The commit segments compose: each `ResolveCommit` under the store's decision.
pub proof fn lemma_onepc_commits_composed(cfg: TCfg, si: int, ld: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sd: Seq<int>, v: MvccView, x: MvccView,
    pend: Seq<(Key, Lock, bool)>, recs: Seq<Seq<u8>>, start_ts: TimeStamp, primary: Seq<u8>, c: int, n: int)
    requires
        store_composed(cfg, si, ld, env, others, sd), begun(env, start_ts.0 as int),
        onepc_cpre(cfg, si, v, x, pend, recs, start_ts, primary, c), tx_known(cfg, start_ts.0 as int),
        onepc_cinv(cfg, si, ld, x, pend, recs, start_ts.0 as int, c, 0),
        authorized(ld, start_ts.0 as int, c),
        0 <= n <= pend.len(),
    ensures store_composed(cfg, si, onepc_clog(cfg, ld, pend, start_ts.0 as int, c, n), env, others, onepc_sched(sd, n)),
    decreases n,
{
    let t = start_ts.0 as int;
    if n > 0 {
        lemma_onepc_commits_composed(cfg, si, ld, env, others, sd, v, x, pend, recs, start_ts, primary, c, n - 1);
        lemma_onepc_commits(cfg, si, ld, v, x, pend, recs, start_ts, primary, c, n - 1);
        lemma_onepc_commits(cfg, si, ld, v, x, pend, recs, start_ts, primary, c, n);
        let l = onepc_clog(cfg, ld, pend, t, c, n - 1);
        let sc = onepc_sched(sd, n - 1);
        let k = kid(pend[n - 1].0.0@);
        assert(authorized(l, t, c));
        lemma_run_wf(cfg, si, ld, env, others, sd); // [MS-1c] the authority is this store's: the primary is here
        assert(crate::protocol::TiKV::ghost_log::primary_home(cfg, t) == si);
        assert(crate::ports::tikv::surface::compose_bridge::prim_log(cfg, si, l, env, others, t) == l);
        assert(crate::ports::tikv::surface::compose_bridge::prim_authorized(cfg, si, l, env, others, t, c));
        assert(commit_evidence_at(cfg, si, l, env, others, t, c));
        lemma_ev_commit(cfg, si, l, env, others, sc, k, t, c);
        lemma_store_segment(cfg, si, l, env, others, sc, commit_label(cfg, replay(l), k, t, c));
    }
}

/// [1PC-3b] A one-phase write without a fallback composes with the environment: the prewrites over the virtual view,
/// the store's decision at the maximum of the minima, the commits. Premises beyond the store-level ones: the client
/// began the transaction and has not given up on it (the client contract: no cancellation while a one-phase request is
/// in flight), the request carries all of its keys, `c` is the maximum.
pub proof fn lemma_onepc_composed(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, v: MvccView,
    pend: Seq<(Key, Lock, bool)>, recs: Seq<Seq<u8>>, start_ts: TimeStamp, primary: Seq<u8>, c: int)
    requires
        store_composed(cfg, si, log, env, others, sched), onepc_pre(cfg, si, log, v, pend, start_ts, primary),
        begun(env, start_ts.0 as int), !replay(env).cancelled.contains(start_ts.0 as int),
        onepc_cover(cfg, v, pend, start_ts.0 as int), onepc_max(cfg, v, pend, start_ts.0 as int, c),
        recs_ok(pend, recs, start_ts, c), c <= u64::MAX,
        forall|k: int| #[trigger] cfg.c[start_ts.0 as int].keys.contains(k) ==> mine(cfg, si, k), // [MS-1b] a one-phase transaction's keys are all this store's (the request's)
    ensures ({
        let t = start_ts.0 as int;
        let x = virt_view(v, pend, pend.len() as int);
        let l2 = onepc_log(cfg, log, pend, t, c);
        &&& store_composed(cfg, si, l2, env, others, onepc_sched(onepc_sched(sched, pend.len() as int).push(0), pend.len() as int))
        &&& store_inv(cfg, si, l2, commit_virt_view(x, pend, recs, c, pend.len() as int))
        &&& onepc_cinv(cfg, si, onepc_dlog(cfg, log, pend, t, c), x, pend, recs, t, c, pend.len() as int)
        &&& onepc_end_frame(cfg, replay(log), replay(l2), t, c) // [1PC-4c]
    }),
{
    let t = start_ts.0 as int;
    let len = pend.len() as int;
    let s0 = replay(log);
    // the primary is a pending key: hosted here, unlocked and without a version above the start or a rollback of `t`
    assert(cfg.c[t].keys.contains(cfg.c[t].primary) && crate::protocol::TiKV::ghost_log::tcfg_ok(cfg)) by { // [MS-1b] n stores
        reveal(store_composed); assert(crate::protocol::TiKV::model::config_ok(cfg.c));
    }
    crate::ports::tikv::surface::codec::axiom_kof(cfg.c[t].primary);
    assert(!own_async_sec(cfg, v, kof(cfg.c[t].primary), t));
    let jp = choose|j: int| 0 <= j < len && kid((#[trigger] pend[j]).0.0@) == cfg.c[t].primary;
    let kbp = pend[jp].0.0@;
    assert(pend_entry_ok(cfg, si, v, pend[jp], start_ts, primary));
    crate::ports::tikv::surface::codec::axiom_kid(kbp);
    assert(kof(cfg.c[t].primary) == kbp);
    assert(primary_home(cfg, t) == si);
    lemma_run_wf(cfg, si, log, env, others, sched);
    // not aborted: no rollback of `t` and no later version on its primary
    assert(!s0.aborted.contains(t)) by {
        if s0.aborted.contains(t) {
            if exists|c2: int| #[trigger] has_version(v, kof(cfg.c[t].primary), c2) && c2 > t {
                let c2 = choose|c2: int| #[trigger] has_version(v, kof(cfg.c[t].primary), c2) && c2 > t;
                assert(c2 <= start_ts.0);
            }
        }
    }
    // not committed: not decided (a decided transaction holds its primary or has its record there), and no record of
    // `t` on its primary (a commit timestamp is above the start, and no version is)
    assert(!s0.installed.dom().contains((t, cfg.c[t].primary))) by {
        if s0.installed.dom().contains((t, cfg.c[t].primary)) {
            let c2 = choose|c2: int| #[trigger] installs(v, kof(cfg.c[t].primary), t, c2);
            assert(s0.installed[(t, cfg.c[t].primary)] == c2);
            assert(s0.commits.dom().contains(t));
            assert(c2 > t);
            assert(has_version(v, kbp, c2));
        }
    }
    assert(!s0.locks.dom().contains(cfg.c[t].primary));
    assert(!s0.decided.dom().contains(t));
    assert(!s0.commits.dom().contains(t));
    // the prewrites
    lemma_onepc_prewrites(cfg, si, log, v, pend, start_ts, primary, len);
    lemma_onepc_prewrites_composed(cfg, si, log, env, others, sched, v, pend, start_ts, primary, len);
    let lp = onepc_plog(cfg, log, pend, t, len);
    let sp = onepc_sched(sched, len);
    let x = virt_view(v, pend, len);
    let s = replay(lp);
    lemma_virt_view(v, pend, len);
    // the decision's premises: every key locked by `t` with its minimum, at most `c`, one at `c`; the primary's floor.
    // A key with the transaction's own async lock is no pending key (those are unlocked at the snapshot): as it was
    assert forall|k: int| #[trigger] cfg.c[t].keys.contains(k) && own_async_sec(cfg, v, kof(k), t) implies
        !kid_among(pend, len, k) && s.locks.dom().contains(k) && s.locks[k] == t && s.mins.dom().contains(k)
        && s.mins[k] == lock_floor(lock_at(v, kof(k)).unwrap()) by {
        if kid_among(pend, len, k) {
            let j = choose|j: int| 0 <= j < len && kid((#[trigger] pend[j]).0.0@) == k;
            assert(pend_entry_ok(cfg, si, v, pend[j], start_ts, primary));
            crate::ports::tikv::surface::codec::axiom_kid(pend[j].0.0@);
        }
        assert(cfg.home.dom().contains(k) && 0 <= cfg.home[k] < cfg.n);
        assert(mine(cfg, si, k));
        let lk = lock_at(v, kof(k)).unwrap();
        assert(lock_at(v, kof(k)) is Some);
        assert(s0.locks.dom().contains(k));
        assert(s0.locks[k] == lock_txn(lk));
        assert(has_min(cfg, k, lk));
        assert(s0.mins.dom().contains(k));
        assert(s0.mins[k] == lock_floor(lk));
        assert(onepc_pinv(cfg, si, log, v, pend, t, len));
        assert(pinv_others(s0, s, pend, len));
        assert(s.locks.dom().contains(k) == s0.locks.dom().contains(k));
        assert(s.locks[k] == s0.locks[k] && s.mins.dom().contains(k) && s.mins[k] == s0.mins[k]);
    }
    assert forall|k: int| #[trigger] cfg.c[t].keys.contains(k) implies s.locks.dom().contains(k) && s.locks[k] == t && s.mins.dom().contains(k)
        && s.mins[k] <= c by {
        if kid_among(pend, len, k) {
            let j = choose|j: int| 0 <= j < len && kid((#[trigger] pend[j]).0.0@) == k;
            assert(lock_floor(pend[j].1) <= c);
        }
    }
    assert(exists|k: int| #[trigger] cfg.c[t].keys.contains(k) && s.mins[k] == c) by {
        if exists|j: int| 0 <= j < len && lock_floor((#[trigger] pend[j]).1) == c {
            let j = choose|j: int| 0 <= j < len && lock_floor((#[trigger] pend[j]).1) == c;
            assert(pend_entry_ok(cfg, si, v, pend[j], start_ts, primary));
            assert(cfg.c[t].keys.contains(kid(pend[j].0.0@)) && s.mins[kid(pend[j].0.0@)] == c);
        } else {
            let k = choose|k: int| #[trigger] cfg.c[t].keys.contains(k) && own_async_sec(cfg, v, kof(k), t) && lock_floor(lock_at(v, kof(k)).unwrap()) == c;
            assert(s.mins[k] == c);
        }
    }
    assert(s.lock_min.dom().contains(cfg.c[t].primary) && s.lock_min[cfg.c[t].primary] <= c) by {
        assert(x.lock.dom().contains(kbp) && x.lock[kbp] == lock_enc(virt_lock(pend[jp].1)));
        assert(lock_at(x, kof(cfg.c[t].primary)) == Some(virt_lock(pend[jp].1)));
        assert(lock_floor(virt_lock(pend[jp].1)) == lock_floor(pend[jp].1));
    }
    assert(store_inv(cfg, si, lp, x));
    lemma_decide_composed(cfg, si, lp, env, others, sp, x, t, c);
    // the commits
    let ld = onepc_dlog(cfg, log, pend, t, c);
    let sd = sp.push(0);
    let sdp = replay(ld);
    assert(onepc_clog(cfg, ld, pend, t, c, 0) == ld);
    assert(commit_virt_view(x, pend, recs, c, 0) == x);
    assert(cinv_frame(sdp, sdp, t, c));
    assert forall|j: int| 0 <= j < len implies sdp.locks.dom().contains(kid((#[trigger] pend[j]).0.0@)) && sdp.locks[kid(pend[j].0.0@)] == t by {}
    assert(cinv_locked(sdp, pend, t, 0));
    assert(cinv_lock_view(x, x, pend, 0));
    assert(cinv_write_view(x, x, pend, recs, c, 0));
    assert(cinv_others(sdp, sdp, pend, 0));
    assert(onepc_cinv(cfg, si, ld, x, pend, recs, t, c, 0));
    assert forall|j: int| 0 <= j < len implies (#[trigger] pend[j]).1.min_commit_ts.0 <= c by {
        assert(pend_entry_ok(cfg, si, v, pend[j], start_ts, primary));
        assert(lock_floor(pend[j].1) <= c);
    }
    assert(start_ts.0 < c) by {
        assert(lock_floor(pend[jp].1) <= c);
    }
    assert(onepc_cpre(cfg, si, v, x, pend, recs, start_ts, primary, c));
    lemma_onepc_commits(cfg, si, ld, v, x, pend, recs, start_ts, primary, c, len);
    lemma_onepc_commits_composed(cfg, si, ld, env, others, sd, v, x, pend, recs, start_ts, primary, c, len);
    // [1PC-4c] the end frame: a pending key is unlocked at the end (the Couple at the final view), any other key's lock as
    // it was (the commits, the decision, the prewrites leave it)
    let l2 = onepc_log(cfg, log, pend, t, c);
    let s1 = replay(l2);
    let xn = commit_virt_view(x, pend, recs, c, len);
    assert(cinv_frame(sdp, s1, t, c) && cinv_others(sdp, s1, pend, len) && cinv_lock_view(x, xn, pend, len));
    assert(couple(cfg, si, xn, s1));
    assert forall|j: int| 0 <= j < len implies !s1.locks.dom().contains(kid((#[trigger] pend[j]).0.0@)) by {
        assert(pend_entry_ok(cfg, si, v, pend[j], start_ts, primary));
        crate::ports::tikv::surface::codec::axiom_kid(pend[j].0.0@);
        assert(!xn.lock.dom().contains(pend[j].0.0@));
    }
    assert(pinv_others(s0, s, pend, len));
    assert forall|k: int| #[trigger] s1.mins.dom().contains(k) && s1.locks.dom().contains(k) implies
        (s0.mins.dom().contains(k) && s0.locks.dom().contains(k) && s1.locks[k] == s0.locks[k]) || s1.locks[k] == t by {
        if kid_among(pend, len, k) {
            let j = choose|j: int| 0 <= j < len && kid((#[trigger] pend[j]).0.0@) == k;
        } else {
            assert(s.locks.dom().contains(k) == s0.locks.dom().contains(k));
        }
    }
    assert(locks_frame(s0, s1, t));
    assert(!s1.locks.dom().contains(cfg.c[t].primary)) by { assert(kid(pend[jp].0.0@) == cfg.c[t].primary); }
    assert(s1.commit_auth == s0.commit_auth.insert(t, c) && s1.decided == s0.decided.insert(t, c));
    // [T4c-H3i] the transaction frame: the prewrites leave the status and the records, the decision commits `t`, the commits
    // install `t`'s records
    assert(pinv_frame(s0, s));
    assert(sdp.installed == s.installed && sdp.aborted == s.aborted);
    assert forall|t2: int| t2 != t && #[trigger] s1.commits.dom().contains(t2) implies s0.commits.dom().contains(t2) by {
        assert(sdp.commits.dom().contains(t2));
    }
    assert forall|p: (int, int)| p.0 != t && #[trigger] s1.installed.dom().contains(p) implies s0.installed.dom().contains(p) by {
        assert(sdp.installed.dom().contains(p));
    }
    assert(onepc_end_frame(cfg, s0, s1, t, c));
}

// ---------------------------------------------------------------------------------------------------------------
// from the command's chain
// ---------------------------------------------------------------------------------------------------------------

/// A one-phase request's mutations: no `CheckNotExists` (its key is the transaction's but takes no lock, so the
/// decision's `all_locked` would not hold: out of scope) and no shared lock.
pub open spec fn onepc_muts_ok(ms: Seq<Mutation>) -> bool {
    forall|j: int| 0 <= j < ms.len() ==> !((#[trigger] ms[j]) is CheckNotExists) && !(ms[j] is SharedLock)
}

/// The request carries every key of the transaction (the client contract).
pub open spec fn onepc_req_cover(cfg: TCfg, ms: Seq<Mutation>, t: int) -> bool {
    forall|k: int| #[trigger] cfg.c[t].keys.contains(k) ==> exists|j: int| 0 <= j < ms.len() && kid((#[trigger] ms[j]).spec_key().0@) == k
}

/// A batch of long values only.
pub open spec fn defaults_only(b: Seq<Modify>) -> bool {
    forall|j: int| 0 <= j < b.len() ==> (#[trigger] b[j]) is Put && b[j]->Put_0@ == CF_DEFAULT@
}

/// The pending locks after the first `n` steps: on distinct keys, each a step's key with the step's minimum; every step
/// pended its key's lock or met the transaction's own async lock at a secondary, reporting its minimum.
pub open spec fn chain_pend(cfg: TCfg, v: MvccView, ms: Seq<Mutation>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>,
    pend: Seq<(Key, Lock, bool)>, n: int, t: int) -> bool
{
    &&& pend.len() <= n
    &&& distinct_keys(pend)
    &&& forall|q: int| #![trigger pend[q]] 0 <= q < pend.len() ==> exists|j: int| #![trigger ms[j]] 0 <= j < n
        && pend[q].0.0@ == ms[j].spec_key().0@ && outs[j] is Ok && lock_floor(pend[q].1) == outs[j].unwrap().0.0 as int
    &&& forall|j: int| #![trigger ms[j]] 0 <= j < n ==> key_among(pend, pend.len() as int, ms[j].spec_key().0@)
        || (own_async_sec(cfg, v, ms[j].spec_key().0@, t) && outs[j] is Ok
            && lock_floor(lock_at(v, ms[j].spec_key().0@).unwrap()) == outs[j].unwrap().0.0 as int)
}

/// The premises the chain's facts are read under.
pub open spec fn onepc_chain_pre(cfg: TCfg, i: int, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64,
    txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fb: int, states: Seq<Seq<Modify>>, pends: Seq<Seq<(Key, Lock, bool)>>,
    outs: Seq<MvccResult<(TimeStamp, OldValue)>>) -> bool
{
    let t = start_ts.0 as int;
    &&& prewrite_chain_1pc(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fb, states, pends, outs)
    &&& muts_hosted(cfg, i, ms, t) && tx_known(cfg, t) && view_ok(v)
    &&& start_ts.0 > 0 && ttl < TTL_BOUND
    &&& floor_of(start_ts, min_commit_ts) == cfg.c[t].initial_floor
    &&& onepc_muts_ok(ms) && prim_not_async(cfg, v, t) && cfg.one_pc.contains(t)
}

/// Before the fallback every step pended its key's lock, or met the transaction's own async lock at a secondary (a
/// duplicate meeting a classic one reports no minimum: the fallback; one at the primary is not there, `prim_not_async`);
/// a step that failed is no step of the chain there.
pub proof fn lemma_onepc_chain_to(cfg: TCfg, i: int, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64,
    txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fb: int, states: Seq<Seq<Modify>>, pends: Seq<Seq<(Key, Lock, bool)>>,
    outs: Seq<MvccResult<(TimeStamp, OldValue)>>, n: int)
    requires
        onepc_chain_pre(cfg, i, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fb, states, pends, outs),
        0 <= n <= ms.len(), n <= fb,
    ensures
        chain_pend(cfg, v, ms, outs, pends[n], n, start_ts.0 as int), defaults_only(states[n]),
        forall|q: int| 0 <= q < pends[n].len() ==> #[trigger] pend_entry_ok(cfg, i, v, pends[n][q], start_ts, primary),
    decreases n,
{
    let t = start_ts.0 as int;
    if n > 0 {
        lemma_onepc_chain_to(cfg, i, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fb, states, pends, outs, n - 1);
        let j = n - 1;
        let m = ms[j];
        let kb = m.spec_key().0@;
        let r = outs[j];
        let p0 = pends[j];
        assert(prewrite_step_1pc(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, states[j], states[j + 1], pends[j], pends[j + 1], r)
            && !too_large(r) && (r is Ok ==> r.unwrap().0.0 != 0));
        assert(j != fb && (r is Ok || too_large(r)));
        assert(r is Ok);
        assert(!(m is CheckNotExists) && !(m is SharedLock));
        assert(muts_hosted(cfg, i, ms, t));
        assert(is_encoded(kb) && mine(cfg, i, kid(kb)) && cfg.c[t].keys.contains(kid(kb)) && (is_data_mutation(m) <==> cfg.c[t].data_keys.contains(kid(kb))));
        let own = lock_at(v, kb) is Some && lock_at(v, kb).unwrap().ts == start_ts;
        // the earlier pending keys are earlier steps' keys: none is this step's
        assert forall|q: int| 0 <= q < p0.len() implies (#[trigger] p0[q]).0.0@ != kb by {
            let j2 = choose|j2: int| #![trigger ms[j2]] 0 <= j2 < j && p0[q].0.0@ == ms[j2].spec_key().0@ && outs[j2] is Ok
                && lock_floor(p0[q].1) == outs[j2].unwrap().0.0 as int;
            assert(ms[j2].spec_key().0@ != ms[j].spec_key().0@);
        }
        if own {
            // the transaction's own lock: async (a classic one reports no minimum), at a secondary (`prim_not_async`)
            let lk = lock_at(v, kb).unwrap();
            assert(lk.use_async_commit);
            assert(v.lock.dom().contains(kb));
            assert(lk.min_commit_ts.0 > lk.ts.0);
            assert(kid(kb) != cfg.c[t].primary) by {
                if kid(kb) == cfg.c[t].primary { axiom_kid(kb); assert(kof(cfg.c[t].primary) == kb); }
            }
            assert(own_async_sec(cfg, v, kb, t));
            assert(pends[n] == p0 && states[n] == states[j]);
            assert forall|q: int| #![trigger pends[n][q]] 0 <= q < pends[n].len() implies exists|j2: int| #![trigger ms[j2]] 0 <= j2 < n
                && pends[n][q].0.0@ == ms[j2].spec_key().0@ && outs[j2] is Ok && lock_floor(pends[n][q].1) == outs[j2].unwrap().0.0 as int by {
                let j2 = choose|j2: int| #![trigger ms[j2]] 0 <= j2 < j && p0[q].0.0@ == ms[j2].spec_key().0@ && outs[j2] is Ok
                    && lock_floor(p0[q].1) == outs[j2].unwrap().0.0 as int;
            }
            assert forall|j2: int| #![trigger ms[j2]] 0 <= j2 < n implies key_among(pends[n], pends[n].len() as int, ms[j2].spec_key().0@)
                || (own_async_sec(cfg, v, ms[j2].spec_key().0@, t) && outs[j2] is Ok
                    && lock_floor(lock_at(v, ms[j2].spec_key().0@).unwrap()) == outs[j2].unwrap().0.0 as int) by {}
        } else {
            let e = pends[n].last();
            assert(pends[n] == p0.push(e));
            let l = e.1;
            assert(e.0.0@ == kb);
            assert(lock_shape_1pc(l, lock_type_of(m).unwrap(), primary, start_ts, ttl, m.spec_value(), txn_size, r.unwrap().0, txn_source));
            assert(lock_floor(l) == r.unwrap().0.0 as int);
            assert(short_len_ok(l)) by {
                if l.short_value is Some { assert(!long_value(m.spec_value())); }
            }
            assert(lock_record_async_ok(virt_lock(l)));
            assert(pend_entry_ok(cfg, i, v, e, start_ts, primary));
            let pn = pends[n];
            assert forall|q: int| 0 <= q < pn.len() implies #[trigger] pend_entry_ok(cfg, i, v, pn[q], start_ts, primary) by {
                if q < p0.len() { assert(pn[q] == p0[q]); }
            }
            assert(distinct_keys(pn)) by {
                assert forall|q1: int, q2: int| 0 <= q1 < pn.len() && 0 <= q2 < pn.len() && q1 != q2 implies (#[trigger] pn[q1]).0.0@ != (#[trigger] pn[q2]).0.0@ by {
                    if q1 < p0.len() && q2 < p0.len() { assert(pn[q1] == p0[q1] && pn[q2] == p0[q2]); }
                    else if q1 < p0.len() { assert(pn[q1] == p0[q1]); assert(p0[q1].0.0@ != kb); }
                    else { assert(pn[q2] == p0[q2]); assert(p0[q2].0.0@ != kb); }
                }
            }
            assert forall|q: int| #![trigger pn[q]] 0 <= q < pn.len() implies exists|j2: int| #![trigger ms[j2]] 0 <= j2 < n
                && pn[q].0.0@ == ms[j2].spec_key().0@ && outs[j2] is Ok && lock_floor(pn[q].1) == outs[j2].unwrap().0.0 as int by {
                if q < p0.len() {
                    assert(pn[q] == p0[q]);
                    let j2 = choose|j2: int| #![trigger ms[j2]] 0 <= j2 < j && p0[q].0.0@ == ms[j2].spec_key().0@ && outs[j2] is Ok
                        && lock_floor(p0[q].1) == outs[j2].unwrap().0.0 as int;
                } else {
                    assert(pn[q] == e);
                    assert(pn[q].0.0@ == ms[j].spec_key().0@);
                }
            }
            assert forall|j2: int| #![trigger ms[j2]] 0 <= j2 < n implies key_among(pn, pn.len() as int, ms[j2].spec_key().0@)
                || (own_async_sec(cfg, v, ms[j2].spec_key().0@, t) && outs[j2] is Ok
                    && lock_floor(lock_at(v, ms[j2].spec_key().0@).unwrap()) == outs[j2].unwrap().0.0 as int) by {
                if j2 < j {
                    if key_among(p0, p0.len() as int, ms[j2].spec_key().0@) {
                        let q = choose|q: int| 0 <= q < p0.len() && (#[trigger] p0[q]).0.0@ == ms[j2].spec_key().0@;
                        assert(pn[q] == p0[q]);
                    }
                } else {
                    assert(pn[p0.len() as int] == e);
                }
            }
            assert forall|q: int| 0 <= q < states[n].len() implies (#[trigger] states[n][q]) is Put && states[n][q]->Put_0@ == CF_DEFAULT@ by {
                if q < states[j].len() { assert(states[n][q] == states[j][q]); }
            }
        }
    } else {
        assert(pends[0].len() == 0 && states[0].len() == 0);
    }
}

/// A lock's short value is short.
pub open spec fn short_len_ok(l: Lock) -> bool { crate::ports::tikv::surface::codec::short_len(l.short_value) <= 255 }

/// The maximum of the steps' minima is one of them, and above each.
pub proof fn lemma_fmax_bounds(outs: Seq<MvccResult<(TimeStamp, OldValue)>>, n: int)
    requires 0 < n <= outs.len(), forall|j: int| 0 <= j < n ==> (#[trigger] outs[j]) is Ok,
    ensures
        forall|j: int| 0 <= j < n ==> (#[trigger] outs[j]).unwrap().0.0 as int <= fmax(outs, n),
        exists|j: int| 0 <= j < n && (#[trigger] outs[j]).unwrap().0.0 as int == fmax(outs, n),
    decreases n,
{
    if n > 1 {
        lemma_fmax_bounds(outs, n - 1);
        if outs[n - 1].unwrap().0.0 as int > fmax(outs, n - 1) {
            assert(outs[n - 1].unwrap().0.0 as int == fmax(outs, n));
        } else {
            let j = choose|j: int| 0 <= j < n - 1 && (#[trigger] outs[j]).unwrap().0.0 as int == fmax(outs, n - 1);
            assert(outs[j].unwrap().0.0 as int == fmax(outs, n));
        }
    } else {
        assert(fmax(outs, 0) == 0);
        assert(outs[0].unwrap().0.0 as int == fmax(outs, 1));
    }
}

/// Long values leave the lock and write column families as they were.
pub proof fn lemma_defaults_view(v: MvccView, b: Seq<Modify>)
    requires defaults_only(b),
    ensures view_after(v, b).lock == v.lock, view_after(v, b).write == v.write,
    decreases b.len(),
{
    if b.len() > 0 {
        assert forall|j: int| 0 <= j < b.drop_last().len() implies (#[trigger] b.drop_last()[j]) is Put && b.drop_last()[j]->Put_0@ == CF_DEFAULT@ by {
            assert(b.drop_last()[j] == b[j]);
        }
        lemma_defaults_view(v, b.drop_last());
        assert(b.last() == b[b.len() - 1]);
        assert(CF_DEFAULT@ != crate::ports::tikv::shims::engine_traits::CF_LOCK@ && CF_DEFAULT@ != CF_WRITE@);
    }
}

/// The commit records over `old`, the first `m` of them: the lock family as it was, each record at its key and `c`,
/// the other positions as they were.
pub open spec fn recs_view_ok(w0: MvccView, w: MvccView, new: Seq<Modify>, pend: Seq<(Key, Lock, bool)>, n0: int, c: int, m: int) -> bool {
    &&& w.lock == w0.lock
    &&& forall|p: Seq<u8>| !rec_among(pend, m, c, p) ==> (#[trigger] w.write.dom().contains(p) == w0.write.dom().contains(p))
        && (w0.write.dom().contains(p) ==> w.write[p] == w0.write[p])
    &&& forall|j: int| 0 <= j < m ==> w.write.dom().contains(with_ts((#[trigger] pend[j]).0.0@, c)) && w.write[with_ts(pend[j].0.0@, c)] == new[n0 + j]->Put_2@
}

#[verifier::spinoff_prover] // [MS-2] flaky in the module's grown context (passes on its own)
pub proof fn lemma_records_view(v: MvccView, old: Seq<Modify>, new: Seq<Modify>, pend: Seq<(Key, Lock, bool)>, start_ts: TimeStamp, c: int, m: int)
    requires records_of_pending(old, new, pend, start_ts, c), distinct_keys(pend), 0 <= m <= pend.len(),
    ensures recs_view_ok(view_after(v, old), view_after(v, new.take(old.len() + m)), new, pend, old.len() as int, c, m),
    decreases m,
{
    let n0 = old.len() as int;
    let w0 = view_after(v, old);
    if m == 0 {
        assert(new.take(n0) =~= old);
    } else {
        lemma_records_view(v, old, new, pend, start_ts, c, m - 1);
        let b = new.take(n0 + m);
        assert(b.drop_last() =~= new.take(n0 + m - 1));
        assert(b.last() == new[n0 + (m - 1)]);
        let wp = view_after(v, new.take(n0 + m - 1));
        let w = view_after(v, b);
        let kb = pend[m - 1].0.0@;
        let p0 = with_ts(kb, c);
        assert(CF_WRITE@ != crate::ports::tikv::shims::engine_traits::CF_LOCK@);
        assert(w == MvccView { write: wp.write.insert(p0, new[n0 + (m - 1)]->Put_2@), ..wp });
        assert forall|p: Seq<u8>| !rec_among(pend, m, c, p) implies (#[trigger] w.write.dom().contains(p) == w0.write.dom().contains(p))
            && (w0.write.dom().contains(p) ==> w.write[p] == w0.write[p]) by {
            assert(p != p0) by { if p == p0 { assert(rec_among(pend, m, c, p)); } }
            assert(!rec_among(pend, m - 1, c, p)) by {
                if rec_among(pend, m - 1, c, p) { let j = choose|j: int| 0 <= j < m - 1 && with_ts((#[trigger] pend[j]).0.0@, c) == p; assert(rec_among(pend, m, c, p)); }
            }
            // [T4b] the previous step's frame, at `p` (its trigger is the earlier view's entry)
            assert(wp.write.dom().contains(p) == w0.write.dom().contains(p));
            assert(w0.write.dom().contains(p) ==> wp.write[p] == w0.write[p]);
        }
        assert forall|j: int| 0 <= j < m implies w.write.dom().contains(with_ts((#[trigger] pend[j]).0.0@, c)) && w.write[with_ts(pend[j].0.0@, c)] == new[n0 + j]->Put_2@ by {
            if j < m - 1 {
                axiom_with_ts(pend[j].0.0@, c);
                axiom_with_ts(kb, c);
                assert(pend[j].0.0@ != kb);
            }
        }
    }
}

/// [1PC-3b] The chain's maximum without a fallback: one of the pending minima or the own async locks' minima, at least
/// each of them, above the start (the primary is pended); every key of the transaction pended or holding its own async lock.
pub proof fn lemma_onepc_chain_max(cfg: TCfg, i: int, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64,
    txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fb: int, states: Seq<Seq<Modify>>, pends: Seq<Seq<(Key, Lock, bool)>>,
    outs: Seq<MvccResult<(TimeStamp, OldValue)>>)
    requires
        onepc_chain_pre(cfg, i, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fb, states, pends, outs),
        fb >= ms.len(), ms.len() > 0, onepc_req_cover(cfg, ms, start_ts.0 as int),
        cfg.c[start_ts.0 as int].keys.contains(cfg.c[start_ts.0 as int].primary),
        pends.len() == ms.len() + 1,
        chain_pend(cfg, v, ms, outs, pends.last(), ms.len() as int, start_ts.0 as int),
        pend_ok(cfg, i, v, pends.last(), start_ts, primary),
    ensures ({
        let pend = pends.last();
        let c = fmax(outs, ms.len() as int);
        &&& onepc_max(cfg, v, pend, start_ts.0 as int, c) && start_ts.0 < c <= u64::MAX
        &&& onepc_cover(cfg, v, pend, start_ts.0 as int)
    }),
{
    let t = start_ts.0 as int;
    let len = ms.len() as int;
    let pend = pends.last();
    let c = fmax(outs, len);
    // a pending key is unlocked at the snapshot, so a step's key is pended or holds the own async lock, not both
    assert forall|j: int| 0 <= j < len && #[trigger] key_among(pend, pend.len() as int, ms[j].spec_key().0@) implies
        !own_async_sec(cfg, v, ms[j].spec_key().0@, t) by {
        let q = choose|q: int| 0 <= q < pend.len() && (#[trigger] pend[q]).0.0@ == ms[j].spec_key().0@;
        assert(pend_entry_ok(cfg, i, v, pend[q], start_ts, primary));
    }
    // the maximum
    assert forall|j: int| 0 <= j < len implies (#[trigger] outs[j]) is Ok by {
        assert(j != fb && !too_large(outs[j]) && (outs[j] is Ok || too_large(outs[j])));
    }
    lemma_fmax_bounds(outs, len);
    assert forall|q: int| 0 <= q < pend.len() implies lock_floor((#[trigger] pend[q]).1) <= c by {
        let j = choose|j: int| #![trigger ms[j]] 0 <= j < len && pend[q].0.0@ == ms[j].spec_key().0@ && outs[j] is Ok
            && lock_floor(pend[q].1) == outs[j].unwrap().0.0 as int;
        assert(outs[j].unwrap().0.0 as int <= c);
    }
    // every key of the transaction is a step's (the request is the whole transaction)
    assert forall|k: int| #[trigger] cfg.c[t].keys.contains(k) implies exists|j: int| #![trigger ms[j]] 0 <= j < len
        && kid(ms[j].spec_key().0@) == k && kof(k) == ms[j].spec_key().0@ by {
        let j = choose|j: int| 0 <= j < ms.len() && kid((#[trigger] ms[j]).spec_key().0@) == k;
        assert(muts_hosted(cfg, i, ms, t));
        assert(is_encoded(ms[j].spec_key().0@));
        axiom_kid(ms[j].spec_key().0@);
    }
    assert forall|k: int| #[trigger] cfg.c[t].keys.contains(k) && own_async_sec(cfg, v, kof(k), t) implies lock_floor(lock_at(v, kof(k)).unwrap()) <= c by {
        let j = choose|j: int| #![trigger ms[j]] 0 <= j < len && kid(ms[j].spec_key().0@) == k && kof(k) == ms[j].spec_key().0@;
        assert(!key_among(pend, pend.len() as int, ms[j].spec_key().0@));
        assert(outs[j].unwrap().0.0 as int <= c);
    }
    let j0 = choose|j: int| 0 <= j < len && (#[trigger] outs[j]).unwrap().0.0 as int == c;
    assert(muts_hosted(cfg, i, ms, t));
    let kb0 = ms[j0].spec_key().0@;
    axiom_kid(kb0);
    if key_among(pend, pend.len() as int, kb0) {
        let q = choose|q: int| 0 <= q < pend.len() && (#[trigger] pend[q]).0.0@ == kb0;
        let j = choose|j: int| #![trigger ms[j]] 0 <= j < len && pend[q].0.0@ == ms[j].spec_key().0@ && outs[j] is Ok
            && lock_floor(pend[q].1) == outs[j].unwrap().0.0 as int;
        assert(j == j0) by { if j != j0 { assert(ms[j].spec_key().0@ != ms[j0].spec_key().0@); } }
        assert(lock_floor(pend[q].1) == c);
    } else {
        assert(own_async_sec(cfg, v, kb0, t));
        assert(cfg.c[t].keys.contains(kid(kb0)) && kof(kid(kb0)) == kb0);
        assert(lock_floor(lock_at(v, kof(kid(kb0))).unwrap()) == c);
    }
    assert(onepc_max(cfg, v, pend, t, c));
    // the primary is pended (a key with the own async lock is a secondary): its floor is above the start
    let jp = choose|j: int| #![trigger ms[j]] 0 <= j < len && kid(ms[j].spec_key().0@) == cfg.c[t].primary && kof(cfg.c[t].primary) == ms[j].spec_key().0@;
    assert(!own_async_sec(cfg, v, ms[jp].spec_key().0@, t));
    let qp = choose|q: int| 0 <= q < pend.len() && (#[trigger] pend[q]).0.0@ == ms[jp].spec_key().0@;
    assert(start_ts.0 < c) by {
        assert(pend_entry_ok(cfg, i, v, pend[qp], start_ts, primary));
        assert(lock_floor(pend[qp].1) <= c);
    }
    assert(c <= u64::MAX) by {
        assert(outs[j0].unwrap().0.0 as int <= u64::MAX);
    }
    // the cover
    assert forall|k: int| #[trigger] cfg.c[t].keys.contains(k) implies kid_among(pend, pend.len() as int, k) || own_async_sec(cfg, v, kof(k), t) by {
        let j = choose|j: int| #![trigger ms[j]] 0 <= j < len && kid(ms[j].spec_key().0@) == k && kof(k) == ms[j].spec_key().0@;
        if key_among(pend, pend.len() as int, ms[j].spec_key().0@) {
            let q = choose|q: int| 0 <= q < pend.len() && (#[trigger] pend[q]).0.0@ == ms[j].spec_key().0@;
            assert(kid(pend[q].0.0@) == k);
        }
    }
}

/// [1PC-3b] What the command's chain gives the surface: the pending locks with their facts, every key of the request
/// pended, the maximum one of the minima and above each, the records `recs_ok`, and the view the batch leaves the one the
/// virtual history ends at (lock and write families).
pub proof fn lemma_onepc_chain(cfg: TCfg, i: int, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64,
    txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fb: int, states: Seq<Seq<Modify>>, pends: Seq<Seq<(Key, Lock, bool)>>,
    outs: Seq<MvccResult<(TimeStamp, OldValue)>>, batch: Seq<Modify>)
    requires
        onepc_chain_pre(cfg, i, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fb, states, pends, outs),
        fb >= ms.len(),
        records_of_pending(states.last(), batch, pends.last(), start_ts, fmax(outs, ms.len() as int)),
        ms.len() > 0, onepc_req_cover(cfg, ms, start_ts.0 as int),
        cfg.c[start_ts.0 as int].keys.contains(cfg.c[start_ts.0 as int].primary),
    ensures ({
        let pend = pends.last();
        let c = fmax(outs, ms.len() as int);
        let recs = Seq::new(pend.len(), |j: int| batch[states.last().len() + j]->Put_2@);
        let x = virt_view(v, pend, pend.len() as int);
        &&& chain_pend(cfg, v, ms, outs, pend, ms.len() as int, start_ts.0 as int)
        &&& pend_ok(cfg, i, v, pend, start_ts, primary)
        &&& onepc_max(cfg, v, pend, start_ts.0 as int, c) && start_ts.0 < c <= u64::MAX
        &&& recs_ok(pend, recs, start_ts, c)
        &&& onepc_cover(cfg, v, pend, start_ts.0 as int)
        &&& forall|xn: MvccView| #![trigger cinv_lock_view(x, xn, pend, pend.len() as int)]
            cinv_lock_view(x, xn, pend, pend.len() as int) && cinv_write_view(x, xn, pend, recs, c, pend.len() as int)
            ==> view_after(v, batch).lock == xn.lock && view_after(v, batch).write == xn.write
    }),
{
    let t = start_ts.0 as int;
    let len = ms.len() as int;
    let pend = pends.last();
    assert(pends.len() == len + 1 && states.len() == len + 1);
    assert(pend == pends[len]);
    lemma_onepc_chain_to(cfg, i, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fb, states, pends, outs, len);
    let c = fmax(outs, len);
    let recs = Seq::new(pend.len(), |j: int| batch[states.last().len() + j]->Put_2@);
    // the pending locks: their facts, on distinct keys (the request's)
    assert(pend_ok(cfg, i, v, pend, start_ts, primary));
    lemma_onepc_chain_max(cfg, i, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fb, states, pends, outs);
    // the records
    assert forall|j: int| 0 <= j < pend.len() implies write_of_ok(#[trigger] recs[j], pend[j].1, start_ts, c) by {
        assert(batch[states.last().len() + j] == batch[states.last().len() as int + j]);
    }
    assert(recs_ok(pend, recs, start_ts, c));
    // the view: long values, then the records
    let old = states.last();
    lemma_defaults_view(v, old);
    lemma_records_view(v, old, batch, pend, start_ts, c, pend.len() as int);
    assert(batch.take(old.len() + pend.len() as int) =~= batch);
    let vf = view_after(v, batch);
    let w0 = view_after(v, old);
    let x = virt_view(v, pend, pend.len() as int);
    lemma_virt_view(v, pend, pend.len() as int);
    assert forall|xn: MvccView| #![trigger cinv_lock_view(x, xn, pend, pend.len() as int)]
        cinv_lock_view(x, xn, pend, pend.len() as int) && cinv_write_view(x, xn, pend, recs, c, pend.len() as int)
        implies view_after(v, batch).lock == xn.lock && view_after(v, batch).write == xn.write by {
        assert forall|kb: Seq<u8>| #[trigger] vf.lock.dom().contains(kb) == xn.lock.dom().contains(kb)
            && (vf.lock.dom().contains(kb) ==> vf.lock[kb] == xn.lock[kb]) by {
            if key_among(pend, pend.len() as int, kb) {
                let j = choose|j: int| 0 <= j < pend.len() && (#[trigger] pend[j]).0.0@ == kb;
                assert(pend_entry_ok(cfg, i, v, pend[j], start_ts, primary));
                assert(!v.lock.dom().contains(kb));
                assert(!xn.lock.dom().contains(kb));
            }
        }
        assert(vf.lock =~= xn.lock);
        assert forall|p: Seq<u8>| #[trigger] vf.write.dom().contains(p) == xn.write.dom().contains(p)
            && (vf.write.dom().contains(p) ==> vf.write[p] == xn.write[p]) by {
            if rec_among(pend, pend.len() as int, c, p) {
                let j = choose|j: int| 0 <= j < pend.len() && with_ts((#[trigger] pend[j]).0.0@, c) == p;
                assert(xn.write[p] == recs[j]);
            }
        }
        assert(vf.write =~= xn.write);
    }
}

/// [1PC-3b] A one-phase command without a fallback, as its certificate states it (the chain, the batch the chain's last
/// state with the pending locks' commit records at the maximum), is the history `onepc_log`: it composes with the
/// environment, and the view the batch leaves is coupled with it. The host's premises: the request's static ones (as
/// the async prewrite's: hosted keys, the primary, the floor, the TTL), the one-phase client contracts (the whole
/// transaction in the request, no `CheckNotExists`, no async record of its own at the primary — `prim_not_async`, the
/// hosts' invariant — and the transaction begun and not cancelled), and the fence (every read the store recorded at a
/// data key of the request is below that key's minimum: the concurrency manager's, as for the async prewrite).
pub proof fn lemma_onepc_write(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, sched: Seq<int>, v: MvccView, ms: Seq<Mutation>,
    start_ts: TimeStamp, primary: Seq<u8>, ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fb: int,
    states: Seq<Seq<Modify>>, pends: Seq<Seq<(Key, Lock, bool)>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, batch: Seq<Modify>)
    requires
        store_composed(cfg, si, log, env, others, sched), store_inv(cfg, si, log, v),
        onepc_chain_pre(cfg, si, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fb, states, pends, outs),
        fb >= ms.len(),
        records_of_pending(states.last(), batch, pends.last(), start_ts, fmax(outs, ms.len() as int)),
        ms.len() > 0, onepc_req_cover(cfg, ms, start_ts.0 as int),
        kid(enc_key(primary)) == cfg.c[start_ts.0 as int].primary,
        // the fence, at each pending lock (the key guard the command hands the write publishes it)
        forall|q: int, r: Read| 0 <= q < pends.last().len() && cfg.c[start_ts.0 as int].data_keys.contains(kid(pends.last()[q].0.0@))
            && #[trigger] replay(log).reads.contains(r) && r.key == kid((#[trigger] pends.last()[q]).0.0@) ==> lock_floor(pends.last()[q].1) > r.ts,
        begun(env, start_ts.0 as int), !replay(env).cancelled.contains(start_ts.0 as int),
    ensures ({
        let t = start_ts.0 as int;
        let pend = pends.last();
        let c = fmax(outs, ms.len() as int);
        let l2 = onepc_log(cfg, log, pend, t, c);
        &&& store_composed(cfg, si, l2, env, others, onepc_sched(onepc_sched(sched, pend.len() as int).push(0), pend.len() as int))
        &&& store_inv(cfg, si, l2, view_after(v, batch))
        &&& onepc_end_frame(cfg, replay(log), replay(l2), t, c) // [1PC-4c]
    }),
{
    let t = start_ts.0 as int;
    let pend = pends.last();
    let len = pend.len() as int;
    let c = fmax(outs, ms.len() as int);
    let recs = Seq::new(pend.len(), |j: int| batch[states.last().len() + j]->Put_2@);
    assert(cfg.c[t].keys.contains(cfg.c[t].primary)) by { reveal(store_composed); assert(crate::protocol::TiKV::model::config_ok(cfg.c)); }
    lemma_onepc_chain(cfg, si, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fb, states, pends, outs, batch);
    assert(onepc_pre(cfg, si, log, v, pend, start_ts, primary));
    // [MS-1b] every key of the transaction is a mutation's (`onepc_req_cover`), hosted here (`muts_hosted`)
    assert forall|k: int| #[trigger] cfg.c[start_ts.0 as int].keys.contains(k) implies mine(cfg, si, k) by {
        let j = choose|j: int| 0 <= j < ms.len() && kid((#[trigger] ms[j]).spec_key().0@) == k;
        assert(mine(cfg, si, kid(ms[j].spec_key().0@)));
    }
    lemma_onepc_composed(cfg, si, log, env, others, sched, v, pend, recs, start_ts, primary, c);
    let x = virt_view(v, pend, len);
    let xn = commit_virt_view(x, pend, recs, c, len);
    let l2 = onepc_log(cfg, log, pend, t, c);
    assert(onepc_cinv(cfg, si, onepc_dlog(cfg, log, pend, t, c), x, pend, recs, t, c, len));
    assert(cinv_lock_view(x, xn, pend, len) && cinv_write_view(x, xn, pend, recs, c, len));
    let vf = view_after(v, batch);
    assert(vf.lock == xn.lock && vf.write == xn.write);
    lemma_couple_lock_write(cfg, si, xn, vf, replay(l2));
    lemma_view_ok_lock_write(xn, vf);
}

// ---------------------------------------------------------------------------------------------------------------
// for the hosts
// ---------------------------------------------------------------------------------------------------------------

/// The one-phase request's facts hold of its mutations in the order processed (a permutation of the request's).
pub proof fn lemma_onepc_perm(cfg: TCfg, ns: Seq<Mutation>, ms: Seq<Mutation>, perm: Seq<int>, t: int)
    requires permuted(ns, ms, perm), ns.to_multiset() == ms.to_multiset(),
    ensures
        onepc_muts_ok(ns) ==> onepc_muts_ok(ms),
        onepc_req_cover(cfg, ns, t) ==> onepc_req_cover(cfg, ms, t),
{
    if onepc_muts_ok(ns) {
        assert forall|j: int| 0 <= j < ms.len() implies !((#[trigger] ms[j]) is CheckNotExists) && !(ms[j] is SharedLock) by {
            assert(ms[j] == ns[perm[j]]);
        }
    }
    if onepc_req_cover(cfg, ns, t) {
        ns.to_multiset_ensures();
        ms.to_multiset_ensures();
        assert forall|k: int| #[trigger] cfg.c[t].keys.contains(k) implies exists|j: int| 0 <= j < ms.len() && kid((#[trigger] ms[j]).spec_key().0@) == k by {
            let j = choose|j: int| 0 <= j < ns.len() && kid((#[trigger] ns[j]).spec_key().0@) == k;
            assert(ns.contains(ns[j]));
            assert(ms.to_multiset().count(ns[j]) > 0);
            assert(ms.contains(ns[j]));
            let j2 = choose|j2: int| 0 <= j2 < ms.len() && ms[j2] == ns[j];
            assert(kid(ms[j2].spec_key().0@) == k);
        }
    }
}

/// The history of a one-phase write extends the store's.
pub proof fn lemma_onepc_log_extends(cfg: TCfg, log: Seq<Entry>, pend: Seq<(Key, Lock, bool)>, t: int, c: int)
    ensures extends(log, onepc_log(cfg, log, pend, t, c)),
{
    lemma_onepc_plog_extends(cfg, log, pend, t, pend.len() as int);
    let lp = onepc_plog(cfg, log, pend, t, pend.len() as int);
    lemma_action_seg_extends(cfg, lp, decide_label(t, c));
    lemma_extends_trans(log, lp, onepc_dlog(cfg, log, pend, t, c));
    lemma_onepc_clog_extends(cfg, onepc_dlog(cfg, log, pend, t, c), pend, t, c, pend.len() as int);
    lemma_extends_trans(log, onepc_dlog(cfg, log, pend, t, c), onepc_log(cfg, log, pend, t, c));
}

pub proof fn lemma_onepc_plog_extends(cfg: TCfg, log: Seq<Entry>, pend: Seq<(Key, Lock, bool)>, t: int, n: int)
    ensures extends(log, onepc_plog(cfg, log, pend, t, n)),
    decreases n,
{
    if n <= 0 { lemma_extends_refl(log); } else {
        lemma_onepc_plog_extends(cfg, log, pend, t, n - 1);
        let l = onepc_plog(cfg, log, pend, t, n - 1);
        lemma_action_seg_extends(cfg, l, virt_label(pend[n - 1], t));
        lemma_extends_trans(log, l, onepc_plog(cfg, log, pend, t, n));
    }
}

pub proof fn lemma_onepc_clog_extends(cfg: TCfg, log: Seq<Entry>, pend: Seq<(Key, Lock, bool)>, t: int, c: int, n: int)
    ensures extends(log, onepc_clog(cfg, log, pend, t, c, n)),
    decreases n,
{
    if n <= 0 { lemma_extends_refl(log); } else {
        lemma_onepc_clog_extends(cfg, log, pend, t, c, n - 1);
        let l = onepc_clog(cfg, log, pend, t, c, n - 1);
        lemma_action_seg_extends(cfg, l, commit_label(cfg, replay(l), kid(pend[n - 1].0.0@), t, c));
        lemma_extends_trans(log, l, onepc_clog(cfg, log, pend, t, c, n));
    }
}

/// [1PC-4c] No one-phase transaction holds its primary with a minimum: the concurrent host's invariant (an async
/// prewrite is never a one-phase transaction's, the client contract; a one-phase write leaves its primary committed, or
/// classic after a fallback). `prim_not_async` is read off it through the Couple.
pub open spec fn onepc_prims_ok(cfg: TCfg, s: Proj) -> bool {
    forall|t: int| #[trigger] cfg.one_pc.contains(t) && tx_known(cfg, t) && s.locks.dom().contains(cfg.c[t].primary)
        && s.locks[cfg.c[t].primary] == t ==> !s.mins.dom().contains(cfg.c[t].primary)
}

/// The invariant at the projection gives `prim_not_async` at a view coupled with it (the primary hosted here).
pub proof fn lemma_prim_not_async_of(cfg: TCfg, i: int, v: MvccView, s: Proj, t: int)
    requires onepc_prims_ok(cfg, s), couple(cfg, i, v, s), cfg.one_pc.contains(t), tx_known(cfg, t), mine(cfg, i, cfg.c[t].primary),
    ensures prim_not_async(cfg, v, t),
{
    let p = cfg.c[t].primary;
    if lock_at(v, kof(p)) is Some && lock_txn(lock_at(v, kof(p)).unwrap()) == t && lock_at(v, kof(p)).unwrap().use_async_commit {
        assert(s.locks.dom().contains(p) && s.locks[p] == t);
        assert(has_min(cfg, p, lock_at(v, kof(p)).unwrap()));
        assert(s.mins.dom().contains(p));
    }
}

} // verus!
