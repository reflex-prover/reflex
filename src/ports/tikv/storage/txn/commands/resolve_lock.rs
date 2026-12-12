//! Port of TiKV `src/storage/txn/commands/resolve_lock.rs` (pinned: third_party/tikv.lock, v8.5.8).
//! Seeded verbatim by scripts/port_seed_tikv.py (import re-anchoring, dropping the thiserror
//! derive and the declarations of unported modules only); every further edit is logged in
//! docs/ghost-log/tikv/port-audit.md.

// Copyright 2020 TiKV Project Authors. Licensed under Apache-2.0.

// #[PerformanceCriticalPath]
use crate::ports::tikv::shims::collections::HashMap;
use crate::ports::tikv::txn_types::{Key, Lock, TimeStamp};

use crate::ports::tikv::storage::{
    ProcessResult, Snapshot,
    kv::WriteData,
    lock_manager::LockManager,
    mvcc::{
        Error as MvccError, ErrorInner as MvccErrorInner, MAX_TXN_WRITE_SIZE, MvccTxn,
        SnapshotReader,
    },
    txn::{
        Error, ErrorInner, Result, cleanup,
        commands::{
            Command, CommandExt, ReaderWithStats, ReleasedLocks, ResolveLockReadPhase,
            ResponsePolicy, TypedCommand, WriteCommand, WriteContext, WriteResult,
        },
        commit,
    },
};
// [port, T1c] the specifications the contract names
use vstd::prelude::*;
use vstd::std_specs::hash::obeys_key_model;
use crate::ports::tikv::shims::kvproto::kvrpcpb::Context;
use crate::ports::tikv::shims::tikv_util::deadline::Deadline;
use crate::ports::tikv::surface::codec::is_encoded;
use crate::ports::tikv::surface::views::{MvccView, view_ok};
use crate::ports::tikv::surface::couple::{untouched, lemma_untouched_pending, commit_outcome, commit_fits, lemma_commit_keeps_untouched, per_key_cost};
use crate::protocol::TiKV::ghost_log::TCfg; // [T3b-2]
use crate::ports::tikv::surface::abort::{rl_hosted, lemma_rl_hosted_at, cleanup_outcome, lock_consistent, rollback_cost, rollback_fits, resolve_chain, resolve_outcome_at,
    rl_key, rl_txn, rl_cts, rl_old, rl_cost, resolve_keys_cost, lemma_rl_cost_prefix, lemma_cleanup_keeps_untouched};
use crate::ports::tikv::storage::mvcc::ReleasedLock;
use crate::ports::tikv::storage::mvcc::reader::rwf;
use crate::ports::tikv::storage::txn::commands::ContextFacts;
use crate::ports::tikv::txn_types::LockType;

command! {
    /// Resolve locks according to `txn_status`.
    ///
    /// During the GC operation, this should be called to clean up stale locks whose timestamp is
    /// before safe point.
    /// This should follow after a `ResolveLockReadPhase`.
    ResolveLock:
        cmd_ty => (),
        display => {
            "kv::resolve_lock {:?} scan_key({:?}) key_locks({:?})",
            (txn_status, scan_key, key_locks),
        }
        content => {
            /// Maps lock_ts to commit_ts. If a transaction was rolled back, it is mapped to 0.
            ///
            /// For example, let `txn_status` be `{ 100: 101, 102: 0 }`, then it means that the transaction
            /// whose start_ts is 100 was committed with commit_ts `101`, and the transaction whose
            /// start_ts is 102 was rolled back. If there are these keys in the db:
            ///
            /// * "k1", lock_ts = 100
            /// * "k2", lock_ts = 102
            /// * "k3", lock_ts = 104
            /// * "k4", no lock
            ///
            /// Here `"k1"`, `"k2"` and `"k3"` each has a not-yet-committed version, because they have
            /// locks. After calling resolve_lock, `"k1"` will be committed with commit_ts = 101 and `"k2"`
            /// will be rolled back.  `"k3"` will not be affected, because its lock_ts is not contained in
            /// `txn_status`. `"k4"` will not be affected either, because it doesn't have a non-committed
            /// version.
            txn_status: HashMap<TimeStamp, TimeStamp>,
            scan_key: Option<Key>,
            key_locks: Vec<(Key, Lock)>,
        }
        in_heap => {
            txn_status,
            scan_key,
            key_locks,
        }
}

impl CommandExt for ResolveLock {
    ctx!();
    tag!(resolve_lock);
    request_type!(KvResolveLock);
    property!(is_sys_cmd);

    fn write_bytes(&self) -> usize {
        self.key_locks
            .iter()
            .map(|(key, _)| key.as_encoded().len())
            .sum()
    }

    gen_lock!(key_locks: multiple(|(key, _)| key));
}

verus! { // [port, T1c] the resolve, with its certificate: the chain of commits and rollbacks over the locks it was given

broadcast use {vstd::std_specs::hash::group_hash_axioms, vstd::std_specs::hash::axiom_random_state_builds_valid_hashers, crate::ports::hash_wf::group_tables_wf}; // group_tables_wf: [trusted, Verus 0.2026.12] see ports/hash_wf.rs

/// [T1c] `TimeStamp` obeys the hash table's key model (a newtype over `u64` with the derived `Hash` / `Eq`): the
/// assumption vstd asks for a user key type (`trusted.txt`).
pub proof fn axiom_timestamp_key_model()
    ensures obeys_key_model::<TimeStamp>(),
{
    assume(obeys_key_model::<TimeStamp>());
}

/// [T1c] The gate on a resolve (`gate.md` G12): the locks' keys encoded and pairwise distinct; each lock's
/// transaction a TSO one with a status in the map, a commit status above it; the snapshot's state well formed; the
/// two store facts per key; the batch's byte counter has room for every lock. [T4c] A pessimistic lock admitted (G1
/// lifted: the commit removes a stale one with no record, the cleanup rolls it back as a prewrite lock).
/// [T3b-2] The gate's per-lock conjuncts (named so that the gate assembles lock by lock; the one-forall form had
/// become flaky to assemble).
pub open spec fn resolve_gate_at(key_locks: Seq<(Key, Lock)>, statuses: Map<TimeStamp, TimeStamp>, v: MvccView, j: int) -> bool {
    &&& is_encoded(rl_key(key_locks, j))
    &&& rl_txn(key_locks, j).0 > 0 && statuses.contains_key(rl_txn(key_locks, j))
    &&& (rl_cts(statuses, key_locks, j).0 != 0 ==> rl_txn(key_locks, j).0 < rl_cts(statuses, key_locks, j).0)
    // the cleanup's two store facts, for the locks rolled back
    &&& rl_cts(statuses, key_locks, j).0 == 0 ==> lock_consistent(v, rl_key(key_locks, j)) // [T3b-5 step 3c (C)] no overlap premise
}

pub open spec fn resolve_gate(key_locks: Seq<(Key, Lock)>, statuses: Map<TimeStamp, TimeStamp>, v: MvccView) -> bool {
    &&& view_ok(v)
    &&& forall|j: int| 0 <= j < key_locks.len() ==> #[trigger] resolve_gate_at(key_locks, statuses, v, j)
    &&& forall|j: int, j2: int| 0 <= j < j2 < key_locks.len() ==> #[trigger] rl_key(key_locks, j) != #[trigger] rl_key(key_locks, j2)
    &&& resolve_keys_cost(key_locks, statuses, key_locks.len() as int) <= usize::MAX
}

/// [T3b-2] The gate from the stable part's facts (`rl_hosted`) and the two store facts per lock
/// rolled back, assembled lock by lock (the per-lock lemmas; quantified transfers had become flaky).
pub proof fn lemma_resolve_gate_of(cfg: TCfg, i: int, key_locks: Seq<(Key, Lock)>, statuses: Map<TimeStamp, TimeStamp>, v: MvccView)
    requires
        view_ok(v),
        rl_hosted(cfg, i, key_locks, statuses),
        forall|j: int| 0 <= j < key_locks.len() && rl_cts(statuses, key_locks, j).0 == 0 ==>
            lock_consistent(v, #[trigger] rl_key(key_locks, j)),
        resolve_keys_cost(key_locks, statuses, key_locks.len() as int) <= usize::MAX,
    ensures resolve_gate(key_locks, statuses, v),
{
    assert forall|j: int| 0 <= j < key_locks.len() implies #[trigger] resolve_gate_at(key_locks, statuses, v, j) by {
        lemma_rl_hosted_at(cfg, i, key_locks, statuses, j);
        if rl_cts(statuses, key_locks, j).0 == 0 {
            assert(lock_consistent(v, rl_key(key_locks, j)));
        }
    }
    assert forall|j: int, j2: int| 0 <= j < j2 < key_locks.len() implies #[trigger] rl_key(key_locks, j) != #[trigger] rl_key(key_locks, j2) by {}
}

/// [T3b-2] One lock's gate facts.
pub proof fn lemma_resolve_gate_at(key_locks: Seq<(Key, Lock)>, statuses: Map<TimeStamp, TimeStamp>, v: MvccView, j: int)
    requires resolve_gate(key_locks, statuses, v), 0 <= j < key_locks.len(),
    ensures
        is_encoded(rl_key(key_locks, j)),
        rl_txn(key_locks, j).0 > 0,
        statuses.contains_key(rl_txn(key_locks, j)),
        rl_cts(statuses, key_locks, j).0 != 0 ==> rl_txn(key_locks, j).0 < rl_cts(statuses, key_locks, j).0,
        rl_cts(statuses, key_locks, j).0 == 0 ==> lock_consistent(v, rl_key(key_locks, j)),
{
    assert(resolve_gate_at(key_locks, statuses, v, j));
}

/// [T1c] The status cache's entries a resolve reports: each a commit the chain performed.
pub open spec fn known_ok(known: Seq<(TimeStamp, TimeStamp)>, key_locks: Seq<(Key, Lock)>, statuses: Map<TimeStamp, TimeStamp>, done: int) -> bool {
    forall|p: (TimeStamp, TimeStamp)| #[trigger] known.contains(p) ==>
        exists|j: int| 0 <= j < done && p == (#[trigger] rl_txn(key_locks, j), rl_cts(statuses, key_locks, j)) && rl_cts(statuses, key_locks, j).0 != 0
}

/// [port, T1c, T9-call] `known_txn_status.sort(); known_txn_status.dedup();`: the entries as a set are unchanged
/// (vstd has no specification for `sort` / `dedup`).
#[verifier::external_body]
fn sort_dedup_known(v: &mut Vec<(TimeStamp, TimeStamp)>)
    ensures v@.to_set() == old(v)@.to_set()
{
    v.sort();
    v.dedup();
}

/// [port, T1c, T9-call] the continuation (`ResolveLockReadPhase`, a `Command`: a host type) built as a process result.
#[verifier::external_body]
fn next_read_phase(ctx: Context, deadline: Deadline, txn_status: HashMap<TimeStamp, TimeStamp>, scan_key: Option<Key>) -> ProcessResult {
    let next_cmd = ResolveLockReadPhase {
        ctx,
        deadline,
        txn_status,
        scan_key,
    };
    ProcessResult::NextCommand {
        cmd: Command::ResolveLockReadPhase(next_cmd),
    }
}

impl<S: Snapshot, L: LockManager> WriteCommand<S, L> for ResolveLock {
    open spec fn gate(&self, snapshot: S, ctx: ContextFacts) -> bool { resolve_gate(self.key_locks@, self.txn_status@, snapshot.mvcc_view()) }

    /// The certificate (`coupling.md` §3, ResolveLock): the batch is the chain over a prefix of the locks (the command
    /// stops when the batch is large; the rest goes to the next read phase), each lock committed at its status or
    /// rolled back; the status cache learns commits the chain performed.
    open spec fn cert(&self, snapshot: S, r: Result<WriteResult>) -> bool {
        r is Ok ==> {
            let wr = r.unwrap();
            &&& exists|done: int, states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>|
                #[trigger] resolve_chain(snapshot.mvcc_view(), self.key_locks@, self.txn_status@, states, outs, done)
                && wr.to_be_write.modifies@ == states.last().modifies@
                && known_ok(wr.known_txn_status@, self.key_locks@, self.txn_status@, done)
                // [T2-3d] a request within the write-size bound resolves every lock and chains no read phase
                && (resolve_keys_cost(self.key_locks@, self.txn_status@, self.key_locks@.len() as int) < MAX_TXN_WRITE_SIZE as int
                    ==> done == self.key_locks@.len() && (self.scan_key is None ==> wr.pr == ProcessResult::Res))
            &&& wr.new_acquired_locks@.len() == 0 // [T2-3d] no pessimistic lock acquired (the scheduler's finish reads it)
        }
    }

    fn process_write(mut self, snapshot: S, context: WriteContext<'_, L>) -> (r: Result<WriteResult>) {
        let ghost v = snapshot.mvcc_view();
        let ghost kl = self.key_locks@;
        let ghost st = self.txn_status@;
        proof { axiom_timestamp_key_model(); }
        let (ctx, txn_status, key_locks) = (self.ctx, self.txn_status, self.key_locks);

        let mut txn = MvccTxn::new(TimeStamp::zero(), context.concurrency_manager);
        let mut reader = ReaderWithStats::new(
            SnapshotReader::new_with_ctx(TimeStamp::zero(), snapshot, &ctx),
            context.statistics,
        );

        // [port, T2-3d, T3] `self.scan_key.take()` as a move of the field (`self` is owned): the request's scan key stays
        // readable in the specification (set on a continuation of a read phase; the host admits fresh requests)
        let mut scan_key = self.scan_key;
        let rows = key_locks.len();
        let mut released_locks = ReleasedLocks::new();
        let mut known_txn_status = vec![];
        // [port, T1c, T3] `for (current_key, current_lock) in key_locks { .. break; }` as an index loop with
        // invariants (the pair borrowed from the vector, the key cloned), the `break` as a flag in the loop condition;
        // the status read from the map once into a `let`; the reader reached as `&mut reader.reader` (T9-call)
        let ghost mut states: Seq<MvccTxn> = seq![txn];
        let ghost mut outs: Seq<Option<ReleasedLock>> = Seq::empty();
        let mut idx: usize = 0;
        let mut broke = false;
        while idx < key_locks.len() && !broke
            invariant
                idx <= kl.len(), kl == key_locks@, st == txn_status@,
                resolve_gate(kl, st, v), obeys_key_model::<TimeStamp>(),
                rwf(reader.reader.reader), reader.reader.reader.snapshot.mvcc_view() == v,
                txn.locks_for_1pc@.len() == 0, txn.new_locks@.len() == 0,
                states.len() == idx + 1, outs.len() == idx,
                states[0].modifies@.len() == 0,
                states.last() == txn,
                forall|j: int| 0 <= j < idx ==> #[trigger] resolve_outcome_at(v, kl, st, states, outs, j),
                forall|j: int| idx <= j < kl.len() ==> untouched(txn.modifies@, #[trigger] rl_key(kl, j)),
                txn.write_size <= resolve_keys_cost(kl, st, idx as int),
                known_ok(known_txn_status@, kl, st, idx as int),
                broke ==> scan_key is Some,
                // [T2-3d] the break happens only past the write-size bound; without it the scan key stays unset
                !broke ==> scan_key == self.scan_key,
                broke ==> MAX_TXN_WRITE_SIZE as int <= resolve_keys_cost(kl, st, idx as int),
            decreases kl.len() - idx + (if broke { 0int } else { 1int }),
        {
            // [port, T1c, T3] `let (current_key, current_lock) = &key_locks[idx];`: the pair's components borrowed
            // separately (the verifier reads the vector's element, not a destructured reference)
            let current_key = &key_locks[idx].0;
            let current_lock = &key_locks[idx].1;
            // No special casing for shared locks here, `cleanup` and `commit` will handle
            // them.
            txn.start_ts = current_lock.ts;
            reader.reader.start_ts = current_lock.ts;
            proof {
                lemma_resolve_gate_at(kl, st, v, idx as int); // [T3b-2] this lock's gate facts
                assert(rl_key(kl, idx as int) == current_key.0@);
                assert(rl_txn(kl, idx as int) == current_lock.ts);
                assert(st.contains_key(current_lock.ts));
            }
            let commit_ts = *txn_status
                .get(&current_lock.ts)
                .expect("txn status not found");
            // [port, T1c, T3] the key cloned once before the branch (both arms clone it): the proof names the copy
            let ck = current_key.clone();
            proof {
                assert(commit_ts == st[current_lock.ts]);
                assert(commit_ts == rl_cts(st, kl, idx as int));
                assert(ck.0@ == rl_key(kl, idx as int));
                assert(untouched(txn.modifies@, ck.0@));
                lemma_untouched_pending(txn.modifies@, ck);
                if commit_ts.0 == 0 {
                    assert(rl_cts(st, kl, idx as int).0 == 0);
                    assert(lock_consistent(v, ck.0@));
                }
                lemma_rl_cost_prefix(kl, st, idx as int + 1, kl.len() as int);
                if commit_ts.0 != 0 { assert(commit_fits(txn, current_key.0@)); } else { assert(rollback_fits(txn, current_key.0@)); }
            }
            let ghost txn_before = txn;
            proof { assert(txn_before == rl_old(kl, states, idx as int)); }

            let released = if commit_ts.is_zero() {
                cleanup(
                    &mut txn,
                    &mut reader.reader,
                    ck,
                    TimeStamp::zero(),
                    false,
                )?
            } else if commit_ts > current_lock.ts {
                // Continue to resolve locks if the not found committed locks are pessimistic
                // type. They could be left if the transaction is finally committed and
                // pessimistic conflict retry happens during execution.
                match commit(&mut txn, &mut reader.reader, ck, commit_ts) {
                    Ok(res) => {
                        let ghost known_before = known_txn_status@;
                        known_txn_status.push((current_lock.ts, commit_ts));
                        proof {
                            assert forall|p: (TimeStamp, TimeStamp)| #[trigger] known_txn_status@.contains(p) implies
                                exists|j: int| 0 <= j < idx + 1 && p == (#[trigger] rl_txn(kl, j), rl_cts(st, kl, j)) && rl_cts(st, kl, j).0 != 0 by {
                                if p == (current_lock.ts, commit_ts) {
                                    assert(p == (rl_txn(kl, idx as int), rl_cts(st, kl, idx as int)));
                                } else {
                                    assert(known_before.contains(p));
                                }
                            }
                            assert(known_ok(known_txn_status@, kl, st, idx as int + 1));
                        }
                        res
                    }
                    Err(MvccError(deref!(MvccErrorInner::TxnLockNotFound { .. })))
                        if current_lock.is_pessimistic_lock() =>
                    {
                        None
                    }
                    Err(err) => return Err(err.into()),
                }
            } else {
                return Err(Error::from(ErrorInner::InvalidTxnTso {
                    start_ts: current_lock.ts,
                    commit_ts,
                }));
            };
            proof {
                let states0 = states;
                let outs0 = outs;
                states = states.push(txn);
                outs = outs.push(released);
                assert(rl_key(kl, idx as int) == ck.0@ && rl_txn(kl, idx as int) == current_lock.ts && rl_cts(st, kl, idx as int) == commit_ts);
                if commit_ts.0 != 0 {
                    // [T4c] or the stale pessimistic lock already gone: nothing written
                    assert(commit_outcome(v, ck.0@, current_lock.ts, commit_ts, txn_before, txn, released)
                        || (current_lock.lock_type == LockType::Pessimistic && released is None && txn == txn_before));
                } else {
                    assert(cleanup_outcome(v, ck.0@, current_lock.ts, false, txn_before, txn, released));
                }
                assert(resolve_outcome_at(v, kl, st, states, outs, idx as int));
                assert forall|j: int| 0 <= j < idx + 1 implies #[trigger] resolve_outcome_at(v, kl, st, states, outs, j) by {
                    if j < idx {
                        assert(resolve_outcome_at(v, kl, st, states0, outs0, j));
                        assert(states[j] == states0[j] && states[j + 1] == states0[j + 1] && outs[j] == outs0[j]);
                    }
                }
                assert forall|j: int| idx + 1 <= j < kl.len() implies untouched(txn.modifies@, #[trigger] rl_key(kl, j)) by {
                    if commit_ts.0 != 0 {
                        if released is Some {
                            if crate::ports::tikv::surface::couple::is_pess_lock(crate::ports::tikv::surface::views::lock_at(v, ck.0@).unwrap()) {
                                // [T4c] a stale pessimistic lock: the unlock alone
                                crate::ports::tikv::surface::couple::lemma_unlock_keeps_untouched(txn_before, txn, ck.0@, rl_key(kl, j));
                            } else {
                                lemma_commit_keeps_untouched(txn_before.modifies@, txn.modifies@, ck.0@, commit_ts.0 as int, rl_key(kl, j));
                            }
                        }
                    } else {
                        lemma_cleanup_keeps_untouched(v, ck.0@, current_lock.ts, false, txn_before, txn, released, rl_key(kl, j));
                    }
                }
            }
            released_locks.push(released);

            if txn.write_size() >= MAX_TXN_WRITE_SIZE {
                scan_key = Some(current_key.clone());
                broke = true;
            }
            idx += 1;
        }
        let ghost done = idx as int;
        proof {
            // [T2-3d] within the bound: no break, every lock resolved
            lemma_rl_cost_prefix(kl, st, done, kl.len() as int);
            if resolve_keys_cost(kl, st, kl.len() as int) < MAX_TXN_WRITE_SIZE as int { assert(!broke); assert(done == kl.len()); }
        }
        let ghost known0 = known_txn_status@;

        sort_dedup_known(&mut known_txn_status);
        proof {
            assert forall|p: (TimeStamp, TimeStamp)| #[trigger] known_txn_status@.contains(p) implies
                exists|j: int| 0 <= j < done && p == (#[trigger] rl_txn(kl, j), rl_cts(st, kl, j)) && rl_cts(st, kl, j).0 != 0 by {
                assert(known_txn_status@.to_set().contains(p));
                assert(known0.to_set().contains(p));
                assert(known0.contains(p));
            }
            assert(known_ok(known_txn_status@, kl, st, done));
        }

        let pr = if scan_key.is_none() {
            ProcessResult::Res
        } else {
            next_read_phase(ctx.clone(), self.deadline, txn_status, scan_key)
        };
        let new_acquired_locks = txn.take_new_locks();
        let mut write_data = WriteData::from_modifies(txn.into_modifies());
        write_data.set_allowed_on_disk_almost_full();
        let ghost known_final = known_txn_status@;
        // [port, T1c, T3] the result bound to `wr` before `Ok(..)`: the certificate is asserted of it
        let wr = WriteResult {
            ctx,
            to_be_write: write_data,
            rows,
            pr,
            lock_info: vec![],
            released_locks,
            new_acquired_locks,
            lock_guards: vec![],
            response_policy: ResponsePolicy::OnApplied,
            known_txn_status,
        };
        proof {
            assert(resolve_chain(v, kl, st, states, outs, done));
            assert(resolve_chain(snapshot.mvcc_view(), self.key_locks@, self.txn_status@, states, outs, done));
            assert(wr.to_be_write.modifies@ == states.last().modifies@);
            assert(wr.known_txn_status@ == known_final);
            assert(known_ok(known_final, kl, st, done));
            assert(known_ok(wr.known_txn_status@, self.key_locks@, self.txn_status@, done));
            assert(wr.new_acquired_locks@.len() == 0);
            assert(resolve_keys_cost(kl, st, kl.len() as int) < MAX_TXN_WRITE_SIZE as int ==> done == kl.len() && (self.scan_key is None ==> wr.pr == ProcessResult::Res));
            assert(exists|d2: int, s2: Seq<MvccTxn>, o2: Seq<Option<ReleasedLock>>|
                #[trigger] resolve_chain(snapshot.mvcc_view(), self.key_locks@, self.txn_status@, s2, o2, d2)
                && wr.to_be_write.modifies@ == s2.last().modifies@
                && known_ok(wr.known_txn_status@, self.key_locks@, self.txn_status@, d2)
                && (resolve_keys_cost(self.key_locks@, self.txn_status@, self.key_locks@.len() as int) < MAX_TXN_WRITE_SIZE as int
                    ==> d2 == self.key_locks@.len() && (self.scan_key is None ==> wr.pr == ProcessResult::Res)));
            assert(<ResolveLock as WriteCommand<S, L>>::cert(&self, snapshot, Ok(wr)));
        }
        Ok(wr)
    }
}

} // verus!

// To resolve a key, the write size is about 100~150 bytes, depending on key and
// value length. The write batch will be around 32KB if we scan 256 keys each
// time.
pub const RESOLVE_LOCK_BATCH_SIZE: usize = 256;

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use crate::ports::tikv::shims::concurrency_manager::ConcurrencyManager;
    use crate::ports::tikv::shims::kvproto::kvrpcpb::Context;
    use crate::ports::tikv::shims::tikv_util::deadline::Deadline;

    use super::*;
    use crate::ports::tikv::storage::{
        TestEngineBuilder,
        kv::Engine,
        lock_manager::MockLockManager,
        mvcc::tests::{
            must_get_commit_ts, must_get_rollback_ts, must_load_shared_lock, must_unlocked, write,
        },
        txn::{
            commands::{WriteCommand, WriteContext},
            scheduler::DEFAULT_EXECUTION_DURATION_LIMIT,
            tests::{must_acquire_shared_pessimistic_lock, must_shared_prewrite_lock},
            txn_status_cache::TxnStatusCache,
        },
    };

    fn run_resolve_lock<E: Engine>(
        engine: &mut E,
        txn_status: HashMap<TimeStamp, TimeStamp>,
        key_locks: Vec<(Key, Lock)>,
    ) {
        let ctx = Context::default();
        let snapshot = engine.snapshot(Default::default()).unwrap();
        let cm = ConcurrencyManager::new(TimeStamp::new(100));
        let command = ResolveLock {
            ctx: ctx.clone(),
            txn_status,
            scan_key: None,
            key_locks,
            deadline: Deadline::from_now(DEFAULT_EXECUTION_DURATION_LIMIT),
        };
        let lock_mgr = MockLockManager::new();
        let write_context = WriteContext {
            lock_mgr: &lock_mgr,
            concurrency_manager: cm,
            extra_op: Default::default(),
            statistics: &mut Default::default(),
            async_apply_prewrite: false,
            raw_ext: None,
            txn_status_cache: Arc::new(TxnStatusCache::new_for_test()),
        };
        let result = command.process_write(snapshot, write_context).unwrap();
        write(engine, &ctx, result.to_be_write.modifies);
    }

    /// This test demonstrates a bug where resolving multiple sub-locks from the
    /// same SharedLocks in a single batch results in incorrect behavior.
    ///
    /// The bug occurs because:
    /// 1. ResolveLockReadPhase flattens SharedLocks into individual (Key, Lock)
    ///    pairs
    /// 2. ResolveLock processes each pair in a loop using the SAME snapshot
    /// 3. Each iteration reads the ORIGINAL SharedLocks (all sub-locks present)
    /// 4. Each iteration removes ONE sub-lock and writes the remaining
    /// 5. Since the snapshot doesn't see pending writes, each iteration
    ///    overwrites the previous one
    /// 6. The LAST write wins, leaving incorrect locks
    ///
    /// Example:
    /// - SharedLocks on key: [ts=10, ts=20], both need rollback
    /// - Iteration 1: reads [10,20], removes 10, writes [20]
    /// - Iteration 2: reads [10,20] (same snapshot!), removes 20, writes [10]
    /// - Final result: [10] (should be empty!)
    #[test]
    fn test_resolve_multiple_shared_locks_same_key() {
        let mut engine = TestEngineBuilder::new().build().unwrap();
        let key = b"shared-resolve-key";
        let pk1 = b"pk1";
        let pk2 = b"pk2";

        // Create SharedLocks with two sub-locks: ts=10 and ts=20
        must_acquire_shared_pessimistic_lock(&mut engine, key, pk1, 10, 15, 3000);
        must_shared_prewrite_lock(&mut engine, key, pk1, 10, 15);
        must_acquire_shared_pessimistic_lock(&mut engine, key, pk2, 20, 25, 3000);
        must_shared_prewrite_lock(&mut engine, key, pk2, 20, 25);

        // Load the SharedLocks to get the Lock structures
        let snapshot = engine.snapshot(Default::default()).unwrap();
        let mut reader = crate::ports::tikv::storage::mvcc::MvccReader::new(snapshot, None, true);
        let lock_or_shared = reader.load_lock(&Key::from_raw(key)).unwrap().unwrap();
        let mut shared_locks = match lock_or_shared {
            crate::ports::tikv::shims::tikv_util::Either::Right(sl) => sl,
            _ => panic!("expected SharedLocks"),
        };
        assert_eq!(shared_locks.len(), 2);

        // Extract individual locks (simulating what ResolveLockReadPhase does)
        let lock1 = shared_locks.get_lock(&10.into()).unwrap().unwrap().clone();
        let lock2 = shared_locks.get_lock(&20.into()).unwrap().unwrap().clone();

        // Build txn_status: rollback both transactions
        let mut txn_status = HashMap::default();
        txn_status.insert(10.into(), 0.into()); // rollback ts=10
        txn_status.insert(20.into(), 0.into()); // rollback ts=20

        // Simulate what happens when ResolveLock processes both locks from the
        // same SharedLocks in a single batch. The key_locks contains the same
        // key twice with different locks.
        let key_locks = vec![(Key::from_raw(key), lock1), (Key::from_raw(key), lock2)];

        run_resolve_lock(&mut engine, txn_status, key_locks);

        // Both transactions should have rollback records
        must_get_rollback_ts(&mut engine, key, 10);
        must_get_rollback_ts(&mut engine, key, 20);

        // After resolving both locks, the key should be unlocked (no locks
        // remaining).
        must_unlocked(&mut engine, key);
    }

    #[test]
    fn test_resolve_shared_locks_same_key_mixed_commit_and_rollback() {
        let mut engine = TestEngineBuilder::new().build().unwrap();
        let key = b"shared-resolve-mixed";
        let pk1 = b"pk1";
        let pk2 = b"pk2";
        let pk3 = b"pk3";

        // Construct one key with three shared sub-locks.
        must_acquire_shared_pessimistic_lock(&mut engine, key, pk1, 10, 15, 3000);
        must_shared_prewrite_lock(&mut engine, key, pk1, 10, 15);
        must_acquire_shared_pessimistic_lock(&mut engine, key, pk2, 20, 25, 3000);
        must_shared_prewrite_lock(&mut engine, key, pk2, 20, 25);
        must_acquire_shared_pessimistic_lock(&mut engine, key, pk3, 30, 35, 3000);
        must_shared_prewrite_lock(&mut engine, key, pk3, 30, 35);

        let mut shared_locks = must_load_shared_lock(&mut engine, key);
        assert_eq!(shared_locks.len(), 3);
        let lock10 = shared_locks.get_lock(&10.into()).unwrap().unwrap().clone();
        let lock20 = shared_locks.get_lock(&20.into()).unwrap().unwrap().clone();

        // Resolve mixed statuses in one batch on the same key.
        let mut txn_status = HashMap::default();
        txn_status.insert(10.into(), 0.into()); // rollback
        txn_status.insert(20.into(), 25.into()); // commit
        let key_locks = vec![(Key::from_raw(key), lock10), (Key::from_raw(key), lock20)];
        run_resolve_lock(&mut engine, txn_status, key_locks);

        must_get_rollback_ts(&mut engine, key, 10);
        must_get_commit_ts(&mut engine, key, 20, 25);

        // The unresolved sibling sub-lock must remain after the mixed batch.
        shared_locks = must_load_shared_lock(&mut engine, key);
        assert_eq!(shared_locks.len(), 1);
        assert!(shared_locks.get_lock(&10.into()).unwrap().is_none());
        assert!(shared_locks.get_lock(&20.into()).unwrap().is_none());
        let lock30 = shared_locks.get_lock(&30.into()).unwrap().unwrap().clone();

        // Resolve the final sub-lock and ensure key is fully unlocked.
        let mut txn_status = HashMap::default();
        txn_status.insert(30.into(), 0.into());
        run_resolve_lock(&mut engine, txn_status, vec![(Key::from_raw(key), lock30)]);

        must_get_rollback_ts(&mut engine, key, 30);
        must_unlocked(&mut engine, key);
    }
}
