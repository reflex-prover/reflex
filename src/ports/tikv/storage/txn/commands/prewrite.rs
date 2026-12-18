//! Port of TiKV `src/storage/txn/commands/prewrite.rs` (pinned: third_party/tikv.lock, v8.5.8).
//! Seeded verbatim by scripts/port_seed_tikv.py (import re-anchoring, dropping the thiserror
//! derive and the declarations of unported modules only); every further edit is logged in
//! docs/ghost-log/tikv/port-audit.md.

// Copyright 2020 TiKV Project Authors. Licensed under Apache-2.0.

// #[PerformanceCriticalPath]
//! Functionality for handling optimistic and pessimistic prewrites. These are
//! separate commands (although maybe they shouldn't be since there is only one
//! protobuf), but handling of the commands is similar. We therefore have a
//! single type (Prewriter) to handle both kinds of prewrite.

use std::mem;
use vstd::prelude::*;
use crate::ports::tikv::surface::codec::{is_encoded, with_ts, lex_lt, axiom_with_ts, axiom_with_ts_prefix, axiom_with_ts_order_same,
    axiom_with_ts_order_diff, axiom_lex_lt_order, axiom_lex_lt_trans};
use crate::ports::tikv::surface::views::{MvccView, view_ok, has_version, lock_at, cf_of, TTL_BOUND};
use crate::ports::tikv::surface::couple::{untouched, concerns};
use crate::ports::tikv::surface::host_types::features_enabled;
use crate::ports::tikv::storage::mvcc::reader::rwf;
use crate::ports::tikv::storage::mvcc::Result as MvccResult;
use crate::ports::tikv::storage::kv::Modify;
use crate::ports::tikv::storage::txn::actions::prewrite::{prewrite_step, prewrite_fits, lock_cost, lock_batch, lock_type_of,
    sec_bytes_opt, sec_bytes_arg, secs, lock_batch_async, too_large, prewrite_facts, prewrite_cost}; // [T3b-2]
use crate::ports::tikv::storage::txn::actions::prewrite::{prewrite_step_1pc, value_batch, pending_1pc, lock_shape_1pc, long_value, value_cost}; // [1PC-2]
use crate::ports::tikv::surface::codec::{write_of, axiom_write_bytes_len, axiom_lock_bytes_len, lock_bytes_len, short_len, rb_bytes, LOCK_BYTES_OVERHEAD, WRITE_BYTES_OVERHEAD}; // [1PC-2]
use crate::ports::tikv::surface::couple::{commit_record, write_type_of_lock}; // [1PC-2]
use crate::ports::tikv::surface::views::{write_matches, rb_marked}; // [1PC-2]
use crate::ports::tikv::txn_types::Lock; // [1PC-2]
use crate::ports::tikv::storage::kv::cf_size; // [1PC-2]
use crate::ports::tikv::surface::codec::{lemma_sec_bytes_nonneg, enc_key, lock_of, sec_bytes}; // [T3b-2]
use crate::ports::tikv::shims::concurrency_manager::KeyHandleGuard; // [T3b-2]
use crate::ports::tikv::storage::txn::commands::ContextFacts;
use crate::ports::tikv::txn_types::{OldValue, LockType, Value};
use crate::ports::tikv::shims::engine_traits::{CF_LOCK, CF_DEFAULT};
use crate::ports::tikv::shims::engine_traits::CF_WRITE;
use crate::ports::tikv::shims::kvproto::kvrpcpb::{
    AssertionLevel, ExtraOp, PrewriteRequestForUpdateTsConstraint,
    PrewriteRequestPessimisticAction::{self, *},
};
use crate::ports::tikv::storage::kv::SnapshotExt;
use crate::ports::tikv::txn_types::{
    Key, Mutation, OldValues, TimeStamp, TxnExtra, Write, WriteType, insert_old_value_if_resolved,
};

use super::ReaderWithStats;
use crate::ports::tikv::storage::{
    Context, Error as StorageError, ProcessResult, Snapshot,
    kv::WriteData,
    lock_manager::LockManager,
    mvcc::{
        Error as MvccError, ErrorInner as MvccErrorInner, MvccTxn, SnapshotReader,
        has_data_in_range, metrics::*,
    },
    txn::{
        Error, ErrorInner, Result,
        actions::{
            common::check_committed_record_on_err,
            prewrite::{CommitKind, TransactionKind, TransactionProperties, prewrite},
        },
        commands::{
            Command, CommandExt, ReleasedLocks, ResponsePolicy, TypedCommand, WriteCommand,
            WriteContext, WriteResult,
        },
    },
    types::PrewriteResult,
};

verus! { // [port, T-slice] read by the verified forward scan
pub(crate) const FORWARD_MIN_MUTATIONS_NUM: usize = 12;
} // verus!

command! {
    /// The prewrite phase of a transaction. The first phase of 2PC.
    ///
    /// This prepares the system to commit the transaction. Later a [`Commit`](Command::Commit)
    /// or a [`Rollback`](Command::Rollback) should follow.
    Prewrite:
        cmd_ty => PrewriteResult,
        content => {
            /// The set of mutations to apply.
            mutations: Vec<Mutation>,
            /// The primary lock. Secondary locks (from `mutations`) will refer to the primary lock.
            primary: Vec<u8>,
            /// The transaction timestamp.
            start_ts: TimeStamp,
            lock_ttl: u64,
            skip_constraint_check: bool,
            /// How many keys this transaction involved.
            txn_size: u64,
            min_commit_ts: TimeStamp,
            /// Limits the maximum value of commit ts of async commit and 1PC, which can be used to
            /// avoid inconsistency with schema change.
            max_commit_ts: TimeStamp,
            /// All secondary keys in the whole transaction (i.e., as sent to all nodes, not only
            /// this node). Only present if using async commit.
            secondary_keys: Option<Vec<Vec<u8>>>,
            /// When the transaction involves only one region, it's possible to commit the
            /// transaction directly with 1PC protocol.
            try_one_pc: bool,
            /// Controls how strict the assertions should be.
            /// Assertions is a mechanism to check the constraint on the previous version of data
            /// that must be satisfied as long as data is consistent.
            assertion_level: AssertionLevel,
        }
        in_heap => {
            primary, mutations,
        }
}

impl std::fmt::Display for Prewrite {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "kv::command::prewrite mutations({:?}) primary({:?}) secondary_len({:?})@ {} {} {} {} {} {} {} {:?} | {:?}",
            self.mutations,
            crate::ports::tikv::shims::log_wrappers::Value::key(self.primary.as_slice()),
            self.secondary_keys.as_ref().map(|sk| sk.len()),
            self.start_ts,
            self.lock_ttl,
            self.skip_constraint_check,
            self.txn_size,
            self.min_commit_ts,
            self.max_commit_ts,
            self.try_one_pc,
            self.assertion_level,
            self.ctx,
        )
    }
}

impl std::fmt::Debug for Prewrite {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self)
    }
}

impl Prewrite {
    #[cfg(test)]
    pub fn with_defaults(
        mutations: Vec<Mutation>,
        primary: Vec<u8>,
        start_ts: TimeStamp,
    ) -> TypedCommand<PrewriteResult> {
        Prewrite::new(
            mutations,
            primary,
            start_ts,
            0,
            false,
            0,
            TimeStamp::default(),
            TimeStamp::default(),
            None,
            false,
            AssertionLevel::Off,
            Context::default(),
        )
    }

    #[cfg(test)]
    pub fn with_1pc(
        mutations: Vec<Mutation>,
        primary: Vec<u8>,
        start_ts: TimeStamp,
        max_commit_ts: TimeStamp,
    ) -> TypedCommand<PrewriteResult> {
        Prewrite::new(
            mutations,
            primary,
            start_ts,
            0,
            false,
            0,
            TimeStamp::default(),
            max_commit_ts,
            None,
            true,
            AssertionLevel::Off,
            Context::default(),
        )
    }

    #[cfg(test)]
    pub fn with_lock_ttl(
        mutations: Vec<Mutation>,
        primary: Vec<u8>,
        start_ts: TimeStamp,
        lock_ttl: u64,
    ) -> TypedCommand<PrewriteResult> {
        Prewrite::new(
            mutations,
            primary,
            start_ts,
            lock_ttl,
            false,
            0,
            TimeStamp::default(),
            TimeStamp::default(),
            None,
            false,
            AssertionLevel::Off,
            Context::default(),
        )
    }

    pub fn with_context(
        mutations: Vec<Mutation>,
        primary: Vec<u8>,
        start_ts: TimeStamp,
        ctx: Context,
    ) -> TypedCommand<PrewriteResult> {
        Prewrite::new(
            mutations,
            primary,
            start_ts,
            0,
            false,
            0,
            TimeStamp::default(),
            TimeStamp::default(),
            None,
            false,
            AssertionLevel::Off,
            ctx,
        )
    }

}

verus! { // [port, T-slice] the optimistic prewrite command, with its certificate

/// [port, T-slice, T9-call] `OldValues::default()`: an empty map (a `HashMap` behind a type alias; vstd's spec needs
/// the key model)
#[verifier::external_body]
fn old_values_default() -> OldValues {
    OldValues::default()
}

impl Prewrite {
    /// The prewriter a request becomes, as the specifications see it (its old values are whatever `into_prewriter` makes).
    pub open spec fn spec_prewriter(&self, old_values: OldValues) -> Prewriter<Optimistic> {
        Prewriter {
            kind: Optimistic { skip_constraint_check: self.skip_constraint_check },
            mutations: self.mutations, start_ts: self.start_ts, lock_ttl: self.lock_ttl, txn_size: self.txn_size,
            try_one_pc: self.try_one_pc, min_commit_ts: self.min_commit_ts, max_commit_ts: self.max_commit_ts,
            primary: self.primary, secondary_keys: self.secondary_keys, assertion_level: self.assertion_level,
            ctx: self.ctx, old_values,
        }
    }

    // [port, T-slice, T9-syntax] moved out of the `impl Prewrite` above into this `verus!` block (the constructors
    // there are test helpers); the body is the original
    fn into_prewriter(self) -> (r: Prewriter<Optimistic>)
        ensures r == self.spec_prewriter(r.old_values)
    {
        Prewriter {
            kind: Optimistic {
                skip_constraint_check: self.skip_constraint_check,
            },
            mutations: self.mutations,
            start_ts: self.start_ts,
            lock_ttl: self.lock_ttl,
            txn_size: self.txn_size,
            try_one_pc: self.try_one_pc,
            min_commit_ts: self.min_commit_ts,
            max_commit_ts: self.max_commit_ts,

            primary: self.primary,
            secondary_keys: self.secondary_keys,

            assertion_level: self.assertion_level,

            ctx: self.ctx,
            old_values: old_values_default(), // [port, T-slice, T9-call] `OldValues::default()`
        }
    }
}

} // verus!
impl CommandExt for Prewrite {
    ctx!();
    tag!(prewrite);
    request_type!(KvPrewrite);
    ts!(start_ts);

    fn write_bytes(&self) -> usize {
        let mut bytes = 0;
        for m in &self.mutations {
            match *m {
                Mutation::Put((ref key, ref value), _)
                | Mutation::Insert((ref key, ref value), _) => {
                    bytes += key.as_encoded().len();
                    bytes += value.len();
                }
                Mutation::Delete(ref key, _)
                | Mutation::Lock(ref key, _)
                | Mutation::SharedLock(ref key, _) => {
                    bytes += key.as_encoded().len();
                }
                Mutation::CheckNotExists(..) => (),
            }
        }
        bytes
    }

    gen_lock!(mutations: multiple(|x| x.key()));
}

verus! {
impl<S: Snapshot, L: LockManager> WriteCommand<S, L> for Prewrite {
    open spec fn gate(&self, snapshot: S, ctx: ContextFacts) -> bool {
        prewriter_gate(self.spec_prewriter(arbitrary()), snapshot.mvcc_view(), ctx)
    }

    /// The certificate (`coupling.md` §3, Prewrite): the batch is empty (a key was locked, or the transaction turned
    /// out committed already: the completion without a write), or it is the chain of the mutations' outcomes in the
    /// order processed (a permutation of the request's: the forward scan sorts them).
    open spec fn cert(&self, snapshot: S, r: Result<WriteResult>) -> bool {
        prewriter_cert(self.spec_prewriter(arbitrary()), snapshot.mvcc_view(), r)
    }

    fn process_write(self, snapshot: S, context: WriteContext<'_, L>) -> (r: Result<WriteResult>) {
        let ghost v = snapshot.mvcc_view();
        let ghost p0 = self;
        let pw = self.into_prewriter();
        let ghost pw0 = pw; // [1PC-2] the prewriter as handed over (read after the move, in the proof)
        proof { assert(prewriter_gate(pw, v, context.facts())); }
        let r = pw.process_write(snapshot, context);
        proof {
            let p1 = p0.spec_prewriter(arbitrary());
            assert(p1.start_ts == pw.start_ts && p1.primary == pw.primary && p1.lock_ttl == pw.lock_ttl && p1.txn_size == pw.txn_size
                && p1.min_commit_ts == pw.min_commit_ts && p1.ctx == pw.ctx && p1.mutations == pw.mutations && p1.secondary_keys == pw.secondary_keys
                && p1.try_one_pc == pw.try_one_pc);
            if r is Ok && pw0.try_one_pc && r.unwrap().to_be_write.modifies@.len() > 0 {
                // [1PC-2] the one-phase arm, as the prewriter certified it (with a write, no other arm applies)
                let wr = r.unwrap();
                let (ms, states, pends, outs, fb) = choose|ms: Seq<Mutation>, states: Seq<Seq<Modify>>, pends: Seq<Seq<(Key, Lock, bool)>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, fb: int|
                    #[trigger] prewrite_chain_1pc(v, muts::<Optimistic>(ms), pw.start_ts, pw.primary@, pw.lock_ttl, pw.txn_size, pw.min_commit_ts, pw.ctx.txn_source, fb, states, pends, outs)
                    && ms.to_multiset() == pw.mutations@.to_multiset()
                    && (exists|perm: Seq<int>| #[trigger] permuted(pw.mutations@, ms, perm))
                    && (fb >= ms.len() ==> records_of_pending(states.last(), wr.to_be_write.modifies@, pends.last(), pw.start_ts, fmax(outs, ms.len() as int))
                        && fmax(outs, ms.len() as int) > pw.start_ts.0 as int
                        && wr.pr->PrewriteResult_result.one_pc_commit_ts.0 as int == fmax(outs, ms.len() as int)
                        && wr.known_txn_status@ == seq![(pw.start_ts, wr.pr->PrewriteResult_result.one_pc_commit_ts)]
                        && guards_of_1pc(wr.lock_guards@, pends.last(), false))
                    && (fb < ms.len() ==> wr.to_be_write.modifies@ == states.last()
                        && wr.pr->PrewriteResult_result.one_pc_commit_ts.0 == 0 && wr.lock_guards@.len() == 0);
                assert(prewrite_chain_1pc(v, muts::<Optimistic>(ms), p1.start_ts, p1.primary@, p1.lock_ttl, p1.txn_size, p1.min_commit_ts, p1.ctx.txn_source, fb, states, pends, outs)
                    && ms.to_multiset() == p1.mutations@.to_multiset()
                    && (exists|perm: Seq<int>| #[trigger] permuted(p1.mutations@, ms, perm))
                    && (fb >= ms.len() ==> records_of_pending(states.last(), wr.to_be_write.modifies@, pends.last(), p1.start_ts, fmax(outs, ms.len() as int))
                        && fmax(outs, ms.len() as int) > p1.start_ts.0 as int
                        && wr.pr->PrewriteResult_result.one_pc_commit_ts.0 as int == fmax(outs, ms.len() as int)
                        && wr.known_txn_status@ == seq![(p1.start_ts, wr.pr->PrewriteResult_result.one_pc_commit_ts)]
                        && guards_of_1pc(wr.lock_guards@, pends.last(), false))
                    && (fb < ms.len() ==> wr.to_be_write.modifies@ == states.last()
                        && wr.pr->PrewriteResult_result.one_pc_commit_ts.0 == 0 && wr.lock_guards@.len() == 0));
            } else if r is Ok && !pw0.try_one_pc && r.unwrap().to_be_write.modifies@.len() > 0 {
                if pw.secondary_keys is None {
                    let (ms, states, outs) = choose|ms: Seq<Mutation>, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>|
                        #[trigger] prewrite_chain(v, muts::<Optimistic>(ms), pw.start_ts, pw.primary@, pw.lock_ttl, pw.txn_size, pw.min_commit_ts, pw.ctx.txn_source, states, outs)
                        && ms.to_multiset() == pw.mutations@.to_multiset()
                        && (exists|perm: Seq<int>| #[trigger] permuted(pw.mutations@, ms, perm))
                        && r.unwrap().to_be_write.modifies@ == states.last();
                    assert(prewrite_chain(v, muts::<Optimistic>(ms), p1.start_ts, p1.primary@, p1.lock_ttl, p1.txn_size, p1.min_commit_ts, p1.ctx.txn_source, states, outs)
                        && ms.to_multiset() == p1.mutations@.to_multiset()
                        && (exists|perm: Seq<int>| #[trigger] permuted(p1.mutations@, ms, perm))
                        && r.unwrap().to_be_write.modifies@ == states.last());
                } else {
                    let wr = r.unwrap();
                    let (ms, states, outs, fb) = choose|ms: Seq<Mutation>, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, fb: int|
                        #[trigger] prewrite_chain_async(v, muts::<Optimistic>(ms), pw.start_ts, pw.primary@, pw.lock_ttl, pw.txn_size, pw.min_commit_ts, pw.ctx.txn_source, pw.secondary_keys, fb, states, outs)
                        && ms.to_multiset() == pw.mutations@.to_multiset()
                        && (exists|perm: Seq<int>| #[trigger] permuted(pw.mutations@, ms, perm))
                        && wr.to_be_write.modifies@ == states.last()
                        && wr.pr->PrewriteResult_result.min_commit_ts.0 as int == (if fb < ms.len() { 0 } else { fmax(outs, ms.len() as int) })
                        && guards_of(wr.lock_guards@, muts::<Optimistic>(ms), states, outs, fb);
                    assert(prewrite_chain_async(v, muts::<Optimistic>(ms), p1.start_ts, p1.primary@, p1.lock_ttl, p1.txn_size, p1.min_commit_ts, p1.ctx.txn_source, p1.secondary_keys, fb, states, outs)
                        && ms.to_multiset() == p1.mutations@.to_multiset()
                        && (exists|perm: Seq<int>| #[trigger] permuted(p1.mutations@, ms, perm))
                        && wr.to_be_write.modifies@ == states.last()
                        && wr.pr->PrewriteResult_result.min_commit_ts.0 as int == (if fb < ms.len() { 0 } else { fmax(outs, ms.len() as int) })
                        && guards_of(wr.lock_guards@, muts::<Optimistic>(ms), states, outs, fb));
                }
            }
            assert(prewriter_cert(p1, v, r));
            assert(<Prewrite as WriteCommand<S, L>>::cert(&p0, snapshot, r));
        }
        r
    }
}
} // verus!

command! {
    /// The prewrite phase of a transaction using pessimistic locking. The first phase of 2PC.
    ///
    /// This prepares the system to commit the transaction. Later a [`Commit`](Command::Commit)
    /// or a [`Rollback`](Command::Rollback) should follow.
    PrewritePessimistic:
        cmd_ty => PrewriteResult,
        content => {
            /// The set of mutations to apply; the bool = is pessimistic lock.
            mutations: Vec<(Mutation, PrewriteRequestPessimisticAction)>,
            /// The primary lock. Secondary locks (from `mutations`) will refer to the primary lock.
            primary: Vec<u8>,
            /// The transaction timestamp.
            start_ts: TimeStamp,
            lock_ttl: u64,
            for_update_ts: TimeStamp,
            /// How many keys this transaction involved.
            txn_size: u64,
            min_commit_ts: TimeStamp,
            /// Limits the maximum value of commit ts of 1PC and async commit, which can be used to
            /// avoid inconsistency with schema change.
            max_commit_ts: TimeStamp,
            /// All secondary keys in the whole transaction (i.e., as sent to all nodes, not only
            /// this node). Only present if using async commit.
            secondary_keys: Option<Vec<Vec<u8>>>,
            /// When the transaction involves only one region, it's possible to commit the
            /// transaction directly with 1PC protocol.
            try_one_pc: bool,
            /// Controls how strict the assertions should be.
            /// Assertions is a mechanism to check the constraint on the previous version of data
            /// that must be satisfied as long as data is consistent.
            assertion_level: AssertionLevel,
            /// Constraints on the pessimistic locks that have to be checked when prewriting.
            for_update_ts_constraints: Vec<PrewriteRequestForUpdateTsConstraint>,
        }
        in_heap => {
            primary,
            secondary_keys,
            // TODO: for_update_ts_constraints, mutations
        }
}

impl std::fmt::Display for PrewritePessimistic {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "kv::command::pessimistic_prewrite mutations({:?}) primary({:?}) secondary_len({:?})@ {} {} {} {} {} {} {:?} (for_update_ts constraints: {:?}) | {:?}",
            self.mutations,
            crate::ports::tikv::shims::log_wrappers::Value::key(self.primary.as_slice()),
            self.secondary_keys.as_ref().map(|sk| sk.len()),
            self.start_ts,
            self.lock_ttl,
            self.txn_size,
            self.min_commit_ts,
            self.max_commit_ts,
            self.try_one_pc,
            self.assertion_level,
            self.for_update_ts_constraints,
            self.ctx,
        )
    }
}
impl std::fmt::Debug for PrewritePessimistic {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self)
    }
}

impl PrewritePessimistic {
    #[cfg(test)]
    pub fn with_defaults(
        mutations: Vec<(Mutation, PrewriteRequestPessimisticAction)>,
        primary: Vec<u8>,
        start_ts: TimeStamp,
        for_update_ts: TimeStamp,
    ) -> TypedCommand<PrewriteResult> {
        PrewritePessimistic::new(
            mutations,
            primary,
            start_ts,
            0,
            for_update_ts,
            0,
            TimeStamp::default(),
            TimeStamp::default(),
            None,
            false,
            AssertionLevel::Off,
            vec![],
            Context::default(),
        )
    }

    #[cfg(test)]
    pub fn with_1pc(
        mutations: Vec<(Mutation, PrewriteRequestPessimisticAction)>,
        primary: Vec<u8>,
        start_ts: TimeStamp,
        for_update_ts: TimeStamp,
        max_commit_ts: TimeStamp,
    ) -> TypedCommand<PrewriteResult> {
        PrewritePessimistic::new(
            mutations,
            primary,
            start_ts,
            0,
            for_update_ts,
            0,
            TimeStamp::default(),
            max_commit_ts,
            None,
            true,
            AssertionLevel::Off,
            vec![],
            Context::default(),
        )
    }

    #[cfg(test)]
    pub fn with_for_update_ts_constraints(
        mutations: Vec<(Mutation, PrewriteRequestPessimisticAction)>,
        primary: Vec<u8>,
        start_ts: TimeStamp,
        for_update_ts: TimeStamp,
        for_update_ts_constraints: impl IntoIterator<Item = (usize, TimeStamp)>,
    ) -> TypedCommand<PrewriteResult> {
        PrewritePessimistic::new(
            mutations,
            primary,
            start_ts,
            0,
            for_update_ts,
            0,
            TimeStamp::default(),
            TimeStamp::default(),
            None,
            false,
            AssertionLevel::Off,
            for_update_ts_constraints
                .into_iter()
                .map(|(index, expected_for_update_ts)| {
                    let mut constraint = PrewriteRequestForUpdateTsConstraint::default();
                    constraint.set_index(index as u32);
                    constraint.set_expected_for_update_ts(expected_for_update_ts.into_inner());
                    constraint
                })
                .collect(),
            Context::default(),
        )
    }

}

impl CommandExt for PrewritePessimistic {
    ctx!();
    tag!(prewrite);
    request_type!(KvPrewrite);
    ts!(start_ts);

    fn write_bytes(&self) -> usize {
        let mut bytes = 0;
        for (m, _) in &self.mutations {
            match m {
                Mutation::Put((ref key, ref value), _)
                | Mutation::Insert((ref key, ref value), _) => {
                    bytes += key.as_encoded().len();
                    bytes += value.len();
                }
                Mutation::Delete(ref key, _)
                | Mutation::Lock(ref key, _)
                | Mutation::SharedLock(ref key, _) => {
                    bytes += key.as_encoded().len();
                }
                Mutation::CheckNotExists(..) => (),
            }
        }
        bytes
    }

    gen_lock!(mutations: multiple(|(x, _)| x.key()));
}

verus! {
/// [T4c-H3g] The prewriter a pessimistic request becomes when it carries no `for_update_ts` constraint (`into_prewriter`:
/// each mutation with its action and no expectation; the other fields as they are).
pub open spec fn matches_p(c: PrewritePessimistic, pw: Prewriter<Pessimistic>) -> bool {
    &&& pw.kind == (Pessimistic { for_update_ts: c.for_update_ts })
    &&& pw.mutations@.len() == c.mutations@.len()
    // [PL-5] a mutation's expected `for_update_ts` is the last constraint naming its index (fair locking's)
    &&& forall|j: int| 0 <= j < c.mutations@.len() ==> #[trigger] pw.mutations@[j] == (PessimisticMutation {
            mutation: c.mutations@[j].0, pessimistic_action: c.mutations@[j].1, expected_for_update_ts: expected_of(c.for_update_ts_constraints@, j) })
    &&& pw.start_ts == c.start_ts && pw.txn_size == c.txn_size && pw.primary == c.primary && pw.try_one_pc == c.try_one_pc
    &&& pw.secondary_keys == c.secondary_keys && pw.lock_ttl == c.lock_ttl && pw.min_commit_ts == c.min_commit_ts
    &&& pw.max_commit_ts == c.max_commit_ts && pw.assertion_level == c.assertion_level && pw.ctx == c.ctx
}

/// [PL-5] The expected `for_update_ts` the constraints give mutation `j`: the last constraint naming `j` (the loop of
/// `into_prewriter` overwrites), none if no constraint names it.
pub open spec fn expected_of(cs: Seq<PrewriteRequestForUpdateTsConstraint>, j: int) -> Option<TimeStamp>
    decreases cs.len(),
{
    if cs.len() == 0 { None }
    else if cs.last().index as int == j { Some(TimeStamp(cs.last().expected_for_update_ts)) }
    else { expected_of(cs.drop_last(), j) }
}

/// [PL-5] Every constraint names a mutation of the request (TiDB's: the indices of the keys it locked with conflict).
pub open spec fn constraints_in_range(c: PrewritePessimistic) -> bool {
    forall|i: int| 0 <= i < c.for_update_ts_constraints@.len() ==> (#[trigger] c.for_update_ts_constraints@[i]).index < c.mutations@.len()
}

impl PrewritePessimistic {
    // [port, T4c-H3g, T9-syntax] moved out of the `impl PrewritePessimistic` above into this `verus!` block and forwarded
    // (`external_body`: the iterator's `map(Into::into).collect()` and `box_err!` have no specification); the body is the
    // original
    #[verifier::external_body]
    fn into_prewriter(self) -> (r: Result<Prewriter<Pessimistic>>)
        ensures constraints_in_range(self) ==> r is Ok && matches_p(self, r.unwrap()), // [PL-5] (was: no constraint)
    {
        let mut mutations: Vec<PessimisticMutation> =
            self.mutations.into_iter().map(Into::into).collect();
        for item in self.for_update_ts_constraints {
            let index = item.index as usize;
            if index >= mutations.len() {
                return Err(ErrorInner::Other(box_err!("prewrite request invalid: for_update_ts constraint set for index {} while {} mutations were given", index, mutations.len())).into());
            }
            mutations[index].expected_for_update_ts = Some(item.expected_for_update_ts.into());
        }
        Ok(Prewriter {
            kind: Pessimistic {
                for_update_ts: self.for_update_ts,
            },
            start_ts: self.start_ts,
            txn_size: self.txn_size,
            primary: self.primary,
            mutations,

            try_one_pc: self.try_one_pc,
            secondary_keys: self.secondary_keys,
            lock_ttl: self.lock_ttl,
            min_commit_ts: self.min_commit_ts,
            max_commit_ts: self.max_commit_ts,

            assertion_level: self.assertion_level,

            ctx: self.ctx,
            old_values: OldValues::default(),
        })
    }
}

impl<S: Snapshot, L: LockManager> WriteCommand<S, L> for PrewritePessimistic {
    /// [T4c-H3g] The gate: [PL-5] the `for_update_ts` constraints name the request's mutations (was: none), and the
    /// prewriter's gate of the prewriter the request becomes (a pessimistic transaction's two-phase request: `kind_ok`).
    open spec fn gate(&self, snapshot: S, ctx: ContextFacts) -> bool {
        &&& constraints_in_range(*self)
        &&& forall|pw: Prewriter<Pessimistic>| #[trigger] matches_p(*self, pw) ==> prewriter_gate(pw, snapshot.mvcc_view(), ctx)
    }

    /// [T4c-H3g] The certificate: the prewriter's, of the prewriter the request became.
    open spec fn cert(&self, snapshot: S, r: Result<WriteResult>) -> bool {
        exists|pw: Prewriter<Pessimistic>| #[trigger] matches_p(*self, pw) && prewriter_cert(pw, snapshot.mvcc_view(), r)
    }

    fn process_write(self, snapshot: S, context: WriteContext<'_, L>) -> (r: Result<WriteResult>) {
        let ghost v = snapshot.mvcc_view();
        let ghost p0 = self;
        // [port, T4c-H3g, T3] `self.into_prewriter()?.process_write(snapshot, context)` with the prewriter bound to a `let`
        // (the proof reads it)
        let pw = self.into_prewriter()?;
        let ghost pw0 = pw;
        proof { assert(matches_p(p0, pw0)); assert(prewriter_gate(pw, v, context.facts())); }
        let r = pw.process_write(snapshot, context);
        proof { assert(matches_p(p0, pw0) && prewriter_cert(pw0, v, r)); }
        r
    }
}
} // verus!

/// Handles both kinds of prewrite (K statically indicates either optimistic or
/// pessimistic).
verus! { // [port, T-slice] the prewriter: the loop over the mutations and its certificate

/// `perm` is a permutation of `0..n`: a reordering's index map.
pub open spec fn is_perm(perm: Seq<int>, n: int) -> bool {
    &&& perm.len() == n
    &&& forall|i: int| 0 <= i < n ==> 0 <= #[trigger] perm[i] < n
    &&& forall|i: int, i2: int| 0 <= i < n && 0 <= i2 < n && i != i2 ==> #[trigger] perm[i] != #[trigger] perm[i2]
}

/// `new` is `old` reordered by `perm`.
pub open spec fn permuted<T>(old: Seq<T>, new: Seq<T>, perm: Seq<int>) -> bool {
    &&& is_perm(perm, old.len() as int) && new.len() == old.len()
    &&& forall|j: int| 0 <= j < new.len() ==> #[trigger] new[j] == old[perm[j]]
}

/// The identity is a permutation.
pub proof fn lemma_identity_perm<T>(ms: Seq<T>)
    ensures permuted(ms, ms, Seq::new(ms.len(), |i: int| i)),
{
    let perm = Seq::new(ms.len(), |i: int| i);
    assert forall|j: int| 0 <= j < ms.len() implies #[trigger] ms[j] == ms[perm[j]] by {}
}

/// The mutations of a kind, as `Mutation`s.
pub open spec fn muts<K: PrewriteKind>(ms: Seq<K::Mutation>) -> Seq<Mutation> {
    ms.map(|j: int, m: K::Mutation| m.spec_mutation())
}

/// The mutations' keys (the associated type's projection is kept inside this one function: the verifier does not
/// connect `Self::Mutation`'s calls in a trait contract with the implementing type's).
pub open spec fn keys_of_m<M: MutationLock>(ms: Seq<M>) -> Seq<Seq<u8>> {
    ms.map(|j: int, m: M| m.spec_mutation().spec_key().0@)
}

pub open spec fn encoded_keys(keys: Seq<Seq<u8>>) -> bool {
    forall|j: int| 0 <= j < keys.len() ==> is_encoded(#[trigger] keys[j])
}

/// No key of the list has a version at all.
pub open spec fn no_versions(v: MvccView, keys: Seq<Seq<u8>>) -> bool {
    forall|j: int, c: int| 0 <= j < keys.len() ==> !(#[trigger] has_version(v, keys[j], c))
}

/// The bytes a prewrite command's mutations charge at most, in order.
pub open spec fn prewrite_keys_cost(ms: Seq<Mutation>, primary: Seq<u8>, sk: Option<Vec<Vec<u8>>>) -> int
    decreases ms.len(),
{
    if ms.len() == 0 { 0 } else { prewrite_keys_cost(ms.drop_last(), primary, sk) + lock_cost(ms.last().spec_key().0@, primary, ms.last().spec_value(), sec_bytes_opt(sk)) }
}

pub proof fn lemma_prewrite_cost_step(ms: Seq<Mutation>, primary: Seq<u8>, sk: Option<Vec<Vec<u8>>>, i: int)
    requires 0 <= i < ms.len(),
    ensures prewrite_keys_cost(ms.take(i + 1), primary, sk) == prewrite_keys_cost(ms.take(i), primary, sk) + lock_cost(ms[i].spec_key().0@, primary, ms[i].spec_value(), sec_bytes_opt(sk)),
{
    assert(ms.take(i + 1).drop_last() =~= ms.take(i));
    assert(ms.take(i + 1).last() == ms[i]);
}

pub proof fn lemma_prewrite_cost_prefix(ms: Seq<Mutation>, primary: Seq<u8>, sk: Option<Vec<Vec<u8>>>, i: int)
    requires 0 <= i <= ms.len(),
    ensures prewrite_keys_cost(ms.take(i), primary, sk) <= prewrite_keys_cost(ms, primary, sk),
    decreases ms.len() - i,
{
    lemma_sec_bytes_nonneg(sec_bytes_arg(sk));
    if i < ms.len() {
        lemma_prewrite_cost_step(ms, primary, sk, i);
        lemma_prewrite_cost_prefix(ms, primary, sk, i + 1);
    } else {
        assert(ms.take(i) =~= ms);
    }
}

/// [T-slice] The gate on a prewrite command (`gate.md` G1, G3, G4): optimistic with the request's skip flag off,
/// no secondaries, no 1PC, no assertions, no old values; encoded, distinct keys, no shared-lock mutation; the byte
/// counter has room; the host's feature switch off.
pub open spec fn prewriter_gate<K: PrewriteKind>(p: Prewriter<K>, v: MvccView, ctx: ContextFacts) -> bool {
    &&& view_ok(v)
    &&& p.start_ts.0 > 0 && p.start_ts.0 < u64::MAX // a TSO timestamp ([T3b-2] below the maximum: `.next()`)
    &&& p.lock_ttl < TTL_BOUND // [T1c] the lock's TTL bounded (`gate.md` G7)
    &&& kind_ok(p) && !p.kind.skips() // [T4c-H3g] an optimistic request, or a pessimistic transaction's two-phase one
    // [fix T-4] a pessimistic request: its transaction's locks in the view sit below the maximum `for_update_ts` (TSO values)
    &&& !p.kind.optimistic() ==> crate::ports::tikv::storage::txn::own_futs_ok(v, p.start_ts)
    &&& p.assertion_level == AssertionLevel::Off // [T3b-2] secondaries admitted (async commit); [1PC-2] 1PC admitted
    // [1PC-2] a one-phase request carries no secondaries (the gate's shape: TiDB sends either) and at least one mutation
    // (`one_pc_commit`'s `assert_ne!`: the maximum of the minima is a timestamp)
    &&& p.try_one_pc ==> p.secondary_keys is None && p.mutations@.len() > 0
    // [1PC-2] the byte counter has room for the commit records too, in whichever order (the forward scan sorts them)
    &&& p.try_one_pc ==> forall|ms: Seq<K::Mutation>| #[trigger] ms.to_multiset() == p.mutations@.to_multiset() ==>
        prewrite_keys_cost_1pc(muts::<K>(ms), p.primary@) <= usize::MAX
    &&& ctx.extra_op == ExtraOp::Noop
    &&& !features_enabled()
    &&& forall|j: int| 0 <= j < p.mutations@.len() ==> is_encoded((#[trigger] p.mutations@[j]).spec_mutation().spec_key().0@)
        && !(p.mutations@[j].spec_mutation() is SharedLock)
    &&& forall|j: int, j2: int| 0 <= j < j2 < p.mutations@.len() ==>
        (#[trigger] p.mutations@[j]).spec_mutation().spec_key().0@ != (#[trigger] p.mutations@[j2]).spec_mutation().spec_key().0@
    // the byte counter has room, in whichever order the mutations are processed (the forward scan sorts them)
    &&& forall|ms: Seq<K::Mutation>| #[trigger] ms.to_multiset() == p.mutations@.to_multiset() ==>
        prewrite_keys_cost(muts::<K>(ms), p.primary@, p.secondary_keys) <= usize::MAX
}

/// The chain of a prewrite command over its mutations (in the order processed): the buffer states between the
/// mutations and each mutation's outcome, from an empty buffer of the transaction; every outcome an `Ok`.
pub open spec fn prewrite_chain(v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64, txn_size: u64,
    min_commit_ts: TimeStamp, txn_source: u64, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>) -> bool
{
    &&& states.len() == ms.len() + 1 && outs.len() == ms.len()
    &&& states[0].len() == 0
    // each step a prewrite that went through, or an error the command swallowed with nothing written (a stutter)
    &&& forall|j: int| 0 <= j < ms.len() ==>
        ((#[trigger] outs[j]) is Ok && prewrite_step(v, ms[j].spec_key().0@, ms[j], start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, None, states[j], states[j + 1], outs[j]))
        || (outs[j] is Err && states[j + 1] == states[j])
}

/// [T4c-H3g] The request's kind as a step reads it: none for an optimistic request, the `for_update_ts` of a pessimistic
/// transaction's.
pub open spec fn pfut_of<K: PrewriteKind>(k: K) -> Option<TimeStamp> {
    if k.optimistic() { None } else { Some(k.pess_fut()) }
}

/// [T4c-H3g] A step of the prewrite by the request's kind: the optimistic step, or a pessimistic transaction's two-phase
/// one (`prewrite_step_pess`) at its `for_update_ts`.
pub open spec fn prewrite_step_k(pfut: Option<TimeStamp>, v: MvccView, kb: Seq<u8>, m: Mutation, start_ts: TimeStamp, primary: Seq<u8>,
    ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, sec: Option<Seq<Seq<u8>>>, old: Seq<Modify>, new: Seq<Modify>,
    r: MvccResult<(TimeStamp, OldValue)>) -> bool
{
    match pfut {
        None => prewrite_step(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, sec, old, new, r),
        Some(f) => crate::ports::tikv::storage::txn::actions::prewrite::prewrite_step_pess(v, kb, m, start_ts, primary, ttl, txn_size,
            min_commit_ts, txn_source, f, sec, old, new, r), // [T4d-1] with the secondaries
    }
}

/// [T4c-H3g] The request's kind and its mutations' actions: an optimistic request (no pessimistic action, no expected
/// `for_update_ts`), or a pessimistic transaction's two-phase or [T4d-2] async-commit one (every mutation
/// `DoPessimisticCheck`, no one-phase, the `for_update_ts` at or above the start).
pub open spec fn kind_ok<K: PrewriteKind>(p: Prewriter<K>) -> bool {
    ||| (p.kind.optimistic()
        && forall|j: int| 0 <= j < p.mutations@.len() ==>
            (#[trigger] p.mutations@[j]).spec_action() == PrewriteRequestPessimisticAction::SkipPessimisticCheck
            && p.mutations@[j].spec_expected_for_update_ts() is None)
    ||| (!p.kind.optimistic() && p.kind.pess_fut().0 >= p.start_ts.0 // [T4d-5b] one-phase too
        && p.kind.pess_fut().0 < u64::MAX // [T4d-1] a TSO timestamp (the async minimum is its successor)
        && forall|j: int| 0 <= j < p.mutations@.len() ==>
            (#[trigger] p.mutations@[j]).spec_action() == PrewriteRequestPessimisticAction::DoPessimisticCheck)
}

/// [T4c-H3g] The chain of a pessimistic transaction's two-phase prewrite (as `prewrite_chain`, each step
/// `prewrite_step_pess` at the request's `for_update_ts`).
pub open spec fn prewrite_chain_pess(v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64, txn_size: u64,
    min_commit_ts: TimeStamp, txn_source: u64, fut: TimeStamp, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>) -> bool
{
    &&& states.len() == ms.len() + 1 && outs.len() == ms.len()
    &&& states[0].len() == 0
    &&& forall|j: int| 0 <= j < ms.len() ==>
        ((#[trigger] outs[j]) is Ok && crate::ports::tikv::storage::txn::actions::prewrite::prewrite_step_pess(v, ms[j].spec_key().0@, ms[j],
            start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fut, None, states[j], states[j + 1], outs[j]))
        || (outs[j] is Err && states[j + 1] == states[j])
}

/// [T3b-2] The gate reads the context's extra-op only.
pub proof fn lemma_prewriter_gate_ctx<K: PrewriteKind>(p: Prewriter<K>, v: MvccView, f1: ContextFacts, f2: ContextFacts)
    requires prewriter_gate(p, v, f1), f1.extra_op == f2.extra_op,
    ensures prewriter_gate(p, v, f2),
{
}

/// [T3b-2] The secondaries the action is handed for mutation `m` of an async request `sk` (`Some(..)`): the full
/// list on the primary (when non-empty), an empty list elsewhere; `None` for a classic request.
pub open spec fn secs_for(sk: Option<Vec<Vec<u8>>>, primary: Seq<u8>, m: Mutation) -> Option<Seq<Seq<u8>>> {
    match sk {
        None => None,
        Some(v) => if v@.len() > 0 && m.spec_key().0@ == enc_key(primary) { secs(sk) } else { Some(Seq::empty()) },
    }
}

/// [T3b-2] The secondaries step `j` of the chain carried: the request's until the fallback step `fb` (inclusive:
/// the fallback step is the one that errored with them), none after.
pub open spec fn sec_at(sk: Option<Vec<Vec<u8>>>, primary: Seq<u8>, ms: Seq<Mutation>, fb: int, j: int) -> Option<Seq<Seq<u8>>> {
    if j <= fb { secs_for(sk, primary, ms[j]) } else { None }
}

/// [T3b-2] The maximum of the minima the first `n` steps reported (0 for none).
pub open spec fn fmax(outs: Seq<MvccResult<(TimeStamp, OldValue)>>, n: int) -> int
    decreases n,
{
    if n <= 0 { 0 } else {
        let prev = fmax(outs, n - 1);
        let cur = if outs[n - 1] is Ok { outs[n - 1].unwrap().0.0 as int } else { 0 };
        if cur > prev { cur } else { prev }
    }
}

/// [T3b-2] `fmax` reads the first `n` steps only.
pub proof fn lemma_fmax_prefix(outs0: Seq<MvccResult<(TimeStamp, OldValue)>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, n: int)
    requires forall|j: int| 0 <= j < n ==> outs[j] == outs0[j],
    ensures fmax(outs, n) == fmax(outs0, n),
    decreases n,
{
    if n > 0 { lemma_fmax_prefix(outs0, outs, n - 1); }
}

/// [T3b-2] Step `j` wrote an async record (went through with a minimum, with a record: not a duplicate).
pub open spec fn async_wrote(states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, j: int) -> bool {
    outs[j] is Ok && outs[j].unwrap().0.0 != 0 && states[j + 1].len() > states[j].len()
}

/// [T3b-2] The key guards a prewrite hands the write: one per async record written, with the record published
/// (what the effect's fence argument reads); none after a fallback.
pub open spec fn guards_of(guards: Seq<KeyHandleGuard>, ms: Seq<Mutation>, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, fb: int) -> bool {
    &&& fb < ms.len() ==> guards.len() == 0
    &&& fb >= ms.len() ==> forall|j: int| 0 <= j < ms.len() && #[trigger] async_wrote(states, outs, j) ==>
        exists|g: int| 0 <= g < guards.len() && (#[trigger] guards[g]).key@ == ms[j].spec_key().0@
            && guards[g].published@ == lock_of(states[j + 1].last()->Put_2@)
}

/// [T3b-2] The chain of an async request: each step with the secondaries `sec_at` gives it (the request's until the
/// fallback), the fallback step `fb` (if before the end) the one that fell back — `CommitTsTooLarge`, or a duplicate
/// reporting no minimum.
pub open spec fn prewrite_chain_async(v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64, txn_size: u64,
    min_commit_ts: TimeStamp, txn_source: u64, sk: Option<Vec<Vec<u8>>>, fb: int, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>) -> bool
{
    &&& states.len() == ms.len() + 1 && outs.len() == ms.len()
    &&& states[0].len() == 0
    &&& 0 <= fb <= ms.len()
    &&& forall|j: int| 0 <= j < ms.len() ==>
        prewrite_step(v, ms[j].spec_key().0@, ms[j], start_ts, primary, ttl, txn_size, min_commit_ts, txn_source,
            sec_at(sk, primary, ms, fb, j), states[j], states[j + 1], #[trigger] outs[j])
    &&& fb < ms.len() ==> (too_large(outs[fb]) || (outs[fb] is Ok && outs[fb].unwrap().0.0 == 0))
    &&& forall|j: int| 0 <= j < fb ==> !too_large(#[trigger] outs[j]) && (outs[j] is Ok ==> outs[j].unwrap().0.0 != 0)
}

/// [T4d-2] The chain of a pessimistic transaction's async request: `prewrite_chain_async` with each step
/// `prewrite_step_pess` at the request's `for_update_ts` (its secondaries `sec_at`'s: the request's until the fallback).
pub open spec fn prewrite_chain_pess_async(v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64, txn_size: u64,
    min_commit_ts: TimeStamp, txn_source: u64, fut: TimeStamp, sk: Option<Vec<Vec<u8>>>, fb: int, states: Seq<Seq<Modify>>,
    outs: Seq<MvccResult<(TimeStamp, OldValue)>>) -> bool
{
    &&& states.len() == ms.len() + 1 && outs.len() == ms.len()
    &&& states[0].len() == 0
    &&& 0 <= fb <= ms.len()
    &&& forall|j: int| 0 <= j < ms.len() ==>
        crate::ports::tikv::storage::txn::actions::prewrite::prewrite_step_pess(v, ms[j].spec_key().0@, ms[j], start_ts, primary, ttl,
            txn_size, min_commit_ts, txn_source, fut, sec_at(sk, primary, ms, fb, j), states[j], states[j + 1], #[trigger] outs[j])
    &&& fb < ms.len() ==> (too_large(outs[fb]) || (outs[fb] is Ok && outs[fb].unwrap().0.0 == 0))
    &&& forall|j: int| 0 <= j < fb ==> !too_large(#[trigger] outs[j]) && (outs[j] is Ok ==> outs[j].unwrap().0.0 != 0)
}

/// [1PC-2] The classic records of the pending locks (`fallback_1pc_locks`: `use_one_pc` off, each put as a lock entry, in
/// the pending order), appended to `old`.
pub open spec fn classic_of_pending(old: Seq<Modify>, new: Seq<Modify>, pend: Seq<(Key, Lock, bool)>) -> bool {
    let n = old.len() as int;
    &&& new.len() == n + pend.len()
    &&& forall|i: int| 0 <= i < n ==> new[i] == old[i]
    &&& forall|i: int| 0 <= i < pend.len() ==> (#[trigger] new[n + i]) is Put && new[n + i]->Put_0@ == CF_LOCK@
        && new[n + i]->Put_1.0@ == pend[i].0.0@
        && lock_of(new[n + i]->Put_2@) == Some(Lock { use_one_pc: false, ..pend[i].1 })
}

/// [1PC-2] The commit records of the pending locks at `c` (`handle_1pc_locks`: each lock's `commit_record` at the
/// transaction's start, at `(key, c)`, in the pending order), appended to `old`.
pub open spec fn records_of_pending(old: Seq<Modify>, new: Seq<Modify>, pend: Seq<(Key, Lock, bool)>, start_ts: TimeStamp, c: int) -> bool {
    let n = old.len() as int;
    &&& new.len() == n + pend.len()
    &&& forall|i: int| 0 <= i < n ==> new[i] == old[i]
    &&& forall|i: int| 0 <= i < pend.len() ==> (#[trigger] new[n + i]) is Put && new[n + i]->Put_0@ == CF_WRITE@
        && new[n + i]->Put_1.0@ == with_ts(pend[i].0.0@, c)
        && write_of(new[n + i]->Put_2@) is Some
        && write_matches(write_of(new[n + i]->Put_2@).unwrap(), commit_record(pend[i].1, start_ts, c))
}

/// [T4d-5b] How many pending locks carry the flag (a converted pessimistic lock to remove at the commit).
pub open spec fn rm_count(pend: Seq<(Key, Lock, bool)>) -> int
    decreases pend.len(),
{
    if pend.len() == 0 { 0 } else { rm_count(pend.drop_last()) + if pend.last().2 { 1int } else { 0int } }
}

/// [T4d-5b] The position of pending lock `i`'s commit record among the records `handle_1pc_locks` appends (a flagged
/// lock's `Delete` follows its record).
pub open spec fn pend_pos(pend: Seq<(Key, Lock, bool)>, i: int) -> int { i + rm_count(pend.take(i)) }

/// [T4d-5b] `records_of_pending` with the flagged locks' deletions (`handle_1pc_locks` of a pessimistic transaction): each
/// pending lock's commit record at `c`, followed by the `Delete` of its key's lock when flagged, in the pending order.
pub open spec fn records_of_pending_p(old: Seq<Modify>, new: Seq<Modify>, pend: Seq<(Key, Lock, bool)>, start_ts: TimeStamp, c: int) -> bool {
    let n = old.len() as int;
    &&& new.len() == n + pend.len() + rm_count(pend)
    &&& forall|i: int| 0 <= i < n ==> new[i] == old[i]
    &&& forall|i: int| #![trigger pend_pos(pend, i)] 0 <= i < pend.len() ==> {
        let q = n + pend_pos(pend, i);
        &&& new[q] is Put && new[q]->Put_0@ == CF_WRITE@ && new[q]->Put_1.0@ == with_ts(pend[i].0.0@, c)
        &&& write_of(new[q]->Put_2@) is Some
        &&& write_matches(write_of(new[q]->Put_2@).unwrap(), commit_record(pend[i].1, start_ts, c))
        &&& pend[i].2 ==> new[q + 1] is Delete && new[q + 1]->Delete_0@ == CF_LOCK@ && new[q + 1]->Delete_1.0@ == pend[i].0.0@
    }
}

/// [T4d-5b] `pend_wf` without "no pessimistic lock to remove": a pessimistic transaction's pending locks may be flagged.
pub open spec fn pend_wf_p(pend: Seq<(Key, Lock, bool)>) -> bool {
    forall|i: int| 0 <= i < pend.len() ==> {
        let (k, l, rm) = #[trigger] pend[i];
        &&& is_encoded(k.0@)
        &&& l.lock_type != LockType::Shared && l.lock_type != LockType::Pessimistic
        &&& l.secondaries@.len() == 0 && l.rollback_ts@.len() == 0 && short_len(l.short_value) <= 255
    }
}

/// [1PC-2] A pending lock as `write_lock` leaves it: an encoded key, a data or neutral lock of the request's primary with
/// a short value, no secondaries, no marks, no pessimistic lock to remove (the shape `pending_1pc` gives, kept by the loop).
pub open spec fn pend_wf(pend: Seq<(Key, Lock, bool)>) -> bool {
    forall|i: int| 0 <= i < pend.len() ==> {
        let (k, l, rm) = #[trigger] pend[i];
        &&& is_encoded(k.0@) && !rm
        &&& l.lock_type != LockType::Shared && l.lock_type != LockType::Pessimistic
        &&& l.secondaries@.len() == 0 && l.rollback_ts@.len() == 0 && short_len(l.short_value) <= 255
    }
}

/// [1PC-2] The bytes the pending locks may still charge the batch: a lock record each (the fallback's), which also covers a
/// commit record each (the one-phase commit's: `WRITE_BYTES_OVERHEAD + 255 + 8 + cf_size(CF_WRITE)` is below the lock's
/// `LOCK_BYTES_OVERHEAD + 255 + cf_size(CF_LOCK)`).
/// [1PC-2] A commit record's bytes at most (`handle_1pc_locks`: the write CF, the key with its timestamp, a short value).
pub open spec fn wrec_cost(kb: Seq<u8>) -> int { cf_size(CF_WRITE) + kb.len() + 8 + WRITE_BYTES_OVERHEAD + 255 }
/// [1PC-2] A pending lock's bytes at most: its lock record (the fallback's) and its commit record (the commit's).
pub open spec fn pend_cost(e: (Key, Lock, bool)) -> int { cf_size(CF_LOCK) + e.0.0@.len() + LOCK_BYTES_OVERHEAD + e.1.primary@.len() + 255 + wrec_cost(e.0.0@) }

/// [1PC-2] The bytes a one-phase request may charge the batch, mutation by mutation: the prewrite's (a lock record and a long
/// value) and a commit record (`gate.md`: the counter's room, a resource bound).
pub open spec fn prewrite_keys_cost_1pc(ms: Seq<Mutation>, primary: Seq<u8>) -> int
    decreases ms.len(),
{
    if ms.len() == 0 { 0 } else {
        prewrite_keys_cost_1pc(ms.drop_last(), primary) + lock_cost(ms.last().spec_key().0@, primary, ms.last().spec_value(), 0) + wrec_cost(ms.last().spec_key().0@)
    }
}

pub proof fn lemma_cost_1pc_step(ms: Seq<Mutation>, primary: Seq<u8>, i: int)
    requires 0 <= i < ms.len(),
    ensures prewrite_keys_cost_1pc(ms.take(i + 1), primary) == prewrite_keys_cost_1pc(ms.take(i), primary)
        + lock_cost(ms[i].spec_key().0@, primary, ms[i].spec_value(), 0) + wrec_cost(ms[i].spec_key().0@),
{
    assert(ms.take(i + 1).drop_last() =~= ms.take(i));
    assert(ms.take(i + 1).last() == ms[i]);
}

pub proof fn lemma_cost_1pc_prefix(ms: Seq<Mutation>, primary: Seq<u8>, i: int)
    requires 0 <= i <= ms.len(),
    ensures prewrite_keys_cost_1pc(ms.take(i), primary) <= prewrite_keys_cost_1pc(ms, primary),
    decreases ms.len() - i,
{
    if i < ms.len() {
        lemma_cost_1pc_step(ms, primary, i);
        lemma_cost_1pc_prefix(ms, primary, i + 1);
    } else { assert(ms.take(i) =~= ms); }
}

/// [1PC-2] An async-commit lock's minimum is above its start (`view_ok`): a duplicate under one-phase commit reports it.
pub proof fn lemma_lock_async_min(v: MvccView, kb: Seq<u8>)
    requires view_ok(v), lock_at(v, kb) is Some, lock_at(v, kb).unwrap().use_async_commit,
    ensures lock_at(v, kb).unwrap().min_commit_ts.0 > lock_at(v, kb).unwrap().ts.0,
{
    assert(v.lock.dom().contains(kb));
}
pub open spec fn pending_bytes(pend: Seq<(Key, Lock, bool)>) -> int
    decreases pend.len(),
{
    if pend.len() == 0 { 0 } else { pending_bytes(pend.drop_last()) + pend_cost(pend.last()) }
}

pub proof fn lemma_pending_bytes_step(pend: Seq<(Key, Lock, bool)>, i: int)
    requires 0 <= i < pend.len(),
    ensures pending_bytes(pend.take(i + 1)) == pending_bytes(pend.take(i)) + pend_cost(pend[i]),
{
    assert(pend.take(i + 1).drop_last() =~= pend.take(i));
    assert(pend.take(i + 1).last() == pend[i]);
}

pub proof fn lemma_pending_bytes_nonneg(pend: Seq<(Key, Lock, bool)>)
    ensures pending_bytes(pend) >= 0,
    decreases pend.len(),
{
    if pend.len() > 0 { lemma_pending_bytes_nonneg(pend.drop_last()); }
}

pub proof fn lemma_pending_bytes_push(pend: Seq<(Key, Lock, bool)>, e: (Key, Lock, bool))
    ensures pending_bytes(pend.push(e)) == pending_bytes(pend) + pend_cost(e),
{
    assert(pend.push(e).drop_last() =~= pend);
    assert(pend.push(e).last() == e);
}

/// [1PC-2] The key guards a one-phase prewrite hands the write: one per pending lock, with the lock published (what the
/// effect's fence argument reads); none after a fallback.
pub open spec fn guards_of_1pc(guards: Seq<KeyHandleGuard>, pend: Seq<(Key, Lock, bool)>, fallen: bool) -> bool {
    &&& fallen ==> guards.len() == 0
    &&& !fallen ==> forall|i: int| #![trigger pend[i]] 0 <= i < pend.len() ==>
        exists|g: int| 0 <= g < guards.len() && (#[trigger] guards[g]).key@ == pend[i].0.0@ && guards[g].published@ == Some(pend[i].1)
}

/// [1PC-2] The pending locks' keys are keys of the first `n` mutations (what keeps the later keys untouched by the fallback).
pub open spec fn pend_keys_of(pend: Seq<(Key, Lock, bool)>, ms: Seq<Mutation>, n: int) -> bool {
    forall|i: int| #![trigger pend[i]] 0 <= i < pend.len() ==> exists|j: int| 0 <= j < n && pend[i].0.0@ == (#[trigger] ms[j]).spec_key().0@
}

/// [1PC-2] The chain of a one-phase request: the pending step (`prewrite_step_1pc`) for every key before the fallback step
/// `fb`; at `fb` (if before the end) the step that fell back — `CommitTsTooLarge` (its classic record written), or a
/// duplicate reporting no minimum (nothing written) — followed by the pending locks' classic records
/// (`fallback_1pc_locks`), nothing pending after; the classic step for every key after. `states` are the batches between
/// the steps, `pends` the pending locks between them.
pub open spec fn prewrite_chain_1pc(v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64, txn_size: u64,
    min_commit_ts: TimeStamp, txn_source: u64, fb: int, states: Seq<Seq<Modify>>, pends: Seq<Seq<(Key, Lock, bool)>>,
    outs: Seq<MvccResult<(TimeStamp, OldValue)>>) -> bool
{
    &&& prewrite_chain_1pc_to(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fb, states, pends, outs, ms.len() as int)
    // [1PC-3b] no step failed but the fallback step (a failure returns the error or reports the lock, and nothing is
    // written), or a later `CommitTsTooLarge` (which the action's contract does not exclude under two-phase commit)
    &&& forall|j: int| 0 <= j < ms.len() && j != fb ==> (#[trigger] outs[j]) is Ok || too_large(outs[j])
}

/// [1PC-2] The one-phase chain over the first `n` steps (the loop's invariant; `n = ms.len()` is the chain).
pub open spec fn prewrite_chain_1pc_to(v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64, txn_size: u64,
    min_commit_ts: TimeStamp, txn_source: u64, fb: int, states: Seq<Seq<Modify>>, pends: Seq<Seq<(Key, Lock, bool)>>,
    outs: Seq<MvccResult<(TimeStamp, OldValue)>>, n: int) -> bool
{
    &&& 0 <= n <= ms.len()
    &&& states.len() == n + 1 && outs.len() == n && pends.len() == n + 1
    &&& states[0].len() == 0 && pends[0].len() == 0
    &&& 0 <= fb <= n
    &&& forall|j: int| 0 <= j < fb ==>
        prewrite_step_1pc(v, ms[j].spec_key().0@, ms[j], start_ts, primary, ttl, txn_size, min_commit_ts, txn_source,
            states[j], states[j + 1], pends[j], pends[j + 1], #[trigger] outs[j])
        && !too_large(outs[j]) && (outs[j] is Ok ==> outs[j].unwrap().0.0 != 0)
    &&& fb < n ==> {
        &&& (too_large(outs[fb]) || (outs[fb] is Ok && outs[fb].unwrap().0.0 == 0))
        &&& exists|mid: Seq<Modify>| #[trigger] prewrite_step_1pc(v, ms[fb].spec_key().0@, ms[fb], start_ts, primary, ttl, txn_size, min_commit_ts, txn_source,
                states[fb], mid, pends[fb], pends[fb], outs[fb]) && classic_of_pending(mid, states[fb + 1], pends[fb])
        &&& pends[fb + 1].len() == 0
    }
    &&& forall|j: int| fb < j < n ==>
        prewrite_step(v, ms[j].spec_key().0@, ms[j], start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, None, states[j], states[j + 1], #[trigger] outs[j])
        && pends[j + 1].len() == 0
}

/// [T4d-5b] A one-phase step by the request's kind: the optimistic one, or a pessimistic transaction's
/// (`prewrite_step_pess_1pc`) at its `for_update_ts`.
pub open spec fn prewrite_step_1pc_k(pfut: Option<TimeStamp>, v: MvccView, kb: Seq<u8>, m: Mutation, start_ts: TimeStamp, primary: Seq<u8>,
    ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, old: Seq<Modify>, new: Seq<Modify>,
    oldp: Seq<(Key, Lock, bool)>, newp: Seq<(Key, Lock, bool)>, r: MvccResult<(TimeStamp, OldValue)>) -> bool
{
    match pfut {
        None => prewrite_step_1pc(v, kb, m, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, old, new, oldp, newp, r),
        Some(f) => crate::ports::tikv::storage::txn::actions::prewrite::prewrite_step_pess_1pc(v, kb, m, start_ts, primary, ttl, txn_size,
            min_commit_ts, txn_source, f, old, new, oldp, newp, r),
    }
}

/// [T4d-5b] A pessimistic transaction's one-phase chain (`prewrite_chain_1pc`'s shape at the request's `for_update_ts`): each
/// step `prewrite_step_pess_1pc` until the fallback step, which writes its two-phase record and turns the pending locks into
/// two-phase records (`classic_of_pending`); the steps after it two-phase (`prewrite_step_pess`, no secondaries).
pub open spec fn prewrite_chain_1pc_pess(v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64, txn_size: u64,
    min_commit_ts: TimeStamp, txn_source: u64, fut: TimeStamp, fb: int, states: Seq<Seq<Modify>>, pends: Seq<Seq<(Key, Lock, bool)>>,
    outs: Seq<MvccResult<(TimeStamp, OldValue)>>) -> bool
{
    &&& prewrite_chain_1pc_k_to(Some(fut), v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fb, states, pends, outs, ms.len() as int)
    &&& forall|j: int| 0 <= j < ms.len() && j != fb ==> (#[trigger] outs[j]) is Ok || too_large(outs[j])
}

/// [T4d-5b] The one-phase chain over the first `n` steps by the request's kind (the loop's invariant): `prewrite_chain_1pc_to`
/// with the kind's steps.
pub open spec fn prewrite_chain_1pc_k_to(pfut: Option<TimeStamp>, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>,
    ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fb: int, states: Seq<Seq<Modify>>, pends: Seq<Seq<(Key, Lock, bool)>>,
    outs: Seq<MvccResult<(TimeStamp, OldValue)>>, n: int) -> bool
{
    &&& 0 <= n <= ms.len()
    &&& states.len() == n + 1 && outs.len() == n && pends.len() == n + 1
    &&& states[0].len() == 0 && pends[0].len() == 0
    &&& 0 <= fb <= n
    &&& forall|j: int| 0 <= j < fb ==>
        prewrite_step_1pc_k(pfut, v, ms[j].spec_key().0@, ms[j], start_ts, primary, ttl, txn_size, min_commit_ts, txn_source,
            states[j], states[j + 1], pends[j], pends[j + 1], #[trigger] outs[j])
        && !too_large(outs[j]) && (outs[j] is Ok ==> outs[j].unwrap().0.0 != 0)
    &&& fb < n ==> {
        &&& (too_large(outs[fb]) || (outs[fb] is Ok && outs[fb].unwrap().0.0 == 0))
        &&& exists|mid: Seq<Modify>| #[trigger] prewrite_step_1pc_k(pfut, v, ms[fb].spec_key().0@, ms[fb], start_ts, primary, ttl, txn_size,
                min_commit_ts, txn_source, states[fb], mid, pends[fb], pends[fb], outs[fb]) && classic_of_pending(mid, states[fb + 1], pends[fb])
        &&& pends[fb + 1].len() == 0
    }
    &&& forall|j: int| fb < j < n ==>
        prewrite_step_k(pfut, v, ms[j].spec_key().0@, ms[j], start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, None,
            states[j], states[j + 1], #[trigger] outs[j])
        && pends[j + 1].len() == 0
}

/// [proof hint, 2026-12-18] The chain's three quantified clauses by name, so that the loop can state each one on its own and
/// `lemma_chain_1pc_k_to_intro` can put them together away from the loop's context (the whole was flaky there: every
/// sub-assertion held, the conjunction did not, on Verus 0.2026.12.18).
pub open spec fn chain_1pc_k_before(pfut: Option<TimeStamp>, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>,
    ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fb: int, states: Seq<Seq<Modify>>, pends: Seq<Seq<(Key, Lock, bool)>>,
    outs: Seq<MvccResult<(TimeStamp, OldValue)>>, n: int) -> bool
{
    forall|j: int| 0 <= j < fb ==>
        prewrite_step_1pc_k(pfut, v, ms[j].spec_key().0@, ms[j], start_ts, primary, ttl, txn_size, min_commit_ts, txn_source,
            states[j], states[j + 1], pends[j], pends[j + 1], #[trigger] outs[j])
        && !too_large(outs[j]) && (outs[j] is Ok ==> outs[j].unwrap().0.0 != 0)
}

pub open spec fn chain_1pc_k_at(pfut: Option<TimeStamp>, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>,
    ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fb: int, states: Seq<Seq<Modify>>, pends: Seq<Seq<(Key, Lock, bool)>>,
    outs: Seq<MvccResult<(TimeStamp, OldValue)>>, n: int) -> bool
{
    fb < n ==> {
        &&& (too_large(outs[fb]) || (outs[fb] is Ok && outs[fb].unwrap().0.0 == 0))
        &&& exists|mid: Seq<Modify>| #[trigger] prewrite_step_1pc_k(pfut, v, ms[fb].spec_key().0@, ms[fb], start_ts, primary, ttl, txn_size,
                min_commit_ts, txn_source, states[fb], mid, pends[fb], pends[fb], outs[fb]) && classic_of_pending(mid, states[fb + 1], pends[fb])
        &&& pends[fb + 1].len() == 0
    }
}

pub open spec fn chain_1pc_k_after(pfut: Option<TimeStamp>, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>,
    ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fb: int, states: Seq<Seq<Modify>>, pends: Seq<Seq<(Key, Lock, bool)>>,
    outs: Seq<MvccResult<(TimeStamp, OldValue)>>, n: int) -> bool
{
    forall|j: int| fb < j < n ==>
        prewrite_step_k(pfut, v, ms[j].spec_key().0@, ms[j], start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, None,
            states[j], states[j + 1], #[trigger] outs[j])
        && pends[j + 1].len() == 0
}

pub proof fn lemma_chain_1pc_k_to_intro(pfut: Option<TimeStamp>, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>,
    ttl: u64, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, fb: int, states: Seq<Seq<Modify>>, pends: Seq<Seq<(Key, Lock, bool)>>,
    outs: Seq<MvccResult<(TimeStamp, OldValue)>>, n: int)
    requires
        0 <= n <= ms.len(),
        states.len() == n + 1 && outs.len() == n && pends.len() == n + 1,
        states[0].len() == 0 && pends[0].len() == 0,
        0 <= fb <= n,
        chain_1pc_k_before(pfut, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fb, states, pends, outs, n),
        chain_1pc_k_at(pfut, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fb, states, pends, outs, n),
        chain_1pc_k_after(pfut, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fb, states, pends, outs, n),
    ensures prewrite_chain_1pc_k_to(pfut, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fb, states, pends, outs, n),
{
}

/// [T4d-5b] The optimistic kind's chain is `prewrite_chain_1pc_to`.
pub proof fn lemma_chain_1pc_k_none(v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>, ttl: u64, txn_size: u64,
    min_commit_ts: TimeStamp, txn_source: u64, fb: int, states: Seq<Seq<Modify>>, pends: Seq<Seq<(Key, Lock, bool)>>,
    outs: Seq<MvccResult<(TimeStamp, OldValue)>>, n: int)
    requires prewrite_chain_1pc_k_to(None, v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fb, states, pends, outs, n),
    ensures prewrite_chain_1pc_to(v, ms, start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, fb, states, pends, outs, n),
{
    if fb < n {
        let mid = choose|mid: Seq<Modify>| #[trigger] prewrite_step_1pc_k(None, v, ms[fb].spec_key().0@, ms[fb], start_ts, primary, ttl, txn_size,
            min_commit_ts, txn_source, states[fb], mid, pends[fb], pends[fb], outs[fb]) && classic_of_pending(mid, states[fb + 1], pends[fb]);
        assert(prewrite_step_1pc(v, ms[fb].spec_key().0@, ms[fb], start_ts, primary, ttl, txn_size, min_commit_ts, txn_source,
            states[fb], mid, pends[fb], pends[fb], outs[fb]));
    }
    assert forall|j: int| 0 <= j < fb implies prewrite_step_1pc(v, ms[j].spec_key().0@, ms[j], start_ts, primary, ttl, txn_size, min_commit_ts,
        txn_source, states[j], states[j + 1], pends[j], pends[j + 1], #[trigger] outs[j]) by {
        assert(prewrite_step_1pc_k(None, v, ms[j].spec_key().0@, ms[j], start_ts, primary, ttl, txn_size, min_commit_ts, txn_source,
            states[j], states[j + 1], pends[j], pends[j + 1], outs[j]));
    }
    assert forall|j: int| fb < j < n implies prewrite_step(v, ms[j].spec_key().0@, ms[j], start_ts, primary, ttl, txn_size, min_commit_ts,
        txn_source, None, states[j], states[j + 1], #[trigger] outs[j]) by {
        assert(prewrite_step_k(None, v, ms[j].spec_key().0@, ms[j], start_ts, primary, ttl, txn_size, min_commit_ts, txn_source, None,
            states[j], states[j + 1], outs[j]));
    }
}

/// [1PC-2] Without a fallback every step reported a minimum above the start (a pending step's, or a `CheckNotExists`'s),
/// so the maximum over a non-empty chain is above the start.
pub proof fn lemma_fmax_above(outs: Seq<MvccResult<(TimeStamp, OldValue)>>, n: int, s: int)
    requires 0 < n <= outs.len(), forall|j: int| 0 <= j < n ==> (#[trigger] outs[j]) is Ok && outs[j].unwrap().0.0 as int > s,
    ensures fmax(outs, n) > s,
    decreases n,
{
    if n > 1 { lemma_fmax_above(outs, n - 1, s); }
}

/// [1PC-2] A long value's entry concerns its own key alone.
pub proof fn lemma_value_batch_keeps_untouched(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, start_ts: TimeStamp, value: Option<Value>, other: Seq<u8>)
    requires value_batch(old, new, kb, start_ts, value), untouched(old, other), other != kb,
    ensures untouched(new, other),
{
    axiom_with_ts(kb, start_ts.0 as int);
    if long_value(value) {
        let n = old.len() as int;
        assert forall|j: int| 0 <= j < new.len() implies !concerns(#[trigger] new[j], other) by {
            if j < n { assert(new[j] == old[j]); }
        }
    }
}

/// [1PC-2] The pending locks' classic records concern the pending keys alone.
pub proof fn lemma_classic_of_pending_keeps_untouched(old: Seq<Modify>, new: Seq<Modify>, pend: Seq<(Key, Lock, bool)>, other: Seq<u8>)
    requires classic_of_pending(old, new, pend), untouched(old, other), forall|i: int| 0 <= i < pend.len() ==> (#[trigger] pend[i]).0.0@ != other,
    ensures untouched(new, other),
{
    let n = old.len() as int;
    assert forall|j: int| 0 <= j < new.len() implies !concerns(#[trigger] new[j], other) by {
        if j < n { assert(new[j] == old[j]); } else { assert(new[j] == new[n + (j - n)]); assert(pend[j - n].0.0@ != other); }
    }
}

/// The certificate of a prewrite command: the batch is empty (a key was locked, or the transaction turned out
/// committed already: the completion without a write, roadmap §3.5), or it is the chain over a permutation of the
/// request's mutations — [T3b-2] the classic chain for a classic request; for an async one, the async chain with its
/// fallback step, the reply's minimum the maximum of the steps' (0 after a fallback), the key guards of the records.
pub open spec fn prewriter_cert<K: PrewriteKind>(p: Prewriter<K>, v: MvccView, r: Result<WriteResult>) -> bool {
    r is Ok ==> {
        let wr = r.unwrap();
        &&& {
            ||| wr.to_be_write.modifies@.len() == 0
            ||| (p.kind.optimistic() && p.secondary_keys is None && !p.try_one_pc && exists|ms: Seq<K::Mutation>, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>|
                #[trigger] prewrite_chain(v, muts::<K>(ms), p.start_ts, p.primary@, p.lock_ttl, p.txn_size, p.min_commit_ts, p.ctx.txn_source, states, outs)
                && ms.to_multiset() == p.mutations@.to_multiset()
                && (exists|perm: Seq<int>| #[trigger] permuted(p.mutations@, ms, perm))
                && wr.to_be_write.modifies@ == states.last())
            // [T4c-H3g] a pessimistic transaction's two-phase request: the pessimistic chain
            ||| (!p.kind.optimistic() && p.secondary_keys is None && !p.try_one_pc && exists|ms: Seq<K::Mutation>, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>|
                #[trigger] prewrite_chain_pess(v, muts::<K>(ms), p.start_ts, p.primary@, p.lock_ttl, p.txn_size, p.min_commit_ts, p.ctx.txn_source,
                    p.kind.pess_fut(), states, outs)
                && ms.to_multiset() == p.mutations@.to_multiset()
                && (exists|perm: Seq<int>| #[trigger] permuted(p.mutations@, ms, perm))
                && wr.to_be_write.modifies@ == states.last())
            // [T4d-2] a pessimistic transaction's async request: the pessimistic async chain with its fallback step, the reply's
            // minimum, the key guards of the records
            ||| (!p.kind.optimistic() && p.secondary_keys is Some && exists|ms: Seq<K::Mutation>, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, fb: int|
                #[trigger] prewrite_chain_pess_async(v, muts::<K>(ms), p.start_ts, p.primary@, p.lock_ttl, p.txn_size, p.min_commit_ts, p.ctx.txn_source,
                    p.kind.pess_fut(), p.secondary_keys, fb, states, outs)
                && ms.to_multiset() == p.mutations@.to_multiset()
                && (exists|perm: Seq<int>| #[trigger] permuted(p.mutations@, ms, perm))
                && wr.to_be_write.modifies@ == states.last()
                && wr.pr->PrewriteResult_result.min_commit_ts.0 as int == (if fb < ms.len() { 0 } else { fmax(outs, ms.len() as int) })
                && guards_of(wr.lock_guards@, muts::<K>(ms), states, outs, fb))
            // [1PC-2] a one-phase request: the 1PC chain with its fallback step; without a fallback the batch is the chain's
            // last state with the pending locks' commit records at the maximum of the minima (the reply's `one_pc_commit_ts`,
            // also the status the write makes known), the guards of the pending locks; after a fallback the chain's last
            // state (the classic records), no commit timestamp, no guard
            ||| (p.kind.optimistic() && p.try_one_pc && exists|ms: Seq<K::Mutation>, states: Seq<Seq<Modify>>, pends: Seq<Seq<(Key, Lock, bool)>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, fb: int|
                #[trigger] prewrite_chain_1pc(v, muts::<K>(ms), p.start_ts, p.primary@, p.lock_ttl, p.txn_size, p.min_commit_ts, p.ctx.txn_source, fb, states, pends, outs)
                && ms.to_multiset() == p.mutations@.to_multiset()
                && (exists|perm: Seq<int>| #[trigger] permuted(p.mutations@, ms, perm))
                && (fb >= ms.len() ==> records_of_pending(states.last(), wr.to_be_write.modifies@, pends.last(), p.start_ts, fmax(outs, ms.len() as int))
                    && fmax(outs, ms.len() as int) > p.start_ts.0 as int
                    && wr.pr->PrewriteResult_result.one_pc_commit_ts.0 as int == fmax(outs, ms.len() as int)
                    && wr.known_txn_status@ == seq![(p.start_ts, wr.pr->PrewriteResult_result.one_pc_commit_ts)]
                    && guards_of_1pc(wr.lock_guards@, pends.last(), false))
                && (fb < ms.len() ==> wr.to_be_write.modifies@ == states.last()
                    && wr.pr->PrewriteResult_result.one_pc_commit_ts.0 == 0 && wr.lock_guards@.len() == 0))
            // [T4d-5b] a pessimistic transaction's one-phase request: the pessimistic one-phase chain; without a fallback the
            // pending locks' records at the maximum with the converted locks deleted (`records_of_pending_p`), as the optimistic
            // one's otherwise
            ||| (!p.kind.optimistic() && p.try_one_pc && exists|ms: Seq<K::Mutation>, states: Seq<Seq<Modify>>, pends: Seq<Seq<(Key, Lock, bool)>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, fb: int|
                #[trigger] prewrite_chain_1pc_pess(v, muts::<K>(ms), p.start_ts, p.primary@, p.lock_ttl, p.txn_size, p.min_commit_ts, p.ctx.txn_source,
                    p.kind.pess_fut(), fb, states, pends, outs)
                && ms.to_multiset() == p.mutations@.to_multiset()
                && (exists|perm: Seq<int>| #[trigger] permuted(p.mutations@, ms, perm))
                && (fb >= ms.len() ==> records_of_pending_p(states.last(), wr.to_be_write.modifies@, pends.last(), p.start_ts, fmax(outs, ms.len() as int))
                    && fmax(outs, ms.len() as int) > p.start_ts.0 as int
                    && wr.pr->PrewriteResult_result.one_pc_commit_ts.0 as int == fmax(outs, ms.len() as int)
                    && wr.known_txn_status@ == seq![(p.start_ts, wr.pr->PrewriteResult_result.one_pc_commit_ts)]
                    && guards_of_1pc(wr.lock_guards@, pends.last(), false))
                && (fb < ms.len() ==> wr.to_be_write.modifies@ == states.last()
                    && wr.pr->PrewriteResult_result.one_pc_commit_ts.0 == 0 && wr.lock_guards@.len() == 0))
            ||| (p.kind.optimistic() && p.secondary_keys is Some && exists|ms: Seq<K::Mutation>, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, fb: int|
                #[trigger] prewrite_chain_async(v, muts::<K>(ms), p.start_ts, p.primary@, p.lock_ttl, p.txn_size, p.min_commit_ts, p.ctx.txn_source, p.secondary_keys, fb, states, outs)
                && ms.to_multiset() == p.mutations@.to_multiset()
                && (exists|perm: Seq<int>| #[trigger] permuted(p.mutations@, ms, perm))
                && wr.to_be_write.modifies@ == states.last()
                && wr.pr->PrewriteResult_result.min_commit_ts.0 as int == (if fb < ms.len() { 0 } else { fmax(outs, ms.len() as int) })
                && guards_of(wr.lock_guards@, muts::<K>(ms), states, outs, fb))
        }
        // [T2-4g] the reply is the prewrite's result (the scheduler's finish reads that it is not a chained command)
        &&& wr.pr is PrewriteResult
    }
}

/// A prewrite's entries concern their key only: the other keys stay untouched in the batch.
pub proof fn lemma_lock_batch_keeps_untouched(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, lock_type: LockType, primary: Seq<u8>,
    start_ts: TimeStamp, ttl: u64, value: Option<Value>, txn_size: u64, min_commit_ts: TimeStamp, txn_source: u64, other: Seq<u8>)
    requires
        lock_batch(old, new, kb, lock_type, primary, start_ts, ttl, value, txn_size, min_commit_ts, txn_source),
        untouched(old, other), other != kb,
    ensures untouched(new, other),
{
    let n = old.len() as int;
    axiom_with_ts(kb, start_ts.0 as int);
    assert(CF_DEFAULT@ != CF_LOCK@);
    assert forall|j: int| 0 <= j < new.len() implies !concerns(#[trigger] new[j], other) by {
        if j < n { assert(new[j] == old[j]); }
    }
}

/// [T4c-H3g] As `lemma_lock_batch_keeps_untouched`, for a pessimistic transaction's record (`lock_batch_p`).
pub proof fn lemma_lock_batch_p_keeps_untouched(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, lock_type: LockType, primary: Seq<u8>,
    start_ts: TimeStamp, value: Option<Value>, txn_size: u64, txn_source: u64, other: Seq<u8>)
    requires
        crate::ports::tikv::storage::txn::actions::prewrite::lock_batch_p(old, new, kb, lock_type, primary, start_ts, value, txn_size, txn_source),
        untouched(old, other), other != kb,
    ensures untouched(new, other),
{
    let n = old.len() as int;
    axiom_with_ts(kb, start_ts.0 as int);
    assert(CF_DEFAULT@ != CF_LOCK@);
    assert forall|j: int| 0 <= j < new.len() implies !concerns(#[trigger] new[j], other) by {
        if j < n { assert(new[j] == old[j]); }
    }
}

/// [T4d-2] As `lemma_lock_batch_p_keeps_untouched`, for a pessimistic transaction's async record.
pub proof fn lemma_lock_batch_ap_keeps_untouched(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, lock_type: LockType, primary: Seq<u8>,
    start_ts: TimeStamp, value: Option<Value>, txn_size: u64, txn_source: u64, secondaries: Seq<Seq<u8>>, other: Seq<u8>)
    requires
        crate::ports::tikv::storage::txn::actions::prewrite::lock_batch_ap(old, new, kb, lock_type, primary, start_ts, value, txn_size, txn_source, secondaries),
        untouched(old, other), other != kb,
    ensures untouched(new, other),
{
    let n = old.len() as int;
    axiom_with_ts(kb, start_ts.0 as int);
    assert(CF_DEFAULT@ != CF_LOCK@);
    assert forall|j: int| 0 <= j < new.len() implies !concerns(#[trigger] new[j], other) by {
        if j < n { assert(new[j] == old[j]); }
    }
}

/// [T3b-2] As `lemma_lock_batch_keeps_untouched`, for an async record.
pub proof fn lemma_lock_batch_async_keeps_untouched(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, lock_type: LockType, primary: Seq<u8>,
    start_ts: TimeStamp, ttl: u64, value: Option<Value>, txn_size: u64, min: TimeStamp, txn_source: u64, secondaries: Seq<Seq<u8>>, other: Seq<u8>)
    requires
        lock_batch_async(old, new, kb, lock_type, primary, start_ts, ttl, value, txn_size, min, txn_source, secondaries),
        untouched(old, other), other != kb,
    ensures untouched(new, other),
{
    let n = old.len() as int;
    axiom_with_ts(kb, start_ts.0 as int);
    assert(CF_DEFAULT@ != CF_LOCK@);
    assert forall|j: int| 0 <= j < new.len() implies !concerns(#[trigger] new[j], other) by {
        if j < n { assert(new[j] == old[j]); }
    }
}

/// `has_data_in_range` found CF_WRITE empty over `[keys[0], with_ts(keys.last(), 0))`, the keys sorted: no key of
/// the batch has a version.
pub proof fn lemma_range_empty(v: MvccView, keys: Seq<Seq<u8>>)
    requires
        view_ok(v), keys.len() > 0,
        forall|j: int| 0 <= j < keys.len() ==> is_encoded(#[trigger] keys[j]),
        forall|i: int, j: int| 0 <= i < j < keys.len() ==> !lex_lt(#[trigger] keys[j], #[trigger] keys[i]),
        forall|p: Seq<u8>| #[trigger] v.write.dom().contains(p) ==> lex_lt(p, keys[0]) || !lex_lt(p, with_ts(keys[keys.len() - 1], 0)),
    ensures forall|j: int, c: int| 0 <= j < keys.len() ==> !(#[trigger] has_version(v, keys[j], c)),
{
    let first = keys[0];
    let last = keys[keys.len() - 1];
    assert forall|j: int, c: int| 0 <= j < keys.len() implies !(#[trigger] has_version(v, keys[j], c)) by {
        if has_version(v, keys[j], c) {
            let kb = keys[j];
            let p = with_ts(kb, c);
            assert(v.write.dom().contains(p));
            axiom_with_ts(kb, c);
            assert(0 < c);
            // `p` is not below `first`
            axiom_with_ts_prefix(kb, c);
            axiom_lex_lt_order(p, kb);
            axiom_lex_lt_order(first, kb);
            axiom_lex_lt_order(p, p);
            if kb != first {
                assert(!lex_lt(kb, first));
                assert(lex_lt(first, kb));
                axiom_with_ts_prefix(first, c);
                axiom_with_ts_order_diff(first, c, kb, c);
                axiom_lex_lt_trans(first, with_ts(first, c), p);
                axiom_lex_lt_trans(p, first, p);
            } else {
                axiom_lex_lt_trans(p, kb, p);
            }
            assert(!lex_lt(p, first));
            // `p` is below `with_ts(last, 0)`
            let right = with_ts(last, 0);
            if kb == last {
                axiom_with_ts_order_same(kb, c, 0);
            } else {
                axiom_lex_lt_order(kb, last);
                assert(!lex_lt(last, kb));
                axiom_with_ts_order_diff(kb, c, last, 0);
            }
            assert(lex_lt(p, right));
        }
    }
}

/// [port, T-slice, T9-call] `snapshot.clone()`: a snapshot's clone reads the same state (a host contract: `Snapshot:
/// Clone`'s clone is the same snapshot; `gate.md` C3).
#[verifier::external_body]
pub(super) fn snapshot_clone<S: Snapshot>(s: &S) -> (r: S) // [PL-6b, T9-vis] shared with the resumed acquire
    ensures r.mvcc_view() == s.mvcc_view()
{
    s.clone()
}

/// [port, T-slice, T9-call] `mutations.sort_by(|a, b| a.key().cmp(b.key()))`: the mutations sorted by key (`Key`'s
/// `Ord` is the engine's byte order, `lex_lt`); the same mutations.
#[verifier::external_body]
fn sort_mutations_by_key(mutations: &mut Vec<Mutation>)
    ensures
        mutations@.len() == old(mutations)@.len(), mutations@.to_multiset() == old(mutations)@.to_multiset(),
        exists|perm: Seq<int>| #[trigger] permuted(old(mutations)@, mutations@, perm),
        forall|i: int, j: int| 0 <= i < j < mutations@.len() ==> !lex_lt((#[trigger] mutations@[j]).spec_key().0@, (#[trigger] mutations@[i]).spec_key().0@),
{
    mutations.sort_by(|a, b| a.key().cmp(b.key()));
}

/// [port, T-slice, T9-call] `context.txn_status_cache.get_committed_no_promote(start_ts)`: the status cache (a cache
/// of stable facts, T1c); read on the pessimistic path only, outside the gate.
#[verifier::external_body]
fn status_cache_committed(cache: &crate::ports::tikv::storage::txn::txn_status_cache::TxnStatusCache, start_ts: TimeStamp) -> Option<TimeStamp> {
    cache.get_committed_no_promote(start_ts)
}

/// [port, T-slice, T9-call] `WriteData::default()` (a derived `Default`: an empty batch)
#[verifier::external_body]
fn write_data_default() -> (r: WriteData)
    ensures r.modifies@.len() == 0
{
    WriteData::default()
}

// [port, T-slice, T9-vis] the fields are `pub` so that the specifications can read them
pub struct Prewriter<K: PrewriteKind> {
    pub kind: K,
    pub mutations: Vec<K::Mutation>,
    pub primary: Vec<u8>,
    pub start_ts: TimeStamp,
    pub lock_ttl: u64,
    pub txn_size: u64,
    pub min_commit_ts: TimeStamp,
    pub max_commit_ts: TimeStamp,
    pub secondary_keys: Option<Vec<Vec<u8>>>,
    pub old_values: OldValues,
    pub try_one_pc: bool,
    pub assertion_level: AssertionLevel,
    pub ctx: Context,
}


impl<K: PrewriteKind> Prewriter<K> {
    /// Entry point for handling a prewrite by Prewriter.
    fn process_write(
        self,
        snapshot: impl Snapshot,
        mut context: WriteContext<'_, impl LockManager>,
    ) -> (r: Result<WriteResult>)
        requires prewriter_gate(self, snapshot.mvcc_view(), ContextFacts { extra_op: context.extra_op, async_apply_prewrite: context.async_apply_prewrite }),
        ensures prewriter_cert(self, snapshot.mvcc_view(), r),
    {
        let ghost v = snapshot.mvcc_view();
        let ghost p0 = self;
        // [port, T-slice, T3] `mut self` as a mutable local (`this`): the postcondition names the argument
        let mut this = self;
        if let TransactionKind::Pessimistic(_) = this.kind.txn_kind() {
            // [port, T-slice, T9-call] `context.txn_status_cache.get_committed_no_promote(this.start_ts)`
            if let Some(commit_ts) = status_cache_committed(&context.txn_status_cache, this.start_ts)
            {
                fail_point!("before_prewrite_txn_status_cache_hit");
                if this.ctx.is_retry_request {
                    MVCC_PREWRITE_REQUEST_AFTER_COMMIT_COUNTER_VEC
                        .retry_req
                        .inc();
                } else {
                    MVCC_PREWRITE_REQUEST_AFTER_COMMIT_COUNTER_VEC
                        .non_retry_req
                        .inc();
                }
                warn!("prewrite request received due to transaction is known to be already committed"; "start_ts" => %this.start_ts, "commit_ts" => %commit_ts);
                // In normal cases if the transaction is committed, then the key should have
                // been already prewritten successfully. But in order to
                // simplify code as well as prevent possible corner cases or
                // special cases in the future, we disallow skipping constraint
                // check in this case.
                // We regard this request as a retried request no matter if it really is (the
                // original request may arrive later than retried request due to
                // network latency, in which case we'd better handle it like a
                // retried request).
                this.ctx.is_retry_request = true;
            } else {
                fail_point!("before_prewrite_txn_status_cache_miss");
            }
        }

        this.kind
            .can_skip_constraint_check(&mut this.mutations, &snapshot, &mut context)?;
        proof {
            // the request's facts, carried across the scan's reordering
            let perm = choose|perm: Seq<int>| #[trigger] permuted(p0.mutations@, this.mutations@, perm);
            let ms = this.mutations@;
            assert forall|j: int| 0 <= j < ms.len() implies is_encoded((#[trigger] ms[j]).spec_mutation().spec_key().0@)
                && !(ms[j].spec_mutation() is SharedLock) by {
                assert(ms[j] == p0.mutations@[perm[j]]);
            }
            // [T4c-H3g] the request's kind and its mutations' actions, carried across the reordering
            assert(kind_ok(this)) by {
                if p0.kind.optimistic() {
                    assert forall|j: int| 0 <= j < ms.len() implies (#[trigger] ms[j]).spec_action() == PrewriteRequestPessimisticAction::SkipPessimisticCheck
                        && ms[j].spec_expected_for_update_ts() is None by {
                        assert(ms[j] == p0.mutations@[perm[j]]);
                    }
                } else {
                    assert forall|j: int| 0 <= j < ms.len() implies (#[trigger] ms[j]).spec_action() == PrewriteRequestPessimisticAction::DoPessimisticCheck by {
                        assert(ms[j] == p0.mutations@[perm[j]]);
                    }
                }
            }
            assert forall|j: int, j2: int| 0 <= j < j2 < ms.len() implies
                (#[trigger] ms[j]).spec_mutation().spec_key().0@ != (#[trigger] ms[j2]).spec_mutation().spec_key().0@ by {
                assert(ms[j] == p0.mutations@[perm[j]]);
                assert(ms[j2] == p0.mutations@[perm[j2]]);
                assert(perm[j] != perm[j2]);
            }
            assert(ms.to_multiset() == p0.mutations@.to_multiset());
            assert(prewrite_keys_cost(muts::<K>(ms), p0.primary@, p0.secondary_keys) <= usize::MAX);
            if p0.try_one_pc { assert(prewrite_keys_cost_1pc(muts::<K>(ms), p0.primary@) <= usize::MAX); } // [1PC-2]
            assert(ms.len() == p0.mutations@.len()); // [1PC-2] (a permutation)
            assert forall|j: int| 0 <= j < keys_of_m::<K::Mutation>(ms).len() implies is_encoded(#[trigger] keys_of_m::<K::Mutation>(ms)[j]) by {
                assert(keys_of_m::<K::Mutation>(ms)[j] == ms[j].spec_mutation().spec_key().0@);
            }
            assert(encoded_keys(keys_of_m::<K::Mutation>(ms)));
        }
        this.check_max_ts_synced(&snapshot)?;
        let mut txn = MvccTxn::new(this.start_ts, context.concurrency_manager);
        let mut reader = ReaderWithStats::new(
            SnapshotReader::new_with_ctx(this.start_ts, snapshot, &this.ctx),
            context.statistics,
        );
        let rows = this.mutations.len();
        let ghost ms1 = this.mutations@;
        // [port, T-slice, T9-call] `&mut reader`: the `DerefMut` coercion made explicit
        let res = this.prewrite(&mut txn, &mut reader.reader, context.extra_op);
        let (locks, final_min_commit_ts) = res?;
        let ghost txn1 = txn;
        let ghost locks1 = locks@;
        let ghost this1 = this; // [1PC-2] the prewriter as handed to `write_result` (read after the move, in the proof)
        let wr = this.write_result(
            locks,
            txn,
            final_min_commit_ts,
            rows,
            context.async_apply_prewrite,
        );
        proof {
            assert(ms1.to_multiset() == p0.mutations@.to_multiset());
            assert(exists|perm: Seq<int>| #[trigger] permuted(p0.mutations@, ms1, perm));
            if locks1.len() == 0 && p0.try_one_pc && p0.kind.optimistic() && !(exists|states: Seq<Seq<Modify>>, pends: Seq<Seq<(Key, Lock, bool)>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, fb: int|
                    #[trigger] prewrite_chain_1pc(v, muts::<K>(ms1), p0.start_ts, p0.primary@, p0.lock_ttl, p0.txn_size, p0.min_commit_ts, p0.ctx.txn_source, fb, states, pends, outs)
                    && txn1.modifies@ == states.last() && txn1.locks_for_1pc@ == pends.last()
                    && (this1.try_one_pc <==> fb >= p0.mutations@.len())
                    && final_min_commit_ts.0 as int == (if fb < p0.mutations@.len() { 0 } else { fmax(outs, p0.mutations@.len() as int) })
                    && (fb >= p0.mutations@.len() ==> fmax(outs, p0.mutations@.len() as int) > p0.start_ts.0 as int
                        && pend_wf(pends.last()) && txn1.write_size + pending_bytes(pends.last()) <= usize::MAX
                        && guards_of_1pc(txn1.guards@, pends.last(), false))
                    && (fb < p0.mutations@.len() ==> txn1.guards@.len() == 0)) {
                // [1PC-2] found committed already: nothing written or pending, the batch empty
                assert(txn1.modifies@.len() == 0 && txn1.locks_for_1pc@.len() == 0);
                assert(wr.to_be_write.modifies@.len() == 0);
            } else if locks1.len() == 0 && p0.try_one_pc && p0.kind.optimistic() {
                // [1PC-2] the one-phase chain's witnesses carried to the certificate: the write's records (no fallback) or the
                // chain's last state (a fallback)
                let (states, pends, outs, fb) = choose|states: Seq<Seq<Modify>>, pends: Seq<Seq<(Key, Lock, bool)>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, fb: int|
                    #[trigger] prewrite_chain_1pc(v, muts::<K>(ms1), p0.start_ts, p0.primary@, p0.lock_ttl, p0.txn_size, p0.min_commit_ts, p0.ctx.txn_source, fb, states, pends, outs)
                    && txn1.modifies@ == states.last() && txn1.locks_for_1pc@ == pends.last()
                    && (this1.try_one_pc <==> fb >= p0.mutations@.len())
                    && final_min_commit_ts.0 as int == (if fb < p0.mutations@.len() { 0 } else { fmax(outs, p0.mutations@.len() as int) })
                    && (fb >= p0.mutations@.len() ==> fmax(outs, p0.mutations@.len() as int) > p0.start_ts.0 as int
                        && pend_wf(pends.last()) && txn1.write_size + pending_bytes(pends.last()) <= usize::MAX
                        && guards_of_1pc(txn1.guards@, pends.last(), false))
                    && (fb < p0.mutations@.len() ==> txn1.guards@.len() == 0);
                assert(ms1.len() == p0.mutations@.len());
                if fb >= ms1.len() {
                    assert(this1.try_one_pc);
                    assert(final_min_commit_ts.0 != 0);
                    assert(records_of_pending(states.last(), wr.to_be_write.modifies@, pends.last(), p0.start_ts, fmax(outs, ms1.len() as int)));
                    assert(wr.pr->PrewriteResult_result.one_pc_commit_ts.0 as int == fmax(outs, ms1.len() as int));
                    assert(wr.known_txn_status@ == seq![(p0.start_ts, wr.pr->PrewriteResult_result.one_pc_commit_ts)]);
                    assert(guards_of_1pc(wr.lock_guards@, pends.last(), false));
                } else {
                    assert(!this1.try_one_pc);
                    assert(wr.to_be_write.modifies@ == states.last());
                    assert(wr.pr->PrewriteResult_result.one_pc_commit_ts.0 == 0 && wr.lock_guards@.len() == 0);
                }
                assert(prewrite_chain_1pc(v, muts::<K>(ms1), p0.start_ts, p0.primary@, p0.lock_ttl, p0.txn_size, p0.min_commit_ts, p0.ctx.txn_source, fb, states, pends, outs)
                    && ms1.to_multiset() == p0.mutations@.to_multiset()
                    && (exists|perm: Seq<int>| #[trigger] permuted(p0.mutations@, ms1, perm)));
            } else if locks1.len() == 0 && p0.try_one_pc && !(exists|states: Seq<Seq<Modify>>, pends: Seq<Seq<(Key, Lock, bool)>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, fb: int|
                    #[trigger] prewrite_chain_1pc_pess(v, muts::<K>(ms1), p0.start_ts, p0.primary@, p0.lock_ttl, p0.txn_size, p0.min_commit_ts, p0.ctx.txn_source,
                        p0.kind.pess_fut(), fb, states, pends, outs)
                    && txn1.modifies@ == states.last() && txn1.locks_for_1pc@ == pends.last()
                    && (this1.try_one_pc <==> fb >= p0.mutations@.len())
                    && final_min_commit_ts.0 as int == (if fb < p0.mutations@.len() { 0 } else { fmax(outs, p0.mutations@.len() as int) })
                    && (fb >= p0.mutations@.len() ==> fmax(outs, p0.mutations@.len() as int) > p0.start_ts.0 as int
                        && pend_wf_p(pends.last()) && txn1.write_size + pending_bytes(pends.last()) <= usize::MAX
                        && guards_of_1pc(txn1.guards@, pends.last(), false))
                    && (fb < p0.mutations@.len() ==> txn1.guards@.len() == 0)) {
                // [T4d-5b] a pessimistic request found committed already: nothing written or pending
                assert(txn1.modifies@.len() == 0 && txn1.locks_for_1pc@.len() == 0);
                assert(wr.to_be_write.modifies@.len() == 0);
            } else if locks1.len() == 0 && p0.try_one_pc {
                // [T4d-5b] the pessimistic one-phase chain's witnesses carried to the certificate
                let (states, pends, outs, fb) = choose|states: Seq<Seq<Modify>>, pends: Seq<Seq<(Key, Lock, bool)>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, fb: int|
                    #[trigger] prewrite_chain_1pc_pess(v, muts::<K>(ms1), p0.start_ts, p0.primary@, p0.lock_ttl, p0.txn_size, p0.min_commit_ts, p0.ctx.txn_source,
                        p0.kind.pess_fut(), fb, states, pends, outs)
                    && txn1.modifies@ == states.last() && txn1.locks_for_1pc@ == pends.last()
                    && (this1.try_one_pc <==> fb >= p0.mutations@.len())
                    && final_min_commit_ts.0 as int == (if fb < p0.mutations@.len() { 0 } else { fmax(outs, p0.mutations@.len() as int) })
                    && (fb >= p0.mutations@.len() ==> fmax(outs, p0.mutations@.len() as int) > p0.start_ts.0 as int
                        && pend_wf_p(pends.last()) && txn1.write_size + pending_bytes(pends.last()) <= usize::MAX
                        && guards_of_1pc(txn1.guards@, pends.last(), false))
                    && (fb < p0.mutations@.len() ==> txn1.guards@.len() == 0);
                assert(ms1.len() == p0.mutations@.len());
                if fb >= ms1.len() {
                    assert(this1.try_one_pc);
                    assert(final_min_commit_ts.0 != 0);
                    assert(records_of_pending_p(states.last(), wr.to_be_write.modifies@, pends.last(), p0.start_ts, fmax(outs, ms1.len() as int)));
                    assert(wr.pr->PrewriteResult_result.one_pc_commit_ts.0 as int == fmax(outs, ms1.len() as int));
                    assert(wr.known_txn_status@ == seq![(p0.start_ts, wr.pr->PrewriteResult_result.one_pc_commit_ts)]);
                    assert(guards_of_1pc(wr.lock_guards@, pends.last(), false));
                } else {
                    assert(!this1.try_one_pc);
                    assert(wr.to_be_write.modifies@ == states.last());
                    assert(wr.pr->PrewriteResult_result.one_pc_commit_ts.0 == 0 && wr.lock_guards@.len() == 0);
                }
                assert(prewrite_chain_1pc_pess(v, muts::<K>(ms1), p0.start_ts, p0.primary@, p0.lock_ttl, p0.txn_size, p0.min_commit_ts, p0.ctx.txn_source,
                        p0.kind.pess_fut(), fb, states, pends, outs)
                    && ms1.to_multiset() == p0.mutations@.to_multiset()
                    && (exists|perm: Seq<int>| #[trigger] permuted(p0.mutations@, ms1, perm)));
            } else if locks1.len() == 0 && txn1.modifies@.len() > 0 {
                if !p0.kind.optimistic() && p0.secondary_keys is Some {
                    // [T4d-2] a pessimistic transaction's async request: the pessimistic async chain's witnesses
                    let (states, outs, fb) = choose|states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, fb: int|
                        #[trigger] prewrite_chain_pess_async(v, muts::<K>(ms1), p0.start_ts, p0.primary@, p0.lock_ttl, p0.txn_size, p0.min_commit_ts,
                            p0.ctx.txn_source, p0.kind.pess_fut(), p0.secondary_keys, fb, states, outs)
                        && txn1.modifies@ == states.last()
                        && (this.secondary_keys is Some <==> fb >= p0.mutations@.len())
                        && final_min_commit_ts.0 as int == (if fb < p0.mutations@.len() { 0 } else { fmax(outs, p0.mutations@.len() as int) })
                        && guards_of(txn1.guards@, muts::<K>(ms1), states, outs, fb);
                    assert(wr.pr->PrewriteResult_result.min_commit_ts.0 as int == (if fb < ms1.len() { 0 } else { fmax(outs, ms1.len() as int) }));
                    assert(prewrite_chain_pess_async(v, muts::<K>(ms1), p0.start_ts, p0.primary@, p0.lock_ttl, p0.txn_size, p0.min_commit_ts,
                            p0.ctx.txn_source, p0.kind.pess_fut(), p0.secondary_keys, fb, states, outs)
                        && ms1.to_multiset() == p0.mutations@.to_multiset()
                        && (exists|perm: Seq<int>| #[trigger] permuted(p0.mutations@, ms1, perm))
                        && wr.to_be_write.modifies@ == states.last()
                        && wr.pr->PrewriteResult_result.min_commit_ts.0 as int == (if fb < ms1.len() { 0 } else { fmax(outs, ms1.len() as int) })
                        && guards_of(wr.lock_guards@, muts::<K>(ms1), states, outs, fb));
                } else if !p0.kind.optimistic() {
                    // [T4c-H3g] a pessimistic transaction's two-phase request: the pessimistic chain's witnesses
                    let (states, outs) = choose|states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>|
                        #[trigger] prewrite_chain_pess(v, muts::<K>(ms1), p0.start_ts, p0.primary@, p0.lock_ttl, p0.txn_size, p0.min_commit_ts,
                            p0.ctx.txn_source, p0.kind.pess_fut(), states, outs)
                        && txn1.modifies@ == states.last();
                    assert(prewrite_chain_pess(v, muts::<K>(ms1), p0.start_ts, p0.primary@, p0.lock_ttl, p0.txn_size, p0.min_commit_ts,
                            p0.ctx.txn_source, p0.kind.pess_fut(), states, outs)
                        && ms1.to_multiset() == p0.mutations@.to_multiset()
                        && (exists|perm: Seq<int>| #[trigger] permuted(p0.mutations@, ms1, perm))
                        && wr.to_be_write.modifies@ == states.last());
                } else if p0.secondary_keys is None {
                    let (states, outs) = choose|states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>|
                        #[trigger] prewrite_chain(v, muts::<K>(ms1), p0.start_ts, p0.primary@, p0.lock_ttl, p0.txn_size, p0.min_commit_ts, p0.ctx.txn_source, states, outs)
                        && txn1.modifies@ == states.last();
                    assert(prewrite_chain(v, muts::<K>(ms1), p0.start_ts, p0.primary@, p0.lock_ttl, p0.txn_size, p0.min_commit_ts, p0.ctx.txn_source, states, outs)
                        && ms1.to_multiset() == p0.mutations@.to_multiset()
                        && (exists|perm: Seq<int>| #[trigger] permuted(p0.mutations@, ms1, perm))
                        && wr.to_be_write.modifies@ == states.last());
                } else {
                    // [T3b-2] the async chain's witnesses carried to the certificate
                    let (states, outs, fb) = choose|states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, fb: int|
                        #[trigger] prewrite_chain_async(v, muts::<K>(ms1), p0.start_ts, p0.primary@, p0.lock_ttl, p0.txn_size, p0.min_commit_ts, p0.ctx.txn_source,
                            p0.secondary_keys, fb, states, outs)
                        && txn1.modifies@ == states.last()
                        && (this.secondary_keys is Some <==> fb >= p0.mutations@.len())
                        && final_min_commit_ts.0 as int == (if fb < p0.mutations@.len() { 0 } else { fmax(outs, p0.mutations@.len() as int) })
                        && guards_of(txn1.guards@, muts::<K>(ms1), states, outs, fb);
                    assert(wr.pr->PrewriteResult_result.min_commit_ts.0 as int == (if fb < ms1.len() { 0 } else { fmax(outs, ms1.len() as int) }));
                    assert(prewrite_chain_async(v, muts::<K>(ms1), p0.start_ts, p0.primary@, p0.lock_ttl, p0.txn_size, p0.min_commit_ts, p0.ctx.txn_source, p0.secondary_keys, fb, states, outs)
                        && ms1.to_multiset() == p0.mutations@.to_multiset()
                        && (exists|perm: Seq<int>| #[trigger] permuted(p0.mutations@, ms1, perm))
                        && wr.to_be_write.modifies@ == states.last()
                        && wr.pr->PrewriteResult_result.min_commit_ts.0 as int == (if fb < ms1.len() { 0 } else { fmax(outs, ms1.len() as int) })
                        && guards_of(wr.lock_guards@, muts::<K>(ms1), states, outs, fb));
                }
            }
            assert(prewriter_cert(p0, v, Ok(wr)));
        }
        Ok(wr)
    }

    // Async commit requires the max timestamp in the concurrency manager to be
    // up-to-date. If it is possibly stale due to leader transfer or region
    // merge, return an error. TODO: Fallback to non-async commit if not synced
    // instead of returning an error.
    fn check_max_ts_synced(&self, snapshot: &impl Snapshot) -> (r: Result<()>)
        ensures !(self.secondary_keys is Some || self.try_one_pc) ==> r is Ok,
    {
        if (self.secondary_keys.is_some() || self.try_one_pc) && !snapshot.ext().is_max_ts_synced()
        {
            Err(ErrorInner::MaxTimestampNotSynced {
                region_id: self.ctx.get_region_id(),
                start_ts: self.start_ts,
            }
            .into())
        } else {
            Ok(())
        }
    }

    /// The core part of the prewrite action. In the abstract, this method
    /// iterates over the mutations in the prewrite and prewrites each one.
    /// It keeps track of any locks encountered and (if it's an async commit
    /// transaction) the min_commit_ts, these are returned by the method.
    /// [1PC-2] Two chains in one loop (the classic/async one and the one-phase one): its own prover and a raised limit.
    #[verifier::spinoff_prover]
    #[verifier::rlimit(120)]
    fn prewrite(
        &mut self,
        txn: &mut MvccTxn,
        reader: &mut SnapshotReader<impl Snapshot>,
        extra_op: ExtraOp,
    ) -> (r: Result<(Vec<std::result::Result<(), StorageError>>, TimeStamp)>)
        requires
            rwf(old(reader).reader), view_ok(old(reader).reader.snapshot.mvcc_view()),
            kind_ok(*old(self)), old(self).start_ts.0 > 0, old(self).start_ts.0 < u64::MAX, // [T3b-2] secondaries admitted; [1PC-2] 1PC admitted; [T4c-H3g] the kinds
            old(self).try_one_pc ==> old(self).secondary_keys is None && old(self).mutations@.len() > 0, // [1PC-2] the gate's shape
            old(self).try_one_pc ==> prewrite_keys_cost_1pc(muts::<K>(old(self).mutations@), old(self).primary@) <= usize::MAX, // [1PC-2]
            old(self).assertion_level == AssertionLevel::Off, extra_op == ExtraOp::Noop, !features_enabled(),
            forall|j: int| 0 <= j < old(self).mutations@.len() ==> is_encoded((#[trigger] old(self).mutations@[j]).spec_mutation().spec_key().0@)
                && !(old(self).mutations@[j].spec_mutation() is SharedLock),
            forall|j: int, j2: int| 0 <= j < j2 < old(self).mutations@.len() ==>
                (#[trigger] old(self).mutations@[j]).spec_mutation().spec_key().0@ != (#[trigger] old(self).mutations@[j2]).spec_mutation().spec_key().0@,
            prewrite_keys_cost(muts::<K>(old(self).mutations@), old(self).primary@, old(self).secondary_keys) <= usize::MAX,
            // the constraint check is skipped only over keys with no version (`can_skip_constraint_check`)
            old(self).kind.skips() ==> no_versions(old(reader).reader.snapshot.mvcc_view(), keys_of_m::<K::Mutation>(old(self).mutations@)),
            !old(self).kind.optimistic() ==> crate::ports::tikv::storage::txn::own_futs_ok(old(reader).reader.snapshot.mvcc_view(), old(self).start_ts), // [fix T-4]
            old(txn).start_ts == old(self).start_ts, old(txn).modifies@.len() == 0, old(txn).write_size == 0, old(txn).locks_for_1pc@.len() == 0,
            old(txn).guards@.len() == 0, // [T3b-2] a fresh buffer holds no key guard
            old(reader).start_ts == old(self).start_ts,
        ensures
            rwf(reader.reader), reader.reader.snapshot == old(reader).reader.snapshot, reader.start_ts == old(reader).start_ts,
            txn.start_ts == old(txn).start_ts, !self.try_one_pc ==> txn.locks_for_1pc@.len() == 0,
            self.start_ts == old(self).start_ts, self.primary == old(self).primary, self.lock_ttl == old(self).lock_ttl,
            self.txn_size == old(self).txn_size, self.min_commit_ts == old(self).min_commit_ts, self.ctx == old(self).ctx,
            self.try_one_pc ==> old(self).try_one_pc, // [1PC-2] one-phase until a fallback
            // [T3b-2] the request's secondaries stay unless the loop fell back (then none)
            self.secondary_keys is None || self.secondary_keys == old(self).secondary_keys,
            old(self).secondary_keys is None ==> self.secondary_keys is None,
            r is Ok ==> {
                ||| r.unwrap().0@.len() > 0
                // [1PC-2] a one-phase request: the 1PC chain, the batch and the pending locks its last states; one-phase still
                // exactly without a fallback, and then the reported maximum above the start, the pending locks well formed with
                // room for their records, and their guards; after a fallback no minimum, no guard
                ||| (old(self).kind.optimistic() && old(self).try_one_pc && exists|states: Seq<Seq<Modify>>, pends: Seq<Seq<(Key, Lock, bool)>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, fb: int|
                    #[trigger] prewrite_chain_1pc(old(reader).reader.snapshot.mvcc_view(), muts::<K>(old(self).mutations@), old(self).start_ts,
                        old(self).primary@, old(self).lock_ttl, old(self).txn_size, old(self).min_commit_ts, old(self).ctx.txn_source, fb, states, pends, outs)
                    && txn.modifies@ == states.last() && txn.locks_for_1pc@ == pends.last()
                    && (self.try_one_pc <==> fb >= old(self).mutations@.len())
                    && r.unwrap().1.0 as int == (if fb < old(self).mutations@.len() { 0 } else { fmax(outs, old(self).mutations@.len() as int) })
                    && (fb >= old(self).mutations@.len() ==> fmax(outs, old(self).mutations@.len() as int) > old(self).start_ts.0 as int
                        && pend_wf(pends.last()) && txn.write_size + pending_bytes(pends.last()) <= usize::MAX
                        && guards_of_1pc(txn.guards@, pends.last(), false))
                    && (fb < old(self).mutations@.len() ==> txn.guards@.len() == 0))
                // [T4d-5b] a pessimistic transaction's one-phase request: the pessimistic one-phase chain, as the optimistic one; the
                // pending locks may be flagged (`pend_wf_p`)
                ||| (!old(self).kind.optimistic() && old(self).try_one_pc && exists|states: Seq<Seq<Modify>>, pends: Seq<Seq<(Key, Lock, bool)>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, fb: int|
                    #[trigger] prewrite_chain_1pc_pess(old(reader).reader.snapshot.mvcc_view(), muts::<K>(old(self).mutations@), old(self).start_ts,
                        old(self).primary@, old(self).lock_ttl, old(self).txn_size, old(self).min_commit_ts, old(self).ctx.txn_source,
                        old(self).kind.pess_fut(), fb, states, pends, outs)
                    && txn.modifies@ == states.last() && txn.locks_for_1pc@ == pends.last()
                    && (self.try_one_pc <==> fb >= old(self).mutations@.len())
                    && r.unwrap().1.0 as int == (if fb < old(self).mutations@.len() { 0 } else { fmax(outs, old(self).mutations@.len() as int) })
                    && (fb >= old(self).mutations@.len() ==> fmax(outs, old(self).mutations@.len() as int) > old(self).start_ts.0 as int
                        && pend_wf_p(pends.last()) && txn.write_size + pending_bytes(pends.last()) <= usize::MAX
                        && guards_of_1pc(txn.guards@, pends.last(), false))
                    && (fb < old(self).mutations@.len() ==> txn.guards@.len() == 0))
                ||| (!old(self).try_one_pc && txn.modifies@.len() == 0)
                // [1PC-2] a one-phase request found committed already (`check_committed_record_on_err`): nothing written or
                // pending, the commit timestamp positive
                ||| (old(self).try_one_pc && r.unwrap().0@.len() == 0 && txn.modifies@.len() == 0 && txn.locks_for_1pc@.len() == 0
                    && r.unwrap().1.0 > 0)
                ||| (old(self).kind.optimistic() && !old(self).try_one_pc && old(self).secondary_keys is None && exists|states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>|
                    #[trigger] prewrite_chain(old(reader).reader.snapshot.mvcc_view(), muts::<K>(old(self).mutations@), old(self).start_ts,
                        old(self).primary@, old(self).lock_ttl, old(self).txn_size, old(self).min_commit_ts, old(self).ctx.txn_source, states, outs)
                    && txn.modifies@ == states.last())
                // [T4c-H3g] a pessimistic transaction's two-phase request: the pessimistic chain
                ||| (!old(self).kind.optimistic() && !old(self).try_one_pc && old(self).secondary_keys is None && exists|states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>|
                    #[trigger] prewrite_chain_pess(old(reader).reader.snapshot.mvcc_view(), muts::<K>(old(self).mutations@), old(self).start_ts,
                        old(self).primary@, old(self).lock_ttl, old(self).txn_size, old(self).min_commit_ts, old(self).ctx.txn_source,
                        old(self).kind.pess_fut(), states, outs)
                    && txn.modifies@ == states.last())
                // [T3b-2] an async request: the async chain, the fallback step, the reported minimum, the guards; the
                // secondaries kept exactly when no fallback happened
                ||| (old(self).kind.optimistic() && old(self).secondary_keys is Some && exists|states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, fb: int|
                    #[trigger] prewrite_chain_async(old(reader).reader.snapshot.mvcc_view(), muts::<K>(old(self).mutations@), old(self).start_ts,
                        old(self).primary@, old(self).lock_ttl, old(self).txn_size, old(self).min_commit_ts, old(self).ctx.txn_source,
                        old(self).secondary_keys, fb, states, outs)
                    && txn.modifies@ == states.last()
                    && (self.secondary_keys is Some <==> fb >= old(self).mutations@.len())
                    && r.unwrap().1.0 as int == (if fb < old(self).mutations@.len() { 0 } else { fmax(outs, old(self).mutations@.len() as int) })
                    && guards_of(txn.guards@, muts::<K>(old(self).mutations@), states, outs, fb))
                // [T4d-2] a pessimistic transaction's async request: the pessimistic async chain, as the async one
                ||| (!old(self).kind.optimistic() && old(self).secondary_keys is Some && exists|states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, fb: int|
                    #[trigger] prewrite_chain_pess_async(old(reader).reader.snapshot.mvcc_view(), muts::<K>(old(self).mutations@), old(self).start_ts,
                        old(self).primary@, old(self).lock_ttl, old(self).txn_size, old(self).min_commit_ts, old(self).ctx.txn_source,
                        old(self).kind.pess_fut(), old(self).secondary_keys, fb, states, outs)
                    && txn.modifies@ == states.last()
                    && (self.secondary_keys is Some <==> fb >= old(self).mutations@.len())
                    && r.unwrap().1.0 as int == (if fb < old(self).mutations@.len() { 0 } else { fmax(outs, old(self).mutations@.len() as int) })
                    && guards_of(txn.guards@, muts::<K>(old(self).mutations@), states, outs, fb))
            },
    {
        let ghost v = reader.reader.snapshot.mvcc_view();
        let ghost p0 = *self;
        let ghost total: Seq<K::Mutation> = self.mutations@;
        let ghost all: Seq<Mutation> = muts::<K>(total);
        let commit_kind = match (&self.secondary_keys, self.try_one_pc) {

            (_, true) => CommitKind::OnePc(self.max_commit_ts),
            (&Some(_), false) => CommitKind::Async(self.max_commit_ts),
            (&None, false) => CommitKind::TwoPc,
        };

        let mut props = TransactionProperties {
            start_ts: self.start_ts,
            kind: self.kind.txn_kind(),
            commit_kind,
            primary: &self.primary,
            txn_size: self.txn_size,
            lock_ttl: self.lock_ttl,
            min_commit_ts: self.min_commit_ts,
            need_old_value: extra_op == ExtraOp::ReadOldValue,
            is_retry_request: self.ctx.is_retry_request,
            assertion_level: self.assertion_level,
            txn_source: self.ctx.get_txn_source(),
        };

        // [port, T-slice, T3] `self.secondary_keys.as_ref().filter(|keys| !keys.is_empty()).map(|_| Key::from_raw(&self.primary))`
        // as a match (no closures)
        let async_commit_pk = match self.secondary_keys.as_ref() {
            Some(keys) if !keys.is_empty() => Some(Key::from_raw(&self.primary)),
            _ => None,
        };
        let mut async_commit_pk = async_commit_pk.as_ref();
        let mut final_min_commit_ts = TimeStamp::zero();
        let mut locks = Vec::new();
        let mut assertion_failure = None;
        let ghost mut states: Seq<Seq<Modify>> = seq![txn.modifies@];
        let ghost mut outs: Seq<MvccResult<(TimeStamp, OldValue)>> = Seq::empty();
        // [T3b-2] the fallback step, if any (the request's secondaries are handed out up to and including it)
        let ghost mut fallen: bool = false;
        let ghost mut fb: int = 0;
        let ghost sk0 = p0.secondary_keys;
        let ghost mut pends: Seq<Seq<(Key, Lock, bool)>> = seq![txn.locks_for_1pc@]; // [1PC-2] the pending locks between the steps
        let ghost onepc = p0.try_one_pc;
        proof { if txn.guards@.len() == 0 {} lemma_pending_bytes_nonneg(txn.locks_for_1pc@); }
        // [port, T-slice, T3] the loop names its iterator (`it`) for the verifier's invariants; the body is the original
        for m in it: mem::take(&mut self.mutations)
            invariant
                it.seq() == total, p0 == *old(self), total == old(self).mutations@, v == old(reader).reader.snapshot.mvcc_view(),
                old(txn).start_ts == p0.start_ts,
                rwf(reader.reader), reader.reader.snapshot == old(reader).reader.snapshot, reader.start_ts == old(reader).start_ts,
                reader.start_ts == p0.start_ts,
                view_ok(v), v == reader.reader.snapshot.mvcc_view(), !features_enabled(),
                !p0.kind.optimistic() ==> crate::ports::tikv::storage::txn::own_futs_ok(v, p0.start_ts), // [fix T-4]
                txn.start_ts == p0.start_ts, !onepc ==> txn.locks_for_1pc@.len() == 0,
                // [1PC-2] the pending locks between the steps: the buffer's, well formed, of processed keys, within the counter
                onepc == p0.try_one_pc, pends.len() == it.index() + 1, pends[0].len() == 0, txn.locks_for_1pc@ == pends.last(),
                pend_wf_p(pends.last()), p0.kind.optimistic() ==> pend_wf(pends.last()), // [T4d-5b] a pessimistic one's may be flagged
                pend_keys_of(pends.last(), all, it.index()),
                txn.write_size + pending_bytes(pends.last()) <= (if onepc { prewrite_keys_cost_1pc(all.take(it.index()), p0.primary@) }
                    else { prewrite_keys_cost(all.take(it.index()), p0.primary@, p0.secondary_keys) }),
                onepc ==> prewrite_keys_cost_1pc(all, p0.primary@) <= usize::MAX,
                fallen ==> txn.locks_for_1pc@.len() == 0,
                self.try_one_pc == (onepc && !fallen),
                onepc ==> sk0 is None,
                // [1PC-2] one-phase, every step so far but the fallback step went through (an error returned or locked the key,
                // or set the assertion failure that returns after the loop) [1PC-3c: after the fallback too, but for a later
                // `CommitTsTooLarge`, which the action's contract does not exclude under two-phase commit]
                onepc && assertion_failure is None && locks@.len() == 0 ==> forall|j: int| 0 <= j < it.index() && j != fb ==> (#[trigger] outs[j]) is Ok || too_large(outs[j]),
                props.start_ts == p0.start_ts,
                props.kind == (if p0.kind.optimistic() { TransactionKind::Optimistic(p0.kind.skips()) } else { TransactionKind::Pessimistic(p0.kind.pess_fut()) }), // [T4c-H3g]
                // [T3b-2] the commit kind follows the secondaries (async until a fallback, two-phase after); [1PC-2] one-phase until a fallback
                props.commit_kind == (if self.secondary_keys is Some { CommitKind::Async(p0.max_commit_ts) } else if self.try_one_pc { CommitKind::OnePc(p0.max_commit_ts) } else { CommitKind::TwoPc }),
                !props.need_old_value, props.assertion_level == AssertionLevel::Off,
                props.primary@ == p0.primary@, props.lock_ttl == p0.lock_ttl, props.txn_size == p0.txn_size,
                props.min_commit_ts == p0.min_commit_ts, props.txn_source == p0.ctx.txn_source,
                self.start_ts == p0.start_ts, self.primary == p0.primary, self.lock_ttl == p0.lock_ttl, self.txn_size == p0.txn_size,
                self.min_commit_ts == p0.min_commit_ts, self.ctx == p0.ctx,
                // [T3b-2] the secondaries, the primary key handle and the reported minimum across the fallback
                sk0 == p0.secondary_keys,
                self.secondary_keys == (if fallen { None::<Vec<Vec<u8>>> } else { sk0 }),
                (async_commit_pk is Some <==> (self.secondary_keys is Some && self.secondary_keys.unwrap()@.len() > 0)),
                async_commit_pk is Some ==> async_commit_pk.unwrap().0@ == enc_key(p0.primary@),
                final_min_commit_ts.0 as int == (if fallen || (sk0 is None && !onepc) { 0 } else { fmax(outs, it.index()) }),
                fallen ==> 0 <= fb < it.index() && (too_large(outs[fb]) || (outs[fb] is Ok && outs[fb].unwrap().0.0 == 0)),
                !fallen ==> fb == it.index(),
                (sk0 is Some || onepc) ==> forall|j: int| 0 <= j < fb ==> !too_large(#[trigger] outs[j]) && (outs[j] is Ok ==> outs[j].unwrap().0.0 != 0),
                locks@.len() == 0 && !onepc ==> guards_of(txn.guards@, all.take(it.index()), states, outs, fb),
                locks@.len() == 0 && onepc ==> guards_of_1pc(txn.guards@, pends.last(), fallen), // [1PC-2]
                // [1PC-2] a one-phase step reports above the start while one-phase (what the maximum rests on)
                onepc ==> forall|j: int| 0 <= j < fb ==> (#[trigger] outs[j]) is Ok ==> outs[j].unwrap().0.0 as int > p0.start_ts.0 as int,
                sk0 is None && !onepc ==> txn.guards@.len() == 0,
                kind_ok(p0), p0.start_ts.0 > 0, p0.start_ts.0 < u64::MAX, // [T4c-H3g]
                forall|j: int| 0 <= j < total.len() ==> is_encoded((#[trigger] total[j]).spec_mutation().spec_key().0@)
                    && !(total[j].spec_mutation() is SharedLock),
                forall|j: int, j2: int| 0 <= j < j2 < total.len() ==>
                    (#[trigger] total[j]).spec_mutation().spec_key().0@ != (#[trigger] total[j2]).spec_mutation().spec_key().0@,
                prewrite_keys_cost(all, p0.primary@, p0.secondary_keys) <= usize::MAX, all == muts::<K>(total),
                p0.kind.skips() ==> no_versions(v, keys_of_m::<K::Mutation>(total)),
                0 <= it.index() <= total.len(),
                states.len() == it.index() + 1, outs.len() == it.index(),
                states[0].len() == 0,
                locks@.len() == 0 ==> states.last() == txn.modifies@
                    && (forall|j: int| it.index() <= j < total.len() ==> untouched(txn.modifies@, (#[trigger] total[j]).spec_mutation().spec_key().0@)),
                locks@.len() == 0 && !onepc ==>
                    (forall|j: int| 0 <= j < it.index() ==>
                        prewrite_step_k(pfut_of(p0.kind), v, all[j].spec_key().0@, all[j], p0.start_ts, p0.primary@, p0.lock_ttl, p0.txn_size, p0.min_commit_ts, p0.ctx.txn_source,
                            sec_at(sk0, p0.primary@, all, (if fallen { fb } else { total.len() as int }), j), states[j], states[j + 1], #[trigger] outs[j])), // [T4c-H3g] by the kind
                // [1PC-2] the one-phase chain over the steps so far
                locks@.len() == 0 && onepc ==> // [T4d-5b] by the kind
                    prewrite_chain_1pc_k_to(pfut_of(p0.kind), v, all, p0.start_ts, p0.primary@, p0.lock_ttl, p0.txn_size, p0.min_commit_ts, p0.ctx.txn_source, fb, states, pends, outs, it.index()),
        {
            let ghost idx = it.index();
            let pessimistic_action = m.pessimistic_action();
            let expected_for_update_ts = m.pessimistic_expected_for_update_ts();
            let m = m.into_mutation();
            proof { assert(m == all[idx]); }
            let key = m.key().clone();
            let mutation_type = m.mutation_type();
            // [port, T-slice, T3] `&self.secondary_keys.as_ref().map(|_| vec![])` as a match (no closure)
            let secondaries_none: Option<Vec<Vec<u8>>> = match self.secondary_keys.as_ref() { Some(_) => Some(vec![]), None => None };
            let mut secondaries = &secondaries_none;
            // [port, T-slice, T3] `Some(m.key()) == async_commit_pk` as a match on the primary (no `==` on `Option<&Key>`)
            if match async_commit_pk { Some(pk) => m.key().eq(pk), None => false } {
                secondaries = &self.secondary_keys;
            }
            let need_min_commit_ts = secondaries.is_some() || self.try_one_pc;
            proof {
                lemma_prewrite_cost_step(all, p0.primary@, p0.secondary_keys, idx);
                lemma_prewrite_cost_prefix(all, p0.primary@, p0.secondary_keys, idx + 1);
                if onepc { lemma_cost_1pc_step(all, p0.primary@, idx); lemma_cost_1pc_prefix(all, p0.primary@, idx + 1); } // [1PC-2]
                // [T3b-2] the secondaries handed to the action are `secs_for`'s, and cost at most the request's
                assert(secs(*secondaries) == sec_at(sk0, p0.primary@, all, (if fallen { fb } else { total.len() as int }), idx)) by {
                    if !fallen && sk0 is Some {
                        if async_commit_pk is Some && key.0@ == enc_key(p0.primary@) {
                            assert(*secondaries == sk0);
                        } else {
                            assert(secondaries_none is Some && secondaries_none.unwrap()@.len() == 0);
                            assert(secs(*secondaries) == Some(Seq::<Seq<u8>>::empty()));
                        }
                    }
                }
                lemma_sec_bytes_nonneg(sec_bytes_arg(sk0));
                assert(sec_bytes_opt(*secondaries) <= sec_bytes_opt(sk0)) by {
                    if secondaries_none is Some {
                        assert(secondaries_none.unwrap()@.len() == 0); // S1
                        assert(sec_bytes(secondaries_none.unwrap()@) == 0); // S2
                        assert(sec_bytes_opt(secondaries_none) == 0); // S3
                    }
                    if *secondaries is Some {
                        assert(*secondaries == secondaries_none || *secondaries == sk0); // S4
                    }
                }
                lemma_pending_bytes_nonneg(pends.last()); // [1PC-2]
                assert(txn.write_size + lock_cost(key.0@, p0.primary@, m.spec_value(), sec_bytes_opt(sk0)) <= usize::MAX); // S5
                assert(prewrite_cost(key.0@, props, m, *secondaries) == lock_cost(key.0@, p0.primary@, m.spec_value(), sec_bytes_opt(*secondaries))); // S6
                assert(prewrite_fits(*txn, key.0@, props, m, *secondaries));
                if p0.kind.skips() {
                    assert(keys_of_m::<K::Mutation>(total)[idx] == key.0@);
                    assert forall|c: int| !(#[trigger] has_version(v, key.0@, c)) by {
                        assert(!has_version(v, keys_of_m::<K::Mutation>(total)[idx], c));
                    }
                }
            }
            let ghost txn_before = *txn;
            proof {
                // [fix T-4] the converted lock's `for_update_ts` bound, from the gate's `own_futs_ok`
                if props.kind is Pessimistic {
                    reveal(crate::ports::tikv::storage::txn::actions::prewrite::own_futs_ok);
                    assert(crate::ports::tikv::storage::txn::own_fut_ok(v, key.0@, props.start_ts));
                }
            }
            let prewrite_result = prewrite(
                txn,
                reader,
                &props,
                m,
                secondaries,
                pessimistic_action,
                expected_for_update_ts,
            );
            let ghost states0 = states;
            let ghost outs0 = outs;
            let ghost pends0 = pends;
            proof {
                states = states.push(txn.modifies@);
                outs = outs.push(prewrite_result);
                assert forall|j: int| 0 <= j < idx implies states[j] == states0[j] && states[j + 1] == states0[j + 1] && outs[j] == outs0[j] by {}
                assert(states[idx] == states0[idx] && states[idx + 1] == txn.modifies@ && outs[idx] == prewrite_result);
                lemma_fmax_prefix(outs0, outs, idx);
                let ghost sec_idx = secs(*secondaries);
                let ghost fbw = if fallen { fb } else { total.len() as int };
                assert(sec_at(sk0, p0.primary@, all, fbw, idx) == sec_idx);
                // [1PC-2] the pending locks after the step: unchanged, or one more (the step's, of the step's key: well formed,
                // within the counter with the batch's long value)
                if onepc && !fallen {
                    assert(props.commit_kind is OnePc);
                    if prewrite_result is Ok && txn.locks_for_1pc@ != txn_before.locks_for_1pc@ && !p0.kind.optimistic() {
                        // [T4d-5b] a pessimistic transaction's pending lock (flagged when it converts the pessimistic lock)
                        let own = lock_at(v, key.0@) is Some && lock_at(v, key.0@).unwrap().ts == p0.start_ts;
                        assert(crate::ports::tikv::storage::txn::actions::prewrite::pending_1pc_p(txn_before.locks_for_1pc@, txn.locks_for_1pc@, key.0@,
                            lock_type_of(m).unwrap(), p0.primary@, p0.start_ts, m.spec_value(), p0.txn_size, prewrite_result.unwrap().0, p0.ctx.txn_source, own));
                        let e = txn.locks_for_1pc@.last();
                        assert(pend_wf_p(txn.locks_for_1pc@)) by {
                            assert forall|i: int| 0 <= i < txn.locks_for_1pc@.len() implies ({
                                let (k, l, rm) = #[trigger] txn.locks_for_1pc@[i];
                                &&& is_encoded(k.0@)
                                &&& l.lock_type != LockType::Shared && l.lock_type != LockType::Pessimistic
                                &&& l.secondaries@.len() == 0 && l.rollback_ts@.len() == 0 && short_len(l.short_value) <= 255
                            }) by {
                                if i < txn_before.locks_for_1pc@.len() { assert(txn.locks_for_1pc@[i] == txn_before.locks_for_1pc@[i]); }
                                else { assert(txn.locks_for_1pc@[i] == e); assert(e.1.lock_type == lock_type_of(m).unwrap()); assert(short_len(e.1.short_value) <= 255); }
                            }
                        }
                        assert(pend_keys_of(txn.locks_for_1pc@, all, idx + 1)) by {
                            assert forall|i: int| #![trigger txn.locks_for_1pc@[i]] 0 <= i < txn.locks_for_1pc@.len() implies exists|j: int| 0 <= j < idx + 1 && txn.locks_for_1pc@[i].0.0@ == (#[trigger] all[j]).spec_key().0@ by {
                                if i < txn_before.locks_for_1pc@.len() {
                                    assert(txn.locks_for_1pc@[i] == txn_before.locks_for_1pc@[i]);
                                    let j = choose|j: int| 0 <= j < idx && txn_before.locks_for_1pc@[i].0.0@ == (#[trigger] all[j]).spec_key().0@;
                                    assert(0 <= j < idx + 1 && txn.locks_for_1pc@[i].0.0@ == all[j].spec_key().0@);
                                } else { assert(txn.locks_for_1pc@[i].0.0@ == all[idx].spec_key().0@); }
                            }
                        }
                        lemma_pending_bytes_push(txn_before.locks_for_1pc@, e);
                        assert(pend_cost(e) + value_cost(key.0@, m.spec_value()) == lock_cost(key.0@, p0.primary@, m.spec_value(), 0) + wrec_cost(key.0@));
                    } else if prewrite_result is Ok && txn.locks_for_1pc@ != txn_before.locks_for_1pc@ {
                        assert(pending_1pc(txn_before.locks_for_1pc@, txn.locks_for_1pc@, key.0@, lock_type_of(m).unwrap(), p0.primary@,
                            p0.start_ts, p0.lock_ttl, m.spec_value(), p0.txn_size, prewrite_result.unwrap().0, p0.ctx.txn_source));
                        let e = txn.locks_for_1pc@.last();
                        assert(pend_wf(txn.locks_for_1pc@)) by {
                            assert forall|i: int| 0 <= i < txn.locks_for_1pc@.len() implies ({
                                let (k, l, rm) = #[trigger] txn.locks_for_1pc@[i];
                                &&& is_encoded(k.0@) && !rm
                                &&& l.lock_type != LockType::Shared && l.lock_type != LockType::Pessimistic
                                &&& l.secondaries@.len() == 0 && l.rollback_ts@.len() == 0 && short_len(l.short_value) <= 255
                            }) by {
                                if i < txn_before.locks_for_1pc@.len() { assert(txn.locks_for_1pc@[i] == txn_before.locks_for_1pc@[i]); }
                                else { assert(txn.locks_for_1pc@[i] == e); assert(e.1.lock_type == lock_type_of(m).unwrap()); assert(short_len(e.1.short_value) <= 255); }
                            }
                        }
                        assert(pend_keys_of(txn.locks_for_1pc@, all, idx + 1)) by {
                            assert forall|i: int| #![trigger txn.locks_for_1pc@[i]] 0 <= i < txn.locks_for_1pc@.len() implies exists|j: int| 0 <= j < idx + 1 && txn.locks_for_1pc@[i].0.0@ == (#[trigger] all[j]).spec_key().0@ by {
                                if i < txn_before.locks_for_1pc@.len() {
                                    assert(txn.locks_for_1pc@[i] == txn_before.locks_for_1pc@[i]);
                                    let j = choose|j: int| 0 <= j < idx && txn_before.locks_for_1pc@[i].0.0@ == (#[trigger] all[j]).spec_key().0@;
                                    assert(0 <= j < idx + 1 && txn.locks_for_1pc@[i].0.0@ == all[j].spec_key().0@);
                                } else { assert(txn.locks_for_1pc@[i].0.0@ == all[idx].spec_key().0@); }
                            }
                        }
                        lemma_pending_bytes_push(txn_before.locks_for_1pc@, e);
                        assert(pend_cost(e) + value_cost(key.0@, m.spec_value()) == lock_cost(key.0@, p0.primary@, m.spec_value(), 0) + wrec_cost(key.0@));
                    } else {
                        assert(txn.locks_for_1pc@ == txn_before.locks_for_1pc@);
                        assert(pend_keys_of(txn.locks_for_1pc@, all, idx + 1)) by {
                            assert forall|i: int| #![trigger txn.locks_for_1pc@[i]] 0 <= i < txn.locks_for_1pc@.len() implies exists|j: int| 0 <= j < idx + 1 && txn.locks_for_1pc@[i].0.0@ == (#[trigger] all[j]).spec_key().0@ by {
                                let j = choose|j: int| 0 <= j < idx && txn_before.locks_for_1pc@[i].0.0@ == (#[trigger] all[j]).spec_key().0@;
                                assert(0 <= j < idx + 1 && txn.locks_for_1pc@[i].0.0@ == all[j].spec_key().0@);
                            }
                        }
                    }
                } else {
                    assert(txn.locks_for_1pc@ == txn_before.locks_for_1pc@);
                    if onepc {
                        assert(pend_keys_of(txn.locks_for_1pc@, all, idx + 1)) by {
                            assert forall|i: int| #![trigger txn.locks_for_1pc@[i]] 0 <= i < txn.locks_for_1pc@.len() implies exists|j: int| 0 <= j < idx + 1 && txn.locks_for_1pc@[i].0.0@ == (#[trigger] all[j]).spec_key().0@ by {
                                let j = choose|j: int| 0 <= j < idx && txn_before.locks_for_1pc@[i].0.0@ == (#[trigger] all[j]).spec_key().0@;
                                assert(0 <= j < idx + 1 && txn.locks_for_1pc@[i].0.0@ == all[j].spec_key().0@);
                            }
                        }
                    }
                }
                if locks@.len() == 0 {
                    // [T3b-2] the other keys stay untouched: the record written (classic, async, or the fallback's classic) concerns `key` only
                    let own = lock_at(v, key.0@) is Some && lock_at(v, key.0@).unwrap().ts == props.start_ts;
                    assert forall|j: int| idx + 1 <= j < total.len() implies untouched(txn.modifies@, (#[trigger] total[j]).spec_mutation().spec_key().0@) by {
                        let other = total[j].spec_mutation().spec_key().0@;
                        if txn.modifies@ != txn_before.modifies@ && !p0.kind.optimistic() && props.commit_kind is OnePc && prewrite_result is Ok {
                            // [T4d-5b] a pessimistic transaction's one-phase step: its long value
                            lemma_value_batch_keeps_untouched(txn_before.modifies@, txn.modifies@, key.0@, p0.start_ts, m.spec_value(), other);
                        } else if txn.modifies@ != txn_before.modifies@ && !p0.kind.optimistic() && prewrite_result is Ok && sec_idx is Some {
                            // [T4d-2] a pessimistic transaction's async record concerns `key` only
                            lemma_lock_batch_ap_keeps_untouched(txn_before.modifies@, txn.modifies@, key.0@, lock_type_of(m).unwrap(), props.primary@,
                                props.start_ts, m.spec_value(), props.txn_size, props.txn_source, sec_idx.unwrap(), other);
                        } else if txn.modifies@ != txn_before.modifies@ && !p0.kind.optimistic() {
                            // [T4c-H3g] a pessimistic transaction's record (the conversion's or the amend's) concerns `key` only
                            lemma_lock_batch_p_keeps_untouched(txn_before.modifies@, txn.modifies@, key.0@, lock_type_of(m).unwrap(), props.primary@,
                                props.start_ts, m.spec_value(), props.txn_size, props.txn_source, other);
                        } else if txn.modifies@ != txn_before.modifies@ {
                            assert(!(own || m is CheckNotExists));
                            if props.commit_kind is OnePc && prewrite_result is Ok {
                                // [1PC-2] the one-phase step's long value
                                lemma_value_batch_keeps_untouched(txn_before.modifies@, txn.modifies@, key.0@, p0.start_ts, m.spec_value(), other);
                            } else if prewrite_result is Ok && sec_idx is Some {
                                lemma_lock_batch_async_keeps_untouched(txn_before.modifies@, txn.modifies@, key.0@, lock_type_of(m).unwrap(), props.primary@,
                                    props.start_ts, props.lock_ttl, m.spec_value(), props.txn_size, prewrite_result.unwrap().0, props.txn_source, sec_idx.unwrap(), other);
                            } else {
                                lemma_lock_batch_keeps_untouched(txn_before.modifies@, txn.modifies@, key.0@, lock_type_of(m).unwrap(), props.primary@,
                                    props.start_ts, props.lock_ttl, m.spec_value(), props.txn_size, props.min_commit_ts, props.txn_source, other);
                            }
                        }
                    }
                    // [1PC-2] the guards of a one-phase request: one more with the pending lock, or as they were
                    if onepc && !fallen {
                        if prewrite_result is Ok && txn.locks_for_1pc@ != txn_before.locks_for_1pc@ {
                            assert(txn.guards@ == txn_before.guards@.push(txn.guards@.last()));
                            assert forall|i: int| #![trigger txn.locks_for_1pc@[i]] 0 <= i < txn.locks_for_1pc@.len() implies
                                exists|g: int| 0 <= g < txn.guards@.len() && (#[trigger] txn.guards@[g]).key@ == txn.locks_for_1pc@[i].0.0@ && txn.guards@[g].published@ == Some(txn.locks_for_1pc@[i].1) by {
                                if i < txn_before.locks_for_1pc@.len() {
                                    assert(txn.locks_for_1pc@[i] == txn_before.locks_for_1pc@[i]);
                                    let g = choose|g: int| 0 <= g < txn_before.guards@.len() && (#[trigger] txn_before.guards@[g]).key@ == txn_before.locks_for_1pc@[i].0.0@ && txn_before.guards@[g].published@ == Some(txn_before.locks_for_1pc@[i].1);
                                    assert(txn.guards@[g] == txn_before.guards@[g]);
                                } else {
                                    let g = txn.guards@.len() - 1;
                                    assert(txn.guards@[g] == txn.guards@.last());
                                    assert(txn.locks_for_1pc@[i] == txn.locks_for_1pc@.last());
                                }
                            }
                        } else {
                            assert(txn.guards == txn_before.guards);
                        }
                        assert(guards_of_1pc(txn.guards@, txn.locks_for_1pc@, false));
                    }
                    // [T3b-2] the guards: a new async record pushed its guard with the record published; otherwise unchanged
                    if !onepc && !fallen {
                        assert forall|j: int| 0 <= j < idx + 1 && #[trigger] async_wrote(states, outs, j) implies
                            exists|g: int| 0 <= g < txn.guards@.len() && (#[trigger] txn.guards@[g]).key@ == all[j].spec_key().0@
                                && txn.guards@[g].published@ == lock_of(states[j + 1].last()->Put_2@) by {
                            if j == idx {
                                // the step wrote an async record: the action pushed its guard with the record published
                                assert(prewrite_result is Ok && txn.modifies@ != txn_before.modifies@);
                                assert(*secondaries is Some);
                                assert(txn.guards@ == txn_before.guards@.push(txn.guards@.last()));
                                let g = txn.guards@.len() - 1;
                                assert(txn.guards@[g] == txn.guards@.last());
                                assert(txn.guards@[g].key@ == all[j].spec_key().0@);
                            } else {
                                assert(async_wrote(states0, outs0, j));
                                assert(fb == idx && all.take(idx).len() == idx && all.take(idx)[j] == all[j]);
                                let g = choose|g: int| 0 <= g < txn_before.guards@.len() && (#[trigger] txn_before.guards@[g]).key@ == all.take(idx)[j].spec_key().0@
                                    && txn_before.guards@[g].published@ == lock_of(states0[j + 1].last()->Put_2@);
                                assert(txn.guards@.len() >= txn_before.guards@.len());
                                assert(txn.guards@[g] == txn_before.guards@[g]);
                            }
                        }
                    }
                }
            }
            match prewrite_result {
                Ok((ts, old_value)) if !(need_min_commit_ts && ts.is_zero()) => {
                    if need_min_commit_ts && final_min_commit_ts < ts {
                        final_min_commit_ts = ts;
                    }
                    proof {
                        // [T3b-2] the reported minimum is the steps' maximum so far (a classic step reports 0); [1PC-2] a one-phase step's too
                        if !fallen && (sk0 is Some || onepc) {
                            assert(outs[idx] == prewrite_result && outs[idx].unwrap().0 == ts);
                            assert(fmax(outs, idx + 1) == (if ts.0 as int > fmax(outs, idx) { ts.0 as int } else { fmax(outs, idx) }));
                            assert(final_min_commit_ts.0 as int == fmax(outs, idx + 1));
                        }
                        if onepc && !fallen {
                            // [1PC-2] above the start: a fresh step's or a `CheckNotExists`'s (`prewrite_step_1pc`), a duplicate's async minimum (`view_ok`)
                            // [T4d-5b] (a converted pessimistic lock is the step's own record: above the start)
                            if lock_at(v, key.0@) is Some && lock_at(v, key.0@).unwrap().ts == p0.start_ts && lock_at(v, key.0@).unwrap().lock_type != LockType::Pessimistic {
                                assert(lock_at(v, key.0@).unwrap().use_async_commit);
                                lemma_lock_async_min(v, key.0@);
                            }
                            assert(ts.0 as int > p0.start_ts.0 as int);
                        }
                    }
                    insert_old_value_if_resolved(
                        &mut self.old_values,
                        key,
                        txn.start_ts,
                        old_value,
                        Some(mutation_type),
                    );
                }

                Ok((..)) => {
                    // If it needs min_commit_ts but min_commit_ts is zero, the lock
                    // has been prewritten and has fallen back from async commit or 1PC.
                    // We should let later keys prewrite in the old 2PC way.
                    props.commit_kind = CommitKind::TwoPc;
                    async_commit_pk = None;
                    self.secondary_keys = None;
                    self.try_one_pc = false;
                    let ghost mid = txn.modifies@; // [1PC-2] the batch before the pending locks' classic records
                    let ghost pend_fb = txn.locks_for_1pc@;
                    let ghost first = !fallen; // [1PC-2] the first fallback of the request (a later one finds nothing pending)
                    proof {
                        // [1PC-2] the pending locks are the step's predecessor's (the step wrote none: an error or a duplicate), and
                        // the counter has room for their records (within the request's one-phase cost)
                        lemma_pending_bytes_nonneg(pend_fb);
                        if onepc && first {
                            if prewrite_result is Ok { assert(prewrite_result.unwrap().0.0 == 0); }
                            assert(pend_fb == txn_before.locks_for_1pc@);
                        }
                    }
                    fallback_1pc_locks(txn);
                    // release memory locks
                    txn.guards = Vec::new();
                    final_min_commit_ts = TimeStamp::zero();
                    proof {
                        if !fallen { fallen = true; fb = idx; } // [T3b-2] the fallback step (a duplicate reporting no minimum)
                        assert(outs[fb] is Ok && outs[fb].unwrap().0.0 == 0 || too_large(outs[fb]));
                        // [1PC-2] the chain's fallback step: the batch after it is the pending locks' classic records over `mid`
                        if onepc && first {
                            assert(fb == idx);
                            states = states.drop_last().push(txn.modifies@);
                            assert(states.len() == idx + 2 && states[idx + 1] == txn.modifies@);
                            assert forall|j: int| 0 <= j <= idx implies states[j] == states0[j] by {}
                            assert(classic_of_pending(mid, txn.modifies@, pend_fb));
                            if locks@.len() == 0 {
                                assert(states0.last() == txn_before.modifies@ && states[idx] == txn_before.modifies@);
                                assert(pends0[idx] == pend_fb);
                                assert(prewrite_step_1pc_k(pfut_of(p0.kind), v, all[idx].spec_key().0@, all[idx], p0.start_ts, p0.primary@, p0.lock_ttl, p0.txn_size, p0.min_commit_ts, p0.ctx.txn_source,
                                    states[idx], mid, pends0[idx], pends0[idx], outs[idx])); // [T4d-5b] by the kind
                                assert(exists|mid2: Seq<Modify>| #[trigger] prewrite_step_1pc_k(pfut_of(p0.kind), v, all[idx].spec_key().0@, all[idx], p0.start_ts, p0.primary@, p0.lock_ttl, p0.txn_size, p0.min_commit_ts, p0.ctx.txn_source,
                                    states[idx], mid2, pends0[idx], pends0[idx], outs[idx]) && classic_of_pending(mid2, states[idx + 1], pends0[idx]));
                                // the later keys stay untouched: the classic records are of processed keys
                                assert forall|j: int| idx + 1 <= j < total.len() implies untouched(txn.modifies@, (#[trigger] total[j]).spec_mutation().spec_key().0@) by {
                                    let other = total[j].spec_mutation().spec_key().0@;
                                    assert(untouched(mid, other));
                                    assert forall|i: int| 0 <= i < pend_fb.len() implies (#[trigger] pend_fb[i]).0.0@ != other by {
                                        let j2 = choose|j2: int| 0 <= j2 < idx + 1 && pend_fb[i].0.0@ == (#[trigger] all[j2]).spec_key().0@;
                                        assert(all[j2] == total[j2].spec_mutation());
                                        assert(j2 < j);
                                    }
                                    lemma_classic_of_pending_keeps_untouched(mid, txn.modifies@, pend_fb, other);
                                }
                            }
                        }
                    }
                }
                Err(MvccError(deref!(MvccErrorInner::WriteConflict {
                    start_ts,
                    conflict_commit_ts,
                    ..
                }))) if conflict_commit_ts > start_ts => {
                    return check_committed_record_on_err(prewrite_result, txn, reader, &key);
                }
                Err(MvccError(deref!(MvccErrorInner::PessimisticLockNotFound { .. }))) => {
                    return check_committed_record_on_err(prewrite_result, txn, reader, &key);
                }
                Err(MvccError(deref!(MvccErrorInner::CommitTsTooLarge { .. }))) => {
                    // The prewrite might be a retry and the record may have been committed.
                    // So, we need to prevent the fallback to avoid duplicate commits.
                    if let Ok(res) =
                        check_committed_record_on_err(prewrite_result, txn, reader, &key)
                    {
                        return Ok(res);
                    }
                    // fallback to not using async commit or 1pc
                    props.commit_kind = CommitKind::TwoPc;
                    async_commit_pk = None;
                    self.secondary_keys = None;
                    self.try_one_pc = false;
                    let ghost mid = txn.modifies@; // [1PC-2] the batch before the pending locks' classic records
                    let ghost pend_fb = txn.locks_for_1pc@;
                    let ghost first = !fallen; // [1PC-2] the first fallback of the request (a later one finds nothing pending)
                    proof {
                        // [1PC-2] the pending locks are the step's predecessor's (the step wrote none: an error or a duplicate), and
                        // the counter has room for their records (within the request's one-phase cost)
                        lemma_pending_bytes_nonneg(pend_fb);
                        if onepc && first {
                            if prewrite_result is Ok { assert(prewrite_result.unwrap().0.0 == 0); }
                            assert(pend_fb == txn_before.locks_for_1pc@);
                        }
                    }
                    fallback_1pc_locks(txn);
                    // release memory locks
                    txn.guards = Vec::new();
                    final_min_commit_ts = TimeStamp::zero();
                    proof {
                        if !fallen { fallen = true; fb = idx; } // [T3b-2] the fallback step (`CommitTsTooLarge`)
                        assert(too_large(prewrite_result));
                        assert(too_large(outs[fb]) || (outs[fb] is Ok && outs[fb].unwrap().0.0 == 0));
                        if onepc && first {
                            assert(fb == idx);
                            states = states.drop_last().push(txn.modifies@);
                            assert(states.len() == idx + 2 && states[idx + 1] == txn.modifies@);
                            assert forall|j: int| 0 <= j <= idx implies states[j] == states0[j] by {}
                            assert(classic_of_pending(mid, txn.modifies@, pend_fb));
                            if locks@.len() == 0 {
                                assert(states0.last() == txn_before.modifies@ && states[idx] == txn_before.modifies@);
                                assert(pends0[idx] == pend_fb);
                                assert(prewrite_step_1pc_k(pfut_of(p0.kind), v, all[idx].spec_key().0@, all[idx], p0.start_ts, p0.primary@, p0.lock_ttl, p0.txn_size, p0.min_commit_ts, p0.ctx.txn_source,
                                    states[idx], mid, pends0[idx], pends0[idx], outs[idx])); // [T4d-5b] by the kind
                                assert(exists|mid2: Seq<Modify>| #[trigger] prewrite_step_1pc_k(pfut_of(p0.kind), v, all[idx].spec_key().0@, all[idx], p0.start_ts, p0.primary@, p0.lock_ttl, p0.txn_size, p0.min_commit_ts, p0.ctx.txn_source,
                                    states[idx], mid2, pends0[idx], pends0[idx], outs[idx]) && classic_of_pending(mid2, states[idx + 1], pends0[idx]));
                                // the later keys stay untouched: the classic records are of processed keys
                                assert forall|j: int| idx + 1 <= j < total.len() implies untouched(txn.modifies@, (#[trigger] total[j]).spec_mutation().spec_key().0@) by {
                                    let other = total[j].spec_mutation().spec_key().0@;
                                    assert(untouched(mid, other));
                                    assert forall|i: int| 0 <= i < pend_fb.len() implies (#[trigger] pend_fb[i]).0.0@ != other by {
                                        let j2 = choose|j2: int| 0 <= j2 < idx + 1 && pend_fb[i].0.0@ == (#[trigger] all[j2]).spec_key().0@;
                                        assert(all[j2] == total[j2].spec_mutation());
                                        assert(j2 < j);
                                    }
                                    lemma_classic_of_pending_keeps_untouched(mid, txn.modifies@, pend_fb, other);
                                }
                            }
                        }
                    }
                }
                Err(MvccError(deref!(MvccErrorInner::KeyIsLocked { .. }))) => {
                    match check_committed_record_on_err(prewrite_result, txn, reader, &key) {
                        Ok(res) => return Ok(res),
                        Err(e) => locks.push(Err(e.into())),
                    }
                }
                Err(e @ MvccError(deref!(MvccErrorInner::AssertionFailed { .. }))) => {
                    if assertion_failure.is_none() {
                        assertion_failure = Some(e);
                    }
                }
                Err(e) => return Err(Error::from(e)),
            }
            proof {
                if !fallen { fb = idx + 1; } // [T3b-2] no fallback yet: the fallback index tracks the position
                pends = pends.push(txn.locks_for_1pc@); // [1PC-2] the pending locks after the step (none after a fallback)
                assert(pends.last() == txn.locks_for_1pc@);
                assert forall|j: int| 0 <= j < idx + 1 implies pends[j] == pends0[j] by {}
                if onepc {
                    // [1PC-2] the one-phase chain one step longer: the step was a pending one (no fallback yet), the fallback step
                    // (this iteration), or a classic one (after an earlier fallback)
                    if locks@.len() == 0 {
                        assert(states[idx] == states0[idx] && pends[idx] == pends0[idx] && outs[idx] == prewrite_result);
                        assert(states[idx + 1] == txn.modifies@ && pends[idx + 1] == txn.locks_for_1pc@);
                        if !fallen {
                            assert(fb == idx + 1);
                            assert(prewrite_step_1pc_k(pfut_of(p0.kind), v, all[idx].spec_key().0@, all[idx], p0.start_ts, p0.primary@, p0.lock_ttl, p0.txn_size, p0.min_commit_ts, p0.ctx.txn_source,
                                states[idx], states[idx + 1], pends[idx], pends[idx + 1], outs[idx])); // [T4d-5b] by the kind
                            assert(!too_large(outs[idx]) && (outs[idx] is Ok ==> outs[idx].unwrap().0.0 != 0));
                        } else if fb == idx {
                            assert(pends[idx + 1].len() == 0);
                        } else {
                            assert(fb < idx);
                            assert(props.commit_kind is TwoPc);
                            assert(secs(*secondaries) is None);
                            assert(prewrite_step_k(pfut_of(p0.kind), v, all[idx].spec_key().0@, all[idx], p0.start_ts, p0.primary@, p0.lock_ttl, p0.txn_size, p0.min_commit_ts, p0.ctx.txn_source, None,
                                states[idx], states[idx + 1], outs[idx]));
                            assert(pends[idx + 1].len() == 0);
                        }
                        // [T4d-5b] the chain's clauses one by one (the earlier steps as at the loop's head)
                        let pf = pfut_of(p0.kind);
                        assert forall|j: int| 0 <= j < fb implies prewrite_step_1pc_k(pf, v, all[j].spec_key().0@, all[j], p0.start_ts, p0.primary@, p0.lock_ttl,
                            p0.txn_size, p0.min_commit_ts, p0.ctx.txn_source, states[j], states[j + 1], pends[j], pends[j + 1], #[trigger] outs[j])
                            && !too_large(outs[j]) && (outs[j] is Ok ==> outs[j].unwrap().0.0 != 0) by {
                            if j < idx {
                                assert(states[j] == states0[j] && states[j + 1] == states0[j + 1] && pends[j] == pends0[j] && pends[j + 1] == pends0[j + 1] && outs[j] == outs0[j]);
                            }
                        }
                        if fb < idx {
                            let mid = choose|mid: Seq<Modify>| #[trigger] prewrite_step_1pc_k(pf, v, all[fb].spec_key().0@, all[fb], p0.start_ts, p0.primary@, p0.lock_ttl,
                                p0.txn_size, p0.min_commit_ts, p0.ctx.txn_source, states0[fb], mid, pends0[fb], pends0[fb], outs0[fb])
                                && classic_of_pending(mid, states0[fb + 1], pends0[fb]);
                            assert(states[fb] == states0[fb] && states[fb + 1] == states0[fb + 1] && pends[fb] == pends0[fb] && pends[fb + 1] == pends0[fb + 1] && outs[fb] == outs0[fb]);
                            assert(prewrite_step_1pc_k(pf, v, all[fb].spec_key().0@, all[fb], p0.start_ts, p0.primary@, p0.lock_ttl,
                                p0.txn_size, p0.min_commit_ts, p0.ctx.txn_source, states[fb], mid, pends[fb], pends[fb], outs[fb])
                                && classic_of_pending(mid, states[fb + 1], pends[fb]));
                        }
                        assert forall|j: int| fb < j < idx + 1 implies prewrite_step_k(pf, v, all[j].spec_key().0@, all[j], p0.start_ts, p0.primary@, p0.lock_ttl,
                            p0.txn_size, p0.min_commit_ts, p0.ctx.txn_source, None, states[j], states[j + 1], #[trigger] outs[j]) && pends[j + 1].len() == 0 by {
                            if j < idx {
                                assert(states[j] == states0[j] && states[j + 1] == states0[j + 1] && pends[j + 1] == pends0[j + 1] && outs[j] == outs0[j]);
                            }
                        }
                        // [proof hint, 2026-11-04] the chain's plain conjuncts first: every sub-assertion held on its own
                        // but the whole was flaky once the crate grew (quinn's `From<VarInt> for u64` specification)
                        assert(0 <= idx + 1 <= all.len());
                        assert(states.len() == idx + 2 && outs.len() == idx + 1 && pends.len() == idx + 2);
                        assert(states[0].len() == 0 && pends[0].len() == 0);
                        assert(0 <= fb <= idx + 1);
                        if fb < idx + 1 {
                            assert(too_large(outs[fb]) || (outs[fb] is Ok && outs[fb].unwrap().0.0 == 0));
                            assert(pends[fb + 1].len() == 0);
                        }
                        // [proof hint, 2026-12-18] each quantified clause by name, then the chain away from this context
                        assert(chain_1pc_k_before(pfut_of(p0.kind), v, all, p0.start_ts, p0.primary@, p0.lock_ttl, p0.txn_size, p0.min_commit_ts, p0.ctx.txn_source, fb, states, pends, outs, idx + 1));
                        assert(chain_1pc_k_after(pfut_of(p0.kind), v, all, p0.start_ts, p0.primary@, p0.lock_ttl, p0.txn_size, p0.min_commit_ts, p0.ctx.txn_source, fb, states, pends, outs, idx + 1));
                        assert(chain_1pc_k_at(pfut_of(p0.kind), v, all, p0.start_ts, p0.primary@, p0.lock_ttl, p0.txn_size, p0.min_commit_ts, p0.ctx.txn_source, fb, states, pends, outs, idx + 1));
                        lemma_chain_1pc_k_to_intro(pfut_of(p0.kind), v, all, p0.start_ts, p0.primary@, p0.lock_ttl, p0.txn_size, p0.min_commit_ts, p0.ctx.txn_source, fb, states, pends, outs, idx + 1);
                    }
                    if fallen { assert(txn.locks_for_1pc@.len() == 0); }
                    assert(pend_keys_of(pends.last(), all, idx + 1));
                    assert(txn.write_size + pending_bytes(pends.last()) <= prewrite_keys_cost_1pc(all.take(idx + 1), p0.primary@));
                }
                if locks@.len() == 0 && !onepc {
                    assert(all.take(idx + 1).len() == idx + 1); // G1
                    assert forall|j: int| 0 <= j < idx + 1 implies all.take(idx + 1)[j] == all[j] by {} // G2
                    if fb < idx + 1 {
                        assert(txn.guards@.len() == 0); // G3
                    } else {
                        assert forall|j: int| 0 <= j < idx + 1 && #[trigger] async_wrote(states, outs, j) implies
                            exists|g: int| 0 <= g < txn.guards@.len() && (#[trigger] txn.guards@[g]).key@ == all.take(idx + 1)[j].spec_key().0@
                                && txn.guards@[g].published@ == lock_of(states[j + 1].last()->Put_2@) by {} // G4
                    }
                    assert(guards_of(txn.guards@, all.take(idx + 1), states, outs, fb)); // G5
                }
            }
        }

        if let Some(e) = assertion_failure {
            return Err(Error::from(e));
        }
        proof {
            if locks@.len() == 0 && onepc {
                // [1PC-2] the one-phase chain over every step; without a fallback the maximum above the start
                assert(prewrite_chain_1pc_k_to(pfut_of(p0.kind), v, all, p0.start_ts, p0.primary@, p0.lock_ttl, p0.txn_size, p0.min_commit_ts, p0.ctx.txn_source, fb, states, pends, outs, all.len() as int));
                assert(self.try_one_pc <==> fb >= all.len());
                if !fallen {
                    assert forall|j: int| 0 <= j < all.len() implies (#[trigger] outs[j]) is Ok && outs[j].unwrap().0.0 as int > p0.start_ts.0 as int by {
                        assert(!too_large(outs[j]));
                        if outs[j] is Err { assert(false); } // a one-phase step that failed otherwise returned the error or locked the key
                    }
                    lemma_fmax_above(outs, all.len() as int, p0.start_ts.0 as int);
                    assert(all.take(all.len() as int) =~= all);
                    assert(txn.write_size + pending_bytes(pends.last()) <= usize::MAX);
                }
                if p0.kind.optimistic() {
                    lemma_chain_1pc_k_none(v, all, p0.start_ts, p0.primary@, p0.lock_ttl, p0.txn_size, p0.min_commit_ts, p0.ctx.txn_source, fb, states, pends, outs, all.len() as int);
                    assert(prewrite_chain_1pc(v, all, p0.start_ts, p0.primary@, p0.lock_ttl, p0.txn_size, p0.min_commit_ts, p0.ctx.txn_source, fb, states, pends, outs));
                } else {
                    // [T4d-5b] a pessimistic transaction's one-phase chain
                    assert(prewrite_chain_1pc_pess(v, all, p0.start_ts, p0.primary@, p0.lock_ttl, p0.txn_size, p0.min_commit_ts, p0.ctx.txn_source,
                        p0.kind.pess_fut(), fb, states, pends, outs));
                }
            }
            if locks@.len() == 0 && !onepc {
                assert(all.take(total.len() as int) =~= all);
                let ghost fbf = if fallen { fb } else { total.len() as int };
                if sk0 is None {
                    assert forall|j: int| 0 <= j < all.len() implies sec_at(sk0, p0.primary@, all, fbf, j) is None by {}
                    if p0.kind.optimistic() {
                        assert(prewrite_chain(v, all, p0.start_ts, p0.primary@, p0.lock_ttl, p0.txn_size, p0.min_commit_ts, p0.ctx.txn_source, states, outs));
                    } else {
                        // [T4c-H3g] a pessimistic transaction's two-phase request: the pessimistic chain
                        assert(prewrite_chain_pess(v, all, p0.start_ts, p0.primary@, p0.lock_ttl, p0.txn_size, p0.min_commit_ts, p0.ctx.txn_source,
                            p0.kind.pess_fut(), states, outs));
                    }
                } else {
                    // [T3b-2] the async chain with its fallback step, the reported minimum, the guards; [T4d-2] the pessimistic one
                    if p0.kind.optimistic() {
                        assert(prewrite_chain_async(v, all, p0.start_ts, p0.primary@, p0.lock_ttl, p0.txn_size, p0.min_commit_ts, p0.ctx.txn_source, sk0, fbf, states, outs));
                    } else {
                        assert(prewrite_chain_pess_async(v, all, p0.start_ts, p0.primary@, p0.lock_ttl, p0.txn_size, p0.min_commit_ts, p0.ctx.txn_source,
                            p0.kind.pess_fut(), sk0, fbf, states, outs));
                    }
                    assert(self.secondary_keys is Some <==> fbf >= all.len());
                    assert(fbf == fb);
                    assert(guards_of(txn.guards@, all, states, outs, fbf));
                }
            }
        }
        Ok((locks, final_min_commit_ts))
    }

    /// Prepare a WriteResult object from the results of executing the prewrite.
    fn write_result(
        self,
        locks: Vec<std::result::Result<(), StorageError>>,
        mut txn: MvccTxn,
        final_min_commit_ts: TimeStamp,
        rows: usize,
        async_apply_prewrite: bool,
    ) -> (r: WriteResult)
        requires
            !self.try_one_pc ==> txn.locks_for_1pc@.len() == 0,
            // [1PC-2] a one-phase commit (no fallback): a timestamp, the pending locks well formed, room for their records
            self.try_one_pc ==> self.secondary_keys is None,
            txn.start_ts == self.start_ts, // [1PC-2] the buffer is the request's (the records carry its start)
            self.try_one_pc && locks@.len() == 0 ==> final_min_commit_ts.0 != 0 && pend_wf_p(txn.locks_for_1pc@) // [T4d-5b] flagged ones too
                && txn.write_size + pending_bytes(txn.locks_for_1pc@) <= usize::MAX,
        ensures
            !self.try_one_pc ==> r.to_be_write.modifies@ == (if locks@.len() == 0 { txn.modifies@ } else { Seq::<Modify>::empty() }),
            r.pr is PrewriteResult, // [T2-4g] the reply is the prewrite's result
            // [T3b-2] the reply's minimum (an async request's aggregate; 0 for a classic one), the guards handed to the write
            r.pr->PrewriteResult_result.min_commit_ts == (if self.secondary_keys is Some { final_min_commit_ts } else { TimeStamp(0) }),
            locks@.len() == 0 ==> r.lock_guards@ == txn.guards@,
            locks@.len() != 0 ==> r.lock_guards@.len() == 0,
            // [1PC-2] the one-phase commit: the pending locks' records at the maximum, the reply's commit timestamp, the status
            // made known; nothing without a write
            self.try_one_pc && locks@.len() == 0 && pend_wf(txn.locks_for_1pc@) ==>
                records_of_pending(txn.modifies@, r.to_be_write.modifies@, txn.locks_for_1pc@, self.start_ts, final_min_commit_ts.0 as int),
            // [T4d-5b] a pessimistic transaction's: the flagged locks deleted after their records
            self.try_one_pc && locks@.len() == 0 ==> records_of_pending_p(txn.modifies@, r.to_be_write.modifies@, txn.locks_for_1pc@, self.start_ts, final_min_commit_ts.0 as int)
                && r.pr->PrewriteResult_result.one_pc_commit_ts == final_min_commit_ts
                && r.known_txn_status@ == seq![(self.start_ts, final_min_commit_ts)],
            !self.try_one_pc ==> r.pr->PrewriteResult_result.one_pc_commit_ts.0 == 0,
            locks@.len() != 0 ==> r.to_be_write.modifies@.len() == 0 && r.pr->PrewriteResult_result.one_pc_commit_ts.0 == 0,
    {
        let async_commit_ts = if self.secondary_keys.is_some() {
            final_min_commit_ts
        } else {
            TimeStamp::zero()
        };

        let mut result = if locks.is_empty() {
            let (one_pc_commit_ts, released_locks) =
                one_pc_commit(self.try_one_pc, &mut txn, final_min_commit_ts);

            let pr = ProcessResult::PrewriteResult {
                result: PrewriteResult {
                    locks: vec![],
                    min_commit_ts: async_commit_ts,
                    one_pc_commit_ts,
                },
            };
            let extra = TxnExtra {
                old_values: self.old_values,
                // Set one_pc flag in TxnExtra to let CDC skip handling the resolver.
                one_pc: self.try_one_pc,
                allowed_in_flashback: false,
            };
            // Here the lock guards are taken and will be released after the write finishes.
            // If an error (KeyIsLocked or WriteConflict) occurs before, these lock guards
            // are dropped along with `txn` automatically.
            let lock_guards = txn.take_guards();
            let new_acquired_locks = txn.take_new_locks();
            let mut to_be_write = WriteData::new(txn.into_modifies(), extra);
            to_be_write.set_disk_full_opt(self.ctx.get_disk_full_opt());

            WriteResult {
                ctx: self.ctx,
                to_be_write,
                rows,
                pr,
                lock_info: vec![],
                released_locks,
                new_acquired_locks,
                lock_guards,
                response_policy: ResponsePolicy::OnApplied,
                known_txn_status: if !one_pc_commit_ts.is_zero() {
                    vec![(self.start_ts, one_pc_commit_ts)]
                } else {
                    vec![]
                },
            }
        } else {
            // Skip write stage if some keys are locked.
            let pr = ProcessResult::PrewriteResult {
                result: PrewriteResult {
                    locks,
                    min_commit_ts: async_commit_ts,
                    one_pc_commit_ts: TimeStamp::zero(),
                },
            };
            WriteResult {
                ctx: self.ctx,
                to_be_write: write_data_default(), // [port, T-slice, T9-call] `WriteData::default()`
                rows,
                pr,
                lock_info: vec![],
                released_locks: ReleasedLocks::new(),
                new_acquired_locks: vec![],
                lock_guards: vec![],
                response_policy: ResponsePolicy::OnApplied,
                known_txn_status: vec![],
            }
        };

        // Currently if `try_one_pc` is set, it must have succeeded here.
        if (!async_commit_ts.is_zero() || self.try_one_pc) && async_apply_prewrite {
            result.response_policy = ResponsePolicy::OnCommitted
        }

        result
    }
}

/// Encapsulates things which must be done differently for optimistic or
/// pessimistic transactions.
pub trait PrewriteKind {
    type Mutation: MutationLock;

    /// The optimistic kind, and (for it) whether the constraint check is skipped.
    spec fn optimistic(&self) -> bool;
    spec fn skips(&self) -> bool;
    /// [T4c-H3g] The pessimistic kind's `for_update_ts`.
    spec fn pess_fut(&self) -> TimeStamp;

    fn txn_kind(&self) -> (r: TransactionKind)
        ensures
            self.optimistic() ==> r == TransactionKind::Optimistic(self.skips()),
            !self.optimistic() ==> r == TransactionKind::Pessimistic(self.pess_fut());

    // [port, T-slice, T9-syntax] the mutations as `&mut Vec<_>` (upstream `&mut [_]`: the verifier has no slice
    // coercion); the callers pass the vector. The `impl Snapshot` / `impl LockManager` arguments as named type
    // parameters: the verifier does not carry a trait contract over an anonymous `impl` parameter into the
    // implementation
    fn can_skip_constraint_check<S: Snapshot, L: LockManager>(
        &mut self,
        _mutations: &mut Vec<Self::Mutation>,
        _snapshot: &S,
        _context: &mut WriteContext<'_, L>,
    ) -> (r: Result<()>)
        ensures
            // the mutations reordered (the forward scan sorts them), nothing else of them changed
            _mutations@.to_multiset() == old(_mutations)@.to_multiset(),
            exists|perm: Seq<int>| #[trigger] permuted(old(_mutations)@, _mutations@, perm),
            self.optimistic() == old(self).optimistic(),
            self.pess_fut() == old(self).pess_fut(), // [T4c-H3g]
            // (stated field by field: a spec method on the `impl LockManager` context crashes the verifier)
            _context.extra_op == old(_context).extra_op, _context.async_apply_prewrite == old(_context).async_apply_prewrite,
            // the skip flag is set only over keys with no version at all (the hypotheses the caller has are inside the
            // implication: a trait `requires` over the `impl Snapshot` argument is not visible to the implementation)
            r is Ok ==> (self.skips() == old(self).skips()
                || (self.skips() && (view_ok(_snapshot.mvcc_view()) && encoded_keys(keys_of_m::<Self::Mutation>(_mutations@))
                    ==> no_versions(_snapshot.mvcc_view(), keys_of_m::<Self::Mutation>(_mutations@))))),
    {
        proof { lemma_identity_perm(_mutations@); }
        Ok(())
    }
}


/// Optimistic `PreWriteKind`.
pub struct Optimistic {
    pub skip_constraint_check: bool,
}
impl PrewriteKind for Optimistic {
    type Mutation = Mutation;
    open spec fn optimistic(&self) -> bool { true }
    open spec fn skips(&self) -> bool { self.skip_constraint_check }
    open spec fn pess_fut(&self) -> TimeStamp { TimeStamp(0) }
    fn txn_kind(&self) -> (r: TransactionKind) {
        TransactionKind::Optimistic(self.skip_constraint_check)
    }
    fn can_skip_constraint_check<S: Snapshot, L: LockManager>(
        &mut self,
        mutations: &mut Vec<Self::Mutation>,
        snapshot: &S,
        context: &mut WriteContext<'_, L>,
    ) -> (r: Result<()>) {
        let ghost v = snapshot.mvcc_view();
        proof { lemma_identity_perm(mutations@); }
        if mutations.len() > FORWARD_MIN_MUTATIONS_NUM {
            sort_mutations_by_key(mutations); // [port, T-slice, T9-call] `mutations.sort_by(|a, b| a.key().cmp(b.key()))`
            let left_key = mutations[0].key(); // [port, T-slice, T3] `mutations.first().unwrap().key()`
            let right_key = mutations[mutations.len() - 1] // [port, T-slice, T3] `mutations.last().unwrap()`
                .key()
                .clone()
                .append_ts(TimeStamp::zero());
            if !has_data_in_range(
                snapshot_clone(snapshot), // [port, T-slice, T9-call] `snapshot.clone()`
                CF_WRITE,
                left_key,
                &right_key,
                &mut context.statistics.write,
            )? {
                proof {
                    let keys = keys_of_m::<Self::Mutation>(mutations@);
                    assert(view_ok(snapshot.mvcc_view()) && encoded_keys(keys) ==> no_versions(snapshot.mvcc_view(), keys)) by {
                        if view_ok(v) && encoded_keys(keys) {
                            assert(cf_of(v, CF_WRITE) == v.write);
                            assert forall|j: int| 0 <= j < keys.len() implies #[trigger] keys[j] == mutations@[j].spec_key().0@ by {}
                            lemma_range_empty(v, keys);
                        }
                    }
                }
                self.skip_constraint_check = true;
            }
        }
        Ok(())
    }
}


/// Pessimistic `PreWriteKind`.
pub struct Pessimistic {
    pub for_update_ts: TimeStamp,
}
impl PrewriteKind for Pessimistic {
    type Mutation = PessimisticMutation;
    open spec fn optimistic(&self) -> bool { false }
    open spec fn skips(&self) -> bool { false }
    open spec fn pess_fut(&self) -> TimeStamp { self.for_update_ts }
    fn txn_kind(&self) -> (r: TransactionKind) {
        TransactionKind::Pessimistic(self.for_update_ts)
    }
}

/// The type of mutation and, optionally, its extra information, differing for
/// the optimistic and pessimistic transaction.
/// For optimistic txns, this is `Mutation`.
/// For pessimistic txns, this is `PessimisticMutation` which contains a
/// `Mutation` and some other extra information necessary for pessimistic txns.
pub trait MutationLock {
    spec fn spec_mutation(&self) -> Mutation;
    spec fn spec_action(&self) -> PrewriteRequestPessimisticAction;
    spec fn spec_expected_for_update_ts(&self) -> Option<TimeStamp>;
    fn pessimistic_action(&self) -> (r: PrewriteRequestPessimisticAction) ensures r == self.spec_action();
    fn pessimistic_expected_for_update_ts(&self) -> (r: Option<TimeStamp>) ensures r == self.spec_expected_for_update_ts();
    fn into_mutation(self) -> (r: Mutation) ensures r == self.spec_mutation();
}
impl MutationLock for Mutation {
    open spec fn spec_mutation(&self) -> Mutation { *self }
    open spec fn spec_action(&self) -> PrewriteRequestPessimisticAction { PrewriteRequestPessimisticAction::SkipPessimisticCheck }
    open spec fn spec_expected_for_update_ts(&self) -> Option<TimeStamp> { None }
    fn pessimistic_action(&self) -> (r: PrewriteRequestPessimisticAction) {
        SkipPessimisticCheck
    }
    fn pessimistic_expected_for_update_ts(&self) -> (r: Option<TimeStamp>) {
        None
    }
    fn into_mutation(self) -> (r: Mutation) {
        self
    }
}

#[derive(Debug)]
pub struct PessimisticMutation {
    pub mutation: Mutation,
    /// Indicates what kind of operations(checks) need to be performed, and also
    /// implies the type of the lock status.
    pub pessimistic_action: PrewriteRequestPessimisticAction,
    /// Specifies whether it needs to check the `for_update_ts` field in the
    /// pessimistic lock during prewrite. If any, the check only passes if the
    /// `for_update_ts` field in pessimistic lock is not greater than the
    /// expected value.
    pub expected_for_update_ts: Option<TimeStamp>,
}

impl MutationLock for PessimisticMutation {
    open spec fn spec_mutation(&self) -> Mutation { self.mutation }
    open spec fn spec_action(&self) -> PrewriteRequestPessimisticAction { self.pessimistic_action }
    open spec fn spec_expected_for_update_ts(&self) -> Option<TimeStamp> { self.expected_for_update_ts }
    fn pessimistic_action(&self) -> (r: PrewriteRequestPessimisticAction) {
        self.pessimistic_action
    }
    fn pessimistic_expected_for_update_ts(&self) -> (r: Option<TimeStamp>) {
        self.expected_for_update_ts
    }
    fn into_mutation(self) -> (r: Mutation) {
        self.mutation
    }
}

impl PessimisticMutation {
    pub fn new(mutation: Mutation, pessimistic_action: PrewriteRequestPessimisticAction) -> Self {
        Self {
            mutation,
            pessimistic_action,
            expected_for_update_ts: None,
        }
    }
}

// [port, T-slice, T9-derive] the conversion's specification trait (vstd's `From` contract), as for `TimeStamp`
impl vstd::std_specs::convert::FromSpecImpl<(Mutation, PrewriteRequestPessimisticAction)> for PessimisticMutation {
    open spec fn obeys_from_spec() -> bool { false }
    open spec fn from_spec(value: (Mutation, PrewriteRequestPessimisticAction)) -> PessimisticMutation {
        PessimisticMutation { mutation: value.0, pessimistic_action: value.1, expected_for_update_ts: None }
    }
}

impl From<(Mutation, PrewriteRequestPessimisticAction)> for PessimisticMutation {
    fn from(value: (Mutation, PrewriteRequestPessimisticAction)) -> Self {
        PessimisticMutation::new(value.0, value.1)
    }
}

/// Commits a 1pc transaction if possible, returns the commit ts and released
/// locks on success.
pub fn one_pc_commit(
    try_one_pc: bool,
    txn: &mut MvccTxn,
    final_min_commit_ts: TimeStamp,
) -> (r: (TimeStamp, ReleasedLocks))
    requires
        !try_one_pc ==> old(txn).locks_for_1pc@.len() == 0,
        // [1PC-2] the one-phase commit: a timestamp, well-formed pending locks, room for their records
        // [T4d-5b] a pessimistic transaction's may be flagged (`pend_wf_p`)
        try_one_pc ==> final_min_commit_ts.0 != 0 && pend_wf_p(old(txn).locks_for_1pc@)
            && old(txn).write_size + pending_bytes(old(txn).locks_for_1pc@) <= usize::MAX,
    ensures
        r.1.0@.len() == rm_count(old(txn).locks_for_1pc@), txn.locks_for_1pc@.len() == 0, txn.start_ts == old(txn).start_ts,
        txn.new_locks == old(txn).new_locks, txn.guards == old(txn).guards, txn.concurrency_manager == old(txn).concurrency_manager,
        !try_one_pc ==> r.0.0 == 0 && *txn == *old(txn),
        try_one_pc ==> r.0 == final_min_commit_ts
            && records_of_pending_p(old(txn).modifies@, txn.modifies@, old(txn).locks_for_1pc@, old(txn).start_ts, final_min_commit_ts.0 as int)
            && txn.write_size <= old(txn).write_size + pending_bytes(old(txn).locks_for_1pc@),
        try_one_pc && pend_wf(old(txn).locks_for_1pc@) ==>
            records_of_pending(old(txn).modifies@, txn.modifies@, old(txn).locks_for_1pc@, old(txn).start_ts, final_min_commit_ts.0 as int),
{
    if try_one_pc {
        assert!(final_min_commit_ts.0 != 0); // [port, T-slice, T3] `assert_ne!`; [1PC-2] `.0`: no `PartialEq` for the verifier
        // All keys can be successfully locked and `try_one_pc` is set. Try to directly
        // commit them.
        let released_locks = handle_1pc_locks(txn, final_min_commit_ts);
        (final_min_commit_ts, released_locks)
    } else {
        assert!(txn.locks_for_1pc.is_empty());
        proof { assert(old(txn).locks_for_1pc@ =~= Seq::<(Key, Lock, bool)>::empty()); assert(rm_count(old(txn).locks_for_1pc@) == 0); }
        (TimeStamp::zero(), ReleasedLocks::new())
    }
}

/// [T4d-5b] The flag count grows by the next lock's flag.
pub proof fn lemma_rm_count_step(pend: Seq<(Key, Lock, bool)>, i: int)
    requires 0 <= i < pend.len(),
    ensures rm_count(pend.take(i + 1)) == rm_count(pend.take(i)) + if pend[i].2 { 1int } else { 0int },
{
    assert(pend.take(i + 1).drop_last() =~= pend.take(i));
    assert(pend.take(i + 1).last() == pend[i]);
}

/// [T4d-5b] The flag count is at most the count of locks.
pub proof fn lemma_rm_count_bound(pend: Seq<(Key, Lock, bool)>)
    ensures 0 <= rm_count(pend) <= pend.len(),
    decreases pend.len(),
{
    if pend.len() > 0 { lemma_rm_count_bound(pend.drop_last()); }
}

/// [T4d-5b] Without a flag `records_of_pending_p` is `records_of_pending` (the positions are the indexes).
pub proof fn lemma_records_p_plain(old: Seq<Modify>, new: Seq<Modify>, pend: Seq<(Key, Lock, bool)>, start_ts: TimeStamp, c: int)
    requires records_of_pending_p(old, new, pend, start_ts, c), forall|i: int| 0 <= i < pend.len() ==> !(#[trigger] pend[i]).2,
    ensures records_of_pending(old, new, pend, start_ts, c),
{
    assert forall|i: int| 0 <= i <= pend.len() implies rm_count(#[trigger] pend.take(i)) == 0 by {
        lemma_rm_count_zero(pend, i);
    }
    let n = old.len() as int;
    assert forall|i: int| 0 <= i < pend.len() implies (#[trigger] new[n + i]) is Put && new[n + i]->Put_0@ == CF_WRITE@
        && new[n + i]->Put_1.0@ == with_ts(pend[i].0.0@, c)
        && write_of(new[n + i]->Put_2@) is Some
        && write_matches(write_of(new[n + i]->Put_2@).unwrap(), commit_record(pend[i].1, start_ts, c)) by {
        assert(rm_count(pend.take(i)) == 0);
        assert(pend_pos(pend, i) == i);
    }
    assert(rm_count(pend.take(pend.len() as int)) == 0);
    assert(pend.take(pend.len() as int) =~= pend);
}

proof fn lemma_rm_count_zero(pend: Seq<(Key, Lock, bool)>, i: int)
    requires 0 <= i <= pend.len(), forall|i2: int| 0 <= i2 < pend.len() ==> !(#[trigger] pend[i2]).2,
    ensures rm_count(pend.take(i)) == 0,
    decreases i,
{
    if i > 0 {
        lemma_rm_count_zero(pend, i - 1);
        lemma_rm_count_step(pend, i - 1);
    } else {
        assert(pend.take(0).len() == 0);
    }
}

/// Commit and delete all 1pc locks in txn.
/// [1PC-2] Verified: each pending lock's commit record at `commit_ts` (`commit_record`), in the pending order; [T4d-5b] a
/// flagged lock (a pessimistic transaction's converted lock) deleted right after its record and released
/// (`records_of_pending_p`); without a flag nothing is released (`records_of_pending`). The loop names its iterator (`it`)
/// for the verifier's invariants; the body is the original.
fn handle_1pc_locks(txn: &mut MvccTxn, commit_ts: TimeStamp) -> (r: ReleasedLocks)
    requires pend_wf_p(old(txn).locks_for_1pc@), old(txn).write_size + pending_bytes(old(txn).locks_for_1pc@) <= usize::MAX,
    ensures
        r.0@.len() == rm_count(old(txn).locks_for_1pc@), txn.locks_for_1pc@.len() == 0, txn.start_ts == old(txn).start_ts,
        txn.new_locks == old(txn).new_locks, txn.guards == old(txn).guards, txn.concurrency_manager == old(txn).concurrency_manager,
        records_of_pending_p(old(txn).modifies@, txn.modifies@, old(txn).locks_for_1pc@, old(txn).start_ts, commit_ts.0 as int),
        pend_wf(old(txn).locks_for_1pc@) ==>
            records_of_pending(old(txn).modifies@, txn.modifies@, old(txn).locks_for_1pc@, old(txn).start_ts, commit_ts.0 as int),
        txn.write_size <= old(txn).write_size + pending_bytes(old(txn).locks_for_1pc@),
{
    let mut released_locks = ReleasedLocks::new();
    let ghost pend = old(txn).locks_for_1pc@;
    let ghost mods0 = old(txn).modifies@;
    let ghost ws0 = old(txn).write_size;
    proof { lemma_pending_bytes_nonneg(pend); assert(pend.take(0) =~= Seq::<(Key, Lock, bool)>::empty()); }

    // [port, 1PC-2, T9-syntax] `for (key, lock, b) in ..` as `for e in ..` with a `let` destructuring: the verifier's loops bind one name
    let pending = txn.take_locks_for_1pc(); // [port, 1PC-2, T9-call] `std::mem::take(&mut txn.locks_for_1pc)`, as a `let`
    for e in it: pending
        invariant
            it.seq() == pend, 0 <= it.index() <= pend.len(),
            pend_wf_p(pend), ws0 + pending_bytes(pend) <= usize::MAX,
            released_locks.0@.len() == rm_count(pend.take(it.index())), txn.locks_for_1pc@.len() == 0, txn.start_ts == old(txn).start_ts,
            txn.new_locks == old(txn).new_locks, txn.guards == old(txn).guards, txn.concurrency_manager == old(txn).concurrency_manager,
            records_of_pending_p(mods0, txn.modifies@, pend.take(it.index()), old(txn).start_ts, commit_ts.0 as int),
            txn.write_size <= ws0 + pending_bytes(pend.take(it.index())),
    {
        let ghost i = it.index();
        let ghost eg = pend[i];
        proof {
            assert(e == eg);
            lemma_pending_bytes_step(pend, i);
            lemma_pending_bytes_nonneg(pend.take(i));
            assert(pending_bytes(pend.take(i + 1)) <= pending_bytes(pend)) by {
                lemma_pending_bytes_prefix(pend, i + 1);
            }
            lemma_rm_count_step(pend, i);
            lemma_rm_count_bound(pend.take(i));
        }
        let (key, lock, delete_pessimistic_lock) = e;
        let write = Write::new(
            WriteType::from_lock_type(lock.lock_type).unwrap(),
            txn.start_ts,
            lock.short_value,
        )
        .set_last_change(lock.last_change)
        .set_txn_source(lock.txn_source);
        let ghost w = write;
        let bytes = write.as_ref().to_bytes();
        proof {
            assert(w.short_value == eg.1.short_value && w.last_change == eg.1.last_change && w.txn_source == eg.1.txn_source);
            axiom_write_bytes_len(write_of(bytes@).unwrap());
            assert(write_of(bytes@).unwrap().short_value is Some ==> write_of(bytes@).unwrap().short_value.unwrap()@ == eg.1.short_value.unwrap()@);
            assert(short_len(write_of(bytes@).unwrap().short_value) == short_len(eg.1.short_value));
            assert(bytes@.len() <= WRITE_BYTES_OVERHEAD + 255);
            axiom_with_ts(key.0@, commit_ts.0 as int);
        }
        // Transactions committed with 1PC should be impossible to overwrite rollback
        // records.
        let ghost mods_before = txn.modifies@;
        let ghost mods_ws = txn.write_size;
        proof { assert(eg.0.0@ == key.0@); assert(wrec_cost(key.0@) <= pend_cost(eg)); }
        txn.put_write(key.clone(), commit_ts, bytes);
        let ghost mods_rec = txn.modifies@;
        proof {
            let m = txn.modifies@.last();
            assert(txn.write_size <= mods_ws + wrec_cost(key.0@)); // the record's bytes: the CF, the key and its timestamp, the record
            assert(write_matches(write_of(m->Put_2@).unwrap(), commit_record(eg.1, old(txn).start_ts, commit_ts.0 as int))) by {
                assert(!rb_marked(eg.1.rollback_ts@, commit_ts.0 as int));
                assert(write_of(m->Put_2@).unwrap().write_type == write_type_of_lock(eg.1.lock_type));
            }
            // the room for the flagged lock's deletion: the pending lock's bytes cover its record and its key's `Delete`
            assert(txn.write_size + cf_size(CF_LOCK) + key.0@.len() <= ws0 + pending_bytes(pend.take(i + 1)));
        }
        if delete_pessimistic_lock {
            released_locks.push(txn.unlock_key(key, true, commit_ts)); // [T4d-5b] a pessimistic transaction's converted lock
        }
        proof {
            let n = mods0.len() as int;
            let q = n + pend_pos(pend.take(i + 1), i);
            assert(pend.take(i + 1).take(i) =~= pend.take(i));
            assert(q == mods_before.len());
            assert(pend.take(i + 1)[i] == eg);
            assert(txn.modifies@.len() == n + (i + 1) + rm_count(pend.take(i + 1)));
            assert(txn.modifies@[q] == mods_rec[q]);
            assert forall|i2: int| 0 <= i2 < n implies #[trigger] txn.modifies@[i2] == mods0[i2] by {
                assert(txn.modifies@[i2] == mods_rec[i2]); assert(mods_rec[i2] == mods_before[i2]);
            }
            assert forall|i2: int| #![trigger pend_pos(pend.take(i + 1), i2)] 0 <= i2 < i + 1 implies {
                let q2 = n + pend_pos(pend.take(i + 1), i2);
                &&& txn.modifies@[q2] is Put && txn.modifies@[q2]->Put_0@ == CF_WRITE@ && txn.modifies@[q2]->Put_1.0@ == with_ts(pend.take(i + 1)[i2].0.0@, commit_ts.0 as int)
                &&& write_of(txn.modifies@[q2]->Put_2@) is Some
                &&& write_matches(write_of(txn.modifies@[q2]->Put_2@).unwrap(), commit_record(pend.take(i + 1)[i2].1, old(txn).start_ts, commit_ts.0 as int))
                &&& pend.take(i + 1)[i2].2 ==> txn.modifies@[q2 + 1] is Delete && txn.modifies@[q2 + 1]->Delete_0@ == CF_LOCK@
                    && txn.modifies@[q2 + 1]->Delete_1.0@ == pend.take(i + 1)[i2].0.0@
            } by {
                if i2 < i {
                    assert(pend.take(i + 1).take(i2) =~= pend.take(i).take(i2));
                    assert(pend_pos(pend.take(i + 1), i2) == pend_pos(pend.take(i), i2));
                    assert(pend.take(i + 1)[i2] == pend.take(i)[i2]);
                    let q2 = n + pend_pos(pend.take(i), i2);
                    lemma_rm_count_bound(pend.take(i).take(i2));
                    lemma_pend_pos_below(pend.take(i), i2); // the record (and its `Delete`) below the batch before the step
                    assert(txn.modifies@[q2] == mods_before[q2]);
                    if pend.take(i)[i2].2 { assert(txn.modifies@[q2 + 1] == mods_before[q2 + 1]); }
                }
            }
            assert(records_of_pending_p(mods0, txn.modifies@, pend.take(i + 1), old(txn).start_ts, commit_ts.0 as int));
        }
    }

    proof {
        assert(pend.take(pend.len() as int) =~= pend); // [1PC-2] the loop ran over every pending lock
        if pend_wf(pend) {
            assert forall|i: int| 0 <= i < pend.len() implies !(#[trigger] pend[i]).2 by { let (k, l, rm) = pend[i]; }
            lemma_records_p_plain(mods0, txn.modifies@, pend, old(txn).start_ts, commit_ts.0 as int);
        }
    }
    released_locks
}

/// [T4d-5b] A prefix carries at most the flags of the whole.
pub proof fn lemma_rm_count_prefix(pend: Seq<(Key, Lock, bool)>, j: int)
    requires 0 <= j <= pend.len(),
    ensures rm_count(pend.take(j)) <= rm_count(pend),
    decreases pend.len() - j,
{
    if j < pend.len() {
        lemma_rm_count_step(pend, j);
        lemma_rm_count_prefix(pend, j + 1);
    } else {
        assert(pend.take(j) =~= pend);
    }
}

/// [T4d-5b] A lock's position (and its `Delete`, if flagged) lies within the records of the locks.
pub proof fn lemma_pend_pos_below(pend: Seq<(Key, Lock, bool)>, i: int)
    requires 0 <= i < pend.len(),
    ensures pend_pos(pend, i) + (if pend[i].2 { 1int } else { 0int }) < pend.len() + rm_count(pend),
{
    lemma_rm_count_step(pend, i);
    lemma_rm_count_prefix(pend, i + 1);
}

/// Change all 1pc locks in txn to 2pc locks.
/// [port, T-slice] 1PC's fallback to 2PC: the 1PC locks become ordinary lock entries. [1PC-2] Verified: each pending
/// lock, `use_one_pc` off, put as a lock record in the pending order (`classic_of_pending`); nothing pending after; the
/// batch's counter within the pending locks' bytes. The loop names its iterator (`it`); the body is the original.
pub(in crate::ports::tikv::storage::txn) fn fallback_1pc_locks(txn: &mut MvccTxn)
    requires pend_wf_p(old(txn).locks_for_1pc@), old(txn).write_size + pending_bytes(old(txn).locks_for_1pc@) <= usize::MAX, // [T4d-5b]
    ensures
        txn.start_ts == old(txn).start_ts, txn.locks_for_1pc@.len() == 0,
        txn.guards == old(txn).guards, txn.concurrency_manager == old(txn).concurrency_manager,
        classic_of_pending(old(txn).modifies@, txn.modifies@, old(txn).locks_for_1pc@),
        txn.write_size <= old(txn).write_size + pending_bytes(old(txn).locks_for_1pc@),
        old(txn).locks_for_1pc@.len() == 0 ==> txn.modifies@ == old(txn).modifies@ && txn.write_size == old(txn).write_size,
{
    let ghost pend = old(txn).locks_for_1pc@;
    let ghost mods0 = old(txn).modifies@;
    let ghost ws0 = old(txn).write_size;
    proof { lemma_pending_bytes_nonneg(pend); }
    // [port, 1PC-2, T9-syntax] `for (key, mut lock, b) in ..` as `for e in ..` with a `let` destructuring
    let pending = txn.take_locks_for_1pc(); // [port, 1PC-2, T9-call] `std::mem::take(&mut txn.locks_for_1pc)`, as a `let`
    for e in it: pending
        invariant
            it.seq() == pend, 0 <= it.index() <= pend.len(),
            pend_wf_p(pend), ws0 + pending_bytes(pend) <= usize::MAX,
            txn.write_size >= ws0,
            txn.locks_for_1pc@.len() == 0, txn.start_ts == old(txn).start_ts,
            txn.guards == old(txn).guards, txn.concurrency_manager == old(txn).concurrency_manager,
            classic_of_pending(mods0, txn.modifies@, pend.take(it.index())),
            txn.write_size <= ws0 + pending_bytes(pend.take(it.index())),
    {
        let ghost i = it.index();
        let ghost eg = pend[i];
        proof {
            assert(e == eg);
            lemma_pending_bytes_step(pend, i);
            lemma_pending_bytes_nonneg(pend.take(i));
            lemma_pending_bytes_prefix(pend, i + 1);
        }
        let (key, mut lock, remove_pessimistic_lock) = e;
        lock.use_one_pc = false;
        let is_new_lock = !remove_pessimistic_lock;
        proof {
            assert(lock == (Lock { use_one_pc: false, ..eg.1 }));
            axiom_lock_bytes_len(lock);
            assert(sec_bytes(lock.secondaries@) == 0);
            assert(rb_bytes(lock.rollback_ts@) == 0);
            assert(lock_bytes_len(lock) <= LOCK_BYTES_OVERHEAD + lock.primary@.len() + 255);
        }
        let ghost mods_before = txn.modifies@;
        txn.put_lock(key, &lock, is_new_lock);
        proof {
            assert(pend.take(i + 1) =~= pend.take(i).push(eg));
            let n = mods0.len() as int;
            assert(txn.modifies@.len() == n + i + 1);
            assert forall|i2: int| 0 <= i2 < n implies #[trigger] txn.modifies@[i2] == mods0[i2] by { assert(txn.modifies@[i2] == mods_before[i2]); }
            assert forall|i2: int| 0 <= i2 < i + 1 implies (#[trigger] txn.modifies@[n + i2]) is Put && txn.modifies@[n + i2]->Put_0@ == CF_LOCK@
                && txn.modifies@[n + i2]->Put_1.0@ == pend.take(i + 1)[i2].0.0@
                && lock_of(txn.modifies@[n + i2]->Put_2@) == Some(Lock { use_one_pc: false, ..pend.take(i + 1)[i2].1 }) by {
                if i2 < i { assert(txn.modifies@[n + i2] == mods_before[n + i2]); assert(pend.take(i + 1)[i2] == pend.take(i)[i2]); }
                else { assert(pend.take(i + 1)[i2] == eg); }
            }
            assert(classic_of_pending(mods0, txn.modifies@, pend.take(i + 1)));
        }
    }
    proof {
        assert(pend.take(pend.len() as int) =~= pend);
        if pend.len() == 0 { assert(txn.modifies@ =~= mods0); }
    }
}

pub proof fn lemma_pending_bytes_prefix(pend: Seq<(Key, Lock, bool)>, i: int)
    requires 0 <= i <= pend.len(),
    ensures pending_bytes(pend.take(i)) <= pending_bytes(pend),
    decreases pend.len() - i,
{
    if i < pend.len() {
        lemma_pending_bytes_step(pend, i);
        lemma_pending_bytes_prefix(pend, i + 1);
        assert(pend_cost(pend[i]) >= 0);
    } else { assert(pend.take(i) =~= pend); }
}

} // verus!

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use crate::ports::tikv::shims::concurrency_manager::ConcurrencyManager;
    use crate::ports::tikv::shims::engine_rocks::ReadPerfInstant;
    use crate::ports::tikv::shims::engine_traits::CF_WRITE;
    use crate::ports::tikv::shims::kvproto::kvrpcpb::{Assertion, Context, ExtraOp};
    use crate::ports::tikv::txn_types::{Key, LastChange, Mutation, TimeStamp};

    use super::*;
    use crate::ports::tikv::storage::{
        Engine, MockLockManager, Snapshot, Statistics, TestEngineBuilder,
        mvcc::{Error as MvccError, ErrorInner as MvccErrorInner, tests::*},
        txn::{
            Error, ErrorInner,
            actions::{
                acquire_pessimistic_lock::tests::{
                    must_acquire_shared_pessimistic_lock, must_pessimistic_locked,
                },
                tests::{
                    must_pessimistic_prewrite_put_async_commit, must_prewrite_delete,
                    must_prewrite_put, must_prewrite_put_async_commit,
                },
            },
            commands::{
                check_txn_status::tests::must_success as must_check_txn_status,
                test_util::{
                    commit, pessimistic_prewrite_check_for_update_ts, pessimistic_prewrite_with_cm,
                    prewrite, prewrite_command, prewrite_with_cm, rollback,
                },
            },
            tests::{
                must_acquire_pessimistic_lock, must_acquire_pessimistic_lock_err, must_commit,
                must_prewrite_put_err_impl, must_prewrite_put_impl, must_rollback,
            },
            txn_status_cache::TxnStatusCache,
        },
        types::TxnStatus,
    };

    fn inner_test_prewrite_skip_constraint_check(pri_key_number: u8, write_num: usize) {
        let mut mutations = Vec::default();
        let pri_key = &[pri_key_number];
        for i in 0..write_num {
            mutations.push(Mutation::make_insert(
                Key::from_raw(&[i as u8]),
                b"100".to_vec(),
            ));
        }
        let mut statistic = Statistics::default();
        let mut engine = TestEngineBuilder::new().build().unwrap();
        prewrite(
            &mut engine,
            &mut statistic,
            vec![Mutation::make_put(
                Key::from_raw(&[pri_key_number]),
                b"100".to_vec(),
            )],
            pri_key.to_vec(),
            99,
            None,
        )
        .unwrap();
        assert_eq!(1, statistic.write.seek);
        let e = prewrite(
            &mut engine,
            &mut statistic,
            mutations.clone(),
            pri_key.to_vec(),
            100,
            None,
        )
        .err()
        .unwrap();
        assert_eq!(3, statistic.write.seek);
        match e {
            Error(deref!(ErrorInner::Mvcc(MvccError(deref!(MvccErrorInner::KeyIsLocked(_)))))) => (),
            _ => panic!("error type not match"),
        }
        commit(
            &mut engine,
            &mut statistic,
            vec![Key::from_raw(&[pri_key_number])],
            99,
            102,
        )
        .unwrap();
        assert_eq!(3, statistic.write.seek);
        let e = prewrite(
            &mut engine,
            &mut statistic,
            mutations.clone(),
            pri_key.to_vec(),
            101,
            None,
        )
        .err()
        .unwrap();
        match e {
            Error(deref!(ErrorInner::Mvcc(MvccError(deref!(MvccErrorInner::WriteConflict {
                ..
            }))))) => (),
            _ => panic!("error type not match"),
        }
        let e = prewrite(
            &mut engine,
            &mut statistic,
            mutations.clone(),
            pri_key.to_vec(),
            104,
            None,
        )
        .err()
        .unwrap();
        match e {
            Error(deref!(ErrorInner::Mvcc(MvccError(deref!(MvccErrorInner::AlreadyExist { .. }))))) => (),
            _ => panic!("error type not match"),
        }

        statistic.write.seek = 0;
        let ctx = Context::default();
        engine
            .delete_cf(
                &ctx,
                CF_WRITE,
                Key::from_raw(&[pri_key_number]).append_ts(102.into()),
            )
            .unwrap();
        prewrite(
            &mut engine,
            &mut statistic,
            mutations.clone(),
            pri_key.to_vec(),
            104,
            None,
        )
        .unwrap();
        // All keys are prewritten successful with only one seek operations.
        assert_eq!(1, statistic.write.seek);
        let keys: Vec<Key> = mutations.iter().map(|m| m.key().clone()).collect();
        commit(&mut engine, &mut statistic, keys.clone(), 104, 105).unwrap();
        let snap = engine.snapshot(Default::default()).unwrap();
        for k in keys {
            let v = snap.get_cf(CF_WRITE, &k.append_ts(105.into())).unwrap();
            assert!(v.is_some());
        }
    }

    #[test]
    fn test_prewrite_skip_constraint_check() {
        inner_test_prewrite_skip_constraint_check(0, FORWARD_MIN_MUTATIONS_NUM + 1);
        inner_test_prewrite_skip_constraint_check(5, FORWARD_MIN_MUTATIONS_NUM + 1);
        inner_test_prewrite_skip_constraint_check(
            FORWARD_MIN_MUTATIONS_NUM as u8,
            FORWARD_MIN_MUTATIONS_NUM + 1,
        );
    }

    #[test]
    fn test_prewrite_skip_too_many_tombstone() {
        use crate::ports::tikv::shims::engine_rocks::{PerfLevel, set_perf_level};

        use crate::ports::tikv::server::gc_worker::gc_by_compact;
        let mut mutations = Vec::default();
        let pri_key_number = 0;
        let pri_key = &[pri_key_number];
        for i in 0..40 {
            mutations.push(Mutation::make_insert(
                Key::from_raw(&[b'z', i as u8]),
                b"100".to_vec(),
            ));
        }
        let mut engine = TestEngineBuilder::new().build().unwrap();
        let keys: Vec<Key> = mutations.iter().map(|m| m.key().clone()).collect();
        let mut statistic = Statistics::default();
        prewrite(
            &mut engine,
            &mut statistic,
            mutations.clone(),
            pri_key.to_vec(),
            100,
            None,
        )
        .unwrap();
        // Rollback to make tombstones in lock-cf.
        rollback(&mut engine, &mut statistic, keys, 100).unwrap();
        // Gc rollback flags store in write-cf to make sure the next prewrite operation
        // will skip seek write cf.
        gc_by_compact(&mut engine, pri_key, 101);
        set_perf_level(PerfLevel::EnableTimeExceptForMutex);
        let perf = ReadPerfInstant::new();
        let mut statistic = Statistics::default();
        while mutations.len() > FORWARD_MIN_MUTATIONS_NUM + 1 {
            mutations.pop();
        }
        prewrite(
            &mut engine,
            &mut statistic,
            mutations,
            pri_key.to_vec(),
            110,
            None,
        )
        .unwrap();
        let d = perf.delta();
        assert_eq!(1, statistic.write.seek);
        assert_eq!(d.internal_delete_skipped_count, 0);
    }

    #[test]
    fn test_prewrite_1pc_with_txn_source() {
        use crate::ports::tikv::storage::mvcc::tests::{must_get, must_get_commit_ts, must_unlocked};

        let mut engine = TestEngineBuilder::new().build().unwrap();
        let cm = crate::ports::tikv::shims::concurrency_manager::ConcurrencyManager::new(1.into());

        let key = b"k";
        let value = b"v";
        let mutations = vec![Mutation::make_put(Key::from_raw(key), value.to_vec())];

        let mut statistics = Statistics::default();
        let mut ctx = Context::default();
        ctx.set_txn_source(1);
        let cmd = Prewrite::new(
            mutations,
            key.to_vec(),
            TimeStamp::from(10),
            0,
            false,
            0,
            TimeStamp::default(),
            TimeStamp::from(15),
            None,
            true,
            AssertionLevel::Off,
            ctx,
        );
        prewrite_command(&mut engine, cm, &mut statistics, cmd).unwrap();

        must_unlocked(&mut engine, key);
        must_get(&mut engine, key, 12, value);
        must_get_commit_ts(&mut engine, key, 10, 11);
        must_get_txn_source(&mut engine, key, 11, 1);
    }

    #[test]
    fn test_prewrite_1pc() {
        use crate::ports::tikv::storage::mvcc::tests::{must_get, must_get_commit_ts, must_unlocked};

        let mut engine = TestEngineBuilder::new().build().unwrap();
        let cm = crate::ports::tikv::shims::concurrency_manager::ConcurrencyManager::new(1.into());

        let key = b"k";
        let value = b"v";
        let mutations = vec![Mutation::make_put(Key::from_raw(key), value.to_vec())];

        let mut statistics = Statistics::default();
        prewrite_with_cm(
            &mut engine,
            cm.clone(),
            &mut statistics,
            mutations,
            key.to_vec(),
            10,
            Some(15),
        )
        .unwrap();
        must_unlocked(&mut engine, key);
        must_get(&mut engine, key, 12, value);
        must_get_commit_ts(&mut engine, key, 10, 11);

        cm.update_max_ts(50.into(), "").unwrap();

        let mutations = vec![Mutation::make_put(Key::from_raw(key), value.to_vec())];

        let mut statistics = Statistics::default();
        // Test the idempotency of prewrite when falling back to 2PC.
        for _ in 0..2 {
            let res = prewrite_with_cm(
                &mut engine,
                cm.clone(),
                &mut statistics,
                mutations.clone(),
                key.to_vec(),
                20,
                Some(30),
            )
            .unwrap();
            assert!(res.min_commit_ts.is_zero());
            assert!(res.one_pc_commit_ts.is_zero());
            must_locked(&mut engine, key, 20);
        }

        must_rollback(&mut engine, key, 20, false);
        let mutations = vec![
            Mutation::make_put(Key::from_raw(key), value.to_vec()),
            Mutation::make_check_not_exists(Key::from_raw(b"non_exist")),
        ];
        let mut statistics = Statistics::default();
        prewrite_with_cm(
            &mut engine,
            cm.clone(),
            &mut statistics,
            mutations,
            key.to_vec(),
            40,
            Some(60),
        )
        .unwrap();

        // Test a 1PC request should not be partially written when encounters error on
        // the halfway. If some of the keys are successfully written as committed state,
        // the atomicity will be broken.
        let (k1, v1) = (b"k1", b"v1");
        let (k2, v2) = (b"k2", b"v2");
        // Lock k2.
        let mut statistics = Statistics::default();
        prewrite_with_cm(
            &mut engine,
            cm.clone(),
            &mut statistics,
            vec![Mutation::make_put(Key::from_raw(k2), v2.to_vec())],
            k2.to_vec(),
            50,
            None,
        )
        .unwrap();
        // Try 1PC on the two keys and it will fail on the second one.
        let mutations = vec![
            Mutation::make_put(Key::from_raw(k1), v1.to_vec()),
            Mutation::make_put(Key::from_raw(k2), v2.to_vec()),
        ];
        prewrite_with_cm(
            &mut engine,
            cm,
            &mut statistics,
            mutations,
            k1.to_vec(),
            60,
            Some(70),
        )
        .unwrap_err();
        must_unlocked(&mut engine, k1);
        must_locked(&mut engine, k2, 50);
        must_get_commit_ts_none(&mut engine, k1, 60);
        must_get_commit_ts_none(&mut engine, k2, 60);
    }

    #[test]
    fn test_prewrite_pessimsitic_1pc() {
        let mut engine = TestEngineBuilder::new().build().unwrap();
        let cm = crate::ports::tikv::shims::concurrency_manager::ConcurrencyManager::new(1.into());
        let key = b"k";
        let value = b"v";

        must_acquire_pessimistic_lock(&mut engine, key, key, 10, 10);

        let mutations = vec![(
            Mutation::make_put(Key::from_raw(key), value.to_vec()),
            DoPessimisticCheck,
        )];
        let mut statistics = Statistics::default();
        pessimistic_prewrite_with_cm(
            &mut engine,
            cm.clone(),
            &mut statistics,
            mutations,
            key.to_vec(),
            10,
            10,
            Some(15),
        )
        .unwrap();

        must_unlocked(&mut engine, key);
        must_get(&mut engine, key, 12, value);
        must_get_commit_ts(&mut engine, key, 10, 11);

        let (k1, v1) = (b"k", b"v");
        let (k2, v2) = (b"k2", b"v2");

        must_acquire_pessimistic_lock(&mut engine, k1, k1, 8, 12);

        let mutations = vec![
            (
                Mutation::make_put(Key::from_raw(k1), v1.to_vec()),
                DoPessimisticCheck,
            ),
            (
                Mutation::make_put(Key::from_raw(k2), v2.to_vec()),
                SkipPessimisticCheck,
            ),
        ];
        statistics = Statistics::default();
        pessimistic_prewrite_with_cm(
            &mut engine,
            cm.clone(),
            &mut statistics,
            mutations,
            k1.to_vec(),
            8,
            12,
            Some(15),
        )
        .unwrap();

        must_unlocked(&mut engine, k1);
        must_unlocked(&mut engine, k2);
        must_get(&mut engine, k1, 16, v1);
        must_get(&mut engine, k2, 16, v2);
        must_get_commit_ts(&mut engine, k1, 8, 13);
        must_get_commit_ts(&mut engine, k2, 8, 13);

        cm.update_max_ts(50.into(), "").unwrap();
        must_acquire_pessimistic_lock(&mut engine, k1, k1, 20, 20);

        let mutations = vec![(
            Mutation::make_put(Key::from_raw(k1), v1.to_vec()),
            DoPessimisticCheck,
        )];
        statistics = Statistics::default();
        let res = pessimistic_prewrite_with_cm(
            &mut engine,
            cm.clone(),
            &mut statistics,
            mutations,
            k1.to_vec(),
            20,
            20,
            Some(30),
        )
        .unwrap();
        assert!(res.min_commit_ts.is_zero());
        assert!(res.one_pc_commit_ts.is_zero());
        must_locked(&mut engine, k1, 20);

        must_rollback(&mut engine, k1, 20, true);

        // Test a 1PC request should not be partially written when encounters error on
        // the halfway. If some of the keys are successfully written as committed state,
        // the atomicity will be broken.

        // Lock k2 with a optimistic lock.
        let mut statistics = Statistics::default();
        prewrite_with_cm(
            &mut engine,
            cm.clone(),
            &mut statistics,
            vec![Mutation::make_put(Key::from_raw(k2), v2.to_vec())],
            k2.to_vec(),
            50,
            None,
        )
        .unwrap();
        // Try 1PC on the two keys and it will fail on the second one.
        let mutations = vec![
            (
                Mutation::make_put(Key::from_raw(k1), v1.to_vec()),
                DoPessimisticCheck,
            ),
            (
                Mutation::make_put(Key::from_raw(k2), v2.to_vec()),
                SkipPessimisticCheck,
            ),
        ];
        must_acquire_pessimistic_lock(&mut engine, k1, k1, 60, 60);
        pessimistic_prewrite_with_cm(
            &mut engine,
            cm,
            &mut statistics,
            mutations,
            k1.to_vec(),
            60,
            60,
            Some(70),
        )
        .unwrap_err();
        must_pessimistic_locked(&mut engine, k1, 60, 60);
        must_locked(&mut engine, k2, 50);
        must_get_commit_ts_none(&mut engine, k1, 60);
        must_get_commit_ts_none(&mut engine, k2, 60);
    }

    #[test]
    fn test_prewrite_async_commit() {
        let mut engine = TestEngineBuilder::new().build().unwrap();
        let cm = crate::ports::tikv::shims::concurrency_manager::ConcurrencyManager::new(1.into());

        let key = b"k";
        let value = b"v";
        let mutations = vec![Mutation::make_put(Key::from_raw(key), value.to_vec())];

        let mut statistics = Statistics::default();
        let cmd = super::Prewrite::new(
            mutations,
            key.to_vec(),
            10.into(),
            0,
            false,
            1,
            TimeStamp::default(),
            TimeStamp::default(),
            Some(vec![]),
            false,
            AssertionLevel::Off,
            Context::default(),
        );

        let res = prewrite_command(&mut engine, cm.clone(), &mut statistics, cmd).unwrap();
        assert!(!res.min_commit_ts.is_zero());
        assert_eq!(res.one_pc_commit_ts, TimeStamp::zero());
        must_locked(&mut engine, key, 10);

        cm.update_max_ts(50.into(), "").unwrap();

        let (k1, v1) = (b"k1", b"v1");
        let (k2, v2) = (b"k2", b"v2");

        let mutations = vec![
            Mutation::make_put(Key::from_raw(k1), v1.to_vec()),
            Mutation::make_put(Key::from_raw(k2), v2.to_vec()),
        ];
        let mut statistics = Statistics::default();
        // calculated_ts > max_commit_ts
        // Test the idempotency of prewrite when falling back to 2PC.
        for _ in 0..2 {
            let cmd = super::Prewrite::new(
                mutations.clone(),
                k1.to_vec(),
                20.into(),
                0,
                false,
                2,
                21.into(),
                40.into(),
                Some(vec![k2.to_vec()]),
                false,
                AssertionLevel::Off,
                Context::default(),
            );

            let res = prewrite_command(&mut engine, cm.clone(), &mut statistics, cmd).unwrap();
            assert!(res.min_commit_ts.is_zero());
            assert!(res.one_pc_commit_ts.is_zero());
            assert!(!must_locked(&mut engine, k1, 20).use_async_commit);
            assert!(!must_locked(&mut engine, k2, 20).use_async_commit);
        }
    }

    #[test]
    fn test_prewrite_pessimsitic_async_commit() {
        let mut engine = TestEngineBuilder::new().build().unwrap();
        let cm = crate::ports::tikv::shims::concurrency_manager::ConcurrencyManager::new(1.into());

        let key = b"k";
        let value = b"v";

        must_acquire_pessimistic_lock(&mut engine, key, key, 10, 10);

        let mutations = vec![(
            Mutation::make_put(Key::from_raw(key), value.to_vec()),
            DoPessimisticCheck,
        )];
        let mut statistics = Statistics::default();
        let cmd = super::PrewritePessimistic::new(
            mutations,
            key.to_vec(),
            10.into(),
            0,
            10.into(),
            1,
            TimeStamp::default(),
            TimeStamp::default(),
            Some(vec![]),
            false,
            AssertionLevel::Off,
            vec![],
            Context::default(),
        );

        let res = prewrite_command(&mut engine, cm.clone(), &mut statistics, cmd).unwrap();
        assert!(!res.min_commit_ts.is_zero());
        assert_eq!(res.one_pc_commit_ts, TimeStamp::zero());
        must_locked(&mut engine, key, 10);

        cm.update_max_ts(50.into(), "").unwrap();

        let (k1, v1) = (b"k1", b"v1");
        let (k2, v2) = (b"k2", b"v2");

        must_acquire_pessimistic_lock(&mut engine, k1, k1, 20, 20);
        must_acquire_pessimistic_lock(&mut engine, k2, k1, 20, 20);

        let mutations = vec![
            (
                Mutation::make_put(Key::from_raw(k1), v1.to_vec()),
                DoPessimisticCheck,
            ),
            (
                Mutation::make_put(Key::from_raw(k2), v2.to_vec()),
                DoPessimisticCheck,
            ),
        ];
        let mut statistics = Statistics::default();
        // calculated_ts > max_commit_ts
        let cmd = super::PrewritePessimistic::new(
            mutations,
            k1.to_vec(),
            20.into(),
            0,
            20.into(),
            2,
            TimeStamp::default(),
            40.into(),
            Some(vec![k2.to_vec()]),
            false,
            AssertionLevel::Off,
            vec![],
            Context::default(),
        );

        let res = prewrite_command(&mut engine, cm, &mut statistics, cmd).unwrap();
        assert!(res.min_commit_ts.is_zero());
        assert!(res.one_pc_commit_ts.is_zero());
        assert!(!must_locked(&mut engine, k1, 20).use_async_commit);
        assert!(!must_locked(&mut engine, k2, 20).use_async_commit);
    }

    #[test]
    // FIXME: Either implement storage::kv traits for all engine types, or avoid using raw engines
    // in this test.
    #[cfg(feature = "test-engine-kv-rocksdb")]
    fn test_out_of_sync_max_ts() {
        use engine_test::kv::KvTestEngineIterator;
        use crate::ports::tikv::shims::engine_traits::{IterOptions, ReadOptions};
        use crate::ports::tikv::shims::kvproto::kvrpcpb::ExtraOp;

        use crate::ports::tikv::storage::{CfName, ConcurrencyManager, MockLockManager, Value, kv::Result};
        #[derive(Clone)]
        struct MockSnapshot;

        struct MockSnapshotExt;

        impl SnapshotExt for MockSnapshotExt {
            fn is_max_ts_synced(&self) -> bool {
                false
            }
        }

        impl Snapshot for MockSnapshot {
            type Iter = KvTestEngineIterator;
            type Ext<'a> = MockSnapshotExt;

            fn get(&self, _: &Key) -> Result<Option<Value>> {
                unimplemented!()
            }
            fn get_cf(&self, _: CfName, _: &Key) -> Result<Option<Value>> {
                unimplemented!()
            }
            fn get_cf_opt(&self, _: ReadOptions, _: CfName, _: &Key) -> Result<Option<Value>> {
                unimplemented!()
            }
            fn iter(&self, _: CfName, _: IterOptions) -> Result<Self::Iter> {
                unimplemented!()
            }
            fn ext(&self) -> MockSnapshotExt {
                MockSnapshotExt
            }
        }

        macro_rules! context {
            () => {
                WriteContext {
                    lock_mgr: &MockLockManager::new(),
                    concurrency_manager: ConcurrencyManager::new(10.into()),
                    extra_op: ExtraOp::Noop,
                    statistics: &mut Statistics::default(),
                    async_apply_prewrite: false,
                    raw_ext: None,
                    txn_status_cache: Arc::new(TxnStatusCache::new_for_test()),
                }
            };
        }

        macro_rules! assert_max_ts_err {
            ($e:expr) => {
                match $e {
                    Err(Error(deref!(ErrorInner::MaxTimestampNotSynced { .. }))) => {}
                    _ => panic!("Should have returned an error"),
                }
            };
        }

        // 2pc should be ok
        let cmd = Prewrite::with_defaults(vec![], vec![1, 2, 3], 10.into());
        cmd.cmd.process_write(MockSnapshot, context!()).unwrap();
        // But 1pc should return an error
        let cmd = Prewrite::with_1pc(vec![], vec![1, 2, 3], 10.into(), 20.into());
        assert_max_ts_err!(cmd.cmd.process_write(MockSnapshot, context!()));
        // And so should async commit
        let mut cmd = Prewrite::with_defaults(vec![], vec![1, 2, 3], 10.into());
        if let Command::Prewrite(p) = &mut cmd.cmd {
            p.secondary_keys = Some(vec![]);
        }
        assert_max_ts_err!(cmd.cmd.process_write(MockSnapshot, context!()));

        // And the same for pessimistic prewrites.
        let cmd = PrewritePessimistic::with_defaults(vec![], vec![1, 2, 3], 10.into(), 15.into());
        cmd.cmd.process_write(MockSnapshot, context!()).unwrap();
        let cmd =
            PrewritePessimistic::with_1pc(vec![], vec![1, 2, 3], 10.into(), 15.into(), 20.into());
        assert_max_ts_err!(cmd.cmd.process_write(MockSnapshot, context!()));
        let mut cmd =
            PrewritePessimistic::with_defaults(vec![], vec![1, 2, 3], 10.into(), 15.into());
        if let Command::PrewritePessimistic(p) = &mut cmd.cmd {
            p.secondary_keys = Some(vec![]);
        }
        assert_max_ts_err!(cmd.cmd.process_write(MockSnapshot, context!()));
    }

    // this test shows which stage in raft can we return the response
    #[test]
    fn test_response_stage() {
        let cm = ConcurrencyManager::new(42.into());
        let start_ts = TimeStamp::new(10);
        let keys = [b"k1", b"k2"];
        let values = [b"v1", b"v2"];
        let mutations = vec![
            Mutation::make_put(Key::from_raw(keys[0]), keys[0].to_vec()),
            Mutation::make_put(Key::from_raw(keys[1]), values[1].to_vec()),
        ];
        let mut statistics = Statistics::default();

        #[derive(Clone)]
        struct Case {
            expected: ResponsePolicy,

            // inputs
            // optimistic/pessimistic prewrite
            pessimistic: bool,
            // async commit on/off
            async_commit: bool,
            // 1pc on/off
            one_pc: bool,
            // async_apply_prewrite enabled in config
            async_apply_prewrite: bool,
        }

        let cases = [
            Case {
                // basic case
                expected: ResponsePolicy::OnApplied,

                pessimistic: false,
                async_commit: false,
                one_pc: false,
                async_apply_prewrite: false,
            },
            Case {
                // async_apply_prewrite does not affect non-async/1pc prewrite
                expected: ResponsePolicy::OnApplied,

                pessimistic: false,
                async_commit: false,
                one_pc: false,
                async_apply_prewrite: true,
            },
            Case {
                // works on async prewrite
                expected: ResponsePolicy::OnCommitted,

                pessimistic: false,
                async_commit: true,
                one_pc: false,
                async_apply_prewrite: true,
            },
            Case {
                // early return can be turned on/off by async_apply_prewrite in context
                expected: ResponsePolicy::OnApplied,

                pessimistic: false,
                async_commit: true,
                one_pc: false,
                async_apply_prewrite: false,
            },
            Case {
                // works on 1pc
                expected: ResponsePolicy::OnCommitted,

                pessimistic: false,
                async_commit: false,
                one_pc: true,
                async_apply_prewrite: true,
            },
        ];
        let cases = cases
            .iter()
            .cloned()
            .chain(cases.iter().cloned().map(|mut it| {
                it.pessimistic = true;
                it
            }));

        for case in cases {
            let secondary_keys = if case.async_commit {
                Some(vec![])
            } else {
                None
            };
            let cmd = if case.pessimistic {
                PrewritePessimistic::new(
                    mutations
                        .iter()
                        .map(|it| (it.clone(), SkipPessimisticCheck))
                        .collect(),
                    keys[0].to_vec(),
                    start_ts,
                    0,
                    11.into(),
                    1,
                    TimeStamp::default(),
                    TimeStamp::default(),
                    secondary_keys,
                    case.one_pc,
                    AssertionLevel::Off,
                    vec![],
                    Context::default(),
                )
            } else {
                Prewrite::new(
                    mutations.clone(),
                    keys[0].to_vec(),
                    start_ts,
                    0,
                    false,
                    1,
                    TimeStamp::default(),
                    TimeStamp::default(),
                    secondary_keys,
                    case.one_pc,
                    AssertionLevel::Off,
                    Context::default(),
                )
            };
            let context = WriteContext {
                lock_mgr: &MockLockManager::new(),
                concurrency_manager: cm.clone(),
                extra_op: ExtraOp::Noop,
                statistics: &mut statistics,
                async_apply_prewrite: case.async_apply_prewrite,
                raw_ext: None,
                txn_status_cache: Arc::new(TxnStatusCache::new_for_test()),
            };
            let mut engine = TestEngineBuilder::new().build().unwrap();
            let snap = engine.snapshot(Default::default()).unwrap();
            let result = cmd.cmd.process_write(snap, context).unwrap();
            assert_eq!(result.response_policy, case.expected);
        }
    }

    // this test for prewrite with should_not_exist flag
    #[test]
    fn test_prewrite_should_not_exist() {
        let mut engine = TestEngineBuilder::new().build().unwrap();
        // concurency_manager.max_tx = 5
        let cm = ConcurrencyManager::new(5.into());
        let mut statistics = Statistics::default();

        let (key, value) = (b"k", b"val");

        // T1: start_ts = 3, commit_ts = 5, put key:value
        must_prewrite_put(&mut engine, key, value, key, 3);
        must_commit(&mut engine, key, 3, 5);

        // T2: start_ts = 15, prewrite on k, with should_not_exist flag set.
        let res = prewrite_with_cm(
            &mut engine,
            cm.clone(),
            &mut statistics,
            vec![Mutation::make_check_not_exists(Key::from_raw(key))],
            key.to_vec(),
            15,
            None,
        )
        .unwrap_err();
        assert!(matches!(
            res,
            Error(deref!(ErrorInner::Mvcc(MvccError(deref!(MvccErrorInner::AlreadyExist { .. })))))
        ));

        assert_eq!(cm.max_ts().into_inner(), 15);

        // T3: start_ts = 8, commit_ts = max_ts + 1 = 16, prewrite a DELETE operation on
        // k
        must_prewrite_delete(&mut engine, key, key, 8);
        must_commit(&mut engine, key, 8, cm.max_ts().into_inner() + 1);

        // T1: start_ts = 10, repeatedly prewrite on k, with should_not_exist flag set
        let res = prewrite_with_cm(
            &mut engine,
            cm,
            &mut statistics,
            vec![Mutation::make_check_not_exists(Key::from_raw(key))],
            key.to_vec(),
            10,
            None,
        )
        .unwrap_err();
        assert!(matches!(
            res,
            Error(deref!(ErrorInner::Mvcc(MvccError(deref!(MvccErrorInner::WriteConflict { .. })))))
        ));
    }

    #[test]
    fn test_optimistic_prewrite_committed_transaction() {
        let mut engine = TestEngineBuilder::new().build().unwrap();
        let cm = ConcurrencyManager::new(1.into());
        let mut statistics = Statistics::default();

        let key = b"k";

        // T1: start_ts = 5, commit_ts = 10, async commit
        must_prewrite_put_async_commit(&mut engine, key, b"v1", key, &Some(vec![]), 5, 10);
        must_commit(&mut engine, key, 5, 10);

        // T2: start_ts = 15, commit_ts = 16, 1PC
        let cmd = Prewrite::with_1pc(
            vec![Mutation::make_put(Key::from_raw(key), b"v2".to_vec())],
            key.to_vec(),
            15.into(),
            TimeStamp::default(),
        );
        let result = prewrite_command(&mut engine, cm.clone(), &mut statistics, cmd).unwrap();
        let one_pc_commit_ts = result.one_pc_commit_ts;

        // T3 is after T1 and T2
        must_prewrite_put(&mut engine, key, b"v3", key, 20);
        must_commit(&mut engine, key, 20, 25);

        // Repeating the T1 prewrite request
        let cmd = Prewrite::new(
            vec![Mutation::make_put(Key::from_raw(key), b"v1".to_vec())],
            key.to_vec(),
            5.into(),
            200,
            false,
            1,
            10.into(),
            TimeStamp::default(),
            Some(vec![]),
            false,
            AssertionLevel::Off,
            Context::default(),
        );
        let context = WriteContext {
            lock_mgr: &MockLockManager::new(),
            concurrency_manager: cm.clone(),
            extra_op: ExtraOp::Noop,
            statistics: &mut statistics,
            async_apply_prewrite: false,
            raw_ext: None,
            txn_status_cache: Arc::new(TxnStatusCache::new_for_test()),
        };
        let snap = engine.snapshot(Default::default()).unwrap();
        let result = cmd.cmd.process_write(snap, context).unwrap();
        assert!(result.to_be_write.modifies.is_empty()); // should not make real modifies
        assert!(result.lock_guards.is_empty());
        match result.pr {
            ProcessResult::PrewriteResult { result } => {
                assert!(result.locks.is_empty());
                assert_eq!(result.min_commit_ts, 10.into()); // equals to the real commit ts
                assert_eq!(result.one_pc_commit_ts, 0.into()); // not using 1PC
            }
            res => panic!("unexpected result {:?}", res),
        }

        // Repeating the T2 prewrite request
        let cmd = Prewrite::with_1pc(
            vec![Mutation::make_put(Key::from_raw(key), b"v2".to_vec())],
            key.to_vec(),
            15.into(),
            TimeStamp::default(),
        );
        let context = WriteContext {
            lock_mgr: &MockLockManager::new(),
            concurrency_manager: cm,
            extra_op: ExtraOp::Noop,
            statistics: &mut statistics,
            async_apply_prewrite: false,
            raw_ext: None,
            txn_status_cache: Arc::new(TxnStatusCache::new_for_test()),
        };
        let snap = engine.snapshot(Default::default()).unwrap();
        let result = cmd.cmd.process_write(snap, context).unwrap();
        assert!(result.to_be_write.modifies.is_empty()); // should not make real modifies
        assert!(result.lock_guards.is_empty());
        match result.pr {
            ProcessResult::PrewriteResult { result } => {
                assert!(result.locks.is_empty());
                assert_eq!(result.min_commit_ts, 0.into()); // 1PC does not need this
                assert_eq!(result.one_pc_commit_ts, one_pc_commit_ts); // equals to the previous 1PC commit_ts
            }
            res => panic!("unexpected result {:?}", res),
        }
    }

    #[test]
    fn test_pessimistic_prewrite_committed_transaction() {
        let mut engine = TestEngineBuilder::new().build().unwrap();
        let cm = ConcurrencyManager::new(1.into());
        let mut statistics = Statistics::default();

        let key = b"k";

        // T1: start_ts = 5, commit_ts = 10, async commit
        must_acquire_pessimistic_lock(&mut engine, key, key, 5, 5);
        must_pessimistic_prewrite_put_async_commit(
            &mut engine,
            key,
            b"v1",
            key,
            &Some(vec![]),
            5,
            5,
            DoPessimisticCheck,
            10,
        );
        must_commit(&mut engine, key, 5, 10);

        // T2: start_ts = 15, commit_ts = 16, 1PC
        must_acquire_pessimistic_lock(&mut engine, key, key, 15, 15);
        let cmd = PrewritePessimistic::with_1pc(
            vec![(
                Mutation::make_put(Key::from_raw(key), b"v2".to_vec()),
                DoPessimisticCheck,
            )],
            key.to_vec(),
            15.into(),
            15.into(),
            TimeStamp::default(),
        );
        let result = prewrite_command(&mut engine, cm.clone(), &mut statistics, cmd).unwrap();
        let one_pc_commit_ts = result.one_pc_commit_ts;

        // T3 is after T1 and T2
        must_prewrite_put(&mut engine, key, b"v3", key, 20);
        must_commit(&mut engine, key, 20, 25);

        // Repeating the T1 prewrite request
        let cmd = PrewritePessimistic::new(
            vec![(
                Mutation::make_put(Key::from_raw(key), b"v1".to_vec()),
                DoPessimisticCheck,
            )],
            key.to_vec(),
            5.into(),
            200,
            5.into(),
            1,
            10.into(),
            TimeStamp::default(),
            Some(vec![]),
            false,
            AssertionLevel::Off,
            vec![],
            Context::default(),
        );
        let context = WriteContext {
            lock_mgr: &MockLockManager::new(),
            concurrency_manager: cm.clone(),
            extra_op: ExtraOp::Noop,
            statistics: &mut statistics,
            async_apply_prewrite: false,
            raw_ext: None,
            txn_status_cache: Arc::new(TxnStatusCache::new_for_test()),
        };
        let snap = engine.snapshot(Default::default()).unwrap();
        let result = cmd.cmd.process_write(snap, context).unwrap();
        assert!(result.to_be_write.modifies.is_empty()); // should not make real modifies
        assert!(result.lock_guards.is_empty());
        match result.pr {
            ProcessResult::PrewriteResult { result } => {
                assert!(result.locks.is_empty());
                assert_eq!(result.min_commit_ts, 10.into()); // equals to the real commit ts
                assert_eq!(result.one_pc_commit_ts, 0.into()); // not using 1PC
            }
            res => panic!("unexpected result {:?}", res),
        }

        // Repeating the T2 prewrite request
        let cmd = PrewritePessimistic::with_1pc(
            vec![(
                Mutation::make_put(Key::from_raw(key), b"v2".to_vec()),
                DoPessimisticCheck,
            )],
            key.to_vec(),
            15.into(),
            15.into(),
            TimeStamp::default(),
        );
        let context = WriteContext {
            lock_mgr: &MockLockManager::new(),
            concurrency_manager: cm,
            extra_op: ExtraOp::Noop,
            statistics: &mut statistics,
            async_apply_prewrite: false,
            raw_ext: None,
            txn_status_cache: Arc::new(TxnStatusCache::new_for_test()),
        };
        let snap = engine.snapshot(Default::default()).unwrap();
        let result = cmd.cmd.process_write(snap, context).unwrap();
        assert!(result.to_be_write.modifies.is_empty()); // should not make real modifies
        assert!(result.lock_guards.is_empty());
        match result.pr {
            ProcessResult::PrewriteResult { result } => {
                assert!(result.locks.is_empty());
                assert_eq!(result.min_commit_ts, 0.into()); // 1PC does not need this
                assert_eq!(result.one_pc_commit_ts, one_pc_commit_ts); // equals to the previous 1PC commit_ts
            }
            res => panic!("unexpected result {:?}", res),
        }
    }

    #[test]
    fn test_repeated_pessimistic_prewrite_1pc() {
        let mut engine = TestEngineBuilder::new().build().unwrap();
        let cm = ConcurrencyManager::new(1.into());
        let mut statistics = Statistics::default();

        must_acquire_pessimistic_lock(&mut engine, b"k2", b"k2", 5, 5);
        // The second key needs a pessimistic lock
        let mutations = vec![
            (
                Mutation::make_put(Key::from_raw(b"k1"), b"v1".to_vec()),
                SkipPessimisticCheck,
            ),
            (
                Mutation::make_put(Key::from_raw(b"k2"), b"v2".to_vec()),
                DoPessimisticCheck,
            ),
        ];
        let res = pessimistic_prewrite_with_cm(
            &mut engine,
            cm.clone(),
            &mut statistics,
            mutations.clone(),
            b"k2".to_vec(),
            5,
            5,
            Some(100),
        )
        .unwrap();
        let commit_ts = res.one_pc_commit_ts;
        cm.update_max_ts(commit_ts.next(), "").unwrap();
        // repeate the prewrite
        let res = pessimistic_prewrite_with_cm(
            &mut engine,
            cm,
            &mut statistics,
            mutations,
            b"k2".to_vec(),
            5,
            5,
            Some(100),
        )
        .unwrap();
        // The new commit ts should be same as before.
        assert_eq!(res.one_pc_commit_ts, commit_ts);
        must_seek_write(&mut engine, b"k1", 100, 5, commit_ts, WriteType::Put);
        must_seek_write(&mut engine, b"k2", 100, 5, commit_ts, WriteType::Put);
    }

    #[test]
    fn test_repeated_prewrite_non_pessimistic_lock() {
        let mut engine = TestEngineBuilder::new().build().unwrap();
        let cm = ConcurrencyManager::new(1.into());
        let mut statistics = Statistics::default();

        let cm = &cm;
        fn prewrite_with_retry_flag<E: Engine>(
            key: &[u8],
            value: &[u8],
            pk: &[u8],
            secondary_keys: Option<Vec<Vec<u8>>>,
            ts: u64,
            pessimistic_action: PrewriteRequestPessimisticAction,
            is_retry_request: bool,
            engine: &mut E,
            cm: &ConcurrencyManager,
            statistics: &mut Statistics,
        ) -> Result<PrewriteResult> {
            let mutation = Mutation::make_put(Key::from_raw(key), value.to_vec());
            let mut ctx = Context::default();
            ctx.set_is_retry_request(is_retry_request);
            let cmd = PrewritePessimistic::new(
                vec![(mutation, pessimistic_action)],
                pk.to_vec(),
                ts.into(),
                100,
                ts.into(),
                1,
                (ts + 1).into(),
                0.into(),
                secondary_keys,
                false,
                AssertionLevel::Off,
                vec![],
                ctx,
            );
            prewrite_command(engine, cm.clone(), statistics, cmd)
        }

        must_acquire_pessimistic_lock(&mut engine, b"k1", b"k1", 10, 10);
        must_pessimistic_prewrite_put_async_commit(
            &mut engine,
            b"k1",
            b"v1",
            b"k1",
            &Some(vec![b"k2".to_vec()]),
            10,
            10,
            DoPessimisticCheck,
            15,
        );
        must_pessimistic_prewrite_put_async_commit(
            &mut engine,
            b"k2",
            b"v2",
            b"k1",
            &Some(vec![]),
            10,
            10,
            SkipPessimisticCheck,
            15,
        );

        // The transaction may be committed by another reader.
        must_commit(&mut engine, b"k1", 10, 20);
        must_commit(&mut engine, b"k2", 10, 20);

        // This is a re-sent prewrite.
        prewrite_with_retry_flag(
            b"k2",
            b"v2",
            b"k1",
            Some(vec![]),
            10,
            SkipPessimisticCheck,
            true,
            &mut engine,
            cm,
            &mut statistics,
        )
        .unwrap();
        // Commit repeatedly, these operations should have no effect.
        must_commit(&mut engine, b"k1", 10, 25);
        must_commit(&mut engine, b"k2", 10, 25);

        // Seek from 30, we should read commit_ts = 20 instead of 25.
        must_seek_write(&mut engine, b"k1", 30, 10, 20, WriteType::Put);
        must_seek_write(&mut engine, b"k2", 30, 10, 20, WriteType::Put);

        // Write another version to the keys.
        must_prewrite_put(&mut engine, b"k1", b"v11", b"k1", 35);
        must_prewrite_put(&mut engine, b"k2", b"v22", b"k1", 35);
        must_commit(&mut engine, b"k1", 35, 40);
        must_commit(&mut engine, b"k2", 35, 40);

        // A retrying non-pessimistic-lock prewrite request should not skip constraint
        // checks. Here it should take no effect, even there's already a newer version
        // after it. (No matter if it's async commit).
        prewrite_with_retry_flag(
            b"k2",
            b"v2",
            b"k1",
            Some(vec![]),
            10,
            SkipPessimisticCheck,
            true,
            &mut engine,
            cm,
            &mut statistics,
        )
        .unwrap();
        must_unlocked(&mut engine, b"k2");

        prewrite_with_retry_flag(
            b"k2",
            b"v2",
            b"k1",
            None,
            10,
            SkipPessimisticCheck,
            true,
            &mut engine,
            cm,
            &mut statistics,
        )
        .unwrap();
        must_unlocked(&mut engine, b"k2");
        // Committing still does nothing.
        must_commit(&mut engine, b"k2", 10, 25);
        // Try a different txn start ts (which haven't been successfully committed
        // before). It should report a PessimisticLockNotFound.
        let err = prewrite_with_retry_flag(
            b"k2",
            b"v2",
            b"k1",
            None,
            11,
            SkipPessimisticCheck,
            true,
            &mut engine,
            cm,
            &mut statistics,
        )
        .unwrap_err();
        assert!(matches!(
            err,
            Error(deref!(ErrorInner::Mvcc(MvccError(deref!(MvccErrorInner::PessimisticLockNotFound {
                ..
            })))))
        ));
        must_unlocked(&mut engine, b"k2");
        // However conflict still won't be checked if there's a non-retry request
        // arriving.
        prewrite_with_retry_flag(
            b"k2",
            b"v2",
            b"k1",
            None,
            10,
            SkipPessimisticCheck,
            false,
            &mut engine,
            cm,
            &mut statistics,
        )
        .unwrap();
        must_locked(&mut engine, b"k2", 10);
    }

    #[test]
    fn test_prewrite_rolledback_transaction() {
        let mut engine = TestEngineBuilder::new().build().unwrap();
        let cm = ConcurrencyManager::new(1.into());
        let mut statistics = Statistics::default();

        let k1 = b"k1";
        let v1 = b"v1";
        let v2 = b"v2";

        // Test the write conflict path.
        must_acquire_pessimistic_lock(&mut engine, k1, v1, 1, 1);
        must_rollback(&mut engine, k1, 1, true);
        must_prewrite_put(&mut engine, k1, v2, k1, 5);
        must_commit(&mut engine, k1, 5, 6);
        let prewrite_cmd = Prewrite::new(
            vec![Mutation::make_put(Key::from_raw(k1), v1.to_vec())],
            k1.to_vec(),
            1.into(),
            10,
            false,
            2,
            2.into(),
            10.into(),
            Some(vec![]),
            false,
            AssertionLevel::Off,
            Context::default(),
        );
        let context = WriteContext {
            lock_mgr: &MockLockManager::new(),
            concurrency_manager: cm.clone(),
            extra_op: ExtraOp::Noop,
            statistics: &mut statistics,
            async_apply_prewrite: false,
            raw_ext: None,
            txn_status_cache: Arc::new(TxnStatusCache::new_for_test()),
        };
        let snap = engine.snapshot(Default::default()).unwrap();
        assert!(prewrite_cmd.cmd.process_write(snap, context).is_err());

        // Test the pessimistic lock is not found path.
        must_acquire_pessimistic_lock(&mut engine, k1, v1, 10, 10);
        must_rollback(&mut engine, k1, 10, true);
        must_acquire_pessimistic_lock(&mut engine, k1, v1, 15, 15);
        let prewrite_cmd = PrewritePessimistic::with_defaults(
            vec![(
                Mutation::make_put(Key::from_raw(k1), v1.to_vec()),
                DoPessimisticCheck,
            )],
            k1.to_vec(),
            10.into(),
            10.into(),
        );
        let context = WriteContext {
            lock_mgr: &MockLockManager::new(),
            concurrency_manager: cm,
            extra_op: ExtraOp::Noop,
            statistics: &mut statistics,
            async_apply_prewrite: false,
            raw_ext: None,
            txn_status_cache: Arc::new(TxnStatusCache::new_for_test()),
        };
        let snap = engine.snapshot(Default::default()).unwrap();
        assert!(prewrite_cmd.cmd.process_write(snap, context).is_err());
    }

    #[test]
    fn test_assertion_fail_on_conflicting_index_key() {
        let mut engine = crate::ports::tikv::storage::TestEngineBuilder::new().build().unwrap();

        // Simulate two transactions that tries to insert the same row with a secondary
        // index, and the second one canceled the first one (by rolling back its lock).

        let t1_start_ts = TimeStamp::compose(1, 0);
        let t2_start_ts = TimeStamp::compose(2, 0);
        let t2_commit_ts = TimeStamp::compose(3, 0);

        // txn1 acquires lock on the row key.
        must_acquire_pessimistic_lock(&mut engine, b"row", b"row", t1_start_ts, t1_start_ts);
        // txn2 rolls it back.
        let err = must_acquire_pessimistic_lock_err(
            &mut engine,
            b"row",
            b"row",
            t2_start_ts,
            t2_start_ts,
        );
        assert!(matches!(err, MvccError(deref!(MvccErrorInner::KeyIsLocked(_)))));
        must_check_txn_status(
            &mut engine,
            b"row",
            t1_start_ts,
            t2_start_ts,
            t2_start_ts,
            false,
            false,
            true,
            |status| status == TxnStatus::PessimisticRollBack,
        );
        // And then txn2 acquire continues and finally commits
        must_acquire_pessimistic_lock(&mut engine, b"row", b"row", t2_start_ts, t2_start_ts);
        must_prewrite_put_impl(
            &mut engine,
            b"row",
            b"value",
            b"row",
            &None,
            t2_start_ts,
            DoPessimisticCheck,
            1000,
            t2_start_ts,
            1,
            t2_start_ts.next(),
            0.into(),
            false,
            Assertion::NotExist,
            AssertionLevel::Strict,
        );
        must_prewrite_put_impl(
            &mut engine,
            b"index",
            b"value",
            b"row",
            &None,
            t2_start_ts,
            SkipPessimisticCheck,
            1000,
            t2_start_ts,
            1,
            t2_start_ts.next(),
            0.into(),
            false,
            Assertion::NotExist,
            AssertionLevel::Strict,
        );
        must_commit(&mut engine, b"row", t2_start_ts, t2_commit_ts);
        must_commit(&mut engine, b"index", t2_start_ts, t2_commit_ts);

        // Txn1 continues. If the two keys are sent in the single prewrite request, the
        // AssertionFailed error won't be returned since there are other error.
        let cm = ConcurrencyManager::new(1.into());
        let mut stat = Statistics::default();
        // Two keys in single request:
        let cmd = PrewritePessimistic::with_defaults(
            vec![
                (
                    Mutation::make_put(Key::from_raw(b"row"), b"value".to_vec()),
                    DoPessimisticCheck,
                ),
                (
                    Mutation::make_put(Key::from_raw(b"index"), b"value".to_vec()),
                    SkipPessimisticCheck,
                ),
            ],
            b"row".to_vec(),
            t1_start_ts,
            t2_start_ts,
        );
        let err = prewrite_command(&mut engine, cm.clone(), &mut stat, cmd).unwrap_err();
        assert!(matches!(
            err,
            Error(deref!(ErrorInner::Mvcc(MvccError(deref!(MvccErrorInner::PessimisticLockNotFound {
                ..
            })))))
        ));
        // Passing keys in different order gets the same result:
        let cmd = PrewritePessimistic::with_defaults(
            vec![
                (
                    Mutation::make_put(Key::from_raw(b"index"), b"value".to_vec()),
                    SkipPessimisticCheck,
                ),
                (
                    Mutation::make_put(Key::from_raw(b"row"), b"value".to_vec()),
                    DoPessimisticCheck,
                ),
            ],
            b"row".to_vec(),
            t1_start_ts,
            t2_start_ts,
        );
        let err = prewrite_command(&mut engine, cm, &mut stat, cmd).unwrap_err();
        assert!(matches!(
            err,
            Error(deref!(ErrorInner::Mvcc(MvccError(deref!(MvccErrorInner::PessimisticLockNotFound {
                ..
            })))))
        ));

        // If the two keys are sent in different requests, it would be the client's duty
        // to ignore the assertion error.
        let err = must_prewrite_put_err_impl(
            &mut engine,
            b"row",
            b"value",
            b"row",
            &None,
            t1_start_ts,
            t1_start_ts,
            DoPessimisticCheck,
            0,
            false,
            Assertion::NotExist,
            AssertionLevel::Strict,
        );
        assert!(matches!(
            err,
            MvccError(deref!(MvccErrorInner::PessimisticLockNotFound { .. }))
        ));
        let err = must_prewrite_put_err_impl(
            &mut engine,
            b"index",
            b"value",
            b"row",
            &None,
            t1_start_ts,
            t1_start_ts,
            SkipPessimisticCheck,
            0,
            false,
            Assertion::NotExist,
            AssertionLevel::Strict,
        );
        assert!(matches!(
            err,
            MvccError(deref!(MvccErrorInner::PessimisticLockNotFound { .. }))
        ));
    }

    #[test]
    fn test_prewrite_committed_encounter_newer_lock() {
        let mut engine = TestEngineBuilder::new().build().unwrap();
        let mut statistics = Statistics::default();

        let k1 = b"k1";
        let v1 = b"v1";
        let v2 = b"v2";

        must_prewrite_put_async_commit(&mut engine, k1, v1, k1, &Some(vec![]), 5, 10);
        // This commit may actually come from a ResolveLock command
        must_commit(&mut engine, k1, 5, 15);

        // Another transaction prewrites
        must_prewrite_put(&mut engine, k1, v2, k1, 20);

        // A retried prewrite of the first transaction should be idempotent.
        let prewrite_cmd = Prewrite::new(
            vec![Mutation::make_put(Key::from_raw(k1), v1.to_vec())],
            k1.to_vec(),
            5.into(),
            2000,
            false,
            1,
            5.into(),
            1000.into(),
            Some(vec![]),
            false,
            AssertionLevel::Off,
            Context::default(),
        );
        let context = WriteContext {
            lock_mgr: &MockLockManager::new(),
            concurrency_manager: ConcurrencyManager::new(20.into()),
            extra_op: ExtraOp::Noop,
            statistics: &mut statistics,
            async_apply_prewrite: false,
            raw_ext: None,
            txn_status_cache: Arc::new(TxnStatusCache::new_for_test()),
        };
        let snap = engine.snapshot(Default::default()).unwrap();
        let res = prewrite_cmd.cmd.process_write(snap, context).unwrap();
        match res.pr {
            ProcessResult::PrewriteResult { result } => {
                assert!(result.locks.is_empty(), "{:?}", result);
                assert_eq!(result.min_commit_ts, 15.into(), "{:?}", result);
            }
            _ => panic!("unexpected result {:?}", res.pr),
        }
    }

    #[test]
    fn test_repeated_prewrite_commit_ts_too_large() {
        let mut engine = TestEngineBuilder::new().build().unwrap();
        let cm = ConcurrencyManager::new(1.into());
        let mut statistics = Statistics::default();

        // First, prewrite and commit normally.
        must_acquire_pessimistic_lock(&mut engine, b"k1", b"k1", 5, 10);
        must_pessimistic_prewrite_put_async_commit(
            &mut engine,
            b"k1",
            b"v1",
            b"k1",
            &Some(vec![b"k2".to_vec()]),
            5,
            10,
            DoPessimisticCheck,
            15,
        );
        must_prewrite_put_impl(
            &mut engine,
            b"k2",
            b"v2",
            b"k1",
            &Some(vec![]),
            5.into(),
            SkipPessimisticCheck,
            100,
            10.into(),
            1,
            15.into(),
            20.into(),
            false,
            Assertion::None,
            AssertionLevel::Off,
        );
        must_commit(&mut engine, b"k1", 5, 18);
        must_commit(&mut engine, b"k2", 5, 18);

        // Update max_ts to be larger than the max_commit_ts.
        cm.update_max_ts(50.into(), "").unwrap();

        // Retry the prewrite on non-pessimistic key.
        // (is_retry_request flag is not set, here we don't rely on it.)
        let mutation = Mutation::make_put(Key::from_raw(b"k2"), b"v2".to_vec());
        let cmd = PrewritePessimistic::new(
            vec![(mutation, SkipPessimisticCheck)],
            b"k1".to_vec(),
            5.into(),
            100,
            10.into(),
            1,
            15.into(),
            20.into(),
            Some(vec![]),
            false,
            AssertionLevel::Off,
            vec![],
            Context::default(),
        );
        let res = prewrite_command(&mut engine, cm, &mut statistics, cmd).unwrap();
        // It should return the real commit TS as the min_commit_ts in the result.
        assert_eq!(res.min_commit_ts, 18.into(), "{:?}", res);
        must_unlocked(&mut engine, b"k2");
    }

    #[test]
    fn test_1pc_calculate_last_change_ts() {
        use crate::ports::tikv::shims::pd_client::FeatureGate;

        use crate::ports::tikv::storage::txn::sched_pool::set_tls_feature_gate;

        let mut engine = TestEngineBuilder::new().build().unwrap();
        let cm = crate::ports::tikv::shims::concurrency_manager::ConcurrencyManager::new(1.into());

        let key = b"k";
        let value = b"v";
        must_prewrite_put(&mut engine, key, value, key, 10);
        must_commit(&mut engine, key, 10, 20);

        // 1PC write a new LOCK
        let mutations = vec![Mutation::make_lock(Key::from_raw(key))];
        let mut statistics = Statistics::default();
        let res = prewrite_with_cm(
            &mut engine,
            cm.clone(),
            &mut statistics,
            mutations.clone(),
            key.to_vec(),
            30,
            Some(40),
        )
        .unwrap();
        must_unlocked(&mut engine, key);
        let write = must_written(&mut engine, key, 30, res.one_pc_commit_ts, WriteType::Lock);
        assert_eq!(write.last_change, LastChange::make_exist(20.into(), 1));

        // 1PC write another LOCK
        let res = prewrite_with_cm(
            &mut engine,
            cm.clone(),
            &mut statistics,
            mutations,
            key.to_vec(),
            50,
            Some(60),
        )
        .unwrap();
        must_unlocked(&mut engine, key);
        let write = must_written(&mut engine, key, 50, res.one_pc_commit_ts, WriteType::Lock);
        assert_eq!(write.last_change, LastChange::make_exist(20.into(), 2));

        // 1PC write a PUT
        let mutations = vec![Mutation::make_put(Key::from_raw(key), b"v2".to_vec())];
        let res = prewrite_with_cm(
            &mut engine,
            cm.clone(),
            &mut statistics,
            mutations,
            key.to_vec(),
            70,
            Some(80),
        )
        .unwrap();
        must_unlocked(&mut engine, key);
        let write = must_written(&mut engine, key, 70, res.one_pc_commit_ts, WriteType::Put);
        assert_eq!(write.last_change, LastChange::Unknown);

        // TiKV 6.4 should not have last_change_ts.
        let feature_gate = FeatureGate::default();
        feature_gate.set_version("6.4.0").unwrap();
        set_tls_feature_gate(feature_gate);
        let mutations = vec![Mutation::make_lock(Key::from_raw(key))];
        let res = prewrite_with_cm(
            &mut engine,
            cm,
            &mut statistics,
            mutations,
            key.to_vec(),
            80,
            Some(90),
        )
        .unwrap();
        must_unlocked(&mut engine, key);
        let write = must_written(&mut engine, key, 80, res.one_pc_commit_ts, WriteType::Lock);
        assert_eq!(write.last_change, LastChange::Unknown);
    }

    #[test]
    fn test_pessimistic_1pc_calculate_last_change_ts() {
        use crate::ports::tikv::shims::pd_client::FeatureGate;

        use crate::ports::tikv::storage::txn::sched_pool::set_tls_feature_gate;

        let mut engine = TestEngineBuilder::new().build().unwrap();
        let cm = crate::ports::tikv::shims::concurrency_manager::ConcurrencyManager::new(1.into());

        let key = b"k";
        let value = b"v";
        must_prewrite_put(&mut engine, key, value, key, 10);
        must_commit(&mut engine, key, 10, 20);

        // Pessimistic 1PC write a new LOCK
        must_acquire_pessimistic_lock(&mut engine, key, key, 30, 30);
        let mutations = vec![(Mutation::make_lock(Key::from_raw(key)), DoPessimisticCheck)];
        let mut statistics = Statistics::default();
        let res = pessimistic_prewrite_with_cm(
            &mut engine,
            cm.clone(),
            &mut statistics,
            mutations.clone(),
            key.to_vec(),
            30,
            30,
            Some(40),
        )
        .unwrap();
        must_unlocked(&mut engine, key);
        let write = must_written(&mut engine, key, 30, res.one_pc_commit_ts, WriteType::Lock);
        assert_eq!(write.last_change, LastChange::make_exist(20.into(), 1));

        // Pessimistic 1PC write another LOCK
        must_acquire_pessimistic_lock(&mut engine, key, key, 50, 50);
        let res = pessimistic_prewrite_with_cm(
            &mut engine,
            cm.clone(),
            &mut statistics,
            mutations,
            key.to_vec(),
            50,
            50,
            Some(60),
        )
        .unwrap();
        must_unlocked(&mut engine, key);
        let write = must_written(&mut engine, key, 50, res.one_pc_commit_ts, WriteType::Lock);
        assert_eq!(write.last_change, LastChange::make_exist(20.into(), 2));

        // Pessimistic 1PC write a PUT
        must_acquire_pessimistic_lock(&mut engine, key, key, 70, 70);
        let mutations = vec![(
            Mutation::make_put(Key::from_raw(key), b"v2".to_vec()),
            DoPessimisticCheck,
        )];
        let res = pessimistic_prewrite_with_cm(
            &mut engine,
            cm.clone(),
            &mut statistics,
            mutations,
            key.to_vec(),
            70,
            70,
            Some(80),
        )
        .unwrap();
        must_unlocked(&mut engine, key);
        let write = must_written(&mut engine, key, 70, res.one_pc_commit_ts, WriteType::Put);
        assert_eq!(write.last_change, LastChange::Unknown);

        // TiKV 6.4 should not have last_change_ts.
        let feature_gate = FeatureGate::default();
        feature_gate.set_version("6.4.0").unwrap();
        set_tls_feature_gate(feature_gate);
        must_acquire_pessimistic_lock(&mut engine, key, key, 80, 80);
        let mutations = vec![(Mutation::make_lock(Key::from_raw(key)), DoPessimisticCheck)];
        let res = pessimistic_prewrite_with_cm(
            &mut engine,
            cm,
            &mut statistics,
            mutations,
            key.to_vec(),
            80,
            80,
            Some(90),
        )
        .unwrap();
        must_unlocked(&mut engine, key);
        let write = must_written(&mut engine, key, 80, res.one_pc_commit_ts, WriteType::Lock);
        assert_eq!(write.last_change, LastChange::Unknown);
    }

    #[test]
    fn test_pessimistic_prewrite_check_for_update_ts() {
        let mut engine = TestEngineBuilder::new().build().unwrap();
        let mut statistics = Statistics::default();

        let k1 = b"k1";
        let k2 = b"k2";
        let k3 = b"k3";

        // In actual cases these kinds of pessimistic locks should be locked in
        // `allow_locking_with_conflict` mode. For simplicity, we pass a large
        // for_update_ts to the pessimistic lock to simulate that case.
        must_acquire_pessimistic_lock(&mut engine, k1, k1, 10, 10);
        must_acquire_pessimistic_lock(&mut engine, k2, k1, 10, 20);
        must_acquire_pessimistic_lock(&mut engine, k3, k1, 10, 20);

        let check_lock_unchanged = |engine: &mut _| {
            must_pessimistic_locked(engine, k1, 10, 10);
            must_pessimistic_locked(engine, k2, 10, 20);
            must_pessimistic_locked(engine, k3, 10, 20);
        };

        let must_be_pessimistic_lock_not_found = |e| match e {
            Error(deref!(ErrorInner::Mvcc(MvccError(
                deref!(MvccErrorInner::PessimisticLockNotFound { .. }),
            )))) => (),
            e => panic!(
                "error type not match: expected PessimisticLockNotFound, got {:?}",
                e
            ),
        };

        let mutations = vec![
            (
                Mutation::make_put(Key::from_raw(k1), b"v1".to_vec()),
                DoPessimisticCheck,
            ),
            (
                Mutation::make_put(Key::from_raw(k2), b"v2".to_vec()),
                DoPessimisticCheck,
            ),
            (
                Mutation::make_put(Key::from_raw(k3), b"v3".to_vec()),
                DoPessimisticCheck,
            ),
        ];

        let e = pessimistic_prewrite_check_for_update_ts(
            &mut engine,
            &mut statistics,
            mutations.clone(),
            k1.to_vec(),
            10,
            15,
            vec![(1, 15)],
        )
        .unwrap_err();
        must_be_pessimistic_lock_not_found(e);
        check_lock_unchanged(&mut engine);

        let e = pessimistic_prewrite_check_for_update_ts(
            &mut engine,
            &mut statistics,
            mutations.clone(),
            k1.to_vec(),
            10,
            15,
            vec![(0, 15), (1, 15), (2, 15)],
        )
        .unwrap_err();
        must_be_pessimistic_lock_not_found(e);
        check_lock_unchanged(&mut engine);

        let e = pessimistic_prewrite_check_for_update_ts(
            &mut engine,
            &mut statistics,
            mutations.clone(),
            k1.to_vec(),
            10,
            15,
            vec![(2, 15), (0, 20)],
        )
        .unwrap_err();
        must_be_pessimistic_lock_not_found(e);
        check_lock_unchanged(&mut engine);

        // lock.for_update_ts < expected is disallowed too.
        let e = pessimistic_prewrite_check_for_update_ts(
            &mut engine,
            &mut statistics,
            mutations.clone(),
            k1.to_vec(),
            10,
            15,
            vec![(0, 15), (2, 20)],
        )
        .unwrap_err();
        must_be_pessimistic_lock_not_found(e);
        check_lock_unchanged(&mut engine);

        // Index out of bound (invalid request).
        pessimistic_prewrite_check_for_update_ts(
            &mut engine,
            &mut statistics,
            mutations.clone(),
            k1.to_vec(),
            10,
            15,
            vec![(3, 30)],
        )
        .unwrap_err();
        check_lock_unchanged(&mut engine);

        pessimistic_prewrite_check_for_update_ts(
            &mut engine,
            &mut statistics,
            mutations,
            k1.to_vec(),
            10,
            15,
            vec![(0, 10), (2, 20)],
        )
        .unwrap();
        must_locked(&mut engine, k1, 10);
        must_locked(&mut engine, k2, 10);
        must_locked(&mut engine, k3, 10);
    }

    #[test]
    fn test_shared_lock_prewrite_cannot_amend_pessimistic_lock() {
        let mut engine = TestEngineBuilder::new().build().unwrap();
        let cm = ConcurrencyManager::new(1.into());
        let mut statistics = Statistics::default();

        let key = b"shared-lock-key";
        let cmd = PrewritePessimistic::with_defaults(
            vec![(
                Mutation::make_shared_lock(Key::from_raw(key)),
                DoPessimisticCheck,
            )],
            key.to_vec(),
            10.into(),
            10.into(),
        );
        // cannot amend pessimistic lock when there is no shared lock.
        let err = prewrite_command(&mut engine, cm.clone(), &mut statistics, cmd).unwrap_err();
        assert!(matches!(
            err,
            Error(deref!(ErrorInner::Mvcc(MvccError(deref!(MvccErrorInner::PessimisticLockNotFound {
                ..
            })))))
        ));

        // Create a shared lock belonging to another transaction
        must_acquire_shared_pessimistic_lock(&mut engine, key, key, 11u64, 11u64, 2000);
        must_load_shared_lock(&mut engine, key);

        let cmd = PrewritePessimistic::with_defaults(
            vec![(
                Mutation::make_shared_lock(Key::from_raw(key)),
                DoPessimisticCheck,
            )],
            key.to_vec(),
            10.into(),
            10.into(),
        );
        // cannot amend pessimistic lock when there is shared lock belong to another
        // transaction.
        let err = prewrite_command(&mut engine, cm, &mut statistics, cmd).unwrap_err();
        assert!(matches!(
            err,
            Error(deref!(ErrorInner::Mvcc(MvccError(deref!(MvccErrorInner::PessimisticLockNotFound {
                ..
            })))))
        ));
        must_load_shared_lock(&mut engine, key);
    }
}
