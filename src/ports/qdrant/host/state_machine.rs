//! [QD5a] lib/storage/src/content_manager/consensus_manager/state_machine.rs at the pin: the driver of the consensus
//! state machine. Port changes are marked `[port, QT-Hn]` (port-audit.md, QD5a). Not in QD5a (host.md §2): the
//! configuration changes (`plan_operations`, `apply_conf_change_with_state_machine`, `apply_conf_change_actions`,
//! `apply_raft_conf_change`), `notify_operation`, and the tests module.
#![allow(unused_imports, unused_variables)]
use vstd::prelude::*;

use super::*;
use super::validation;
use crate::ports::qdrant::couple::*;
use crate::ports::qdrant::csm::{Action, ClusterState, ConsensusStateMachine, NodeContext, Plan};
use crate::ports::qdrant::deps::*;
use crate::ports::qdrant::log;
use crate::ports::qdrant::ops::ConsensusOperations;
use crate::protocol::Qdrant::actions as qa;
use crate::protocol::Qdrant::model as qm;
use crate::protocol::Qdrant::safety as qs;
use crate::ports::qdrant::replay as rp;
use crate::ports::qdrant::agree;
use crate::ports::qdrant::wide; // [QD17-5]
use super::events;
use super::events::{Event, EnvOp};

verus! {

impl<C: CollectionContainer> ConsensusManager<C> {
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub(crate) fn apply_with_state_machine( // [port, QT-H5] `pub(super)`
        &mut self, // [port, QT-H1] `&self`
        operation: &ConsensusOperations,
    ) -> (r: StorageResult<bool>)
        ensures
            final(self).toc.spec_node_context() == old(self).toc.spec_node_context(),
            final(self).responses == old(self).responses,
            final(self).recvd == old(self).recvd, // [QD14] // [QD5b]
            final(self).wal == old(self).wal,
            final(self).persistent.apply_progress_queue == old(self).persistent.apply_progress_queue,
            // [QD5d] the operation's events: the environment's and the writes, no `Close`; StateMatch write by write
            final(self).events@@.h0 == old(self).events@@.h0 && final(self).events@@.me == old(self).events@@.me,
            old(self).events@@.ev.is_prefix_of(final(self).events@@.ev),
            events::no_close(final(self).events@@.ev.skip(old(self).events@@.ev.len() as int)),
            events::ev_ok(final(self).events@@.ev) && gate_w(old(self).storage())
                && hview(old(self).storage()) == events::ereplay(old(self).events@@.h0, old(self).events@@.ev)
                ==> gate_w(final(self).storage())
                    && hview(final(self).storage()) == events::ereplay(old(self).events@@.h0, final(self).events@@.ev),
            r is Err && !(r->Err_0 is ServiceError) ==> final(self).events == old(self).events,
            // [QD5b] an error that is not a service error is the plan's rejection: nothing was executed
            r is Err && !(r->Err_0 is ServiceError) ==> final(self).storage() == old(self).storage()
                && (old(self).host_inv() ==> final(self).host_inv()),
            applied_one(*old(self), *final(self), *operation, r), // [QD5a-1]
            retried_one(*old(self), *final(self), *operation, r), // [QD5a-2]
            retried_w(*old(self), *final(self), *operation, r), // [QD17-5]
            stuttered_one(*old(self), *final(self), *operation, r), // [QD5a-3]
            p3_one(*old(self), *final(self), *operation, r), // [QD5c-3]
            p2_one(*old(self), *operation), // [QD18]
            r is Err && !(r->Err_0 is ServiceError) ==> !final(self).state_machine.needs_reload, // [QD18] the plan's rejection
    {
        let ghost s0 = self.storage();
        let ghost ctx = self.toc.spec_node_context();
        let ghost op = op_view_w(s0, *operation);
        let ghost pre = self.host_inv() && qs::inv(view(s0)) && op is Some && premises_w(s0, op.unwrap());
        let ghost pre2 = self.host_inv() && rp::p1_scope(s0, ctx, *operation);
        let ghost pre3 = self.host_inv() && local_op(*operation);
        let ghost pre4 = self.host_inv() && wide::w_scope(s0, ctx, *operation); // [QD17-5]

        let plan = self.plan_operation(operation)?;

        let ghost cache = self.cache();
        let ghost sm = self.state_machine;
        proof {
            if pre {
                lemma_same_hview(cache, s0, *operation, op.unwrap(), plan.actions@);
            }
            if pre3 {
                lemma_all_local(view(s0), plan.actions@, 0);
                lemma_slice_w(plan.actions@); // [QD12-5] local actions are in both scopes
            }
            if pre && pre2 { // [QD18] the plan's state-changing actions are the model's step
                rp::lemma_strip_apply(view(s0), acts_view_w(plan.actions@));
                crate::protocol::Qdrant::p2::theorem_p2_step(view(s0), op.unwrap());
            }
        }
        // [port, QT16] `for action in &plan.actions`: by index
        let mut i: usize = 0;
        while i < plan.actions.len()
            invariant
                0 <= i <= plan.actions.len(),
                s0 == old(self).storage(),
                ctx == old(self).toc.spec_node_context(),
                op == op_view_w(s0, *operation),
                pre == (old(self).host_inv() && qs::inv(view(s0)) && op is Some && premises_w(s0, op.unwrap())),
                pre2 == (old(self).host_inv() && rp::p1_scope(s0, ctx, *operation)),
                pre3 == (old(self).host_inv() && local_op(*operation)),
                pre4 == (old(self).host_inv() && wide::w_scope(s0, ctx, *operation)), // [QD17-5]
                p2_one(*old(self), *operation), // [QD18]
                pre4 ==> wide::w_ok(s0, ctx, *operation) && in_slice_w(plan.actions@)
                    && qa::apply_all(view(s0), acts_view_w(plan.actions@)) == qa::on_coll(view(s0), wide::w_view(s0, *operation).unwrap().0, wide::w_goal(s0, *operation))
                    && crate::ports::qdrant::reshard::traj_by(view(s0), wide::w_view(s0, *operation).unwrap().0, plan.actions@, wide::w_pts(s0, ctx, *operation))
                    && rp::keeps_aliases_and_peers(plan.actions@),
                pre3 ==> all_local(plan.actions@),
                pre2 || pre3 ==> hsteps(hview(s0), plan.actions@) == agree::p3_next(s0, ctx, *operation), // [QD5c-3]
                self.state_machine == sm,
                self.responses == old(self).responses,
                self.recvd == old(self).recvd, // [QD14]
                // [QD5d]
                self.events@@.h0 == old(self).events@@.h0 && self.events@@.me == old(self).events@@.me,
                old(self).events@@.ev.is_prefix_of(self.events@@.ev),
                events::no_close(self.events@@.ev.skip(old(self).events@@.ev.len() as int)),
                events::ev_ok(self.events@@.ev) && gate_w(s0) && hview(s0) == events::ereplay(old(self).events@@.h0, old(self).events@@.ev)
                    ==> gate_w(self.storage()) && hview(self.storage()) == events::ereplay(old(self).events@@.h0, self.events@@.ev),
                self.wal == old(self).wal,
                self.persistent.apply_progress_queue == old(self).persistent.apply_progress_queue,
                !sm.needs_reload,
                self.toc.spec_node_context() == ctx,
                pre ==> refines_w(s0, op.unwrap(), plan.actions@),
                pre2 ==> rp::p1_accepts(s0, ctx, *operation) && in_slice_w(plan.actions@)
                    && rp::strip(acts_view_w(plan.actions@)) == rp::p1_acts(s0, *operation)
                    && rp::p1_keeps(*operation, plan.actions@),
                pre || pre2 || pre3 || pre4 ==> in_slice_w(plan.actions@) && coupled(cache, s0) && sm.machine.spec_state() == cache
                    && sm.machine.spec_context() == ctx
                    && on_trajectory(s0, plan.actions@, i as int, self.storage()),
            decreases plan.actions.len() - i,
        {
            let action = &plan.actions[i];
            let ghost before = self.storage();
            let ghost m_before = *self;
            proof {
                if pre || pre2 || pre3 || pre4 {
                    assert(act_view_w(plan.actions@[i as int]) is Some);
                    lemma_hsteps_take(hview(s0), plan.actions@, i as int);
                }
            }
            if let Err(error) = self.apply_action(action.clone()) {
                // [QD5d] the environment's writes in this window, and the write if it took effect
                let ghost m_after = *self;
                let ghost ev_new = record_window(m_before, m_after, plan.actions@[i as int]);
                proof { let el = events::EventLog { ev: ev_new, ..self.events@@ }; assert(self.events@@.ev.is_prefix_of(ev_new)) by { assert(self.events@@.ev =~= ev_new.subrange(0, self.events@@.ev.len() as int)); } self.events.borrow_mut().update(el, ()); } // [A21] the event log is extended by the window's events
                proof { lemma_record_window(m_before, m_after, plan.actions@[i as int], old(self).events@@.ev, s0); }
                // An action may have persisted only part of its work. Retry from applied state.
                self.invalidate_state_machine();
                proof {
                    if pre || pre2 || pre3 || pre4 {
                        let s1 = self.storage();
                        let k = if hview(s1) == hview(before) { i as int } else { i as int + 1 };
                        assert(on_trajectory(s0, plan.actions@, k, s1));
                        if pre2 {
                            rp::lemma_crash_point(s0, s1, plan.actions@, k, *operation);
                        }
                        if pre4 { // [QD17-5] a crash point of the plan
                            wide::lemma_w_crash(s0, s1, ctx, *operation, plan.actions@, k);
                        }
                        if pre3 { // [QD5a-3] local actions: the view stays
                            lemma_all_local(view(s0), plan.actions@, k);
                            lemma_slice_w(plan.actions@.take(k)); // [QD12-5]
                            lemma_hsteps_view(hview(s0), plan.actions@.take(k));
                        }
                    }
                }
                return Err(error);
            }
            // [QD5d] the environment's writes in this window, and the write
            let ghost m_after = *self;
            let ghost ev_new = record_window(m_before, m_after, plan.actions@[i as int]);
            proof { let el = events::EventLog { ev: ev_new, ..self.events@@ }; assert(self.events@@.ev.is_prefix_of(ev_new)) by { assert(self.events@@.ev =~= ev_new.subrange(0, self.events@@.ev.len() as int)); } self.events.borrow_mut().update(el, ()); } // [A21] the event log is extended by the window's events
            proof { lemma_record_window(m_before, m_after, plan.actions@[i as int], old(self).events@@.ev, s0); }
            i += 1;
        }

        proof {
            if pre || pre2 || pre3 || pre4 {
                assert(plans_in_slice(seq![plan])) by { assert(seq![plan][0] == plan); }
                // [QD5d] storage is where the plan's actions lead from the cache
                let acts = plan.actions@;
                assert(acts.take(acts.len() as int) =~= acts);
                assert(seq![plan].drop_last() =~= Seq::<Plan>::empty());
                assert(seq![plan].last() == plan);
                assert(hsteps_plans(hview(cache), Seq::<Plan>::empty()) == hview(cache));
                assert(hsteps_plans(hview(cache), seq![plan]) == hsteps(hview(cache), acts));
                assert(hview(self.storage()) == hsteps(hview(s0), acts));
            }
        }
        self.finish_state_machine(std::slice::from_ref(operation), std::slice::from_ref(&plan));
        proof {
            if pre || pre2 || pre3 || pre4 {
                let acts = plan.actions@;
                assert(acts.take(acts.len() as int) =~= acts);
                assert(seq![plan].drop_last() =~= Seq::<Plan>::empty());
                assert(seq![plan].last() == plan);
                assert(hsteps_plans(hview(cache), Seq::<Plan>::empty()) == hview(cache));
                assert(hsteps_plans(hview(cache), seq![plan]) == hsteps(hview(cache), acts));
                lemma_hsteps_view(hview(s0), acts);
                if pre2 {
                    rp::lemma_crash_point(s0, self.storage(), acts, acts.len() as int, *operation);
                }
                if pre4 { // [QD17-5] the whole plan
                    wide::lemma_w_crash(s0, self.storage(), ctx, *operation, acts, acts.len() as int);
                }
                if pre3 {
                    lemma_all_local(view(s0), acts, acts.len() as int);
                    assert(acts.take(acts.len() as int) =~= acts);
                    lemma_slice_w(acts); // [QD12-5]
                }
                assert(hview(self.storage()) == hsteps(hview(s0), acts)); // [QD5c-3]
            }
        }
        Ok(plan.result)
    }

    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    fn plan_operation(&mut self, operation: &ConsensusOperations) -> (r: StorageResult<Plan>) // [port, QT-H1] `&self`
        ensures
            final(self).responses == old(self).responses,
            final(self).recvd == old(self).recvd, // [QD14] // [QD5b]
            final(self).events == old(self).events, // [QD5d]
            final(self).wal == old(self).wal,
            final(self).persistent.apply_progress_queue == old(self).persistent.apply_progress_queue,
            final(self).toc == old(self).toc,
            final(self).persistent == old(self).persistent,
            !final(self).state_machine.needs_reload,
            old(self).host_inv() ==> final(self).host_inv(),
            // [QD5a] the machine's refinement (QD3-3), on the cache it planned on
            r is Ok && gate_w(final(self).cache()) && qs::inv(view(final(self).cache()))
                && op_view_w(final(self).cache(), *operation) is Some
                && premises_w(final(self).cache(), op_view_w(final(self).cache(), *operation).unwrap())
                ==> refines_w(final(self).cache(), op_view_w(final(self).cache(), *operation).unwrap(), r.unwrap().actions@),
            // [QD5a-2] P1 (`ConsensusStateMachine::plan`), carried from the cache to storage
            old(self).host_inv() && rp::p1_scope(old(self).storage(), old(self).toc.spec_node_context(), *operation) ==> {
                &&& r is Ok <==> rp::p1_accepts(old(self).storage(), old(self).toc.spec_node_context(), *operation)
                &&& r is Ok ==> in_slice_w(r.unwrap().actions@)
                    && rp::strip(acts_view_w(r.unwrap().actions@)) == rp::p1_acts(old(self).storage(), *operation)
                    && rp::p1_keeps(*operation, r.unwrap().actions@)
            },
            // [QD17-5] P1 with moves registered (`ConsensusStateMachine::plan`), carried from the cache to storage
            old(self).host_inv() && wide::w_scope(old(self).storage(), old(self).toc.spec_node_context(), *operation) ==> {
                &&& r is Ok <==> wide::w_ok(old(self).storage(), old(self).toc.spec_node_context(), *operation)
                &&& r is Ok ==> in_slice_w(r.unwrap().actions@)
                    && qa::apply_all(view(old(self).storage()), acts_view_w(r.unwrap().actions@)) == qa::on_coll(view(old(self).storage()), wide::w_view(old(self).storage(), *operation).unwrap().0, wide::w_goal(old(self).storage(), *operation))
                    && crate::ports::qdrant::reshard::traj_by(view(old(self).storage()), wide::w_view(old(self).storage(), *operation).unwrap().0, r.unwrap().actions@, wide::w_pts(old(self).storage(), old(self).toc.spec_node_context(), *operation))
                    && rp::keeps_aliases_and_peers(r.unwrap().actions@)
            },
            local_op(*operation) && r is Ok ==> all_local(r.unwrap().actions@), // [QD5a-3]
            // [QD5c-3] P3's determinism (`ConsensusStateMachine::plan`), carried from the cache to storage
            old(self).host_inv() && agree::p3_scope(old(self).storage(), old(self).toc.spec_node_context(), *operation) ==> {
                &&& r is Ok ==> in_slice_w(r.unwrap().actions@) && hsteps(hview(old(self).storage()), r.unwrap().actions@)
                    == agree::p3_next(old(self).storage(), old(self).toc.spec_node_context(), *operation)
                &&& r is Err ==> agree::p3_next(old(self).storage(), old(self).toc.spec_node_context(), *operation)
                    == hview(old(self).storage())
            },
    {
        let plan = self.prepare_state_machine().machine.plan(operation);
        proof { // [QD5a-2]
            if old(self).host_inv() {
                rp::lemma_p1_same_hview(self.cache(), self.storage(), self.toc.spec_node_context(), *operation);
                agree::lemma_p3_same_hview(self.cache(), self.storage(), self.toc.spec_node_context(), *operation); // [QD5c-3]
                wide::lemma_w_same_hview(self.cache(), self.storage(), self.toc.spec_node_context(), *operation); // [QD17-5]
            }
        }
        log::debug!("Consensus state machine operation {operation:?}: {plan:?}");
        plan
    }

    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    fn prepare_state_machine(&mut self) -> (r: &CachedStateMachine) // [port, QT-H1] `&self`, a `MutexGuard`
        ensures
            final(self).responses == old(self).responses,
            final(self).recvd == old(self).recvd, // [QD14] // [QD5b]
            final(self).events == old(self).events, // [QD5d]
            final(self).wal == old(self).wal,
            final(self).persistent.apply_progress_queue == old(self).persistent.apply_progress_queue,
            *r == final(self).state_machine,
            final(self).toc == old(self).toc,
            final(self).persistent == old(self).persistent,
            !final(self).state_machine.needs_reload,
            // [QD5d] a cache still trusted is resynchronized for the dirty collections: it stays coupled
            !old(self).state_machine.needs_reload ==>
                final(self).state_machine.machine.spec_context() == old(self).state_machine.machine.spec_context()
                && (coupled(old(self).cache(), old(self).storage()) ==> coupled(final(self).cache(), final(self).storage())),
            old(self).state_machine.needs_reload ==> final(self).cache() == old(self).storage()
                && final(self).state_machine.machine.spec_context() == old(self).toc.spec_node_context(),
    {
        // Discovery holds the persistent lock through invalidation. Read it before the cache
        // so planning cannot miss an address update, and never execute storage actions here.
        // [port, QT-H1] the guards `persistent` and `cached` as the fields they guard
        let dirty = self.toc.take_dirty_collections();

        if self.state_machine.needs_reload {
            self.state_machine = CachedStateMachine::new(&self.toc, &self.persistent);
        } else {
            proof { lemma_synced_of_coupled(self.cache(), self.storage(), self.toc); }
            resync_collections(&mut self.state_machine.machine, &self.toc, dirty);
            proof { lemma_coupled_of_synced(self.cache(), self.storage(), self.toc); }
        }

        &self.state_machine
    }

    /// Advance after successful execution and refresh external changes independently of validation
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    fn finish_state_machine(&mut self, operations: &[ConsensusOperations], plans: &[Plan]) // [port, QT-H1] `&self`
        ensures
            final(self).responses == old(self).responses,
            final(self).recvd == old(self).recvd, // [QD14] // [QD5b]
            final(self).events == old(self).events, // [QD5d]
            final(self).wal == old(self).wal,
            final(self).persistent.apply_progress_queue == old(self).persistent.apply_progress_queue,
            final(self).toc == old(self).toc,
            final(self).persistent == old(self).persistent,
            old(self).state_machine.needs_reload ==> final(self).state_machine == old(self).state_machine,
            // [QD5a] a cache still trusted moves by the plans' actions; [QD5d] then the dirty collections are
            // resynchronized: if storage is where the actions lead, the cache is coupled with it
            !old(self).state_machine.needs_reload && !final(self).state_machine.needs_reload ==>
                final(self).state_machine.machine.spec_context() == old(self).state_machine.machine.spec_context()
                && (gate_w(old(self).cache()) && plans_in_slice(plans@) && gate_w(old(self).storage())
                    && hsteps_plans(hview(old(self).cache()), plans@) == hview(old(self).storage())
                    ==> coupled(final(self).cache(), final(self).storage())),
    {
        let report = {
            // [port, QT-H1] the guards `persistent` and `cached` as the fields they guard
            if self.state_machine.needs_reload {
                return;
            }

            // [port, QT16] `for plan in plans`: by index
            let mut i: usize = 0;
            while i < plans.len()
                invariant
                    0 <= i <= plans.len(),
                    self.toc == old(self).toc,
                    self.persistent == old(self).persistent,
                    !self.state_machine.needs_reload,
                    self.state_machine.machine.spec_context() == old(self).state_machine.machine.spec_context(),
                    gate_w(old(self).cache()) && plans_in_slice(plans@) ==> gate_w(self.cache())
                        && hview(self.cache()) == hsteps_plans(hview(old(self).cache()), plans@.take(i as int)),
                decreases plans.len() - i,
            {
                let plan = &plans[i];
                proof {
                    assert(plans@.take(i as int + 1).drop_last() =~= plans@.take(i as int));
                }
                self.state_machine.machine.apply_actions(&plan.actions);
                i += 1;
            }
            proof { assert(plans@.take(plans@.len() as int) =~= plans@); }

            // Partial snapshot recovery may have changed collection state during execution.
            proof { // [QD5d]
                if gate_w(old(self).cache()) && plans_in_slice(plans@) && gate_w(old(self).storage())
                    && hsteps_plans(hview(old(self).cache()), plans@) == hview(old(self).storage()) {
                    lemma_synced_of_coupled(self.cache(), self.storage(), self.toc);
                }
            }
            resync_collections(
                &mut self.state_machine.machine,
                &self.toc,
                self.toc.take_dirty_collections(),
            );
            proof { lemma_coupled_of_synced(self.cache(), self.storage(), self.toc); } // [QD5d]

            if Self::should_check_state_machine() {
                let report = validation::compare(
                    self.state_machine.machine.state(),
                    &self.toc,
                    &self.persistent,
                    operations,
                );
                if report.is_some() {
                    self.state_machine.needs_reload = true;
                }
                report
            } else {
                None
            }
        };

        if let Some(report) = report {
            if cfg!(any(test, debug_assertions)) {
                diverged_panic(&report, operations); // [port, QT17] `panic!` with a formatted message
            }

            log::error!(
                "Consensus state machine diverged from applied state: {report}; \
                 operations={operations:?}",
            );
        }
    }

    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub(crate) fn invalidate_state_machine(&mut self) // [port, QT-H1] `&self`; [port, QT-H5] `pub(super)`
        ensures
            final(self).responses == old(self).responses,
            final(self).recvd == old(self).recvd, // [QD14] // [QD5b]
            final(self).events == old(self).events, // [QD5d]
            final(self).wal == old(self).wal,
            final(self).persistent.apply_progress_queue == old(self).persistent.apply_progress_queue,
            final(self).toc == old(self).toc,
            final(self).persistent == old(self).persistent,
            final(self).state_machine.machine == old(self).state_machine.machine,
            final(self).state_machine.needs_reload,
    {
        // [port, QT-H1] the guard `cached` as the field it guards
        if !self.state_machine.needs_reload {
            log::debug!("Consensus state machine invalidated");
        }
        self.state_machine.needs_reload = true;
    }

    /// [QD5b] Hand the result to the operation's waiting clients. [SB-1, QD11] IOMatch at the send: the result may
    /// be handed out only if the log's last record is this application's close with this result, so a function
    /// that notified and did not return has still sent only what its log records. [QD14, A24] The send wrapper: it
    /// forwards to the host's notifier (`host_notify`, trusted) and the send record gains what it handed out, as
    /// it crossed. (Until QD14 this function was the trusted one, and the equation on `responses` was assumed.)
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub(crate) fn notify_operation( // [port, QT-H5] `pub(super)`
        &mut self, // [port, QT-H1] `&self`
        operation: &ConsensusOperations,
        result: StorageResult<bool>,
    )
        requires
            // [QD11] the send rule, on the node's one log: the last record is this application's close, with this
            // operation and this result (and a reading that admits the result)
            old(self).events@@.ev.len() > 0,
            old(self).events@@.ev.last() matches Event::Close(sg) && sg.op == *operation && sg.r == result
                && crate::ports::qdrant::host::reads(sg.label, result),
        ensures
            // [A24] the send wrapper's contract: the record gains exactly what was handed to the notifier
            crate::protocol::ghost_log_io::sent_gains(old(self).responses@@, final(self).responses@@, seq![(*operation, result)]),
            final(self).responses@@ == old(self).responses@@.push((*operation, result)),
            final(self).recvd == old(self).recvd, // [QD14]
            final(self).events == old(self).events, // [QD5d]
            final(self).wal == old(self).wal,
            final(self).persistent.apply_progress_queue == old(self).persistent.apply_progress_queue,
            final(self).toc == old(self).toc,
            final(self).persistent == old(self).persistent,
            final(self).state_machine == old(self).state_machine,
    {
        let ghost r = result;
        host_notify(operation, result); // [QD14, port] was the trusted body `unimplemented!`
        proof {
            self.responses.borrow_mut().cross(seq![(*operation, r)]); // [A24]
            crate::protocol::ghost_log_io::lemma_crossed_one(old(self).responses@@, self.responses@@, (*operation, r));
        }
    }

    #[verifier::external_body]
    fn should_check_state_machine() -> bool {
        // Check every entry in debug builds so tests catch divergences deterministically.
        // Collection reads are expensive, so release builds check a 1% sample.
        cfg!(any(test, debug_assertions)) // [port, QT-H6] `|| rand::random_ratio(1, 100)`: no `rand`; the result is unconstrained
    }
}

/// [port, QT17] the debug-build `panic!` of `finish_state_machine`, with its formatted message (the operations by their
/// count: the port's operation types derive no `Debug`)
#[verifier::external_body]
fn diverged_panic(report: &String, operations: &[ConsensusOperations]) {
    panic!(
        "Consensus state machine diverged from applied state: {report}; \
         operations={}",
        operations.len(),
    );
}

/// Cached applied state. Reload only when the next operation can safely read collections.
pub struct CachedStateMachine { // [port, QT-H5] `pub(super)`, the fields public
    pub machine: ConsensusStateMachine,
    // Discovery runs in async code and cannot synchronously read collections through ToC.
    pub needs_reload: bool,
}

impl CachedStateMachine {
    pub fn new(toc: &impl CollectionContainer, persistent: &Persistent) -> (r: Self) // [port, QT-H5] `pub(super)`
        ensures
            r.machine.spec_state() == applied(*toc, persistent.rest),
            r.machine.spec_context() == toc.spec_node_context(),
            !r.needs_reload,
    {
        let state = read_cluster_state(toc, persistent);
        let context = toc.node_context();
        log::info!(
            "Consensus state machine initialized: peer_id={}, collections={}, peers={}",
            context.peer_id,
            state.collections.len(),
            state.peer_address_by_id.len(),
        );
        let machine = ConsensusStateMachine::new(state, context);

        Self {
            machine,
            needs_reload: false,
        }
    }
}

/// Read complete applied state to initialize the cached consensus state machine
///
/// [QD5a] C1: storage's applied state. [port, QT-H3] the body reads the ToC's collections, aliases and quota and the
/// persistent peers and metadata, which the port keeps opaque; it stays with the host.
#[verifier::external_body]
pub fn read_cluster_state(toc: &impl CollectionContainer, persistent: &Persistent) -> (r: ClusterState)
    ensures r == applied(*toc, persistent.rest),
{
    unimplemented!("the storage read stays with the host (C1)")
}

#[verifier::deprecated_postcondition_mut_ref_style(false)]
fn resync_collections(
    machine: &mut ConsensusStateMachine,
    toc: &impl CollectionContainer,
    collections: Vec<CollectionId>, // [port, QT-H4] `impl IntoIterator<Item = CollectionId>`
)
    ensures
        collections@.len() == 0 ==> *final(machine) == *old(machine), // [QD5a] nothing dirty, nothing changes
        // [QD5d] each dirty collection takes the ToC's state: a cache synchronized with the ToC stays so
        final(machine).spec_context() == old(machine).spec_context(),
        final(machine).spec_state() == (ClusterState {
            collections: final(machine).spec_state().collections, ..old(machine).spec_state() }),
        synced_with(old(machine).spec_state(), toc.spec_collections()@)
            ==> synced_with(final(machine).spec_state(), toc.spec_collections()@),
{
    broadcast use crate::ports::qdrant::support_specs::group_string_keys;
    // [port, QT16] `for collection in collections`: by index
    let mut i: usize = 0;
    while i < collections.len()
        invariant
            0 <= i <= collections.len(),
            collections@.len() == 0 ==> *machine == *old(machine),
            machine.spec_context() == old(machine).spec_context(),
            machine.spec_state() == (ClusterState { collections: machine.spec_state().collections, ..old(machine).spec_state() }),
            synced_with(old(machine).spec_state(), toc.spec_collections()@)
                ==> synced_with(machine.spec_state(), toc.spec_collections()@),
        decreases collections.len() - i,
    {
        let collection = &collections[i];
        let state = toc.collection_state(collection);
        log::debug!(
            "Consensus state machine resynchronizing collection {collection:?}: present={}",
            state.is_some(),
        );
        let ghost before = machine.spec_state();
        machine.resync_collection(collection, state);
        proof {
            let cs: String = *collection;
            crate::ports::qdrant::support_specs::axiom_str_key_of_string(cs);
            assert(crate::ports::qdrant::support_specs::str_key(cs@) == cs);
            assert(crate::ports::qdrant::support_specs::str_key(collection@) == *collection);
            lemma_resync_one(before, machine.spec_state(), *collection, state, toc.spec_collections()@);
        }
        i += 1;
    }
}

/// [QD5d] A cache whose collections agree with the ToC's on the view, both inside the slice.
pub open spec fn synced_with(st: ClusterState, cols: Map<CollectionId, State>) -> bool {
    &&& collections_view(st.collections@) == collections_view(cols)
    &&& gate_w(st)
    &&& forall|k: CollectionId| #[trigger] cols.contains_key(k) ==> coll_gate_w(cols[k])
}

/// [QD5d] One collection resynchronized from the ToC keeps the cache synchronized.
pub proof fn lemma_resync_one(before: ClusterState, after: ClusterState, c: CollectionId, state: Option<State>,
    cols: Map<CollectionId, State>)
    requires
        after == (ClusterState { collections: after.collections, ..before }),
        after.collections@ == match state { Some(st) => before.collections@.insert(c, st), None => before.collections@.remove(c) },
        state is Some <==> cols.contains_key(c),
        state is Some ==> state.unwrap() == cols[c],
    ensures synced_with(before, cols) ==> synced_with(after, cols),
{
    broadcast use crate::ports::qdrant::support_specs::group_string_keys;
    if synced_with(before, cols) {
        lemma_collections_view(cols, c);
        lemma_collections_view(before.collections@, c);
        match state {
            Some(st) => {
                lemma_collections_view_insert(before.collections@, c, st);
                assert(collections_view(before.collections@).insert(c@, coll_view(st)) =~= collections_view(cols));
            },
            None => {
                lemma_collections_view_remove(before.collections@, c);
                assert(collections_view(before.collections@).remove(c@) =~= collections_view(cols));
            },
        }
        assert forall|k: String| #[trigger] after.collections@.contains_key(k) implies coll_gate_w(after.collections@[k]) by {
            if k != c { assert(before.collections@.contains_key(k)); }
        }
    }
}

/// [QD5d] A cache coupled with storage is synchronized with the ToC's collections.
pub proof fn lemma_synced_of_coupled<C: CollectionContainer>(cache: ClusterState, storage: ClusterState, toc: C)
    requires storage == applied_rest_with(toc, storage),
    ensures coupled(cache, storage) ==> synced_with(cache, toc.spec_collections()@),
{
}

/// [QD5d] And back: a synchronized cache that kept everything but its collections is coupled.
pub proof fn lemma_coupled_of_synced<C: CollectionContainer>(cache: ClusterState, storage: ClusterState, toc: C)
    requires storage == applied_rest_with(toc, storage),
    ensures
        synced_with(cache, toc.spec_collections()@) && hview(cache).1 == hview(storage).1
            && hview(cache).2 == hview(storage).2 && hview(cache).3 == hview(storage).3 && gate_w(storage)
            ==> coupled(cache, storage),
{
}

/// [QD5d] A state whose collections are the ToC's.
pub open spec fn applied_rest_with<C: CollectionContainer>(toc: C, s: ClusterState) -> ClusterState {
    ClusterState { collections: toc.spec_collections(), ..s }
}

/// [QD5d] The log after an executor call: the environment's writes in the window, then the write if it took effect
/// (an action outside the slice is recorded as it is: the log stops reading as the model).
pub open(crate) spec fn record_window<C: CollectionContainer>(m0: ConsensusManager<C>, m1: ConsensusManager<C>, a: Action)
    -> Seq<Event>
{
    let envs = env_ops(m0, m1).map_values(|o: EnvOp| Event::Env(o));
    if act_view_w(a) is None || hview(m1.storage()) == hstep(hview(m0.storage()), a) {
        m0.events@@.ev + envs + seq![Event::Act(a)]
    } else {
        m0.events@@.ev + envs
    }
}

/// [QD5d] One executor call keeps the log's growth and, while the log reads as the model, StateMatch.
pub proof fn lemma_record_window<C: CollectionContainer>(m0: ConsensusManager<C>, m1: ConsensusManager<C>, a: Action,
    base: Seq<Event>, s0: ClusterState)
    requires
        base.is_prefix_of(m0.events_s()@@.ev),
        events::no_close(m0.events_s()@@.ev.skip(base.len() as int)),
        events::ev_ok(m0.events_s()@@.ev) && gate_w(s0) && hview(s0) == events::ereplay(m0.events_s()@@.h0, base)
            ==> gate_w(m0.storage()) && hview(m0.storage()) == events::ereplay(m0.events_s()@@.h0, m0.events_s()@@.ev),
        gate_w(m0.storage()) && act_view_w(a) is Some ==> gate_w(m1.storage()),
        gate_w(m0.storage()) && act_view_w(a) is Some ==>
            hview(m1.storage()) == hview(m0.storage()) || hview(m1.storage()) == hstep(hview(m0.storage()), a),
    ensures ({
        let ev = record_window(m0, m1, a);
        &&& base.is_prefix_of(ev)
        &&& events::no_close(ev.skip(base.len() as int))
        &&& events::ev_ok(ev) && gate_w(s0) && hview(s0) == events::ereplay(m0.events_s()@@.h0, base)
            ==> gate_w(m1.storage()) && hview(m1.storage()) == events::ereplay(m0.events_s()@@.h0, ev)
    }),
{
    let h0 = m0.events@@.h0;
    let cur = m0.events@@.ev;
    let envs = env_ops(m0, m1).map_values(|o: EnvOp| Event::Env(o));
    let ev = record_window(m0, m1, a);
    let took = act_view_w(a) is None || hview(m1.storage()) == hstep(hview(m0.storage()), a);
    let tail = if took { envs + seq![Event::Act(a)] } else { envs };
    assert(ev =~= cur + tail);
    // the environment's writes replay to nothing
    assert(events::env_part(envs) =~= envs) by { lemma_env_part_envs(env_ops(m0, m1)); }
    assert(events::env_part(envs) == envs);
    events::lemma_ereplay_append(h0, cur, envs);
    events::lemma_ereplay_env(events::ereplay(h0, cur), envs);
    assert(events::ereplay(h0, cur + envs) == events::ereplay(h0, cur));
    if took {
        let x = Event::Act(a);
        assert(ev =~= (cur + envs) + seq![x]);
        events::lemma_ereplay_append(h0, cur + envs, seq![x]);
        assert(seq![x].drop_last() =~= Seq::<Event>::empty());
        assert(events::ereplay(events::ereplay(h0, cur + envs), Seq::<Event>::empty()) == events::ereplay(h0, cur + envs));
        assert(events::ereplay(events::ereplay(h0, cur + envs), seq![x]) == hstep(events::ereplay(h0, cur + envs), a));
        assert(events::ereplay(h0, ev) == hstep(events::ereplay(h0, cur), a));
    } else {
        assert(ev =~= cur + envs);
        assert(events::ereplay(h0, ev) == events::ereplay(h0, cur));
    }
    // growth
    assert(base.is_prefix_of(ev)) by {
        assert forall|i: int| 0 <= i < base.len() implies ev[i] == base[i] by { assert(ev[i] == cur[i]); }
    }
    assert(events::no_close(ev.skip(base.len() as int))) by {
        let d = ev.skip(base.len() as int);
        assert forall|i: int| 0 <= i < d.len() implies !(#[trigger] d[i] is Close) by {
            let j = i + base.len();
            if j < cur.len() {
                assert(d[i] == cur.skip(base.len() as int)[i]);
            } else {
                assert(d[i] == tail[j - cur.len()]);
                if j - cur.len() < envs.len() {
                    assert(tail[j - cur.len()] == envs[j - cur.len()]);
                }
            }
        }
    }
    // StateMatch
    if events::ev_ok(ev) && gate_w(s0) && hview(s0) == events::ereplay(h0, base) {
        assert(events::ev_ok(cur)) by {
            assert forall|i: int| 0 <= i < cur.len() implies match #[trigger] cur[i] {
                Event::Act(x) => act_view_w(x) is Some,
                Event::Close(s) => !(s.label is Unknown),
                Event::Env(_) => true,
            } by { assert(ev[i] == cur[i]); }
        }
        if took && act_view_w(a) is None {
            let k = ev.len() - 1;
            assert(ev[k] == Event::Act(a));
        }
    }
}

/// [QD5d] The environment's events of a window are all environment events.
pub proof fn lemma_env_part_envs(ops: Seq<EnvOp>)
    ensures events::env_part(ops.map_values(|o: EnvOp| Event::Env(o))) =~= ops.map_values(|o: EnvOp| Event::Env(o)),
    decreases ops.len(),
{
    if ops.len() > 0 {
        lemma_env_part_envs(ops.drop_last());
        assert(ops.map_values(|o: EnvOp| Event::Env(o)).drop_last() =~= ops.drop_last().map_values(|o: EnvOp| Event::Env(o)));
    }
}


/// [QD14, port, QT-H9] The host's notifier: a map of broadcast senders behind a lock (`on_consensus_op_apply`),
/// which stays with the host. Trusted, and only a forwarding call: it has no contract and reaches no ghost state
/// (`notify_operation` records what it is handed).
#[verifier::external_body]
pub fn host_notify(operation: &ConsensusOperations, result: StorageResult<bool>) {
    unimplemented!("the notifier stays with the host")
}

} // verus!
