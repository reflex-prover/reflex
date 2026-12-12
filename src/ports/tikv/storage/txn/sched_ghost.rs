//! [T2-4b (b2)] The scheduler as the latches' client. The authorities of the fine-grained state (`SchedGhost`: one
//! per latch slot and per task slot, the allocator's, the pool's, and every live command's state) live in an atomic
//! invariant (`SchedInv`) whose predicate is `SchedView::inv` of their value; a thread's critical section holds the
//! slot halves (`clatch.rs`'s `SlotCell`, the task slot's cell) and the **token of the command it acts on** (one per
//! command, `CmdState`-valued: issued, acquiring, parked — deposited in the invariant —, woken, taken, finishing,
//! releasing), opens the invariant for an instant, moves the authorities with the halves and the token, and closes
//! it with `sched_view.rs`'s step lemma. `AcqClient` is the client of an `acquire` / `collect_pending` call,
//! `RelClient` of a `release`; the other critical sections are the `ghost_*` steps. Record: coupling.md §4.13.

use vstd::prelude::*;
use vstd::invariant::{AtomicInvariant, InvariantPredicate, OpenInvariantCredit};
use vstd::open_atomic_invariant_in_proof;
use vstd::resource::ghost_var::{GhostVar, GhostVarAuth};
use vstd::resource::imap::{GhostIMapAuth, GhostIPointsTo};
use vstd::resource::Loc;
use vstd::imap::IMap;
use vstd::iset::ISet;
use crate::ports::tikv::surface::views::HashSlice;
use super::latch::{Latch, LView, Lock, hash_set, lemma_first_some_contains};
use super::clatch::{CLatches, LatchClient, SlotStep, StepKind, StepPre, PreKind, valid_step, pre_facts, kind_in_mode, step_wake, acq_steps, acq_step_ok, toks_of_steps, wakes_of};
use super::sched_view::{CtxView, SchedView, CmdState, live_state};
use super::sched_store::{StoreSt, StoreView, store_ok, live_cmd, ctx_state, env_grows, lemma_store_ok_step, lemma_store_ok_insert, lemma_store_ok_arrive, lemma_store_ok_effect, lemma_store_ok_env, lemma_store_ok_decide, lemma_store_ok_other, lemma_slot_update_frame, lemma_live_cmd_frame};
use crate::ports::tikv::storage::txn::commands::Command;
use crate::ports::tikv::surface::ready::{cmd_stable, log_frame};
use crate::protocol::TiKV::ghost_log::{replay, TikvP};
use super::sched_store::{glog_is, glog_record}; // [TG-1]
use crate::protocol::ghost_log_handle::GLog; // [TG-1] the store's history behind the library's handle
use crate::ports::tikv::surface::store::{Reply, io_out, reply_matched, lemma_io_out_extends}; // [CS-3]
use super::scheduler::{TASKS_SLOTS_NUM, id_index_spec, lemma_slots_num, cmd_covers};
use super::task::Task;

verus! {


// the infinite-set and infinite-map lemmas are not in the verifier's default group (as `latch.rs`)
broadcast use vstd::iset::group_iset_lemmas, vstd::imap::group_imap_lemmas, vstd::imap_lib::group_imap_union, vstd::imap_lib::group_imap_properties, crate::ports::tikv::surface::state_match::lemma_couple_format;

/// A command's token: its cid and its state.
pub type CmdTok = GhostIPointsTo<u64, CmdState>;

/// The invariant's constant: where the authorities live.
pub ghost struct SchedK {
    pub size: usize,
    pub tok_id: Loc,
    pub lat_ids: Seq<Loc>,
    pub slot_ids: Seq<Loc>,
    pub alloc_id: Loc,
    pub pool_id: Loc,
    pub cmd_id: Loc,
    /// [T2-4c] the store's value, the transactions in use, the pending arrivals
    pub st_id: Loc,
    pub arr_id: Loc,
    /// [TIO-4] the replies recorded in the history and not yet handed out (their tickets)
    pub pend_id: Loc,
    /// [TIO-6] the tickets of the requests an executing command was handed (for the history updates after its effect)
    pub srv_id: Loc,
    /// [TCH-2] the engine's applied view when the host was made (what the write record starts from)
    pub wbase: crate::ports::tikv::surface::views::MvccView,
}

/// [TCH-3] What an executing command's step did at the engine: wrote its batch (`write_held`, or the peer's in-memory
/// table took it), or the engine refused the proposal (`Engine::proposal_refused`: its error, and whether the proposal
/// was made first) and nothing was written.
pub ghost enum Eff {
    Wrote(Seq<crate::ports::tikv::storage::kv::Modify>),
    Refused(crate::ports::tikv::storage::kv::Error, bool),
}

/// [TCH-3] A refusal the engine reported: the command, the error, whether the proposal was made first.
pub ghost struct Refusal {
    pub cid: u64,
    pub err: crate::ports::tikv::storage::kv::Error,
    pub proposed: bool,
}

/// The authorities: the invariant's content — and the deposited tokens of the parked commands (nobody acts on a
/// parked command until the release that makes it the front of its pending hash takes its token out).
pub tracked struct SchedGhost {
    pub lat: Map<int, GhostVarAuth<Latch>>,
    pub slots: Map<int, GhostVarAuth<Map<u64, CtxView>>>,
    pub alloc: GhostVarAuth<u64>,
    pub pool: GhostVarAuth<Seq<Task>>,
    pub cmd: GhostIMapAuth<u64, CmdState>,
    pub parked: Map<u64, CmdTok>,
    /// [T2-4c] the store's value (its half in the engine's cell), the transactions in use (its half there too), the
    /// pending arrivals (their fragments the arrival tokens) and the next arrival number
    pub store: GhostVarAuth<StoreSt>,
    pub arr: GhostIMapAuth<nat, Command>,
    pub ghost arr_next: nat,
    /// [CS-3] the replies the host sent that the spec observes (its half in the engine's cell): the paper's IOMatch, the
    /// output half — every one has its record in the store's history
    /// [TIO-4, A24] The send record: every reply handed to a client, with its reading, crossed at the hand-over
    /// (`ghost_store_hand_over`, called by the reply interfaces) only.
    pub outs: crate::protocol::ghost_log_io::IoRec<crate::ports::tikv::surface::store::Out>,
    /// [TIO-4] The replies the spec observes that are recorded in the history (`ghost_store_reply`, under the engine's
    /// lock) and not yet handed out: the recording thread holds the ticket, the hand-over takes it.
    pub pend: GhostIMapAuth<nat, Reply>,
    pub ghost pend_next: nat,
    /// [TG-1] the store's history, behind the common library's log handle (`GLog`): the only way to add to it is the
    /// handle's record operations (through `record_closed`: each segment's permission first, then its writes), in the critical
    /// section that opens this invariant. The store's value (`store`) names the same history.
    pub glog: GLog<TikvP>,
    /// [TIO-4, A24] The receive record: every request the environment delivered to the host, as it came in, crossed at
    /// the arrival event (`ghost_store_arrive`) only.
    pub ins: crate::protocol::ghost_log_io::IoRec<Command>,
    /// [TIO-6] The run so far: the lengths of the history and of the two records after every atomic step that grew one
    /// of them (the arrival, a history update, the hand-over), from the host's making.
    pub ghost hist: Seq<super::sched_store::Bound>,
    /// [TIO-6] The requests a thread took a ticket for while its command was live (`ghost_store_served`): the index in the
    /// receive record and the command there. A history update after the command's effect (the commit's status segment)
    /// names the request it serves by the ticket.
    pub srv: GhostIMapAuth<nat, (nat, Command)>,
    pub ghost srv_next: nat,
    /// [TCH-2, A26] The write record: every batch an executing thread handed to the engine (`write_held`, or the peer's
    /// in-memory table when it took the batch), as it crossed, in order; crossed at the effect (`ghost_ctx_effect`) only.
    pub writes: crate::protocol::ghost_log_io::IoRec<Seq<crate::ports::tikv::storage::kv::Modify>>,
    /// [TCH-3, A26] The refusal record: every refusal of a proposal the engine reported to an executing thread
    /// (`Engine::proposal_refused`), as it came in, in order; crossed at the refused step (`ghost_ctx_effect`) only.
    pub refusals: crate::protocol::ghost_log_io::IoRec<Refusal>,
    /// [TCH-5, A26] The status cache's record: every status a thread handed to the transaction status cache
    /// (`TxnStatusCache::insert_committed`), as it crossed; crossed at the write's finish (`ghost_cache_cross`) only.
    pub cached: crate::protocol::ghost_log_io::IoRec<(crate::ports::tikv::txn_types::TimeStamp, crate::ports::tikv::txn_types::TimeStamp)>,
}

impl SchedGhost {
    /// The authorities are the constant's; the deposited tokens are exactly the parked commands'.
    pub open spec fn wf(&self, k: SchedK) -> bool {
        &&& k.lat_ids.len() == k.size && k.slot_ids.len() == TASKS_SLOTS_NUM
        &&& forall|s: int| 0 <= s < k.size ==> #[trigger] self.lat.dom().contains(s)
        &&& forall|s: int| 0 <= s < k.size ==> (#[trigger] self.lat[s]).id() == k.lat_ids[s]
        &&& forall|s: int| 0 <= s < TASKS_SLOTS_NUM ==> #[trigger] self.slots.dom().contains(s)
        &&& forall|s: int| 0 <= s < TASKS_SLOTS_NUM ==> (#[trigger] self.slots[s]).id() == k.slot_ids[s]
        &&& self.alloc.id() == k.alloc_id
        &&& self.pool.id() == k.pool_id
        &&& self.cmd.id() == k.cmd_id
        &&& forall|c: u64| #[trigger] self.parked.dom().contains(c) <==> (self.cmd@.dom().contains(c) && self.cmd@[c] == CmdState::Parked)
        &&& forall|c: u64| #[trigger] self.parked.dom().contains(c) ==> self.parked[c].id() == k.cmd_id && self.parked[c]@ == (c, CmdState::Parked)
        &&& self.store.id() == k.st_id && self.arr.id() == k.arr_id
        &&& forall|a: nat| #[trigger] self.arr@.dom().contains(a) ==> a < self.arr_next
        &&& io_out(self.store@.log, self.outs@) // [CS-3]; [TIO-4] over the send record
        &&& self.pend.id() == k.pend_id && pend_ok(self.store@.log, self.pend@) // [TIO-4]
        &&& forall|a: nat| #[trigger] self.pend@.dom().contains(a) ==> a < self.pend_next
        &&& glog_is(self.glog, self.store@) // [TG-1]
        &&& super::sched_store::run_inv(self.store@.cfg, self.store@.log, self.ins@, self.outs@, self.hist) // [TIO-6]
        &&& self.srv.id() == k.srv_id && srv_ok(self.ins@, self.srv@) // [TIO-6]
        &&& forall|a: nat| #[trigger] self.srv@.dom().contains(a) ==> a < self.srv_next
        &&& self.store@.view == crate::ports::tikv::surface::store::views_after(k.wbase, self.writes@) // [TCH-2] the view is the recorded batches applied
        &&& forall|i: int| 0 <= i < self.refusals@.len() ==> !crate::ports::tikv::surface::host_types::undetermined((#[trigger] self.refusals@[i]).err) // [TCH-3] every refusal is determined
    }

    /// [T2-4c] The store's side of the invariant's value.
    pub open spec fn sview(&self) -> StoreView {
        StoreView { st: self.store@, arr: self.arr@, ins: self.ins@ }
    }

    /// The value the authorities read.
    pub open spec fn view(&self, k: SchedK) -> SchedView {
        SchedView {
            slots: Seq::new(TASKS_SLOTS_NUM as nat, |s: int| self.slots[s]@),
            id_alloc: self.alloc@,
            lat: LView { slots: Seq::new(k.size as nat, |s: int| self.lat[s]@), size: k.size, tok_id: k.tok_id },
            pool: self.pool@,
            cmd: self.cmd@,
        }
    }
}

/// [TIO-6] Every ticket names a request of the receive record.
pub open spec fn srv_ok(ins: Seq<Command>, srv: IMap<nat, (nat, Command)>) -> bool {
    forall|a: nat| #[trigger] srv.dom().contains(a) ==> srv[a].0 < ins.len() && ins[srv[a].0 as int] == srv[a].1
}

/// The invariant's predicate: the authorities are the constant's and their value satisfies the fine invariant.
pub struct FinePred;

impl InvariantPredicate<SchedK, SchedGhost> for FinePred {
    open spec fn inv(k: SchedK, g: SchedGhost) -> bool {
        &&& g.wf(k)
        &&& g.view(k).inv()
        &&& store_ok(k.tok_id, g.view(k), g.sview())
    }
}

pub type SchedInv = AtomicInvariant<SchedK, SchedGhost, FinePred>;

/// The constant describes these latches.
pub open spec fn k_matches(k: SchedK, cl: &CLatches) -> bool {
    &&& k.size == cl.size
    &&& k.tok_id == cl.tok_id@
    &&& k.lat_ids == cl.var_ids@
}

/// A command's token in the hands of a thread: its cid and state.
pub open spec fn tok_is(t: CmdTok, k: SchedK, cid: u64, st: CmdState) -> bool {
    &&& t.id() == k.cmd_id
    &&& t@ == (cid, st)
}

// ---------------------------------------------------------------------------------------------------
// The client of an acquire
// ---------------------------------------------------------------------------------------------------

/// The client of one `acquire` or `collect_pending` call for command `cid`: the thread holds `cid`'s task slot (its
/// half) and `cid`'s token (`Acquiring`, or `Woken` for a wake-up) — kept in a map so that a park can deposit it.
/// The view's context runs ahead of the exec lock within the call (one owned hash per owning step: `pos`), the two
/// agree again when the call returns.
pub tracked struct AcqClient<'a> {
    pub inv: &'a SchedInv,
    pub slot_half: GhostVar<Map<u64, CtxView>>,
    pub tok: Map<u64, CmdTok>,
    pub ghost cid: u64,
    /// The context at the call's start.
    pub ghost c_init: CtxView,
    pub ghost lock0: Lock,
    pub ghost mode_: PreKind,
    pub ghost pos_: int,
    pub ghost bound_: int,
    pub ghost steps_: Seq<SlotStep>,
}

impl<'a> AcqClient<'a> {
    pub open spec fn k(&self) -> SchedK { self.inv.constant() }

    /// The command's context as the thread holds it.
    pub open spec fn ctx(&self) -> CtxView { self.slot_half@[self.cid] }

    /// The thread still holds the command's token (not deposited by a park).
    pub open spec fn holding(&self) -> bool { self.tok.dom().contains(self.cid) }

    /// The token's state.
    pub open spec fn state(&self) -> CmdState { self.tok[self.cid].value() }

    /// A wake-up call: the token says `Woken`.
    pub open spec fn woken(&self) -> bool { self.holding() && self.state() is Woken }

    /// The client's own well-formedness (`ok` less the latches).
    pub open spec fn wf(&self) -> bool {
        &&& self.k().slot_ids.len() == TASKS_SLOTS_NUM
        &&& self.slot_half.id() == self.k().slot_ids[id_index_spec(self.cid)]
        &&& self.slot_half@.contains_key(self.cid)
        &&& self.ctx().task is Some
        &&& self.lock0.wf() && self.lock0.hashes().len() <= usize::MAX
        &&& self.ctx().lock.required_hashes == self.lock0.required_hashes
        &&& self.lock0.owned_count <= self.pos_
        // the view's owned count is the position, less one after a park (the call ended)
        &&& self.ctx().lock.owned_count == (if self.ctx().parked && !self.woken() { self.pos_ - 1 } else { self.pos_ })
        &&& self.tok.dom().subset_of(set![self.cid])
        // the token: acquiring (unparked), woken (parked, fronting) or finishing (unparked, after a collect);
        // deposited (a park) otherwise
        &&& (self.holding() ==> self.tok[self.cid].id() == self.k().cmd_id && self.tok[self.cid].key() == self.cid)
        &&& (self.holding() ==> (self.state() is Acquiring && !self.ctx().parked)
            || (self.state() is Woken && self.ctx().parked)
            || (self.state() is Finishing && !self.ctx().parked))
        &&& (!self.holding() ==> self.ctx().parked)
        &&& (self.mode_ is Acq || self.mode_ is Collect)
        &&& (self.mode_ is Acq ==> self.bound_ == self.lock0.hashes().len())
        &&& (self.mode_ is Collect ==> self.bound_ == self.lock0.owned_count + 1)
        // a collect's one step leaves the token `Finishing`
        &&& (self.mode_ is Collect && self.steps_.len() > 0 ==> self.holding() && self.state() is Finishing)
        // the context is the initial one advanced by the steps
        &&& self.ctx() == ctx_after_steps(self.c_init, self.steps_)
    }

    /// The client of an `acquire` (`mode` `Acq`) or `collect_pending` (`mode` `Collect`) call for `cid`, from the
    /// task slot's half and the command's token (`Acquiring` for a fresh or continuing acquire, `Woken` for a
    /// wake-up or a collect).
    pub proof fn new(tracked inv: &'a SchedInv, tracked slot_half: GhostVar<Map<u64, CtxView>>, tracked tok: CmdTok,
        cid: u64, lock0: Lock, mode: PreKind) -> (tracked c: AcqClient<'a>)
        requires
            inv.constant().slot_ids.len() == TASKS_SLOTS_NUM,
            slot_half.id() == inv.constant().slot_ids[id_index_spec(cid)],
            slot_half@.contains_key(cid), slot_half@[cid].task is Some,
            lock0.wf(), lock0.hashes().len() <= usize::MAX,
            slot_half@[cid].lock == lock0,
            tok.id() == inv.constant().cmd_id, tok.key() == cid,
            tok.value() is Acquiring || tok.value() is Woken,
            slot_half@[cid].parked == (tok.value() is Woken),
            mode is Acq || (mode is Collect && tok.value() is Woken && lock0.owned_count < lock0.hashes().len()),
        ensures
            c.inv == inv, c.slot_half == slot_half, c.cid == cid, c.lock0 == lock0, c.mode_ == mode,
            c.tok.dom() == set![cid], c.tok[cid] == tok,
            c.pos_ == lock0.owned_count, c.steps_ == Seq::<SlotStep>::empty(), c.wf(), c.live(),
            c.c_init == slot_half@[cid],
            c.bound_ == (if mode is Acq { lock0.hashes().len() as int } else { lock0.owned_count + 1 }),
    {
        let tracked mut tm: Map<u64, CmdTok> = Map::tracked_empty();
        tm.tracked_insert(cid, tok);
        let tracked c = AcqClient {
            inv, slot_half, tok: tm, cid, c_init: slot_half@[cid], lock0, mode_: mode, pos_: lock0.owned_count as int,
            bound_: if mode is Acq { lock0.hashes().len() as int } else { lock0.owned_count + 1 },
            steps_: Seq::empty(),
        };
        assert(c.tok.dom() =~= set![cid]);
        c
    }

    /// The call over: the task slot's half back (the context as the steps left it), and the command's token if the
    /// thread still holds it (`Acquiring` after a successful acquire, `Finishing` after a collect; none after a park,
    /// whose token is deposited).
    pub proof fn into_parts(tracked self) -> (tracked r: (GhostVar<Map<u64, CtxView>>, Map<u64, CmdTok>))
        ensures r.0 == self.slot_half, r.1 == self.tok,
    {
        let tracked AcqClient { slot_half, tok, .. } = self;
        (slot_half, tok)
    }
}

impl<'a> LatchClient for AcqClient<'a> {
    type Frozen = (SchedK, u64, Lock, CtxView, PreKind, int, Map<u64, CtxView>);
    /// ... and the slot's other contexts (the half's map less this command's entry).
    open spec fn frozen(&self) -> (SchedK, u64, Lock, CtxView, PreKind, int, Map<u64, CtxView>) {
        (self.k(), self.cid, self.lock0, self.c_init, self.mode_, self.bound_, self.slot_half@.remove(self.cid))
    }
    open spec fn ok(&self, cl: &CLatches) -> bool {
        &&& k_matches(self.k(), cl)
        &&& self.wf()
    }
    open spec fn steps(&self) -> Seq<SlotStep> { self.steps_ }
    open spec fn who(&self) -> u64 { self.cid }
    open spec fn lock(&self) -> Lock { self.lock0 }
    open spec fn mode(&self) -> PreKind { self.mode_ }
    open spec fn pos(&self) -> int { self.pos_ }
    open spec fn bound(&self) -> int { self.bound_ }
    open spec fn live(&self) -> bool {
        &&& self.holding() && (self.state() is Acquiring || self.state() is Woken)
        &&& (self.mode_ is Collect ==> self.state() is Woken)
    }

    proof fn observe(tracked &self, tracked half: &GhostVar<Latch>, cl: &CLatches, p: StepPre, tracked cred: OpenInvariantCredit) {
        let k = self.k();
        let cid = self.cid;
        let idx = id_index_spec(cid);
        lemma_slots_num();
        let tracked inv = self.inv; // Verus 0.2026.12: the invariant opened must be a proof-mode value, not a field read
        open_atomic_invariant_in_proof!(cred => inv => g => {
            let v = g.view(k);
            g.lat.tracked_borrow(p.s).agree(half);
            g.slots.tracked_borrow(idx).agree(&self.slot_half);
            self.tok.tracked_borrow(cid).agree(&g.cmd);
            assert(v.lat.slots[p.s] == half@);
            assert(v.slotted(cid) && v.ctx_of(cid) == self.ctx());
            assert(v.cmd.dom().contains(cid) && v.cmd[cid] == self.state());
            assert(v.cmd_ok(cid, self.state()));
            if self.woken() {
                v.lemma_ready_of_woken(cid);
            } else {
                v.lemma_ready_of_unparked(cid);
            }
            assert(self.ctx().lock.owned_count == self.pos_);
            assert(p.h == self.ctx().lock.hashes()[self.ctx().lock.owned_count as int]);
            if p.kind is Acq {
                v.lemma_acq_pre(cid, p.h);
            } else {
                v.lemma_collect_pre(cid, p.h);
            }
            assert(v.lat.slot_of(p.h) == p.s);
        });
    }

    proof fn step(tracked &mut self, tracked half: &mut GhostVar<Latch>, cl: &CLatches, st: SlotStep, tracked cred: OpenInvariantCredit) {
        let k = self.k();
        let cid = self.cid;
        let idx = id_index_spec(cid);
        let ghost c0 = self.ctx();
        let ghost c1 = SchedView::ctx_after_acq(c0, st);
        let ghost st_after = SchedView::state_after_acq(st);
        lemma_slots_num();
        let tracked inv = self.inv; // Verus 0.2026.12: the invariant opened must be a proof-mode value, not a field read
        open_atomic_invariant_in_proof!(cred => inv => g => {
            let ghost v0 = g.view(k);
            g.lat.tracked_borrow(st.s).agree(half);
            g.slots.tracked_borrow(idx).agree(&self.slot_half);
            self.tok.tracked_borrow(cid).agree(&g.cmd);
            assert(v0.lat.slots[st.s] == st.before);
            assert(v0.slotted(cid) && v0.ctx_of(cid) == c0);
            assert(v0.lat.slot_of(st.h) == st.s);
            assert(v0.cmd.dom().contains(cid) && v0.cmd[cid] == self.state());
            assert(v0.cmd_ok(cid, self.state()));
            // ready: acquiring (unparked) or woken (fronting its pending hash); the step's kind fits the state
            if self.woken() {
                v0.lemma_ready_of_woken(cid);
                assert(v0.lat.owner(st.h) == Some(cid));
                assert(v0.lat.queue(st.h) == st.before@);
                assert(st.kind is Wake || st.kind is Collect);
            } else {
                v0.lemma_ready_of_unparked(cid);
                assert(v0.unparked_ok(cid, c0));
                assert(!v0.lat.queued(st.h, cid));
                assert(v0.lat.queue(st.h) == st.before@);
                // not a wake: `cid` is not queued at the hash, so not at its front
                if st.kind is Wake {
                    assert(v0.lat.owner(st.h) == Some(cid));
                    lemma_first_some_contains(v0.lat.queue(st.h), st.h);
                    assert(v0.lat.queued(st.h, cid));
                    assert(false);
                }
                assert(st.kind is Own || st.kind is Park);
            }
            assert(v0.cmd[cid] == SchedView::state_before_acq(st));
            assert(c0.lock.owned_count == self.pos_);
            // the authorities move with the halves and the token
            g.lat.tracked_borrow_mut(st.s).update(half, st.after);
            let ghost m1 = self.slot_half@.insert(cid, c1);
            g.slots.tracked_borrow_mut(idx).update(&mut self.slot_half, m1);
            self.tok.tracked_borrow_mut(cid).update(&mut g.cmd, st_after);
            let ghost v1 = g.view(k);
            assert(v1.lat.slots =~= v0.lat.slots.update(st.s, st.after));
            assert(v1.slots =~= v0.slots.update(idx, v0.slots[idx].insert(cid, c1)));
            assert(v1.cmd =~= v0.cmd.insert(cid, st_after));
            SchedView::lemma_inv_acq_step(v0, v1, st);
            // [T2-4c] the store layer: the stepping command's task stays in its context (or it is finishing)
            lemma_slot_update_frame(v0, v1, cid, m1);
            let ghost ex = set![cid];
            assert forall|c: u64| ex.contains(c) && (#[trigger] live_cmd(v1, c)) is Some implies live_cmd(v1, c) == live_cmd(v0, c) by {
                assert(v1.slotted(cid) && v1.ctx_of(cid) == c1 && c1.task == c0.task);
                assert(ctx_state(v0.cmd[cid]));
            }
            lemma_store_ok_step(k.tok_id, v0, v1, g.sview(), ex);
            // a park deposits the token
            if st.kind is Park {
                let tracked t = self.tok.tracked_remove(cid);
                g.parked.tracked_insert(cid, t);
            }
            assert forall|c: u64| #[trigger] g.parked.dom().contains(c) <==> (g.cmd@.dom().contains(c) && g.cmd@[c] == CmdState::Parked) by {}
            assert(g.wf(k));
        });
        self.pos_ = self.pos_ + 1;
        self.steps_ = self.steps_.push(st);
        assert(self.steps_.drop_last() =~= old(self).steps_);
        assert(self.slot_half@.remove(cid) =~= old(self).slot_half@.remove(cid));
        if st.kind is Park { assert(self.tok.dom() =~= Set::<u64>::empty()); }
    }
}

/// The context after a sequence of acquire steps (`ctx_after_acq` folded).
pub open spec fn ctx_after_steps(c0: CtxView, steps: Seq<SlotStep>) -> CtxView
    decreases steps.len(),
{
    if steps.len() == 0 { c0 } else { SchedView::ctx_after_acq(ctx_after_steps(c0, steps.drop_last()), steps.last()) }
}

// ---------------------------------------------------------------------------------------------------
// The client of a release
// ---------------------------------------------------------------------------------------------------

/// The client of one `release` call (no latch kept) for command `cid`, dequeued already: the thread holds `cid`'s
/// token (`Releasing`: its lock and the index of the next hash to release); the woken tokens its steps produce
/// (taken out of the deposit, turned `Woken`) are collected for the wake-up loop.
pub tracked struct RelClient<'a> {
    pub inv: &'a SchedInv,
    pub tok: CmdTok,
    pub wakes: Map<u64, CmdTok>,
    pub ghost cid: u64,
    pub ghost lock0: Lock,
    pub ghost steps_: Seq<SlotStep>,
}

/// The woken commands among a sequence of steps.
pub open spec fn wakes_in(steps: Seq<SlotStep>, w: u64) -> bool {
    exists|k: int| 0 <= k < steps.len() && step_wake((#[trigger] steps[k]).kind) == Some(w)
}

/// No two steps wake the same command.
pub open spec fn wakes_distinct(steps: Seq<SlotStep>) -> bool {
    forall|k1: int, k2: int| 0 <= k1 < k2 < steps.len() && step_wake((#[trigger] steps[k1]).kind) is Some
        ==> step_wake(steps[k1].kind) != step_wake((#[trigger] steps[k2]).kind)
}

/// The wake-up list of a release (`wakes_of` over its steps): every entry is one of the steps' wakes, and the
/// entries are pairwise distinct when the steps' wakes are.
pub proof fn lemma_wakes_of_members(steps: Seq<SlotStep>, n: int)
    requires 0 <= n <= steps.len(), wakes_distinct(steps),
    ensures
        forall|k: int| 0 <= k < wakes_of(steps, 0, n).len() ==> wakes_in(steps, #[trigger] wakes_of(steps, 0, n)[k]),
        forall|k1: int, k2: int| 0 <= k1 < k2 < wakes_of(steps, 0, n).len() ==> #[trigger] wakes_of(steps, 0, n)[k1] != #[trigger] wakes_of(steps, 0, n)[k2],
    decreases n,
{
    if n > 0 {
        lemma_wakes_of_members(steps, n - 1);
        let prev = wakes_of(steps, 0, n - 1);
        let cur = wakes_of(steps, 0, n);
        let w = step_wake(steps[n - 1].kind);
        assert forall|k: int| 0 <= k < cur.len() implies wakes_in(steps, #[trigger] cur[k]) by {
            if k < prev.len() { assert(cur[k] == prev[k]); } else { assert(cur[k] == w.unwrap()); assert(step_wake(steps[n - 1].kind) == Some(cur[k])); }
        }
        assert forall|k1: int, k2: int| 0 <= k1 < k2 < cur.len() implies #[trigger] cur[k1] != #[trigger] cur[k2] by {
            if k2 < prev.len() {
                assert(cur[k1] == prev[k1] && cur[k2] == prev[k2]);
            } else {
                // the new entry is the last step's wake, distinct from every earlier step's
                assert(cur[k2] == w.unwrap());
                assert(cur[k1] == prev[k1]);
                assert(wakes_in(steps, prev[k1]));
                let m = choose|m: int| 0 <= m < steps.len() && step_wake((#[trigger] steps[m]).kind) == Some(prev[k1]);
                lemma_wakes_of_index(steps, n - 1, k1);
                assert(m < n - 1);
                assert(step_wake(steps[m].kind) != step_wake(steps[n - 1].kind));
            }
        }
    }
}

/// An entry of the wake-up list over the first `n` steps is the wake of one of those steps.
pub proof fn lemma_wakes_of_index(steps: Seq<SlotStep>, n: int, k: int)
    requires 0 <= n <= steps.len(), 0 <= k < wakes_of(steps, 0, n).len(), wakes_distinct(steps),
    ensures exists|m: int| 0 <= m < n && step_wake((#[trigger] steps[m]).kind) == Some(wakes_of(steps, 0, n)[k]),
    decreases n,
{
    if n > 0 {
        let prev = wakes_of(steps, 0, n - 1);
        if k < prev.len() {
            lemma_wakes_of_index(steps, n - 1, k);
        } else {
            assert(step_wake(steps[n - 1].kind) == Some(wakes_of(steps, 0, n)[k]));
        }
    }
}

impl<'a> RelClient<'a> {
    pub open spec fn k(&self) -> SchedK { self.inv.constant() }

    /// The index of the next hash to release.
    pub open spec fn pos_(&self) -> int { self.tok.value()->Releasing_1 }

    pub open spec fn wf(&self) -> bool {
        &&& self.tok.id() == self.k().cmd_id
        &&& self.tok.key() == self.cid && self.tok.value() is Releasing && self.tok.value()->Releasing_0 == self.lock0
        &&& self.lock0.wf() && 0 <= self.pos_() <= self.lock0.owned_count
        &&& forall|w: u64| #[trigger] self.wakes.dom().contains(w) ==> self.wakes[w].id() == self.k().cmd_id && self.wakes[w]@ == (w, CmdState::Woken)
        &&& forall|w: u64| #[trigger] self.wakes.dom().contains(w) <==> wakes_in(self.steps_, w)
        &&& wakes_distinct(self.steps_)
    }

    /// The client, from the releasing token.
    pub proof fn new(tracked inv: &'a SchedInv, tracked tok: CmdTok, cid: u64, lock0: Lock) -> (tracked c: RelClient<'a>)
        requires tok.id() == inv.constant().cmd_id, tok@ == (cid, CmdState::Releasing(lock0, 0int)), lock0.wf(),
        ensures
            c.inv == inv, c.tok == tok, c.cid == cid, c.lock0 == lock0, c.steps_ == Seq::<SlotStep>::empty(),
            c.wakes == Map::<u64, CmdTok>::empty(), c.wf(), c.pos_() == 0,
    {
        let tracked c = RelClient { inv, tok, wakes: Map::tracked_empty(), cid, lock0, steps_: Seq::empty() };
        assert forall|w: u64| #[trigger] c.wakes.dom().contains(w) <==> wakes_in(c.steps_, w) by {
            if wakes_in(c.steps_, w) {
                let k = choose|k: int| 0 <= k < c.steps_.len() && step_wake((#[trigger] c.steps_[k]).kind) == Some(w);
            }
        }
        assert(wakes_distinct(c.steps_));
        c
    }

    /// The release over (every owned hash released): the command's token goes; the woken tokens out.
    pub proof fn finish(tracked self, tracked cred: OpenInvariantCredit) -> (tracked wakes: Map<u64, CmdTok>)
        requires self.wf(), self.pos_() == self.lock0.owned_count,
        ensures
            wakes == self.wakes,
            forall|w: u64| #[trigger] wakes.dom().contains(w) ==> wakes[w].id() == self.k().cmd_id && wakes[w]@ == (w, CmdState::Woken),
            forall|w: u64| #[trigger] wakes.dom().contains(w) <==> wakes_in(self.steps_, w),
            wakes_distinct(self.steps_),
        opens_invariants any
    {
        let tracked RelClient { inv, tok, wakes, cid, lock0, steps_ } = self;
        let k = inv.constant();
        open_atomic_invariant_in_proof!(cred => inv => g => {
            let ghost v0 = g.view(k);
            tok.agree(&g.cmd);
            assert(v0.cmd.dom().contains(cid) && v0.cmd[cid] == CmdState::Releasing(lock0, lock0.owned_count as int));
            g.cmd.delete_points_to(tok);
            let ghost v1 = g.view(k);
            assert(v1 == (SchedView { cmd: v0.cmd.remove(cid), ..v0 }));
            SchedView::lemma_inv_rel_done(v0, v1, cid, lock0);
            assert forall|c: u64| #[trigger] g.parked.dom().contains(c) <==> (g.cmd@.dom().contains(c) && g.cmd@[c] == CmdState::Parked) by {}
            assert(g.wf(k));
            // [T2-4c] the store layer: the released command acted for nothing already
            let ghost ex = set![cid];
            assert forall|c: u64| ex.contains(c) && (#[trigger] live_cmd(v1, c)) is Some implies live_cmd(v1, c) == live_cmd(v0, c) by {
                assert(!v1.cmd.dom().contains(cid));
            }
            lemma_store_ok_step(k.tok_id, v0, v1, g.sview(), ex);
        });
        wakes
    }
}

impl<'a> LatchClient for RelClient<'a> {
    type Frozen = (SchedK, u64, Lock);
    open spec fn frozen(&self) -> (SchedK, u64, Lock) { (self.k(), self.cid, self.lock0) }
    open spec fn ok(&self, cl: &CLatches) -> bool {
        &&& k_matches(self.k(), cl)
        &&& self.wf()
    }
    open spec fn steps(&self) -> Seq<SlotStep> { self.steps_ }
    open spec fn who(&self) -> u64 { self.cid }
    open spec fn lock(&self) -> Lock { self.lock0 }
    open spec fn mode(&self) -> PreKind { PreKind::Rel { next: None } }
    open spec fn pos(&self) -> int { self.pos_() }
    open spec fn bound(&self) -> int { self.lock0.owned_count as int }
    open spec fn live(&self) -> bool { true }

    proof fn observe(tracked &self, tracked half: &GhostVar<Latch>, cl: &CLatches, p: StepPre, tracked cred: OpenInvariantCredit) {
        let k = self.k();
        let cid = self.cid;
        let tracked inv = self.inv; // Verus 0.2026.12: the invariant opened must be a proof-mode value, not a field read
        open_atomic_invariant_in_proof!(cred => inv => g => {
            let v = g.view(k);
            g.lat.tracked_borrow(p.s).agree(half);
            self.tok.agree(&g.cmd);
            assert(v.lat.slots[p.s] == half@);
            assert(v.cmd.dom().contains(cid) && v.cmd[cid] == CmdState::Releasing(self.lock0, self.pos_()));
            v.lemma_rel_pre(cid, self.lock0, self.pos_());
            assert(v.lat.slot_of(p.h) == p.s);
        });
    }

    proof fn step(tracked &mut self, tracked half: &mut GhostVar<Latch>, cl: &CLatches, st: SlotStep, tracked cred: OpenInvariantCredit) {
        let k = self.k();
        let cid = self.cid;
        let ghost j = self.pos_();
        let ghost lock0 = self.lock0;
        let ghost wake = step_wake(st.kind);
        let ghost steps0 = self.steps_;
        let tracked inv = self.inv; // Verus 0.2026.12: the invariant opened must be a proof-mode value, not a field read
        open_atomic_invariant_in_proof!(cred => inv => g => {
            let ghost v0 = g.view(k);
            g.lat.tracked_borrow(st.s).agree(half);
            self.tok.agree(&g.cmd);
            assert(v0.lat.slots[st.s] == st.before);
            assert(v0.cmd.dom().contains(cid) && v0.cmd[cid] == CmdState::Releasing(lock0, j));
            assert(v0.lat.slot_of(st.h) == st.s);
            // the state after, as a value first: the step lemma says the woken command was parked
            let ghost cmd1 = v0.cmd.insert(cid, CmdState::Releasing(lock0, j + 1));
            let ghost cmd2 = if wake is Some { cmd1.insert(wake.unwrap(), CmdState::Woken) } else { cmd1 };
            let ghost v1 = SchedView {
                lat: LView { slots: v0.lat.slots.update(st.s, st.after), ..v0.lat },
                cmd: cmd2,
                ..v0
            };
            SchedView::lemma_inv_rel_step(v0, v1, st, lock0, j);
            // the authorities move
            g.lat.tracked_borrow_mut(st.s).update(half, st.after);
            self.tok.update(&mut g.cmd, CmdState::Releasing(lock0, j + 1));
            if wake is Some {
                let w = wake.unwrap();
                assert(v0.cmd[w] == CmdState::Parked);
                // not woken by an earlier step of this release: its token would say `Woken`, not `Parked`
                if self.wakes.dom().contains(w) {
                    self.wakes.tracked_borrow(w).agree(&g.cmd);
                    assert(g.cmd@[w] == CmdState::Woken);
                    assert(false);
                }
                // its token is deposited: out of the deposit, `Woken`
                assert(g.parked.dom().contains(w));
                let tracked mut wt = g.parked.tracked_remove(w);
                wt.update(&mut g.cmd, CmdState::Woken);
                self.wakes.tracked_insert(w, wt);
            }
            assert(g.view(k).lat.slots =~= v1.lat.slots);
            assert(g.view(k).cmd =~= v1.cmd);
            assert(g.view(k) == v1);
            // [T2-4c] the store layer: the releasing command acts for nothing; the woken command's task stays in its context
            let ghost ex = if wake is Some { set![cid, wake.unwrap()] } else { set![cid] };
            assert forall|c: u64| ex.contains(c) && (#[trigger] live_cmd(v1, c)) is Some implies live_cmd(v1, c) == live_cmd(v0, c) by {
                if c == cid { assert(v1.cmd[cid] is Releasing); }
                else { assert(v0.cmd[c] == CmdState::Parked && v1.cmd[c] == CmdState::Woken); assert(v1.slots == v0.slots); }
            }
            lemma_store_ok_step(k.tok_id, v0, v1, g.sview(), ex);
            assert forall|c: u64| #[trigger] g.parked.dom().contains(c) <==> (g.cmd@.dom().contains(c) && g.cmd@[c] == CmdState::Parked) by {}
            assert(g.wf(k));
        });
        let ghost wakes0 = old(self).wakes;
        self.steps_ = self.steps_.push(st);
        assert forall|w: u64| #[trigger] self.wakes.dom().contains(w) <==> wakes_in(self.steps_, w) by {
            if self.wakes.dom().contains(w) {
                if wake == Some(w) { assert(step_wake(self.steps_[steps0.len() as int].kind) == Some(w)); }
                else {
                    let m = choose|m: int| 0 <= m < steps0.len() && step_wake((#[trigger] steps0[m]).kind) == Some(w);
                    assert(step_wake(self.steps_[m].kind) == Some(w));
                }
            }
            if wakes_in(self.steps_, w) {
                let m = choose|m: int| 0 <= m < self.steps_.len() && step_wake((#[trigger] self.steps_[m]).kind) == Some(w);
                if m < steps0.len() { assert(step_wake(steps0[m].kind) == Some(w)); }
            }
        }
        // the new wake is none of the earlier ones (its token was not among the collected)
        assert forall|k1: int, k2: int| 0 <= k1 < k2 < self.steps_.len() && step_wake((#[trigger] self.steps_[k1]).kind) is Some
            implies step_wake(self.steps_[k1].kind) != step_wake((#[trigger] self.steps_[k2]).kind) by {
            if k2 < steps0.len() {
                assert(self.steps_[k1] == steps0[k1] && self.steps_[k2] == steps0[k2]);
            } else {
                assert(self.steps_[k1] == steps0[k1]);
                if step_wake(steps0[k1].kind) == wake {
                    let w1 = wake.unwrap();
                    assert(wakes_in(steps0, w1));
                    assert(wakes0.dom().contains(w1));
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------------
// The slot-level steps (the concurrent scheduler's other critical sections)
// ---------------------------------------------------------------------------------------------------

/// `gen_id`: the allocator advanced by one (the thread holds the allocator's half for the instant of the atomic);
/// the new cid's token (`Issued`) out.
pub proof fn ghost_gen_id(tracked inv: &SchedInv, tracked alloc_half: &mut GhostVar<u64>, tracked cred: OpenInvariantCredit)
    -> (tracked tok: CmdTok)
    requires old(alloc_half).id() == inv.constant().alloc_id, old(alloc_half)@ < u64::MAX,
    ensures
        alloc_half.id() == old(alloc_half).id(), alloc_half@ == old(alloc_half)@ + 1,
        tok_is(tok, inv.constant(), alloc_half@, CmdState::Issued),
    opens_invariants [ inv.namespace() ]
{
    let k = inv.constant();
    let ghost cur = alloc_half@;
    let ghost new = (cur + 1) as u64;
    let tracked mut out: Map<u64, CmdTok> = Map::tracked_empty();
    open_atomic_invariant_in_proof!(cred => inv => g => {
        let ghost v0 = g.view(k);
        g.alloc.agree(alloc_half);
        let ghost v1 = SchedView { id_alloc: new, cmd: v0.cmd.insert(new, CmdState::Issued), ..v0 };
        SchedView::lemma_inv_alloc(v0, v1);
        g.alloc.update(alloc_half, new);
        let tracked t = g.cmd.insert(new, CmdState::Issued);
        assert(g.view(k).cmd =~= v1.cmd);
        assert(g.view(k) == v1);
        let ghost ex = set![new];
        assert forall|c: u64| ex.contains(c) && (#[trigger] live_cmd(v1, c)) is Some implies live_cmd(v1, c) == live_cmd(v0, c) by {
            assert(v1.cmd[c] == CmdState::Issued);
        }
        lemma_store_ok_step(k.tok_id, v0, v1, g.sview(), ex);
        assert forall|c: u64| #[trigger] g.parked.dom().contains(c) <==> (g.cmd@.dom().contains(c) && g.cmd@[c] == CmdState::Parked) by {}
        out.tracked_insert(new, t);
    });
    out.tracked_remove(new)
}

/// An issued cid is unslotted: the thread holding its task slot's half (and the token) reads the slot without it.
pub proof fn ghost_issued_unslotted(tracked inv: &SchedInv, tracked slot_half: &GhostVar<Map<u64, CtxView>>,
    tracked tok: &CmdTok, cid: u64, tracked cred: OpenInvariantCredit)
    requires
        inv.constant().slot_ids.len() == TASKS_SLOTS_NUM,
        slot_half.id() == inv.constant().slot_ids[id_index_spec(cid)],
        tok_is(*tok, inv.constant(), cid, CmdState::Issued),
    ensures !slot_half@.contains_key(cid),
    opens_invariants [ inv.namespace() ]
{
    let k = inv.constant();
    let idx = id_index_spec(cid);
    lemma_slots_num();
    open_atomic_invariant_in_proof!(cred => inv => g => {
        let ghost v0 = g.view(k);
        g.slots.tracked_borrow(idx).agree(slot_half);
        tok.agree(&g.cmd);
        assert(v0.cmd_ok(cid, CmdState::Issued));
        assert(!v0.slotted(cid));
    });
}

/// `schedule_command`: a fresh context inserted under its task slot (the thread holds the slot: its half); the
/// command's token turns from `Issued` to `Acquiring`.
pub proof fn ghost_ctx_insert(tracked inv: &SchedInv, tracked slot_half: &mut GhostVar<Map<u64, CtxView>>,
    tracked tok: &mut CmdTok, tracked arr: GhostIPointsTo<nat, Command>, cid: u64, c1: CtxView, tracked cred: OpenInvariantCredit)
    requires
        inv.constant().slot_ids.len() == TASKS_SLOTS_NUM,
        // [T2-4c] the arrival token of the request: consumed here, the command live from now on
        arr.id() == inv.constant().arr_id, arr.value() == c1.task.unwrap().spec_cmd(),
        old(slot_half).id() == inv.constant().slot_ids[id_index_spec(cid)],
        tok_is(*old(tok), inv.constant(), cid, CmdState::Issued),
        c1.lock.wf(), c1.lock.owned_count == 0, c1.toks_id == inv.constant().tok_id, c1.toks.dom() == ISet::<u64>::empty(),
        c1.task is Some, c1.task.unwrap().spec_cid() == cid, c1.task.unwrap().has_cmd(), cmd_covers(c1.task.unwrap().spec_cmd(), c1.lock),
        c1.woken_empty, !c1.owned ==> c1.cb_some, c1.pr_none, !c1.parked,
    ensures
        slot_half.id() == old(slot_half).id(), slot_half@ == old(slot_half)@.insert(cid, c1),
        !old(slot_half)@.contains_key(cid),
        tok_is(*tok, inv.constant(), cid, CmdState::Acquiring),
    opens_invariants [ inv.namespace() ]
{
    let k = inv.constant();
    let idx = id_index_spec(cid);
    lemma_slots_num();
    open_atomic_invariant_in_proof!(cred => inv => g => {
        let ghost v0 = g.view(k);
        let ghost sv0 = g.sview();
        g.slots.tracked_borrow(idx).agree(slot_half);
        tok.agree(&g.cmd);
        assert(v0.cmd_ok(cid, CmdState::Issued));
        assert(!v0.slotted(cid));
        let ghost m1 = slot_half@.insert(cid, c1);
        let ghost v1 = SchedView { slots: v0.slots.update(idx, m1), cmd: v0.cmd.insert(cid, CmdState::Acquiring), ..v0 };
        SchedView::lemma_inv_ctx_insert(v0, v1, cid, c1);
        g.slots.tracked_borrow_mut(idx).update(slot_half, m1);
        tok.update(&mut g.cmd, CmdState::Acquiring);
        assert(g.view(k).slots =~= v1.slots);
        assert(g.view(k).cmd =~= v1.cmd);
        assert(g.view(k) == v1);
        // [T2-4c] the store layer: the arrival consumed, the command live with its command
        arr.agree(&g.arr);
        let ghost a = arr.key();
        g.arr.delete_points_to(arr);
        assert(g.sview() == (StoreView { arr: sv0.arr.remove(a), ..sv0 }));
        lemma_slot_update_frame(v0, v1, cid, m1);
        lemma_live_cmd_frame(v0, v1, set![cid]);
        assert(live_cmd(v0, cid) is None);
        assert(v1.slotted(cid) && v1.ctx_of(cid) == c1);
        assert(live_cmd(v1, cid) == Some(sv0.arr[a]));
        lemma_store_ok_insert(k.tok_id, v0, v1, sv0, g.sview(), cid, a);
        assert forall|c: u64| #[trigger] g.parked.dom().contains(c) <==> (g.cmd@.dom().contains(c) && g.cmd@[c] == CmdState::Parked) by {}
        assert(g.wf(k));
    });
}

/// `on_schedule` / the task's taking by the acquiring thread: the context's task out (the flags may change too);
/// the command's token turns from `Acquiring` to `Taken`, not pooled.
pub proof fn ghost_ctx_take_task(tracked inv: &SchedInv, tracked slot_half: &mut GhostVar<Map<u64, CtxView>>,
    tracked tok: &mut CmdTok, cid: u64, c1: CtxView, tracked cred: OpenInvariantCredit)
    requires
        inv.constant().slot_ids.len() == TASKS_SLOTS_NUM,
        old(slot_half).id() == inv.constant().slot_ids[id_index_spec(cid)],
        old(slot_half)@.contains_key(cid),
        tok_is(*old(tok), inv.constant(), cid, CmdState::Acquiring),
        ({
            let c0 = old(slot_half)@[cid];
            &&& c0.task is Some && c1.task is None
            &&& c1.lock == c0.lock && c1.toks == c0.toks && c1.toks_id == c0.toks_id && c1.parked == c0.parked
            &&& c1.owned == c0.owned && c1.cb_some == c0.cb_some
            &&& c1.woken_empty && c1.pr_none
            &&& c1.lock.owned_count == c1.lock.hashes().len()
        }),
    ensures
        slot_half.id() == old(slot_half).id(), slot_half@ == old(slot_half)@.insert(cid, c1),
        tok_is(*tok, inv.constant(), cid, CmdState::Taken(old(slot_half)@[cid].task.unwrap(), false, None)),
    opens_invariants [ inv.namespace() ]
{
    let k = inv.constant();
    let idx = id_index_spec(cid);
    let ghost c0 = slot_half@[cid];
    lemma_slots_num();
    open_atomic_invariant_in_proof!(cred => inv => g => {
        let ghost v0 = g.view(k);
        g.slots.tracked_borrow(idx).agree(slot_half);
        tok.agree(&g.cmd);
        assert(v0.slotted(cid) && v0.ctx_of(cid) == c0);
        let ghost m1 = slot_half@.insert(cid, c1);
        let ghost v1 = SchedView { slots: v0.slots.update(idx, m1), cmd: v0.cmd.insert(cid, CmdState::Taken(c0.task.unwrap(), false, None)), ..v0 };
        SchedView::lemma_inv_ctx_update(v0, v1, cid, c1);
        g.slots.tracked_borrow_mut(idx).update(slot_half, m1);
        tok.update(&mut g.cmd, CmdState::Taken(c0.task.unwrap(), false, None));
        assert(g.view(k).slots =~= v1.slots);
        assert(g.view(k).cmd =~= v1.cmd);
        assert(g.view(k) == v1);
        lemma_slot_update_frame(v0, v1, cid, m1);
        let ghost ex = set![cid];
        assert forall|c: u64| ex.contains(c) && (#[trigger] live_cmd(v1, c)) is Some implies live_cmd(v1, c) == live_cmd(v0, c) by {
            assert(v0.ctx_ok(cid, c0));
            assert(v0.cmd[cid] == CmdState::Acquiring);
            assert(v1.cmd[cid] == CmdState::Taken(c0.task.unwrap(), false, None));
        }
        lemma_store_ok_step(k.tok_id, v0, v1, g.sview(), ex);
        assert forall|c: u64| #[trigger] g.parked.dom().contains(c) <==> (g.cmd@.dom().contains(c) && g.cmd@[c] == CmdState::Parked) by {}
        assert(g.wf(k));
    });
}

/// A context dequeued (`dequeue_task_context`) by the thread finishing its command, holding its token — the
/// task's (`Taken`, not pooled) or `Finishing`: the context out of its slot, the token `Releasing`.
pub proof fn ghost_ctx_remove(tracked inv: &SchedInv, tracked slot_half: &mut GhostVar<Map<u64, CtxView>>,
    tracked tok: &mut CmdTok, cid: u64, tracked cred: OpenInvariantCredit)
    requires
        inv.constant().slot_ids.len() == TASKS_SLOTS_NUM,
        old(slot_half).id() == inv.constant().slot_ids[id_index_spec(cid)],
        old(tok).id() == inv.constant().cmd_id, old(tok).key() == cid,
        (old(tok).value() is Taken && !old(tok).value()->Taken_1) || old(tok).value() is Done || old(tok).value() is Finishing,
    ensures
        old(slot_half)@.contains_key(cid),
        slot_half.id() == old(slot_half).id(), slot_half@ == old(slot_half)@.remove(cid),
        tok_is(*tok, inv.constant(), cid, CmdState::Releasing(old(slot_half)@[cid].lock, 0int)),
        old(slot_half)@[cid].lock.wf(), !old(slot_half)@[cid].parked, old(slot_half)@[cid].woken_empty,
        // the context's tokens are those of its owned hashes, of the store's map
        old(slot_half)@[cid].toks_id == inv.constant().tok_id,
        old(slot_half)@[cid].toks.dom() == hash_set(old(slot_half)@[cid].lock.owned()),
        old(tok).value() is Taken || old(tok).value() is Done ==> old(slot_half)@[cid].task is None,
        old(tok).value() is Taken && old(tok).value()->Taken_2 is Some ==> old(slot_half)@[cid].owned && old(slot_half)@[cid].cb_some,
        old(tok).value() is Done ==> old(slot_half)@[cid].owned && old(slot_half)@[cid].cb_some == !old(tok).value()->Done_1, // [PL-7]
        old(tok).value() is Finishing ==> old(slot_half)@[cid].task is Some,
    opens_invariants [ inv.namespace() ]
{
    let k = inv.constant();
    let idx = id_index_spec(cid);
    lemma_slots_num();
    open_atomic_invariant_in_proof!(cred => inv => g => {
        let ghost v0 = g.view(k);
        g.slots.tracked_borrow(idx).agree(slot_half);
        tok.agree(&g.cmd);
        assert(v0.cmd.dom().contains(cid) && v0.cmd[cid] == tok.value());
        assert(v0.cmd_ok(cid, v0.cmd[cid]));
        assert(v0.slotted(cid));
        let ghost c0 = v0.ctx_of(cid);
        assert(slot_half@.contains_key(cid) && slot_half@[cid] == c0);
        assert(v0.ctx_ok(cid, c0));
        assert(v0.holds(c0));
        let ghost m1 = slot_half@.remove(cid);
        let ghost v1 = SchedView { slots: v0.slots.update(idx, m1), cmd: v0.cmd.insert(cid, CmdState::Releasing(c0.lock, 0int)), ..v0 };
        SchedView::lemma_inv_ctx_remove(v0, v1, cid);
        g.slots.tracked_borrow_mut(idx).update(slot_half, m1);
        tok.update(&mut g.cmd, CmdState::Releasing(c0.lock, 0int));
        assert(g.view(k).slots =~= v1.slots);
        assert(g.view(k).cmd =~= v1.cmd);
        assert(g.view(k) == v1);
        lemma_slot_update_frame(v0, v1, cid, m1);
        let ghost ex = set![cid];
        assert forall|c: u64| ex.contains(c) && (#[trigger] live_cmd(v1, c)) is Some implies live_cmd(v1, c) == live_cmd(v0, c) by {
            assert(v1.cmd[cid] is Releasing);
        }
        lemma_store_ok_step(k.tok_id, v0, v1, g.sview(), ex);
        assert forall|c: u64| #[trigger] g.parked.dom().contains(c) <==> (g.cmd@.dom().contains(c) && g.cmd@[c] == CmdState::Parked) by {}
        assert(g.wf(k));
    });
}

/// A task pushed on the pool (`execute` → `SchedPool::enqueue`; the thread holds the pool: its half) with its token
/// (`Taken`, not pooled): the token goes to the pool, flagged pooled.
pub proof fn ghost_pool_push(tracked inv: &SchedInv, tracked pool_half: &mut GhostVar<Seq<Task>>,
    tracked tok: &mut CmdTok, task: Task, tracked cred: OpenInvariantCredit)
    requires
        old(pool_half).id() == inv.constant().pool_id,
        tok_is(*old(tok), inv.constant(), task.spec_cid(), CmdState::Taken(task, false, None)),
    ensures
        pool_half.id() == old(pool_half).id(), pool_half@ == old(pool_half)@.push(task),
        tok_is(*tok, inv.constant(), task.spec_cid(), CmdState::Taken(task, true, None)),
        forall|i: int| 0 <= i < old(pool_half)@.len() ==> (#[trigger] old(pool_half)@[i]).spec_cid() != task.spec_cid(),
    opens_invariants [ inv.namespace() ]
{
    let k = inv.constant();
    let ghost tc = task.spec_cid();
    open_atomic_invariant_in_proof!(cred => inv => g => {
        let ghost v0 = g.view(k);
        g.pool.agree(pool_half);
        tok.agree(&g.cmd);
        let ghost v1 = SchedView { pool: v0.pool.push(task), cmd: v0.cmd.insert(tc, CmdState::Taken(task, true, None)), ..v0 };
        SchedView::lemma_inv_pool_push(v0, v1, task);
        g.pool.update(pool_half, v0.pool.push(task));
        tok.update(&mut g.cmd, CmdState::Taken(task, true, None));
        assert(g.view(k).cmd =~= v1.cmd);
        assert(g.view(k) == v1);
        let ghost ex = set![tc];
        assert forall|c: u64| ex.contains(c) && (#[trigger] live_cmd(v1, c)) is Some implies live_cmd(v1, c) == live_cmd(v0, c) by {
            assert(v0.cmd[tc] == CmdState::Taken(task, false, None) && v1.cmd[tc] == CmdState::Taken(task, true, None));
        }
        lemma_store_ok_step(k.tok_id, v0, v1, g.sview(), ex);
        assert forall|c: u64| #[trigger] g.parked.dom().contains(c) <==> (g.cmd@.dom().contains(c) && g.cmd@[c] == CmdState::Parked) by {}
        assert(g.wf(k));
    });
}

/// The pool's first task taken by the executing thread (`next_ready`): its token out of the pool, not pooled.
pub proof fn ghost_pool_pop(tracked inv: &SchedInv, tracked pool_half: &mut GhostVar<Seq<Task>>,
    tracked tok: &mut CmdTok, tracked cred: OpenInvariantCredit)
    requires
        old(pool_half).id() == inv.constant().pool_id, old(pool_half)@.len() > 0,
        old(tok).id() == inv.constant().cmd_id, old(tok).key() == old(pool_half)@[0].spec_cid(),
    ensures
        pool_half.id() == old(pool_half).id(), pool_half@ == old(pool_half)@.drop_first(),
        tok_is(*tok, inv.constant(), old(pool_half)@[0].spec_cid(), CmdState::Taken(old(pool_half)@[0], false, None)),
        old(pool_half)@[0].has_cmd(),
        forall|i: int| 1 <= i < old(pool_half)@.len() ==> (#[trigger] old(pool_half)@[i]).spec_cid() != old(pool_half)@[0].spec_cid(),
    opens_invariants [ inv.namespace() ]
{
    let k = inv.constant();
    let ghost t0 = pool_half@[0];
    let ghost tc = t0.spec_cid();
    open_atomic_invariant_in_proof!(cred => inv => g => {
        let ghost v0 = g.view(k);
        g.pool.agree(pool_half);
        tok.agree(&g.cmd);
        assert forall|i: int| 1 <= i < v0.pool.len() implies (#[trigger] v0.pool[i]).spec_cid() != tc by {}
        assert(v0.cmd_ok(tc, v0.cmd[tc]));
        let ghost v1 = SchedView { pool: v0.pool.drop_first(), cmd: v0.cmd.insert(tc, CmdState::Taken(t0, false, None)), ..v0 };
        SchedView::lemma_inv_pool_pop(v0, v1);
        g.pool.update(pool_half, v0.pool.drop_first());
        tok.update(&mut g.cmd, CmdState::Taken(t0, false, None));
        assert(g.view(k).cmd =~= v1.cmd);
        assert(g.view(k) == v1);
        let ghost ex = set![tc];
        assert forall|c: u64| ex.contains(c) && (#[trigger] live_cmd(v1, c)) is Some implies live_cmd(v1, c) == live_cmd(v0, c) by {
            assert(v0.cmd[tc] == CmdState::Taken(t0, true, None) && v1.cmd[tc] == CmdState::Taken(t0, false, None));
        }
        lemma_store_ok_step(k.tok_id, v0, v1, g.sview(), ex);
        assert forall|c: u64| #[trigger] g.parked.dom().contains(c) <==> (g.cmd@.dom().contains(c) && g.cmd@[c] == CmdState::Parked) by {}
        assert(g.wf(k));
    });
}

/// A woken command's facts for the thread that holds its task slot and its `Woken` token: slotted, parked, its
/// task present, a pending hash, at its front.
pub proof fn ghost_woken_facts(tracked inv: &SchedInv, tracked slot_half: &GhostVar<Map<u64, CtxView>>,
    tracked tok: &CmdTok, cid: u64, tracked cred: OpenInvariantCredit)
    requires
        inv.constant().slot_ids.len() == TASKS_SLOTS_NUM,
        slot_half.id() == inv.constant().slot_ids[id_index_spec(cid)],
        tok_is(*tok, inv.constant(), cid, CmdState::Woken),
    ensures
        ({
            let c = slot_half@[cid];
            &&& slot_half@.contains_key(cid)
            &&& c.parked && c.task is Some && c.task.unwrap().has_cmd() && c.task.unwrap().spec_cid() == cid && c.lock.wf()
            &&& c.lock.owned_count < c.lock.hashes().len()
            &&& c.toks_id == inv.constant().tok_id && c.toks.dom() == hash_set(c.lock.owned())
            &&& c.woken_empty && (!c.owned ==> c.cb_some) && c.pr_none
        }),
    opens_invariants [ inv.namespace() ]
{
    let k = inv.constant();
    let idx = id_index_spec(cid);
    lemma_slots_num();
    open_atomic_invariant_in_proof!(cred => inv => g => {
        let ghost v0 = g.view(k);
        g.slots.tracked_borrow(idx).agree(slot_half);
        tok.agree(&g.cmd);
        assert(v0.cmd_ok(cid, CmdState::Woken));
        assert(v0.ready_ctx(cid));
        v0.lemma_ready_of_woken(cid);
        assert(v0.ctx_ok(cid, v0.ctx_of(cid)));
    });
}

// ---------------------------------------------------------------------------------------------------
// The exec context after an acquire equals the view's
// ---------------------------------------------------------------------------------------------------

/// The context of a command as the exec `acquire` leaves it equals the view's (the initial context advanced by the
/// call's steps): the lock's owned count, the tokens (the old ones kept, the collected ones reading the slots'), the
/// parked flag.
pub proof fn lemma_acq_ctx_exec(c0: CtxView, steps: Seq<SlotStep>, l0: Lock, lock1: Lock, mine1: IMap<u64, HashSlice>, who: u64, r: bool)
    requires
        c0.lock == l0, l0.wf(), c0.toks.dom() == hash_set(l0.owned()),
        acq_steps(Seq::<SlotStep>::empty(), steps, l0, lock1.owned_count as int, who, r),
        lock1.required_hashes == l0.required_hashes, l0.owned_count <= lock1.owned_count, lock1.owned_count <= lock1.hashes().len(),
        lock1.hashes().len() <= usize::MAX,
        mine1.dom() == hash_set(lock1.owned()),
        forall|h: u64| c0.toks.dom().contains(h) ==> #[trigger] mine1[h] == c0.toks[h],
        toks_of_steps(steps, 0, mine1),
        steps.len() > 0 || !c0.parked,
    ensures ctx_after_steps(c0, steps) == (CtxView { lock: lock1, toks: mine1, parked: !r, ..c0 }),
{
    lemma_acq_ctx_exec_upto(c0, steps, l0, lock1, mine1, who, r, steps.len() as int);
    let n = steps.len() as int;
    let c = ctx_after_steps(c0, steps);
    assert(steps.take(n) =~= steps);
    // the final step count: all owning (if `r`) or all but the last
    let owning = if r { n } else { n - 1 };
    assert(c.lock.owned_count == l0.owned_count + owning);
    assert(c.lock.owned_count == lock1.owned_count);
    assert(c.toks.dom() =~= mine1.dom()) by {
        assert(hash_set(l0.hashes().take(lock1.owned_count as int)) =~= hash_set(lock1.owned()));
    }
    assert(c.toks =~= mine1);
    if n == 0 { assert(r); } else { assert(c.parked == (steps[n - 1].kind is Park)); }
}

/// The view's context after the first `k` steps: the lock's owned count advanced by the owning steps among them,
/// the tokens the initial ones plus the owning steps' hashes (reading the slots'), parked iff the `k`th step parks.
pub proof fn lemma_acq_ctx_exec_upto(c0: CtxView, steps: Seq<SlotStep>, l0: Lock, lock1: Lock, mine1: IMap<u64, HashSlice>, who: u64, r: bool, k: int)
    requires
        c0.lock == l0, l0.wf(), c0.toks.dom() == hash_set(l0.owned()),
        acq_steps(Seq::<SlotStep>::empty(), steps, l0, lock1.owned_count as int, who, r),
        lock1.required_hashes == l0.required_hashes, l0.owned_count <= lock1.owned_count, lock1.owned_count <= lock1.hashes().len(),
        lock1.hashes().len() <= usize::MAX,
        mine1.dom() == hash_set(lock1.owned()),
        forall|h: u64| c0.toks.dom().contains(h) ==> #[trigger] mine1[h] == c0.toks[h],
        toks_of_steps(steps, 0, mine1),
        0 <= k <= steps.len(),
    ensures
        ({
            let c = ctx_after_steps(c0, steps.take(k));
            let owning = if k == steps.len() && !r { k - 1 } else { k };
            &&& c.lock.required_hashes == l0.required_hashes
            &&& c.lock.owned_count == l0.owned_count + owning
            &&& c.toks.dom() == hash_set(l0.hashes().take(l0.owned_count + owning))
            &&& forall|h: u64| #[trigger] c.toks.dom().contains(h) ==> mine1.dom().contains(h) && c.toks[h] == mine1[h]
            &&& c.parked == (if k > 0 { steps[k - 1].kind is Park } else { c0.parked })
            &&& c.task == c0.task && c.owned == c0.owned && c.cb_some == c0.cb_some && c.pr_none == c0.pr_none
            &&& c.woken_empty == c0.woken_empty && c.toks_id == c0.toks_id
        }),
    decreases k,
{
    let owned0 = l0.owned_count as int;
    let owned1 = lock1.owned_count as int;
    if k == 0 {
        assert(steps.take(0) =~= Seq::<SlotStep>::empty());
        assert(l0.hashes().take(owned0) == l0.owned());
    } else {
        lemma_acq_ctx_exec_upto(c0, steps, l0, lock1, mine1, who, r, k - 1);
        let pre = steps.take(k - 1);
        let cur = steps.take(k);
        assert(cur.drop_last() =~= pre);
        assert(cur.last() == steps[k - 1]);
        let st = steps[k - 1];
        let cp = ctx_after_steps(c0, pre);
        let c = ctx_after_steps(c0, cur);
        assert(c == SchedView::ctx_after_acq(cp, st));
        // the step's facts
        assert(acq_step_ok(st, l0, k - 1, who));
        let owning_prev = if k - 1 == steps.len() && !r { k - 2 } else { k - 1 };
        assert(owning_prev == k - 1);
        assert(st.h == l0.hashes()[owned0 + (k - 1)]);
        let owns = st.kind is Own || st.kind is Wake || st.kind is Collect;
        if k < steps.len() || r {
            // an owning step (the last one parks only if the call failed)
            assert(st.kind is Own || st.kind is Wake);
            assert(c.lock.owned_count == owned0 + k);
            assert forall|h: u64| #[trigger] c.toks.dom().contains(h) == hash_set(l0.hashes().take(owned0 + k)).contains(h) by {
                LView::lemma_take_push_contains(l0.hashes(), owned0 + (k - 1), h);
                if h == st.h {
                    assert(l0.hashes().take(owned0 + k)[owned0 + (k - 1)] == st.h);
                } else {
                    assert(c.toks.dom().contains(h) == cp.toks.dom().contains(h));
                }
            }
            assert(c.toks.dom() =~= hash_set(l0.hashes().take(owned0 + k)));
            assert forall|h: u64| #[trigger] c.toks.dom().contains(h) implies mine1.dom().contains(h) && c.toks[h] == mine1[h] by {
                if h == st.h {
                    assert(mine1[st.h] == st.before.toks@@[st.h]);
                    assert(c.toks[h] == st.before.toks@@[st.h]);
                } else {
                    assert(c.toks[h] == cp.toks[h]);
                }
            }
        } else {
            assert(st.kind is Park);
            assert(c.lock.owned_count == owned0 + (k - 1));
            assert(c.toks == cp.toks);
        }
    }
}


/// The context after a `collect_pending` equals the view's: one more owned hash (the pending one), its token
/// reading the slot's, unparked.
pub proof fn lemma_collect_ctx_exec(c0: CtxView, st: SlotStep, lock1: Lock, mine1: IMap<u64, HashSlice>)
    requires
        c0.lock.wf(), c0.lock.owned_count < c0.lock.hashes().len(), c0.lock.hashes().len() <= usize::MAX,
        c0.toks.dom() == hash_set(c0.lock.owned()),
        st.kind is Collect, st.h == c0.lock.hashes()[c0.lock.owned_count as int], valid_step(st),
        lock1.required_hashes == c0.lock.required_hashes, lock1.owned_count == c0.lock.owned_count + 1,
        mine1.dom() == hash_set(c0.lock.hashes().take(c0.lock.owned_count + 1)),
        forall|h: u64| c0.toks.dom().contains(h) ==> #[trigger] mine1[h] == c0.toks[h],
        mine1[st.h] == st.before.toks@@[st.h],
    ensures ctx_after_steps(c0, seq![st]) == (CtxView { lock: lock1, toks: mine1, parked: false, ..c0 }),
{
    let steps = seq![st];
    reveal_with_fuel(ctx_after_steps, 2);
    assert(steps.drop_last() =~= Seq::<SlotStep>::empty());
    assert(steps.last() == st);
    assert(ctx_after_steps(c0, Seq::<SlotStep>::empty()) == c0);
    let c = SchedView::ctx_after_acq(c0, st);
    assert(ctx_after_steps(c0, steps) == c);
    let n0 = c0.lock.owned_count as int;
    assert(c.lock == lock1);
    assert forall|h: u64| #[trigger] c.toks.dom().contains(h) == mine1.dom().contains(h) by {
        LView::lemma_take_push_contains(c0.lock.hashes(), n0, h);
        assert(c0.lock.owned() == c0.lock.hashes().take(n0));
    }
    assert forall|h: u64| #[trigger] c.toks.dom().contains(h) implies c.toks[h] == mine1[h] by {
        if h == st.h {} else { assert(c.toks[h] == c0.toks[h]); }
    }
    assert(c.toks =~= mine1);
}


/// The executing thread's `try_own` on its command's context (its `Taken` token, not pooled, not owned yet): if
/// the context is not owned, it is now and the token says so (the callback is the thread's); if the deadline event
/// owned it first, nothing changes.
pub proof fn ghost_ctx_own(tracked inv: &SchedInv, tracked slot_half: &mut GhostVar<Map<u64, CtxView>>,
    tracked tok: &mut CmdTok, cid: u64, tracked cred: OpenInvariantCredit)
    requires
        inv.constant().slot_ids.len() == TASKS_SLOTS_NUM,
        old(slot_half).id() == inv.constant().slot_ids[id_index_spec(cid)],
        old(tok).id() == inv.constant().cmd_id, old(tok).key() == cid,
        old(tok).value() is Taken, !old(tok).value()->Taken_1, old(tok).value()->Taken_2 is None,
    ensures
        old(slot_half)@.contains_key(cid),
        slot_half.id() == old(slot_half).id(),
        ({
            let c0 = old(slot_half)@[cid];
            &&& (!c0.owned ==> slot_half@ == old(slot_half)@.insert(cid, CtxView { owned: true, ..c0 })
                && tok_is(*tok, inv.constant(), cid, CmdState::Taken(old(tok).value()->Taken_0, false, Some(old(slot_half)@[cid].toks))) && c0.cb_some)
            &&& (c0.owned ==> slot_half@ == old(slot_half)@ && *tok == *old(tok))
            &&& c0.toks_id == inv.constant().tok_id
        }),
    opens_invariants [ inv.namespace() ]
{
    let k = inv.constant();
    let idx = id_index_spec(cid);
    lemma_slots_num();
    open_atomic_invariant_in_proof!(cred => inv => g => {
        let ghost v0 = g.view(k);
        g.slots.tracked_borrow(idx).agree(slot_half);
        tok.agree(&g.cmd);
        assert(v0.cmd.dom().contains(cid) && v0.cmd[cid] == tok.value());
        assert(v0.cmd_ok(cid, v0.cmd[cid]));
        assert(v0.slotted(cid));
        let ghost c0 = v0.ctx_of(cid);
        assert(slot_half@.contains_key(cid) && slot_half@[cid] == c0);
        assert(v0.ctx_ok(cid, c0));
        if !c0.owned {
            let ghost c1 = CtxView { owned: true, ..c0 };
            let ghost m1 = slot_half@.insert(cid, c1);
            let ghost t = tok.value()->Taken_0;
            let ghost v1 = SchedView { slots: v0.slots.update(idx, m1), cmd: v0.cmd.insert(cid, CmdState::Taken(t, false, Some(c0.toks))), ..v0 };
            SchedView::lemma_inv_ctx_own(v0, v1, cid, c1);
            g.slots.tracked_borrow_mut(idx).update(slot_half, m1);
            tok.update(&mut g.cmd, CmdState::Taken(t, false, Some(c0.toks)));
            assert(g.view(k).slots =~= v1.slots);
            assert(g.view(k).cmd =~= v1.cmd);
            assert(g.view(k) == v1);
            lemma_slot_update_frame(v0, v1, cid, m1);
            let ghost ex = set![cid];
            assert forall|c: u64| ex.contains(c) && (#[trigger] live_cmd(v1, c)) is Some implies live_cmd(v1, c) == live_cmd(v0, c) by {
                assert(v1.cmd[cid] == CmdState::Taken(t, false, Some(c0.toks)) && v0.cmd[cid] == CmdState::Taken(t, false, None));
            }
            lemma_store_ok_step(k.tok_id, v0, v1, g.sview(), ex);
            assert forall|c: u64| #[trigger] g.parked.dom().contains(c) <==> (g.cmd@.dom().contains(c) && g.cmd@[c] == CmdState::Parked) by {}
            assert(g.wf(k));
        }
    });
}

/// The host's deadline event on a slotted context (`try_own_and_take_cb`, no token): if the context is not owned,
/// it is now and its callback is taken; else nothing changes.
pub proof fn ghost_ctx_deadline(tracked inv: &SchedInv, tracked slot_half: &mut GhostVar<Map<u64, CtxView>>,
    cid: u64, tracked cred: OpenInvariantCredit)
    requires
        inv.constant().slot_ids.len() == TASKS_SLOTS_NUM,
        old(slot_half).id() == inv.constant().slot_ids[id_index_spec(cid)],
        old(slot_half)@.contains_key(cid),
    ensures
        slot_half.id() == old(slot_half).id(),
        ({
            let c0 = old(slot_half)@[cid];
            &&& (!c0.owned ==> slot_half@ == old(slot_half)@.insert(cid, CtxView { owned: true, cb_some: false, ..c0 }) && c0.cb_some)
            &&& (c0.owned ==> slot_half@ == old(slot_half)@)
        }),
    opens_invariants [ inv.namespace() ]
{
    let k = inv.constant();
    let idx = id_index_spec(cid);
    let ghost c0 = slot_half@[cid];
    lemma_slots_num();
    open_atomic_invariant_in_proof!(cred => inv => g => {
        let ghost v0 = g.view(k);
        g.slots.tracked_borrow(idx).agree(slot_half);
        assert(v0.slotted(cid) && v0.ctx_of(cid) == c0);
        assert(v0.ctx_ok(cid, c0));
        if !c0.owned {
            let ghost c1 = CtxView { owned: true, cb_some: false, ..c0 };
            let ghost m1 = slot_half@.insert(cid, c1);
            let ghost v1 = SchedView { slots: v0.slots.update(idx, m1), ..v0 };
            SchedView::lemma_inv_ctx_deadline(v0, v1, cid, c1);
            g.slots.tracked_borrow_mut(idx).update(slot_half, m1);
            assert(g.view(k).slots =~= v1.slots);
            assert(g.view(k) == v1);
            lemma_slot_update_frame(v0, v1, cid, m1);
            assert(v1.slotted(cid) && v1.ctx_of(cid).task == v0.ctx_of(cid).task);
            lemma_store_ok_step(k.tok_id, v0, v1, g.sview(), Set::<u64>::empty());
        }
    });
}

/// [PL-7] A pipelined acquire's early reply: the executing thread, holding its `Done` token (its callback in its
/// context), takes the callback out; the token records the reply. The store and every other context unchanged.
pub proof fn ghost_ctx_reply(tracked inv: &SchedInv, tracked slot_half: &mut GhostVar<Map<u64, CtxView>>,
    tracked tok: &mut CmdTok, cid: u64, tracked cred: OpenInvariantCredit)
    requires
        inv.constant().slot_ids.len() == TASKS_SLOTS_NUM,
        old(slot_half).id() == inv.constant().slot_ids[id_index_spec(cid)],
        old(tok).id() == inv.constant().cmd_id, old(tok).key() == cid,
        old(tok).value() is Done, !old(tok).value()->Done_1,
    ensures
        old(slot_half)@.contains_key(cid), old(slot_half)@[cid].cb_some,
        slot_half.id() == old(slot_half).id(), slot_half@ == old(slot_half)@.insert(cid, CtxView { cb_some: false, ..old(slot_half)@[cid] }),
        tok_is(*tok, inv.constant(), cid, CmdState::Done(old(tok).value()->Done_0, true)),
    opens_invariants [ inv.namespace() ]
{
    let k = inv.constant();
    let idx = id_index_spec(cid);
    lemma_slots_num();
    open_atomic_invariant_in_proof!(cred => inv => g => {
        let ghost v0 = g.view(k);
        g.slots.tracked_borrow(idx).agree(slot_half);
        tok.agree(&g.cmd);
        assert(v0.cmd.dom().contains(cid) && v0.cmd[cid] == tok.value());
        assert(v0.cmd_ok(cid, v0.cmd[cid]));
        assert(v0.slotted(cid));
        let ghost c0 = v0.ctx_of(cid);
        assert(slot_half@.contains_key(cid) && slot_half@[cid] == c0);
        let ghost t = tok.value()->Done_0;
        let ghost c1 = CtxView { cb_some: false, ..c0 };
        let ghost m1 = slot_half@.insert(cid, c1);
        let ghost v1 = SchedView { slots: v0.slots.update(idx, m1), cmd: v0.cmd.insert(cid, CmdState::Done(t, true)), ..v0 };
        SchedView::lemma_inv_ctx_reply(v0, v1, cid, c1);
        g.slots.tracked_borrow_mut(idx).update(slot_half, m1);
        tok.update(&mut g.cmd, CmdState::Done(t, true));
        assert(g.view(k).slots =~= v1.slots);
        assert(g.view(k).cmd =~= v1.cmd);
        assert(g.view(k) == v1);
        assert forall|c: u64| #[trigger] g.parked.dom().contains(c) <==> (g.cmd@.dom().contains(c) && g.cmd@[c] == CmdState::Parked) by {}
        assert(g.wf(k));
        lemma_slot_update_frame(v0, v1, cid, m1);
        let ghost ex = set![cid];
        assert forall|c: u64| ex.contains(c) && (#[trigger] live_cmd(v1, c)) is Some implies live_cmd(v1, c) == live_cmd(v0, c) by {
            assert(v1.cmd[cid] is Done);
        }
        lemma_store_ok_step(k.tok_id, v0, v1, g.sview(), ex);
    });
}

// ---------------------------------------------------------------------------------------------------
// [T2-4c] The store's steps (the executing thread's effect under the engine's lock; the environment's events)
// ---------------------------------------------------------------------------------------------------

/// The executing thread's effect, under its latches and the engine's lock (`write_held` done on the engine, whose
/// state is now `st1`): its context's tokens re-valued (the same hashes), the token `Done`, the store's value `st1`.
/// The history grew by the command's segments (`log_frame`: at its own transactions' timestamps), so every other
/// live command and every pending arrival stays ready.
pub proof fn ghost_ctx_effect(tracked inv: &SchedInv, tracked slot_half: &mut GhostVar<Map<u64, CtxView>>,
    tracked tok: &mut CmdTok, tracked st_half: &mut GhostVar<StoreSt>, cid: u64, c1: CtxView, st1: StoreSt, eff: Eff, tracked cred: OpenInvariantCredit)
    requires
        // [TCH-2] the batch handed to the engine; [TCH-3] or the refusal the engine reported: determined, nothing changed
        match eff {
            Eff::Wrote(b) => st1.view == crate::ports::tikv::surface::couple::view_after(old(st_half)@.view, b),
            Eff::Refused(err, _) => st1 == old(st_half)@ && !crate::ports::tikv::surface::host_types::undetermined(err),
        },
        inv.constant().slot_ids.len() == TASKS_SLOTS_NUM,
        old(slot_half).id() == inv.constant().slot_ids[id_index_spec(cid)],
        old(tok).id() == inv.constant().cmd_id, old(tok).key() == cid,
        old(tok).value() is Taken, !old(tok).value()->Taken_1, old(tok).value()->Taken_2 is Some,
        old(st_half).id() == inv.constant().st_id,
        c1 == (CtxView { toks: c1.toks, ..old(slot_half)@[cid] }), c1.toks.dom() == old(slot_half)@[cid].toks.dom(),
        super::sched_store::st_run_ok(st1), st1.cfg == old(st_half)@.cfg, st1.env == old(st_half)@.env, st1.toks_id == old(st_half)@.toks_id,
        st1.others == old(st_half)@.others, st1.id == old(st_half)@.id, // [MS-1c] this store's effect leaves the other stores' logs
        old(tok).value()->Taken_0.has_cmd(),
        log_frame(replay(old(st_half)@.log), replay(st1.log), old(tok).value()->Taken_0.spec_cmd()),
        crate::ports::tikv::surface::segments::extends(old(st_half)@.log, st1.log), // [CS-3] the history only grows
        // [TIO-6] the receive half: a first-slice effect's segments claim only the facts its command carries
        crate::ports::tikv::surface::run_model::slice_eff(old(st_half)@.env, old(tok).value()->Taken_0.spec_cmd()) ==>
            crate::ports::tikv::surface::run_model::segs_claim(old(st_half)@.cfg, old(st_half)@.log, st1.log, old(tok).value()->Taken_0.spec_cmd()),
        crate::ports::tikv::surface::asks::segs_ask(old(st_half)@.cfg, old(st_half)@.log, st1.log, old(tok).value()->Taken_0.spec_cmd()), // [DS-W3] per request
    ensures
        old(slot_half)@.contains_key(cid),
        slot_half.id() == old(slot_half).id(), slot_half@ == old(slot_half)@.insert(cid, c1),
        tok_is(*tok, inv.constant(), cid, CmdState::Done(old(tok).value()->Taken_0, false)),
        st_half.id() == old(st_half).id(), st_half@ == st1,
        // what the thread learns of its context: its tokens are the ones recorded at its ownership
        old(slot_half)@[cid].toks == old(tok).value()->Taken_2.unwrap(),
    opens_invariants [ inv.namespace() ]
{
    let k = inv.constant();
    let idx = id_index_spec(cid);
    lemma_slots_num();
    open_atomic_invariant_in_proof!(cred => inv => g => {
        let ghost v0 = g.view(k);
        let ghost sv0 = g.sview();
        g.slots.tracked_borrow(idx).agree(slot_half);
        tok.agree(&g.cmd);
        g.store.agree(st_half);
        assert(v0.cmd.dom().contains(cid) && v0.cmd[cid] == tok.value());
        assert(v0.cmd_ok(cid, v0.cmd[cid]));
        assert(v0.slotted(cid));
        let ghost c0 = v0.ctx_of(cid);
        assert(slot_half@.contains_key(cid) && slot_half@[cid] == c0);
        let ghost t = tok.value()->Taken_0;
        assert(c0.toks == tok.value()->Taken_2.unwrap());
        let ghost m1 = slot_half@.insert(cid, c1);
        let ghost v1 = SchedView { slots: v0.slots.update(idx, m1), cmd: v0.cmd.insert(cid, CmdState::Done(t, false)), ..v0 };
        SchedView::lemma_inv_ctx_effect(v0, v1, cid, c1);
        g.slots.tracked_borrow_mut(idx).update(slot_half, m1);
        tok.update(&mut g.cmd, CmdState::Done(t, false));
        let ghost log0 = g.store@.log;
        let ghost old_writes = g.writes@;
        // [TIO-6] the command is live: it was handed in (`store_ok`), at some index of the receive record
        assert(live_cmd(v0, cid) == Some(t.spec_cmd()));
        assert(sv0.ins.contains(t.spec_cmd()));
        let ghost u = choose|u: int| 0 <= u < g.ins@.len() && g.ins@[u] == t.spec_cmd();
        let ghost sl = crate::ports::tikv::surface::run_model::slice_eff(g.store@.env, t.spec_cmd());
        glog_record(&mut g.glog, g.store@, st1); // [TG-1] the command's segments, recorded through the handle
        let ghost old_refusals = g.refusals@;
        match eff {
            Eff::Wrote(b) => { // [TCH-2] the batch crosses to the engine
                crate::ports::tikv::surface::store::lemma_views_push(k.wbase, g.writes@, b);
                g.writes.cross(seq![b]);
                assert(g.writes@ =~= old_writes.push(b));
            },
            Eff::Refused(err, proposed) => { // [TCH-3] the refusal comes in from the engine
                g.refusals.cross(seq![Refusal { cid, err, proposed }]);
                assert(g.refusals@ =~= old_refusals.push(Refusal { cid, err, proposed }));
            },
        }
        g.store.update(st_half, st1);
        lemma_io_out_extends(log0, st1.log, g.outs@); // [CS-3] the replies keep their records
        lemma_pend_extends(log0, st1.log, g.pend@); // [TIO-4]
        assert(g.outs@.take(g.outs@.len() as int) =~= g.outs@);
        assert(g.ins@.take(g.ins@.len() as int) =~= g.ins@);
        super::sched_store::lemma_run_push(st1.cfg, log0, g.ins@, g.outs@, g.hist, st1.log, g.ins@, g.outs@, Some(u as nat), sl, st1.env); // [TIO-6] the update's boundary
        g.hist = g.hist.push(super::sched_store::Bound { log: st1.log.len(), ins: g.ins@.len(), outs: g.outs@.len(), served: Some(u as nat), sl, env: st1.env });
        assert(g.view(k).slots =~= v1.slots);
        assert(g.view(k).cmd =~= v1.cmd);
        assert(g.view(k) == v1);
        assert forall|c: u64| #[trigger] g.parked.dom().contains(c) <==> (g.cmd@.dom().contains(c) && g.cmd@[c] == CmdState::Parked) by {}
        assert(g.wf(k));
        // the store layer
        lemma_slot_update_frame(v0, v1, cid, m1);
        lemma_live_cmd_frame(v0, v1, set![cid]);
        assert(live_cmd(v0, cid) == Some(t.spec_cmd()));
        assert(live_cmd(v1, cid) is None);
        assert(g.sview() == (StoreView { st: st1, ..sv0 }));
        // [C-2] no premise at the effect: the resolvers' arrival evidence survives every effect (the 6c-2 `effect_disjoint`
        // assume withdrawn; the evidence is the store's abort authority or a fence, host-contract.md §3.u)
        lemma_store_ok_effect(k.tok_id, v0, v1, sv0, g.sview(), cid);
    });
}

/// What the thread holding the engine's lock reads of the store's value through the cell's half: the run is a
/// behaviour of the spec, the latches' tokens are the store's.
pub proof fn ghost_store_facts(tracked inv: &SchedInv, tracked st_half: &GhostVar<StoreSt>, tracked cred: OpenInvariantCredit)
    requires st_half.id() == inv.constant().st_id,
    ensures super::sched_store::st_run_ok(st_half@), st_half@.toks_id == inv.constant().tok_id,
    opens_invariants [ inv.namespace() ]
{
    let k = inv.constant();
    open_atomic_invariant_in_proof!(cred => inv => g => {
        g.store.agree(st_half);
    });
}

/// What the executing thread reads of its command (its `Taken`, owned token; the task slot's half; the engine's
/// lock held): its context's tokens are the recorded ones, its lock is full and covers its keys, its callback is
/// present; and the command is ready at the store.
pub proof fn ghost_exec_facts(tracked inv: &SchedInv, tracked slot_half: &GhostVar<Map<u64, CtxView>>, tracked tok: &CmdTok,
    tracked st_half: &GhostVar<StoreSt>, cid: u64, tracked cred: OpenInvariantCredit)
    requires
        inv.constant().slot_ids.len() == TASKS_SLOTS_NUM,
        slot_half.id() == inv.constant().slot_ids[id_index_spec(cid)],
        tok.id() == inv.constant().cmd_id, tok.key() == cid,
        tok.value() is Taken, !tok.value()->Taken_1, tok.value()->Taken_2 is Some,
        st_half.id() == inv.constant().st_id,
    ensures
        slot_half@.contains_key(cid),
        ({
            let c = slot_half@[cid];
            let t = tok.value()->Taken_0;
            &&& c.toks == tok.value()->Taken_2.unwrap() && c.toks_id == inv.constant().tok_id
            &&& c.task is None && c.owned && c.cb_some && c.lock.wf()
            &&& c.lock.owned_count == c.lock.hashes().len() && c.toks.dom() == hash_set(c.lock.owned())
            &&& t.spec_cid() == cid && t.has_cmd() && cmd_covers(t.spec_cmd(), c.lock)
            &&& super::sched_store::fine_stable(st_half@.cfg, st_half@.id, st_half@.log, st_half@.env, st_half@.others, t.spec_cmd()) // [T4c-H3j]
        }),
        super::sched_store::st_run_ok(st_half@), st_half@.toks_id == inv.constant().tok_id,
    opens_invariants [ inv.namespace() ]
{
    let k = inv.constant();
    let idx = id_index_spec(cid);
    lemma_slots_num();
    open_atomic_invariant_in_proof!(cred => inv => g => {
        let ghost v = g.view(k);
        g.slots.tracked_borrow(idx).agree(slot_half);
        tok.agree(&g.cmd);
        g.store.agree(st_half);
        assert(v.cmd.dom().contains(cid) && v.cmd[cid] == tok.value());
        assert(v.cmd_ok(cid, v.cmd[cid]));
        assert(v.slotted(cid));
        let ghost c = v.ctx_of(cid);
        assert(slot_half@.contains_key(cid) && slot_half@[cid] == c);
        assert(v.ctx_ok(cid, c));
        assert(v.holds(c));
        assert(live_cmd(v, cid) == Some(tok.value()->Taken_0.spec_cmd()));
    });
}

/// The environment delivers a request (the arrival event, under the engine's lock: the engine's state is the
/// store's value): the stable part of its readiness holds at the store; its arrival token out.
pub proof fn ghost_store_arrive(tracked inv: &SchedInv, tracked st_half: &GhostVar<StoreSt>, cmd: Command, tracked cred: OpenInvariantCredit)
    -> (tracked arr: GhostIPointsTo<nat, Command>)
    requires
        st_half.id() == inv.constant().st_id,
        super::sched_store::fine_stable(st_half@.cfg, st_half@.id, st_half@.log, st_half@.env, st_half@.others, cmd), // [T4c-H3j]
    ensures arr.id() == inv.constant().arr_id, arr.value() == cmd,
    opens_invariants [ inv.namespace() ]
{
    let k = inv.constant();
    let tracked mut out: Map<nat, GhostIPointsTo<nat, Command>> = Map::tracked_empty();
    let ghost mut a: nat = 0;
    open_atomic_invariant_in_proof!(cred => inv => g => {
        let ghost v = g.view(k);
        let ghost sv0 = g.sview();
        g.store.agree(st_half);
        a = g.arr_next;
        assert(!g.arr@.dom().contains(a));
        let tracked t = g.arr.insert(a, cmd);
        g.arr_next = a + 1;
        let ghost ins0 = g.ins@;
        g.ins.cross(seq![cmd]); // [TIO-4] the request crossed
        crate::protocol::ghost_log_io::lemma_crossed_one(ins0, g.ins@, cmd);
        assert(g.outs@.take(g.outs@.len() as int) =~= g.outs@);
        crate::ports::tikv::surface::segments::lemma_extends_refl(g.store@.log);
        assert(g.ins@.take(ins0.len() as int) =~= ins0);
        super::sched_store::lemma_run_push(g.store@.cfg, g.store@.log, ins0, g.outs@, g.hist, g.store@.log, g.ins@, g.outs@, None, false, g.store@.env); // [TIO-6] the arrival's boundary
        g.hist = g.hist.push(super::sched_store::Bound { log: g.store@.log.len(), ins: g.ins@.len(), outs: g.outs@.len(), served: None, sl: false, env: g.store@.env });
        assert(srv_ok(g.ins@, g.srv@)) by { // the tickets' requests stay where they are
            assert forall|a2: nat| #[trigger] g.srv@.dom().contains(a2) implies g.srv@[a2].0 < g.ins@.len() && g.ins@[g.srv@[a2].0 as int] == g.srv@[a2].1 by {
                assert(g.ins@.take(ins0.len() as int)[g.srv@[a2].0 as int] == ins0[g.srv@[a2].0 as int]);
            }
        }
        assert(g.sview() == (StoreView { arr: sv0.arr.insert(a, cmd), ins: sv0.ins.push(cmd), st: sv0.st }));
        lemma_store_ok_arrive(k.tok_id, v, sv0, g.sview(), a, cmd);
        assert(g.wf(k));
        out.tracked_insert(a, t);
    });
    out.tracked_remove(a)
}

/// [DS-W7] The environment hands a request in ahead of its arrival (under the engine's lock): it crosses the receive
/// record, and its ticket comes out, for a history update the request itself brings (a commit's decision) before the
/// command is admitted (`ghost_store_admit`).
pub proof fn ghost_store_cross(tracked inv: &SchedInv, tracked st_half: &GhostVar<StoreSt>, cmd: Command, tracked cred: OpenInvariantCredit)
    -> (tracked t: GhostIPointsTo<nat, (nat, Command)>)
    requires st_half.id() == inv.constant().st_id,
    ensures t.id() == inv.constant().srv_id, t.value().1 == cmd,
    opens_invariants [ inv.namespace() ]
{
    let k = inv.constant();
    let tracked mut out: Map<nat, GhostIPointsTo<nat, (nat, Command)>> = Map::tracked_empty();
    let ghost mut a: nat = 0;
    open_atomic_invariant_in_proof!(cred => inv => g => {
        let ghost v = g.view(k);
        let ghost sv0 = g.sview();
        g.store.agree(st_half);
        let ghost ins0 = g.ins@;
        g.ins.cross(seq![cmd]);
        crate::protocol::ghost_log_io::lemma_crossed_one(ins0, g.ins@, cmd);
        assert(g.outs@.take(g.outs@.len() as int) =~= g.outs@);
        crate::ports::tikv::surface::segments::lemma_extends_refl(g.store@.log);
        assert(g.ins@.take(ins0.len() as int) =~= ins0);
        super::sched_store::lemma_run_push(g.store@.cfg, g.store@.log, ins0, g.outs@, g.hist, g.store@.log, g.ins@, g.outs@, None, false, g.store@.env);
        g.hist = g.hist.push(super::sched_store::Bound { log: g.store@.log.len(), ins: g.ins@.len(), outs: g.outs@.len(), served: None, sl: false, env: g.store@.env });
        assert(srv_ok(g.ins@, g.srv@)) by {
            assert forall|a2: nat| #[trigger] g.srv@.dom().contains(a2) implies g.srv@[a2].0 < g.ins@.len() && g.ins@[g.srv@[a2].0 as int] == g.srv@[a2].1 by {
                assert(g.ins@.take(ins0.len() as int)[g.srv@[a2].0 as int] == ins0[g.srv@[a2].0 as int]);
            }
        }
        a = g.srv_next;
        assert(!g.srv@.dom().contains(a));
        assert(g.ins@[ins0.len() as int] == cmd);
        let tracked t = g.srv.insert(a, (ins0.len(), cmd));
        g.srv_next = a + 1;
        assert(g.sview() == (StoreView { ins: sv0.ins.push(cmd), ..sv0 }));
        super::sched_store::lemma_store_ok_cross(k.tok_id, v, sv0, g.sview(), cmd);
        assert(g.wf(k));
        out.tracked_insert(a, t);
    });
    out.tracked_remove(a)
}

/// [DS-W7] A request that crossed (`ghost_store_cross`) is admitted: the stable part of its readiness holds at the
/// store by now; its arrival token out. The receive record does not move (the request crossed once).
pub proof fn ghost_store_admit(tracked inv: &SchedInv, tracked st_half: &GhostVar<StoreSt>, tracked srv: &GhostIPointsTo<nat, (nat, Command)>,
    tracked cred: OpenInvariantCredit) -> (tracked arr: GhostIPointsTo<nat, Command>)
    requires
        st_half.id() == inv.constant().st_id, srv.id() == inv.constant().srv_id,
        super::sched_store::fine_stable(st_half@.cfg, st_half@.id, st_half@.log, st_half@.env, st_half@.others, srv.value().1),
    ensures arr.id() == inv.constant().arr_id, arr.value() == srv.value().1,
    opens_invariants [ inv.namespace() ]
{
    let k = inv.constant();
    let ghost cmd = srv.value().1;
    let tracked mut out: Map<nat, GhostIPointsTo<nat, Command>> = Map::tracked_empty();
    let ghost mut a: nat = 0;
    open_atomic_invariant_in_proof!(cred => inv => g => {
        let ghost v = g.view(k);
        let ghost sv0 = g.sview();
        g.store.agree(st_half);
        srv.agree(&g.srv);
        assert(g.srv@.dom().contains(srv.key()));
        assert(g.ins@[srv.value().0 as int] == cmd);
        a = g.arr_next;
        assert(!g.arr@.dom().contains(a));
        let tracked t = g.arr.insert(a, cmd);
        g.arr_next = a + 1;
        assert(g.sview() == (StoreView { arr: sv0.arr.insert(a, cmd), ..sv0 }));
        super::sched_store::lemma_store_ok_admit(k.tok_id, v, sv0, g.sview(), a, cmd);
        assert(g.wf(k));
        out.tracked_insert(a, t);
    });
    out.tracked_remove(a)
}

/// An environment event on the engine (under its lock; `begin`, `issue_commit`, `snapshot_ts`, `cancel`, done on
/// the engine, whose state is now `st1`): the environment's log grew by one action (`env_grows`), the history and
/// the view untouched; the store's value follows.
pub proof fn ghost_store_env(tracked inv: &SchedInv, tracked st_half: &mut GhostVar<StoreSt>, st1: StoreSt, tracked cred: OpenInvariantCredit)
    requires
        old(st_half).id() == inv.constant().st_id,
        super::sched_store::st_run_ok(st1), st1.cfg == old(st_half)@.cfg, st1.log == old(st_half)@.log, st1.toks_id == old(st_half)@.toks_id,
        st1.others == old(st_half)@.others, st1.id == old(st_half)@.id, // [MS-1c]
        env_grows(old(st_half)@.env, st1.env),
        st1.view == old(st_half)@.view, // [TCH-2] the view moves at the effect alone
    ensures st_half.id() == old(st_half).id(), st_half@ == st1,
    opens_invariants [ inv.namespace() ]
{
    let k = inv.constant();
    open_atomic_invariant_in_proof!(cred => inv => g => {
        let ghost v = g.view(k);
        let ghost sv0 = g.sview();
        g.store.agree(st_half);
        g.store.update(st_half, st1);
        assert(g.sview() == (StoreView { st: st1, ..sv0 }));
        lemma_store_ok_env(k.tok_id, v, sv0, g.sview());
        assert(g.wf(k));
    });
}

/// [MS-3] Another store's step on the store's half (`Engine::other_step`): the other stores' evidence grows, this
/// store's history, view and environment untouched (`lemma_store_ok_other`).
pub proof fn ghost_store_other(tracked inv: &SchedInv, tracked st_half: &mut GhostVar<StoreSt>, st1: StoreSt, tracked cred: OpenInvariantCredit)
    requires
        old(st_half).id() == inv.constant().st_id,
        super::sched_store::st_run_ok(st1), st1.cfg == old(st_half)@.cfg, st1.log == old(st_half)@.log, st1.env == old(st_half)@.env,
        st1.toks_id == old(st_half)@.toks_id, st1.id == old(st_half)@.id,
        crate::ports::tikv::surface::compose_bridge::others_grow(old(st_half)@.cfg, old(st_half)@.id, old(st_half)@.others, st1.others),
        st1.view == old(st_half)@.view, // [TCH-2] the view moves at the effect alone
    ensures st_half.id() == old(st_half).id(), st_half@ == st1,
    opens_invariants [ inv.namespace() ]
{
    let k = inv.constant();
    open_atomic_invariant_in_proof!(cred => inv => g => {
        let ghost v = g.view(k);
        let ghost sv0 = g.sview();
        g.store.agree(st_half);
        g.store.update(st_half, st1);
        assert(g.sview() == (StoreView { st: st1, ..sv0 }));
        lemma_store_ok_other(k.tok_id, v, sv0, g.sview());
        assert(g.wf(k));
    });
}

/// [T3b-4 step 2] The async decision on the store's half (`Engine::decide_async`): the history gains the decision,
/// the evidence fields and the freshness sets untouched (`lemma_store_ok_decide`).
pub proof fn ghost_store_decide(tracked inv: &SchedInv, tracked st_half: &mut GhostVar<StoreSt>, st1: StoreSt, tracked cred: OpenInvariantCredit)
    requires
        old(st_half).id() == inv.constant().st_id,
        crate::ports::tikv::surface::segments::extends(old(st_half)@.log, st1.log), // [CS-3] the history only grows
        super::sched_store::st_run_ok(st1), st1.cfg == old(st_half)@.cfg, st1.env == old(st_half)@.env, st1.toks_id == old(st_half)@.toks_id,
        st1.others == old(st_half)@.others, st1.id == old(st_half)@.id, // [MS-1c]
        forall|u: int| #[trigger] replay(old(st_half)@.log).abort_auth.contains(u) ==> replay(st1.log).abort_auth.contains(u), // [DS-W6] only grows
        forall|t: int, c: int| #[trigger] crate::ports::tikv::surface::compose_bridge::authorized(old(st_half)@.log, t, c) ==> crate::ports::tikv::surface::compose_bridge::authorized(st1.log, t, c),
        forall|t: int, c: int| #[trigger] crate::ports::tikv::surface::couple::decided_at(replay(old(st_half)@.log), t, c) ==> crate::ports::tikv::surface::couple::decided_at(replay(st1.log), t, c),
        replay(st1.log).fence == replay(old(st_half)@.log).fence, replay(st1.log).mins == replay(old(st_half)@.log).mins, replay(st1.log).locks == replay(old(st_half)@.log).locks, // [T3b-4 step 2b-3]
        st1.view == old(st_half)@.view, // [TCH-2] the view moves at the effect alone
        // [DS-W9] the update names no command: the segments it adds answer no request but a read's
        crate::ports::tikv::surface::asks::segs_read(old(st_half)@.log, st1.log),
    ensures st_half.id() == old(st_half).id(), st_half@ == st1,
    opens_invariants [ inv.namespace() ]
{
    let k = inv.constant();
    open_atomic_invariant_in_proof!(cred => inv => g => {
        let ghost v = g.view(k);
        let ghost sv0 = g.sview();
        g.store.agree(st_half);
        let ghost log0 = g.store@.log;
        glog_record(&mut g.glog, g.store@, st1); // [TG-1] the decision's segment, recorded through the handle
        g.store.update(st_half, st1);
        lemma_io_out_extends(log0, st1.log, g.outs@); // [CS-3]
        lemma_pend_extends(log0, st1.log, g.pend@); // [TIO-4]
        assert(g.outs@.take(g.outs@.len() as int) =~= g.outs@);
        assert(g.ins@.take(g.ins@.len() as int) =~= g.ins@);
        super::sched_store::lemma_run_push(st1.cfg, log0, g.ins@, g.outs@, g.hist, st1.log, g.ins@, g.outs@, None, false, st1.env); // [TIO-6] the update's boundary (it names no request)
        g.hist = g.hist.push(super::sched_store::Bound { log: st1.log.len(), ins: g.ins@.len(), outs: g.outs@.len(), served: None, sl: false, env: st1.env });
        assert(g.sview() == (StoreView { st: st1, ..sv0 }));
        lemma_store_ok_decide(k.tok_id, v, sv0, g.sview());
        assert(g.wf(k));
    });
}

/// [TIO-4] A read reply's ticket, carried from the snapshot that records the reply (`CHost::read_snap`) to the getter
/// that hands the value out (`CHost::read_get`); none if the read recorded no reply.
pub tracked struct ReplyTicket {
    pub tracked tk: Option<GhostIPointsTo<nat, Reply>>,
}

/// [TIO-4] The replies recorded and not yet handed out have their records in the history.
pub open spec fn pend_ok(log: Seq<crate::protocol::TiKV::ghost_log::Entry>, pend: IMap<nat, Reply>) -> bool {
    forall|a: nat| #[trigger] pend.dom().contains(a) ==> reply_matched(log, pend[a])
}

/// [TIO-4] The pending replies keep their records as the history grows.
pub proof fn lemma_pend_extends(log: Seq<crate::protocol::TiKV::ghost_log::Entry>, log2: Seq<crate::protocol::TiKV::ghost_log::Entry>, pend: IMap<nat, Reply>)
    requires pend_ok(log, pend), crate::ports::tikv::surface::segments::extends(log, log2),
    ensures pend_ok(log2, pend),
{
    assert forall|a: nat| #[trigger] pend.dom().contains(a) implies reply_matched(log2, pend[a]) by {
        crate::ports::tikv::surface::store::lemma_reply_matched_extends(log, log2, pend[a]);
    }
}

/// [CS-3] A reply is recorded: its record is in the store's history (`reply_matched`). [TIO-4] It is pending until
/// it is handed out: the ticket goes to the hand-over, which crosses the send record (`ghost_store_hand_over`).
pub proof fn ghost_store_reply(tracked inv: &SchedInv, tracked st_half: &GhostVar<StoreSt>, r: Reply, tracked cred: OpenInvariantCredit)
    -> (tracked t: GhostIPointsTo<nat, Reply>)
    requires
        st_half.id() == inv.constant().st_id,
        reply_matched(st_half@.log, r),
    ensures t.id() == inv.constant().pend_id, t.value() == r,
    opens_invariants [ inv.namespace() ]
{
    let k = inv.constant();
    let tracked mut out: Map<nat, GhostIPointsTo<nat, Reply>> = Map::tracked_empty();
    let ghost mut a: nat = 0;
    open_atomic_invariant_in_proof!(cred => inv => g => {
        g.store.agree(st_half);
        a = g.pend_next;
        assert(!g.pend@.dom().contains(a));
        let tracked t = g.pend.insert(a, r);
        g.pend_next = a + 1;
        assert(g.sview() == g.sview());
        assert(g.wf(k));
        out.tracked_insert(a, t);
    });
    out.tracked_remove(a)
}

/// [TIO-4, A24] A reply was handed to a client: it crosses the send record with its reading. A reply the spec observes
/// (`Some(r)`) brings the ticket its recording made, which gives its record in the history (IOMatch's output half);
/// any other reply crosses as `None`. Called by the reply interfaces after the hand-over only
/// (`execute_recorded_c`, `read_get`).
pub proof fn ghost_store_hand_over(tracked inv: &SchedInv, x: crate::ports::tikv::surface::store::Out,
    tracked tk: Option<GhostIPointsTo<nat, Reply>>, tracked cred: OpenInvariantCredit)
    requires
        (x.rep is Some) == (tk is Some),
        tk is Some ==> tk->Some_0.id() == inv.constant().pend_id && tk->Some_0.value() == x.rep->Some_0,
        crate::ports::tikv::surface::store::out_fits(x), // [TIO-4c] the reading fits what crossed
    opens_invariants [ inv.namespace() ]
{
    let rep = x.rep;
    let k = inv.constant();
    open_atomic_invariant_in_proof!(cred => inv => g => {
        let ghost outs0 = g.outs@;
        let ghost log = g.store@.log;
        if rep is Some {
            let tracked t = tk.tracked_unwrap();
            t.agree(&g.pend);
            assert(reply_matched(log, g.pend@[t.key()]));
            g.pend.delete_points_to(t);
        }
        g.outs.cross(seq![x]); // [TIO-4] the reply crossed: what was handed over, with its reading
        crate::protocol::ghost_log_io::lemma_crossed_one(outs0, g.outs@, x);
        crate::ports::tikv::surface::store::lemma_io_out_cross(log, outs0, x);
        assert(g.outs@.take(outs0.len() as int) =~= outs0);
        crate::ports::tikv::surface::segments::lemma_extends_refl(log);
        assert(g.ins@.take(g.ins@.len() as int) =~= g.ins@);
        super::sched_store::lemma_run_push(g.store@.cfg, log, g.ins@, outs0, g.hist, log, g.ins@, g.outs@, None, false, g.store@.env); // [TIO-6] the hand-over's boundary
        g.hist = g.hist.push(super::sched_store::Bound { log: log.len(), ins: g.ins@.len(), outs: g.outs@.len(), served: None, sl: false, env: g.store@.env });
        assert(g.sview() == g.sview());
        assert(g.wf(k));
    });
}

/// [TIO-6] The ticket of the request an executing command was handed: its command is live (its token is `Taken`), so
/// it stands in the receive record (`store_ok`); the ticket names its index there. Taken before the effect, for the
/// history updates that follow it (after the effect the command is no longer live).
pub proof fn ghost_store_served(tracked inv: &SchedInv, tracked tok: &CmdTok, tracked cred: OpenInvariantCredit)
    -> (tracked t: GhostIPointsTo<nat, (nat, Command)>)
    requires
        tok.id() == inv.constant().cmd_id,
        tok.value() is Taken, tok.value()->Taken_0.has_cmd(),
    ensures t.id() == inv.constant().srv_id, t.value().1 == tok.value()->Taken_0.spec_cmd(),
    opens_invariants [ inv.namespace() ]
{
    let k = inv.constant();
    let tracked mut out: Map<nat, GhostIPointsTo<nat, (nat, Command)>> = Map::tracked_empty();
    let ghost mut a: nat = 0;
    open_atomic_invariant_in_proof!(cred => inv => g => {
        let ghost v = g.view(k);
        tok.agree(&g.cmd);
        let ghost cid = tok.key();
        let ghost cmd = tok.value()->Taken_0.spec_cmd();
        assert(v.cmd.dom().contains(cid) && v.cmd[cid] == tok.value());
        assert(live_cmd(v, cid) == Some(cmd));
        assert(g.sview().ins.contains(cmd));
        let ghost u = choose|u: int| 0 <= u < g.ins@.len() && g.ins@[u] == cmd;
        a = g.srv_next;
        assert(!g.srv@.dom().contains(a));
        let tracked t = g.srv.insert(a, (u as nat, cmd));
        g.srv_next = a + 1;
        assert(g.sview() == g.sview());
        assert(g.wf(k));
        out.tracked_insert(a, t);
    });
    out.tracked_remove(a)
}

/// [TIO-6] `ghost_store_decide` for an update that serves a request (the commit's status segment, recorded after the
/// command's effect): the ticket names the request; a first-slice effect's new segments claim only the facts it carries.
pub proof fn ghost_store_decide_for(tracked inv: &SchedInv, tracked st_half: &mut GhostVar<StoreSt>, st1: StoreSt,
    tracked srv: &GhostIPointsTo<nat, (nat, Command)>, tracked cred: OpenInvariantCredit)
    requires
        old(st_half).id() == inv.constant().st_id,
        crate::ports::tikv::surface::segments::extends(old(st_half)@.log, st1.log),
        super::sched_store::st_run_ok(st1), st1.cfg == old(st_half)@.cfg, st1.env == old(st_half)@.env, st1.toks_id == old(st_half)@.toks_id,
        st1.others == old(st_half)@.others, st1.id == old(st_half)@.id,
        forall|u: int| #[trigger] replay(old(st_half)@.log).abort_auth.contains(u) ==> replay(st1.log).abort_auth.contains(u), // [DS-W6] only grows
        forall|t: int, c: int| #[trigger] crate::ports::tikv::surface::compose_bridge::authorized(old(st_half)@.log, t, c) ==> crate::ports::tikv::surface::compose_bridge::authorized(st1.log, t, c),
        forall|t: int, c: int| #[trigger] crate::ports::tikv::surface::couple::decided_at(replay(old(st_half)@.log), t, c) ==> crate::ports::tikv::surface::couple::decided_at(replay(st1.log), t, c),
        replay(st1.log).fence == replay(old(st_half)@.log).fence, replay(st1.log).mins == replay(old(st_half)@.log).mins, replay(st1.log).locks == replay(old(st_half)@.log).locks,
        st1.view == old(st_half)@.view, // [TCH-2] the view moves at the effect alone
        srv.id() == inv.constant().srv_id,
        crate::ports::tikv::surface::run_model::slice_eff(old(st_half)@.env, srv.value().1) ==>
            crate::ports::tikv::surface::run_model::segs_claim(old(st_half)@.cfg, old(st_half)@.log, st1.log, srv.value().1),
        crate::ports::tikv::surface::asks::segs_ask(old(st_half)@.cfg, old(st_half)@.log, st1.log, srv.value().1), // [DS-W3] per request
    ensures st_half.id() == old(st_half).id(), st_half@ == st1,
    opens_invariants [ inv.namespace() ]
{
    let k = inv.constant();
    open_atomic_invariant_in_proof!(cred => inv => g => {
        let ghost v = g.view(k);
        let ghost sv0 = g.sview();
        g.store.agree(st_half);
        srv.agree(&g.srv);
        let ghost u = srv.value().0;
        let ghost sl = crate::ports::tikv::surface::run_model::slice_eff(g.store@.env, srv.value().1);
        assert(g.srv@.dom().contains(srv.key()));
        let ghost log0 = g.store@.log;
        glog_record(&mut g.glog, g.store@, st1);
        g.store.update(st_half, st1);
        lemma_io_out_extends(log0, st1.log, g.outs@);
        lemma_pend_extends(log0, st1.log, g.pend@);
        assert(g.outs@.take(g.outs@.len() as int) =~= g.outs@);
        assert(g.ins@.take(g.ins@.len() as int) =~= g.ins@);
        super::sched_store::lemma_run_push(st1.cfg, log0, g.ins@, g.outs@, g.hist, st1.log, g.ins@, g.outs@, Some(u), sl, st1.env);
        g.hist = g.hist.push(super::sched_store::Bound { log: st1.log.len(), ins: g.ins@.len(), outs: g.outs@.len(), served: Some(u), sl, env: st1.env });
        assert(g.sview() == (StoreView { st: st1, ..sv0 }));
        lemma_store_ok_decide(k.tok_id, v, sv0, g.sview());
        assert(g.wf(k));
    });
}

/// [TIO-6.3] What a state of the atomic invariant gives the run theorem: the store's value is a certified run of the spec
/// and the run so far satisfies `run_inv`. (The rest of `sched_store::cstore_ok` is the run's premises: an empty start,
/// the first slice, the steps' instants.)
pub proof fn lemma_inv_run(k: SchedK, g: SchedGhost)
    requires FinePred::inv(k, g),
    ensures
        super::sched_store::st_run_ok(g.store@),
        super::sched_store::run_inv(g.store@.cfg, g.store@.log, g.ins@, g.outs@, g.hist),
{
}

/// [TCH-5] A status handed to the transaction status cache (the write's finish, `on_write_finished`, with no lock held):
/// it crosses the cache's record. Nothing else of the invariant's value moves.
pub proof fn ghost_cache_cross(tracked inv: &SchedInv, x: (crate::ports::tikv::txn_types::TimeStamp, crate::ports::tikv::txn_types::TimeStamp), tracked cred: OpenInvariantCredit)
    opens_invariants [ inv.namespace() ]
{
    let k = inv.constant();
    open_atomic_invariant_in_proof!(cred => inv => g => {
        let ghost v0 = g.view(k);
        let ghost sv0 = g.sview();
        g.cached.cross(seq![x]);
        assert(g.view(k) == v0 && g.sview() == sv0);
        assert(g.wf(k));
    });
}

/// [TCH-2] What a state of the atomic invariant says of the engine's applied view: it is the view the host was made
/// with, with the recorded batches applied in order — nothing else moved it.
pub proof fn lemma_inv_writes(k: SchedK, g: SchedGhost)
    requires FinePred::inv(k, g),
    ensures g.store@.view == crate::ports::tikv::surface::store::views_after(k.wbase, g.writes@),
{
}

} // verus!
