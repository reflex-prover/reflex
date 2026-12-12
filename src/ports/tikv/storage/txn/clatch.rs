//! [T2-4a] The latches with the slot mutexes real: `Latches` (`latch.rs`) with every slot behind vstd's `RwLock` and
//! the upstream `&self` signatures (`Latches::acquire(&self, ..)`, `release(&self, ..)`), as in TiKV's
//! `Vec<CachePadded<Mutex<Latch>>>`.
//!
//! The abstract value (`LView`, the slots' contents as a sequence) is shared ghost state: every slot's lock holds one
//! half of a ghost variable (`GhostVar<Latch>`) reading the slot's content, the other halves (`GhostVarAuth<Latch>`)
//! are the client's (in its own invariant, `LatchClient`). A critical section on slot `s` is one **step** on the
//! abstract value (`SlotStep`, `valid_step`): the client is told the step and moves its half, so the authorities
//! read the slots at every instant. What the sequential `Latches` took as preconditions of the whole value
//! (`lock_ready`, the owner at the front of a released hash) the client supplies per step (`observe`, `pre_facts`),
//! read off its invariant. Record: docs/ghost-log/tikv/coupling.md §4.11, roadmap §5 T2-4a.

use vstd::prelude::*;
use vstd::rwlock::{RwLock, RwLockPredicate};
use vstd::resource::ghost_var::{GhostVar, GhostVarAuth};
use vstd::resource::Loc;
use vstd::invariant::{OpenInvariantCredit, create_open_invariant_credit};
use vstd::imap::IMap;
use vstd::iset::ISet;
use crate::ports::tikv::surface::views::HashSlice;
use super::latch::{
    Latch, LView, Lock, Toks, hash_set, first_by_hash, remove_first, no_dups, next_power_of_two, lemma_toks_union_dom,
    lemma_push_nodup, lemma_first_push, lemma_first_some_contains, lemma_push_contains, lemma_remove_first,
    lemma_push_front_nodup, lemma_first_push_front, lemma_push_front_contains, lemma_first_none,
};

verus! {

// ---------------------------------------------------------------------------------------------------
// The steps
// ---------------------------------------------------------------------------------------------------

/// What one critical section does to its slot.
pub enum StepKind {
    /// `acquire`: the hash was free; `who` is pushed and owns it (the hash's token leaves the slot).
    Own,
    /// `acquire`: `who` was at the front already (a wake-up); the hash's token leaves the slot, the queue is unchanged.
    Wake,
    /// `acquire`: another command is at the front; `who` is pushed behind it and the call stops.
    Park,
    /// `release`: `who` leaves the front of the hash; a kept hash goes to `keep` (pushed at the front), otherwise the
    /// new front, if any, is `wake`; the hash's token returns to the slot.
    Release { keep: Option<u64>, wake: Option<u64> },
    /// `collect_pending`: `who`, at the front, takes the hash's token; the queue is unchanged.
    Collect,
}

/// One step: on slot `s`, for hash `h` and command `who`, the slot's content before and after.
pub ghost struct SlotStep {
    pub s: int,
    pub h: u64,
    pub who: u64,
    pub kind: StepKind,
    pub before: Latch,
    pub after: Latch,
}

/// The token of `h` left the slot: the domain loses `h`, the other tokens keep their values.
pub open spec fn tok_out(b: Latch, a: Latch, h: u64) -> bool {
    &&& a.toks@.id() == b.toks@.id()
    &&& forall|h2: u64| #[trigger] a.toks@@.dom().contains(h2) == (b.toks@@.dom().contains(h2) && h2 != h)
    &&& forall|h2: u64| h2 != h && b.toks@@.dom().contains(h2) ==> #[trigger] a.toks@@[h2] == b.toks@@[h2]
}

/// The token of `h` returned to the slot: the domain gains `h`, the other tokens keep their values.
pub open spec fn tok_in(b: Latch, a: Latch, h: u64) -> bool {
    &&& a.toks@.id() == b.toks@.id()
    &&& forall|h2: u64| #[trigger] a.toks@@.dom().contains(h2) == (b.toks@@.dom().contains(h2) || h2 == h)
    &&& forall|h2: u64| h2 != h && b.toks@@.dom().contains(h2) ==> #[trigger] a.toks@@[h2] == b.toks@@[h2]
}

/// The right side of a union keeps its values (`combine`: the token moved in reads as it was).
pub proof fn lemma_toks_union_right(a: IMap<u64, HashSlice>, b: IMap<u64, HashSlice>, u: IMap<u64, HashSlice>)
    requires u == a.union_prefer_right(b),
    ensures forall|h: u64| b.dom().contains(h) ==> #[trigger] u[h] == b[h],
{
}

/// The tokens an acquire collected read the slots' values: for every owning step, the hash's token is the slot's.
pub open spec fn toks_of_steps(steps: Seq<SlotStep>, from: int, mine: IMap<u64, HashSlice>) -> bool {
    forall|m: int| from <= m < steps.len() && !((#[trigger] steps[m]).kind is Park) ==>
        mine.dom().contains(steps[m].h) && mine[steps[m].h] == steps[m].before.toks@@[steps[m].h]
}

/// The step's shape: the content after is the content before changed as the kind says.
pub open spec fn valid_step(st: SlotStep) -> bool {
    let b = st.before;
    let a = st.after;
    let h = st.h;
    let who = st.who;
    match st.kind {
        StepKind::Own => {
            &&& first_by_hash(b@, h) is None
            &&& a@ == b@.push((h, who)) && a.collected@ == b.collected@.insert(h) && tok_out(b, a, h)
        },
        StepKind::Wake => {
            &&& first_by_hash(b@, h) == Some(who) && !b.collected@.contains(h)
            &&& a@ == b@ && a.collected@ == b.collected@.insert(h) && tok_out(b, a, h)
        },
        StepKind::Park => {
            &&& first_by_hash(b@, h) is Some && first_by_hash(b@, h) != Some(who) && !b@.contains((h, who))
            &&& a@ == b@.push((h, who)) && a.collected@ == b.collected@ && a.toks@ == b.toks@
        },
        StepKind::Release { keep, wake } => {
            &&& first_by_hash(b@, h) == Some(who) && b.collected@.contains(h)
            &&& (keep is Some ==> !b@.contains((h, keep.unwrap())) && keep.unwrap() != who)
            &&& a@ == (if keep is Some { seq![(h, keep.unwrap())] + remove_first(b@, h) } else { remove_first(b@, h) })
            &&& a.collected@ == b.collected@.remove(h)
            &&& tok_in(b, a, h)
            &&& wake == (if keep is Some { None::<u64> } else { first_by_hash(a@, h) })
        },
        StepKind::Collect => {
            &&& first_by_hash(b@, h) == Some(who) && !b.collected@.contains(h)
            &&& a@ == b@ && a.collected@ == b.collected@.insert(h) && tok_out(b, a, h)
        },
    }
}

/// The kept command of a release step (none for the other kinds).
pub open spec fn step_keep(k: StepKind) -> Option<u64> {
    match k { StepKind::Release { keep, .. } => keep, _ => None }
}

/// The woken command of a release step (none for the other kinds).
pub open spec fn step_wake(k: StepKind) -> Option<u64> {
    match k { StepKind::Release { wake, .. } => wake, _ => None }
}

/// What a step is about to do, for the client's facts before it.
pub enum PreKind {
    /// An `acquire` step for the hash.
    Acq,
    /// A `release` step for the hash; `next`: the command the call keeps latches for, if any (whether or not this hash).
    Rel { next: Option<u64> },
    /// A `collect_pending` step.
    Collect,
}

/// A step about to happen: slot `s`, hash `h`, command `who`.
pub ghost struct StepPre { pub s: int, pub h: u64, pub who: u64, pub kind: PreKind }

/// The facts a step needs of the slot's content before it — the sequential latches' preconditions over the whole
/// value (`lock_ready`; the owner at the front of a released hash; the kept command not queued), per slot.
pub open spec fn pre_facts(p: StepPre, l: Latch) -> bool {
    match p.kind {
        // `who` is queued for the hash only at its front (a wake-up), and then the slot still holds the token
        PreKind::Acq => {
            &&& first_by_hash(l@, p.h) == Some(p.who) ==> !l.collected@.contains(p.h)
            &&& first_by_hash(l@, p.h) != Some(p.who) ==> !l@.contains((p.h, p.who))
        },
        PreKind::Rel { next } => {
            &&& first_by_hash(l@, p.h) == Some(p.who) && l.collected@.contains(p.h)
            &&& next is Some ==> !l@.contains((p.h, next.unwrap())) && next.unwrap() != p.who
        },
        PreKind::Collect => first_by_hash(l@, p.h) == Some(p.who) && !l.collected@.contains(p.h),
    }
}

// ---------------------------------------------------------------------------------------------------
// The slots and the client
// ---------------------------------------------------------------------------------------------------

/// What a slot's lock protects: the latch and the slot's half of its ghost variable.
pub struct SlotCell {
    pub latch: Latch,
    pub half: Tracked<GhostVar<Latch>>,
}

/// The slot lock's invariant: the slot well formed as `LView::wf` says of slot `s`, the half reading the latch.
pub struct SlotPred {
    pub size: usize,
    pub tok_id: Loc,
    pub s: int,
    pub var_id: Loc,
}

impl RwLockPredicate<SlotCell> for SlotPred {
    open spec fn inv(self, c: SlotCell) -> bool {
        &&& no_dups(c.latch@)
        &&& LView::slot_wf(self.size, self.tok_id, self.s, c.latch)
        &&& c.half@.id() == self.var_id
        &&& c.half@@ == c.latch
    }
}

/// The latches, every slot behind its own lock.
pub struct CLatches {
    pub slots: Vec<RwLock<SlotCell, SlotPred>>,
    pub size: usize,
    /// The location of the store's token map (as `Latches::tok_id`).
    pub tok_id: Ghost<Loc>,
    /// The ghost variables' locations, by slot.
    pub var_ids: Ghost<Seq<Loc>>,
    /// An empty token of the store's map (what `empty_toks` duplicates: a fresh command's holdings).
    pub empty: Tracked<Toks>,
}

/// The client of the latches: it keeps the authorities (the other halves) and is told every step, so that it can
/// keep its own invariant over the abstract value — and it supplies, before a step, the facts the step needs of the
/// slot's content (`pre_facts`), which it reads off that invariant.
pub trait LatchClient: Sized {
    /// What a call leaves unchanged of the client (its identity: the invariant it serves, the command's context at
    /// the start, ...), so that the caller reads it back after the call.
    type Frozen;
    spec fn frozen(&self) -> Self::Frozen;

    /// The client is in step with these latches (its authorities are theirs).
    spec fn ok(&self, cl: &CLatches) -> bool;

    /// The steps recorded so far.
    spec fn steps(&self) -> Seq<SlotStep>;

    /// The call the client serves: its command, its lock (as passed to the call), the kind of its steps, and the
    /// index of the lock's hash the next step is on (`acquire`: from the owned count up; `release`: from zero up;
    /// `collect_pending`: the owned count).
    spec fn who(&self) -> u64;
    spec fn lock(&self) -> Lock;
    spec fn mode(&self) -> PreKind;
    spec fn pos(&self) -> int;

    /// The call may take another step (an `acquire` until it parks; a `collect_pending` once).
    spec fn live(&self) -> bool;

    /// The index past the last hash the call steps on (`acquire`: the hashes' count; `release`: the owned count;
    /// `collect_pending`: the owned count plus one).
    spec fn bound(&self) -> int;

    /// Before a step on slot `p.s`: the facts of the slot's content (`half@`).
    proof fn observe(tracked &self, tracked half: &GhostVar<Latch>, cl: &CLatches, p: StepPre, tracked cred: OpenInvariantCredit)
        requires
            self.ok(cl), cl.wf(), 0 <= p.s < cl.size, p.s == LView::slot_of_size(cl.size, p.h),
            half.id() == cl.var_ids@[p.s],
            self.live(), p.who == self.who(), p.kind == self.mode(),
            0 <= self.pos() < self.bound(), self.bound() <= self.lock().hashes().len(), p.h == self.lock().hashes()[self.pos()],
        ensures pre_facts(p, half@),
        opens_invariants any;

    /// A step on slot `st.s`: the half moves to the content after; the client's authority with it.
    proof fn step(tracked &mut self, tracked half: &mut GhostVar<Latch>, cl: &CLatches, st: SlotStep, tracked cred: OpenInvariantCredit)
        requires
            old(self).ok(cl), cl.wf(), 0 <= st.s < cl.size, st.s == LView::slot_of_size(cl.size, st.h),
            old(half).id() == cl.var_ids@[st.s], st.before == old(half)@,
            valid_step(st), no_dups(st.after@), LView::slot_wf(cl.size, cl.tok_id@, st.s, st.after),
            old(self).live(), st.who == old(self).who(), kind_in_mode(old(self).mode(), st.kind),
            0 <= old(self).pos() < old(self).bound(), old(self).bound() <= old(self).lock().hashes().len(),
            st.h == old(self).lock().hashes()[old(self).pos()],
        ensures
            self.ok(cl), half.id() == old(half).id(), half@ == st.after,
            self.steps() == old(self).steps().push(st),
            self.who() == old(self).who(), self.lock() == old(self).lock(), self.mode() == old(self).mode(),
            self.bound() == old(self).bound(), self.pos() == old(self).pos() + 1,
            self.live() == kind_continues(old(self).mode(), st.kind),
            self.frozen() == old(self).frozen(),
        opens_invariants any;
}

/// Whether a call of the given kind goes on after a step of the given kind: an acquire until it parks, a release
/// throughout, a collect once.
pub open spec fn kind_continues(m: PreKind, k: StepKind) -> bool {
    match m {
        PreKind::Acq => !(k is Park),
        PreKind::Rel { next } => true,
        PreKind::Collect => false,
    }
}

/// The step kinds a call of the given kind takes.
pub open spec fn kind_in_mode(m: PreKind, k: StepKind) -> bool {
    match m {
        PreKind::Acq => k is Own || k is Wake || k is Park,
        PreKind::Rel { next } => k is Release && (step_keep(k) is None || step_keep(k) == next),
        PreKind::Collect => k is Collect,
    }
}

// ---------------------------------------------------------------------------------------------------
// The steps on the abstract value
// ---------------------------------------------------------------------------------------------------

/// A step keeps its slot well formed.
pub proof fn lemma_step_slot_wf(size: usize, tok_id: Loc, st: SlotStep)
    requires
        valid_step(st), st.s == LView::slot_of_size(size, st.h),
        no_dups(st.before@), LView::slot_wf(size, tok_id, st.s, st.before),
    ensures no_dups(st.after@), LView::slot_wf(size, tok_id, st.s, st.after),
{
    let b = st.before;
    let a = st.after;
    let h = st.h;
    let who = st.who;
    let s = st.s;
    // the token domain: the slot's hashes not collected
    assert forall|h2: u64| #[trigger] b.toks@@.dom().contains(h2) == (LView::slot_of_size(size, h2) == s && !b.collected@.contains(h2)) by {}
    match st.kind {
        StepKind::Own => {
            lemma_first_none(b@, h);
            lemma_push_nodup(b@, (h, who));
            assert forall|h2: u64| #[trigger] a.collected@.contains(h2) implies
                LView::slot_of_size(size, h2) == s && first_by_hash(a@, h2) is Some by {
                lemma_first_push(b@, (h, who), h2);
            }
        },
        StepKind::Wake | StepKind::Collect => {
            assert forall|h2: u64| #[trigger] a.collected@.contains(h2) implies
                LView::slot_of_size(size, h2) == s && first_by_hash(a@, h2) is Some by {}
        },
        StepKind::Park => {
            lemma_push_nodup(b@, (h, who));
            assert forall|h2: u64| #[trigger] a.collected@.contains(h2) implies
                LView::slot_of_size(size, h2) == s && first_by_hash(a@, h2) is Some by {
                lemma_first_push(b@, (h, who), h2);
            }
        },
        StepKind::Release { keep, wake } => {
            lemma_remove_first(b@, h);
            let q1 = remove_first(b@, h);
            if keep is Some {
                let next = keep.unwrap();
                assert(!q1.contains((h, next)));
                lemma_push_front_nodup(q1, (h, next));
            }
            assert forall|h2: u64| #[trigger] a.collected@.contains(h2) implies
                LView::slot_of_size(size, h2) == s && first_by_hash(a@, h2) is Some by {
                assert(h2 != h);
                assert(first_by_hash(q1, h2) == first_by_hash(b@, h2));
                if keep is Some { lemma_first_push_front(q1, (h, keep.unwrap()), h2); }
            }
        },
    }
    assert(a.toks@@.dom() =~= ISet::new(|h2: u64| LView::slot_of_size(size, h2) == s && !a.collected@.contains(h2)));
}

/// A step on slot `s` of a well-formed value: the value after is well formed; the other hashes read as before; the
/// step's hash reads as its kind says.
pub proof fn lemma_step_view(v0: LView, v1: LView, st: SlotStep)
    requires
        v0.wf(), valid_step(st), 0 <= st.s < v0.size, st.s == v0.slot_of(st.h), v0.slots[st.s] == st.before,
        v1.slots == v0.slots.update(st.s, st.after), v1.size == v0.size, v1.tok_id == v0.tok_id,
    ensures
        v1.wf(),
        forall|h2: u64| h2 != st.h ==> #[trigger] v1.owner(h2) == v0.owner(h2),
        forall|h2: u64, c: u64| h2 != st.h ==> #[trigger] v1.queued(h2, c) == v0.queued(h2, c),
        forall|h2: u64| h2 != st.h ==> #[trigger] v1.collected(h2) == v0.collected(h2),
        forall|h2: u64| #[trigger] v1.slot_of(h2) == v0.slot_of(h2),
        v0.queue(st.h) == st.before@, v1.queue(st.h) == st.after@,
        v0.collected(st.h) == st.before.collected@.contains(st.h), v1.collected(st.h) == st.after.collected@.contains(st.h),
        match st.kind {
            StepKind::Own => {
                &&& v0.owner(st.h) is None && v1.owner(st.h) == Some(st.who)
                &&& forall|c: u64| #[trigger] v1.queued(st.h, c) == (v0.queued(st.h, c) || c == st.who)
                &&& !v0.collected(st.h) && v1.collected(st.h)
                &&& forall|c: u64| !(#[trigger] v0.queued(st.h, c))
            },
            StepKind::Wake | StepKind::Collect => {
                &&& v0.owner(st.h) == Some(st.who) && v1.owner(st.h) == Some(st.who)
                &&& forall|c: u64| #[trigger] v1.queued(st.h, c) == v0.queued(st.h, c)
                &&& !v0.collected(st.h) && v1.collected(st.h)
            },
            StepKind::Park => {
                &&& v0.owner(st.h) is Some && v0.owner(st.h) != Some(st.who) && v1.owner(st.h) == v0.owner(st.h)
                &&& !v0.queued(st.h, st.who)
                &&& forall|c: u64| #[trigger] v1.queued(st.h, c) == (v0.queued(st.h, c) || c == st.who)
                &&& v1.collected(st.h) == v0.collected(st.h)
            },
            StepKind::Release { keep, wake } => {
                &&& v0.owner(st.h) == Some(st.who) && v0.collected(st.h) && !v1.collected(st.h)
                &&& (keep is Some ==> {
                    &&& !v0.queued(st.h, keep.unwrap()) && keep.unwrap() != st.who
                    &&& v1.owner(st.h) == keep
                    &&& forall|c: u64| #[trigger] v1.queued(st.h, c) == ((v0.queued(st.h, c) && c != st.who) || c == keep.unwrap())
                })
                &&& (keep is None ==> {
                    &&& v1.owner(st.h) == wake
                    &&& forall|c: u64| #[trigger] v1.queued(st.h, c) == (v0.queued(st.h, c) && c != st.who)
                    &&& (wake is Some ==> v1.queued(st.h, wake.unwrap()))
                    &&& (wake is None ==> forall|c: u64| !(#[trigger] v1.queued(st.h, c)))
                })
            },
        },
{
    let b = st.before;
    let a = st.after;
    let h = st.h;
    let who = st.who;
    let s = st.s;
    v0.lemma_slot_wf_at(s);
    lemma_step_slot_wf(v0.size, v0.tok_id, st);
    LView::lemma_slot_update(v0, v1, s, a);
    LView::lemma_slot_wf_update(v0, v1, s, a);
    v0.lemma_slot_of(h);
    // the other hashes: those of other slots are untouched; those of this slot read the same queue, changed only
    // at entries of hash `h`
    assert forall|h2: u64| h2 != h implies #[trigger] v1.owner(h2) == v0.owner(h2) by {
        if v0.slot_of(h2) == s {
            assert(v1.queue(h2) == a@ && v0.queue(h2) == b@);
            match st.kind {
                StepKind::Own | StepKind::Park => { lemma_first_push(b@, (h, who), h2); },
                StepKind::Wake | StepKind::Collect => {},
                StepKind::Release { keep, wake } => {
                    lemma_remove_first(b@, h);
                    if keep is Some { lemma_first_push_front(remove_first(b@, h), (h, keep.unwrap()), h2); }
                },
            }
        }
    }
    assert forall|h2: u64, c: u64| h2 != h implies #[trigger] v1.queued(h2, c) == v0.queued(h2, c) by {
        if v0.slot_of(h2) == s {
            assert(v1.queue(h2) == a@ && v0.queue(h2) == b@);
            match st.kind {
                StepKind::Own | StepKind::Park => { lemma_push_contains(b@, (h, who)); },
                StepKind::Wake | StepKind::Collect => {},
                StepKind::Release { keep, wake } => {
                    lemma_remove_first(b@, h);
                    if keep is Some { lemma_push_front_contains(remove_first(b@, h), (h, keep.unwrap())); }
                },
            }
        }
    }
    // the step's hash
    assert(v0.queue(h) == b@ && v1.queue(h) == a@);
    match st.kind {
        StepKind::Own => {
            lemma_first_none(b@, h);
            lemma_first_push(b@, (h, who), h);
            lemma_push_contains(b@, (h, who));
        },
        StepKind::Wake | StepKind::Collect => {},
        StepKind::Park => {
            lemma_first_push(b@, (h, who), h);
            lemma_push_contains(b@, (h, who));
        },
        StepKind::Release { keep, wake } => {
            lemma_remove_first(b@, h);
            let q1 = remove_first(b@, h);
            if keep is Some {
                let next = keep.unwrap();
                lemma_first_push_front(q1, (h, next), h);
                lemma_push_front_contains(q1, (h, next));
                assert forall|c: u64| #[trigger] v1.queued(h, c) == ((v0.queued(h, c) && c != who) || c == next) by {
                    assert(v1.queued(h, c) == (q1.contains((h, c)) || c == next));
                    if q1.contains((h, c)) { assert(b@.contains((h, c)) && first_by_hash(b@, h) != Some(c)); }
                    if b@.contains((h, c)) && c != who { assert(q1.contains((h, c))); }
                }
            } else {
                assert forall|c: u64| #[trigger] v1.queued(h, c) == (v0.queued(h, c) && c != who) by {
                    if q1.contains((h, c)) { assert(b@.contains((h, c)) && first_by_hash(b@, h) != Some(c)); }
                    if b@.contains((h, c)) && c != who { assert(q1.contains((h, c))); }
                }
                if wake is Some {
                    lemma_first_some_contains(q1, h);
                } else {
                    lemma_first_none(q1, h);
                }
            }
        },
    }
}

/// `lock_ok`'s facts of a command survive a step by another command that does not hand it a kept hash: its owned
/// hashes stay at its front and collected, its later hashes stay unqueued for it; `lock_ready` survives; at its
/// pending hash, being queued or not survives, its own front with its collected flag survives, and if it becomes the
/// front (the owner ahead of it released) the token is in the slot.
pub proof fn lemma_step_keeps_others(v0: LView, v1: LView, st: SlotStep, lock: Lock, who: u64)
    requires
        v0.wf(), valid_step(st), 0 <= st.s < v0.size, st.s == v0.slot_of(st.h), v0.slots[st.s] == st.before,
        v1.slots == v0.slots.update(st.s, st.after), v1.size == v0.size, v1.tok_id == v0.tok_id,
        lock.wf(), st.who != who, step_keep(st.kind) != Some(who),
        v0.lock_ok(lock, who),
    ensures
        v1.lock_ok(lock, who),
        v0.lock_ready(lock, who) ==> v1.lock_ready(lock, who),
        lock.owned_count < lock.hashes().len() ==> {
            let hn = lock.hashes()[lock.owned_count as int];
            &&& v1.queued(hn, who) == v0.queued(hn, who)
            &&& (v0.owner(hn) == Some(who) ==> v1.owner(hn) == Some(who) && v1.collected(hn) == v0.collected(hn))
            &&& (v0.owner(hn) != Some(who) && v1.owner(hn) == Some(who) ==> !v1.collected(hn))
        },
{
    lemma_step_view(v0, v1, st);
    let h = st.h;
    // the owned hashes: `who` at the front is nobody else's step to change (an owner's release step is `who`'s own)
    assert forall|j: int| 0 <= j < lock.owned_count implies v1.owner(#[trigger] lock.hashes()[j]) == Some(who) by {
        if lock.hashes()[j] == h {
            match st.kind {
                StepKind::Own => { assert(v0.owner(h) is None); },
                StepKind::Wake | StepKind::Collect => { assert(v0.owner(h) == Some(st.who)); },
                StepKind::Park => {},
                StepKind::Release { keep, wake } => { assert(v0.owner(h) == Some(st.who)); },
            }
        }
    }
    assert forall|j: int| 0 <= j < lock.owned_count implies v1.collected(#[trigger] lock.hashes()[j]) by {
        if lock.hashes()[j] == h {
            match st.kind {
                StepKind::Own => { assert(v0.owner(h) is None); },
                StepKind::Wake | StepKind::Collect => { assert(v0.owner(h) == Some(st.who)); },
                StepKind::Park => {},
                StepKind::Release { keep, wake } => { assert(v0.owner(h) == Some(st.who)); },
            }
        }
    }
    assert forall|j: int| lock.owned_count < j < lock.hashes().len() implies !v1.queued(#[trigger] lock.hashes()[j], who) by {
        if lock.hashes()[j] == h {
            match st.kind {
                StepKind::Own | StepKind::Park => { assert(v1.queued(h, who) == (v0.queued(h, who) || who == st.who)); },
                StepKind::Wake | StepKind::Collect => {},
                StepKind::Release { keep, wake } => {
                    if keep is Some { assert(v1.queued(h, who) == ((v0.queued(h, who) && who != st.who) || who == keep.unwrap())); }
                },
            }
        }
    }
    if lock.owned_count < lock.hashes().len() {
        let hn = lock.hashes()[lock.owned_count as int];
        if hn == h {
            match st.kind {
                StepKind::Own => {
                    assert(!v0.queued(h, who));
                    assert(v1.queued(h, who) == (v0.queued(h, who) || who == st.who));
                    assert(v1.owner(h) == Some(st.who));
                },
                StepKind::Park => {
                    assert(v1.queued(h, who) == (v0.queued(h, who) || who == st.who));
                    assert(v1.owner(h) == v0.owner(h));
                },
                StepKind::Wake | StepKind::Collect => {
                    assert(v0.owner(h) == Some(st.who));
                },
                StepKind::Release { keep, wake } => {
                    assert(v0.owner(h) == Some(st.who));
                    if keep is Some {
                        assert(v1.queued(h, who) == ((v0.queued(h, who) && who != st.who) || who == keep.unwrap()));
                        assert(v1.owner(h) == keep);
                    } else {
                        assert(v1.queued(h, who) == (v0.queued(h, who) && who != st.who));
                        // the new front, if `who`: the token is back in the slot (not collected)
                        if v1.owner(h) == Some(who) { assert(!v1.collected(h)); }
                    }
                },
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------------
// The abstract value of the authorities
// ---------------------------------------------------------------------------------------------------

impl CLatches {
    pub open spec fn wf(&self) -> bool {
        &&& self.size > 0
        &&& self.slots@.len() == self.size
        &&& self.var_ids@.len() == self.size
        &&& forall|s: int| 0 <= s < self.size ==>
            (#[trigger] self.slots@[s]).pred() == (SlotPred { size: self.size, tok_id: self.tok_id@, s, var_id: self.var_ids@[s] })
        &&& self.empty@.id() == self.tok_id@ && self.empty@@ == IMap::<u64, HashSlice>::empty()
    }

    /// An empty token map of this store (the start of a command's holdings; as `Latches::empty_toks`).
    pub fn empty_toks(&self) -> (r: Tracked<Toks>)
        requires self.wf(),
        ensures r@.id() == self.tok_id@, r@@ == IMap::<u64, HashSlice>::empty(),
    {
        let tracked e = self.empty.borrow().empty();
        Tracked(e)
    }

    /// The slot of a hash.
    pub open spec fn slot_of(&self, h: u64) -> int { LView::slot_of_size(self.size, h) }

    /// The authorities are these latches': one per slot, at the slot's location.
    pub open spec fn auths_ok(&self, auths: Map<int, GhostVarAuth<Latch>>) -> bool {
        &&& forall|s: int| 0 <= s < self.size ==> #[trigger] auths.dom().contains(s)
        &&& forall|s: int| 0 <= s < self.size ==> (#[trigger] auths[s]).id() == self.var_ids@[s]
    }

    /// The abstract value the authorities read.
    pub open spec fn abs(&self, auths: Map<int, GhostVarAuth<Latch>>) -> LView {
        LView { slots: Seq::new(self.size as nat, |s: int| auths[s]@), size: self.size, tok_id: self.tok_id@ }
    }

    /// One authority updated: the abstract value's slot updated.
    pub proof fn lemma_abs_update(&self, auths0: Map<int, GhostVarAuth<Latch>>, auths1: Map<int, GhostVarAuth<Latch>>, s: int, a: GhostVarAuth<Latch>)
        requires self.wf(), self.auths_ok(auths0), 0 <= s < self.size, auths1 == auths0.insert(s, a), a.id() == auths0[s].id(),
        ensures
            self.auths_ok(auths1),
            self.abs(auths1).slots == self.abs(auths0).slots.update(s, a@),
            self.abs(auths1).size == self.abs(auths0).size, self.abs(auths1).tok_id == self.abs(auths0).tok_id,
            self.abs(auths0).slots[s] == auths0[s]@,
    {
        assert(auths1.dom() == auths0.dom().insert(s));
        assert forall|s2: int| 0 <= s2 < self.size implies #[trigger] auths1.dom().contains(s2) by {
            assert(auths0.dom().contains(s2));
        }
        assert forall|s2: int| 0 <= s2 < self.size implies (#[trigger] auths1[s2]).id() == self.var_ids@[s2] by {
            if s2 == s { assert(auths1[s2] == a); } else { assert(auths1[s2] == auths0[s2]); }
        }
        assert(self.abs(auths1).slots =~= self.abs(auths0).slots.update(s, a@));
    }

    /// The slot index of a hash (`lock_latch`'s computation).
    fn slot_index(&self, hash: u64) -> (r: usize)
        requires self.wf(),
        ensures r == self.slot_of(hash), r < self.size,
    {
        proof { LView::lemma_slot_of_size(self.size, hash); }
        (hash as usize) & (self.size - 1)
    }

    /// Creates the latches (the size rounded up to a power of two) and their authorities, every slot's queue empty
    /// and nothing collected.
    /// [port, T2-4a, T9-ghost] the store's token map comes in as a ghost argument (as `Latches::new`); the
    /// authorities go out to the client
    pub fn new(size: usize, Tracked(all): Tracked<Toks>) -> (r: (CLatches, Tracked<Map<int, GhostVarAuth<Latch>>>))
        requires size > 0, all@.dom() == ISet::<u64>::full(),
        ensures
            r.0.wf(), r.0.tok_id@ == all.id(), r.0.auths_ok(r.1@),
            forall|s: int| 0 <= s < r.0.size ==>
                (#[trigger] r.1@[s])@@ == Seq::<(u64, u64)>::empty() && r.1@[s]@.collected@ == Set::<u64>::empty(),
            // the authorities' value is well formed (each slot: its tokens, nothing collected)
            forall|s: int| 0 <= s < r.0.size ==> LView::slot_wf(r.0.size, r.0.tok_id@, s, (#[trigger] r.1@[s])@),
            r.0.abs(r.1@).wf(),
    {
        let size = next_power_of_two(size);
        let ghost tok_id = all.id();
        let tracked mut all = all;
        let tracked empty = all.empty();
        let tracked mut auths: Map<int, GhostVarAuth<Latch>> = Map::tracked_empty();
        let ghost mut var_ids: Seq<Loc> = Seq::empty();
        let mut slots: Vec<RwLock<SlotCell, SlotPred>> = Vec::with_capacity(size);
        let mut i: usize = 0;
        while i < size
            invariant
                i <= size, slots@.len() == i, var_ids.len() == i, all.id() == tok_id,
                ISet::new(|h: u64| LView::slot_of_size(size, h) >= i) <= all@.dom(),
                forall|s: int| 0 <= s < i ==> (#[trigger] slots@[s]).pred() == (SlotPred { size, tok_id, s, var_id: var_ids[s] }),
                forall|s: int| 0 <= s < i ==> #[trigger] auths.dom().contains(s),
                forall|s: int| 0 <= s < i ==> (#[trigger] auths[s]).id() == var_ids[s],
                forall|s: int| 0 <= s < i ==> (#[trigger] auths[s])@@ == Seq::<(u64, u64)>::empty() && auths[s]@.collected@ == Set::<u64>::empty(),
                forall|s: int| 0 <= s < i ==> LView::slot_wf(size, tok_id, s, (#[trigger] auths[s])@),
            decreases size - i,
        {
            let ghost mine_set = ISet::new(|h: u64| LView::slot_of_size(size, h) == i);
            proof {
                assert forall|h: u64| #[trigger] mine_set.contains(h) implies all@.dom().contains(h) by {
                    assert(ISet::new(|h: u64| LView::slot_of_size(size, h) >= i).contains(h));
                }
            }
            let tracked part = all.split(mine_set);
            let latch = Latch::new(Tracked(part));
            let tracked (auth, var) = GhostVarAuth::<Latch>::new(latch);
            let ghost pred = SlotPred { size, tok_id, s: i as int, var_id: var.id() };
            let ghost auths0 = auths;
            let ghost var_ids0 = var_ids;
            let ghost auth_v = auth;
            proof {
                assert(latch.toks@@.dom() =~= ISet::new(|h: u64| LView::slot_of_size(size, h) == i as int && !latch.collected@.contains(h)));
                assert(LView::slot_wf(size, tok_id, i as int, latch));
                auths.tracked_insert(i as int, auth);
                var_ids = var_ids.push(var.id());
                assert(auths == auths0.insert(i as int, auth_v));
                assert(auths.dom() == auths0.dom().insert(i as int));
                assert forall|s: int| 0 <= s < i + 1 implies #[trigger] auths.dom().contains(s) by {
                    if s != i { assert(auths0.dom().contains(s)); }
                }
                assert forall|s: int| 0 <= s < i + 1 implies (#[trigger] auths[s]).id() == var_ids[s] by {
                    if s == i { assert(auths[s] == auth_v); assert(var_ids[s] == var.id()); }
                    else { assert(auths[s] == auths0[s]); assert(var_ids[s] == var_ids0[s]); }
                }
                assert forall|s: int| 0 <= s < i + 1 implies (#[trigger] auths[s])@@ == Seq::<(u64, u64)>::empty() && auths[s]@.collected@ == Set::<u64>::empty() by {
                    if s == i { assert(auths[s] == auth_v); } else { assert(auths[s] == auths0[s]); }
                }
                assert forall|s: int| 0 <= s < i + 1 implies LView::slot_wf(size, tok_id, s, (#[trigger] auths[s])@) by {
                    if s == i { assert(auths[s] == auth_v); } else { assert(auths[s] == auths0[s]); }
                }
                let next_set = ISet::new(|h: u64| LView::slot_of_size(size, h) >= i + 1);
                assert forall|h: u64| #[trigger] next_set.contains(h) implies all@.dom().contains(h) by {
                    assert(ISet::new(|h: u64| LView::slot_of_size(size, h) >= i).contains(h));
                    assert(!mine_set.contains(h));
                }
            }
            slots.push(RwLock::new(SlotCell { latch, half: Tracked(var) }, Ghost(pred)));
            i += 1;
        }
        let r = CLatches { slots, size, tok_id: Ghost(tok_id), var_ids: Ghost(var_ids), empty: Tracked(empty) };
        proof {
            let v = r.abs(auths);
            assert forall|s: int| 0 <= s < v.slots.len() implies no_dups(#[trigger] v.slots[s]@) by {}
            assert forall|s: int| 0 <= s < v.slots.len() implies #[trigger] LView::slot_wf(v.size, v.tok_id, s, v.slots[s]) by {}
        }
        (r, Tracked(auths))
    }

    /// Tries to acquire the latches specified by the `lock` for command with ID `who` (as `Latches::acquire`, slot by
    /// slot under the slot's lock): `who` is pushed onto the queue of each hash in turn until one is fronted by
    /// another command. Returns true if all the latches are acquired.
    /// [port, T2-4a, T9-ghost] `mine`: the tokens `who` holds; `c`: the client, told every step
    pub fn acquire<C: LatchClient>(&self, lock: &mut Lock, who: u64, Tracked(mine): Tracked<&mut Toks>, Tracked(c): Tracked<&mut C>) -> (r: bool)
        requires
            self.wf(), old(lock).wf(), old(mine).id() == self.tok_id@, old(mine)@.dom() == hash_set(old(lock).owned()),
            old(c).ok(self), old(c).who() == who, old(c).lock() == *old(lock), old(c).mode() == PreKind::Acq,
            old(c).pos() == old(lock).owned_count, old(c).live(), old(c).bound() == old(lock).hashes().len(),
        ensures
            c.ok(self), c.who() == who, c.lock() == *old(lock), c.mode() == PreKind::Acq, c.live() == r, c.bound() == old(c).bound(),
            c.frozen() == old(c).frozen(),
            c.pos() == old(lock).owned_count + (c.steps().len() - old(c).steps().len()),
            lock.wf(), lock.required_hashes == old(lock).required_hashes, old(lock).owned_count <= lock.owned_count,
            r == (lock.owned_count == lock.hashes().len()),
            mine.id() == old(mine).id(), mine@.dom() == hash_set(lock.owned()),
            forall|h: u64| old(mine)@.dom().contains(h) ==> #[trigger] mine@[h] == old(mine)@[h],
            acq_steps(old(c).steps(), c.steps(), *old(lock), lock.owned_count as int, who, r),
            toks_of_steps(c.steps(), old(c).steps().len() as int, mine@),
    {
        let ghost l0 = *lock;
        let ghost m0 = mine@;
        let ghost steps0 = c.steps();
        let mut acquired_count: usize = 0;
        let mut broke = false;
        proof { assert(l0.owned() == l0.hashes().take(l0.owned_count as int)); }
        // [port, T-slice, T3] `for &key_hash in &lock.required_hashes[lock.owned_count..] { .. break; }` as an index
        // loop whose condition carries the break
        let mut i: usize = lock.owned_count;
        while i < lock.required_hashes.len() && !broke
            invariant
                self.wf(), *lock == l0, l0.wf(), c.ok(self),
                c.who() == who, c.lock() == l0, c.mode() == PreKind::Acq, c.pos() == i + (if broke { 1int } else { 0int }), c.live() == !broke,
                c.bound() == l0.hashes().len(), c.frozen() == old(c).frozen(),
                l0.owned_count <= i <= l0.hashes().len(), i == l0.owned_count + acquired_count,
                mine.id() == self.tok_id@, mine@.dom() == hash_set(l0.hashes().take(i as int)),
                m0.dom() == hash_set(l0.owned()),
                forall|h: u64| m0.dom().contains(h) ==> #[trigger] mine@[h] == m0[h],
                acq_steps(steps0, c.steps(), l0, i as int, who, !broke),
                toks_of_steps(c.steps(), steps0.len() as int, mine@),
            decreases l0.hashes().len() - i + (if broke { 0int } else { 1int }),
        {
            let key_hash = lock.required_hashes[i];
            let idx = self.slot_index(key_hash);
            let ghost s = idx as int;
            // the slot's lock (`lock_latch`): the content and the half out, back at the end
            let (cell, handle) = self.slots[idx].acquire_write();
            let SlotCell { latch: mut latch, half: Tracked(mut half) } = cell;
            let ghost before = latch;
            let tracked cred1 = create_open_invariant_credit();
            let tracked cred2 = create_open_invariant_credit();
            proof {
                assert(self.slots@[s].pred() == (SlotPred { size: self.size, tok_id: self.tok_id@, s, var_id: self.var_ids@[s] }));
                c.observe(&half, self, StepPre { s, h: key_hash, who, kind: PreKind::Acq }, cred1);
            }
            let ghost q = before@;
            let ghost c0 = before.collected@;
            let ghost steps_before = c.steps();
            let ghost m_before = mine@;
            let ghost mut tv = IMap::<u64, HashSlice>::empty();
            let ghost mut kind = StepKind::Park;
            let ghost mut collected_now = false;
            match latch.get_first_req_by_hash(key_hash) {
                Some(cid) => {
                    if cid == who {
                        proof {
                            // a wake-up: `who` is at the front, the slot still holds the token
                            assert(!c0.contains(key_hash));
                            assert(LView::slot_wf(self.size, self.tok_id@, s, before));
                            assert(before.toks@@.dom().contains(key_hash));
                            let tracked t = latch.toks.borrow_mut().split(ISet::empty().insert(key_hash));
                            tv = t@;
                            mine.combine(t);
                            lemma_toks_union_dom(m_before, tv, mine@);
                            collected_now = true;
                            kind = StepKind::Wake;
                        }
                        latch.collected = Ghost(c0.insert(key_hash));
                        acquired_count += 1;
                    } else {
                        latch.wait_for_wake(key_hash, who);
                        broke = true;
                    }
                }
                None => {
                    proof {
                        // the hash is free: nobody holds its token
                        assert(LView::slot_wf(self.size, self.tok_id@, s, before));
                        assert(!c0.contains(key_hash));
                        assert(before.toks@@.dom().contains(key_hash));
                        let tracked t = latch.toks.borrow_mut().split(ISet::empty().insert(key_hash));
                        tv = t@;
                        mine.combine(t);
                        lemma_toks_union_dom(m_before, tv, mine@);
                        collected_now = true;
                        kind = StepKind::Own;
                    }
                    latch.collected = Ghost(c0.insert(key_hash));
                    latch.wait_for_wake(key_hash, who);
                    acquired_count += 1;
                }
            }
            let ghost st = SlotStep { s, h: key_hash, who, kind, before, after: latch };
            proof {
                // the step's shape: the token moved out (the split's domains and values)
                if collected_now {
                    assert forall|h2: u64| #[trigger] latch.toks@@.dom().contains(h2) == (before.toks@@.dom().contains(h2) && h2 != key_hash) by {}
                    assert forall|h2: u64| h2 != key_hash && before.toks@@.dom().contains(h2) implies #[trigger] latch.toks@@[h2] == before.toks@@[h2] by {
                        lemma_toks_union_dom(latch.toks@@, tv, before.toks@@);
                    }
                }
                assert(valid_step(st));
                lemma_step_slot_wf(self.size, self.tok_id@, st);
                c.step(&mut half, self, st, cred2);
                // the tokens held: those of the scanned prefix; the old ones keep their values (the new one's hash is
                // above every owned hash)
                let ni = i + (if collected_now { 1int } else { 0int });
                assert forall|h: u64| #[trigger] mine@.dom().contains(h) == hash_set(l0.hashes().take(ni)).contains(h) by {
                    LView::lemma_take_push_contains(l0.hashes(), i as int, h);
                    if collected_now {
                        assert(mine@.dom().contains(h) == (m_before.dom().contains(h) || tv.dom().contains(h)));
                    }
                }
                assert(mine@.dom() =~= hash_set(l0.hashes().take(ni)));
                assert forall|h: u64| m0.dom().contains(h) implies #[trigger] mine@[h] == m0[h] by {
                    if collected_now {
                        let j = choose|j: int| 0 <= j < l0.owned().len() && l0.owned()[j] == h;
                        assert(l0.hashes()[j] == h);
                        assert(l0.hashes()[j] < l0.hashes()[i as int]);
                        assert(!tv.dom().contains(h));
                        assert(mine@[h] == m_before[h]);
                    }
                }
                // the steps: one more, for this hash
                assert(c.steps() == steps_before.push(st));
                let ni2 = i + (if broke { 0int } else { 1int });
                assert forall|m: int| steps0.len() <= m < c.steps().len() implies acq_step_ok(#[trigger] c.steps()[m], l0, m - steps0.len(), who) by {
                    if m < steps_before.len() { assert(c.steps()[m] == steps_before[m]); } else { assert(c.steps()[m] == st); }
                }
                assert forall|m: int| steps0.len() <= m < steps0.len() + (ni2 - l0.owned_count) implies
                    (#[trigger] c.steps()[m]).kind is Own || c.steps()[m].kind is Wake by {
                    if m < steps_before.len() { assert(c.steps()[m] == steps_before[m]); } else { assert(c.steps()[m] == st); }
                }
                assert(acq_steps(steps0, c.steps(), l0, ni2, who, !broke));
                // the tokens read the slots': this step's (the split keeps the value, the combine prefers it), the
                // earlier ones' untouched (their hashes are below this one)
                if collected_now {
                    lemma_toks_union_right(m_before, tv, mine@);
                    assert(tv[key_hash] == before.toks@@[key_hash]);
                }
                assert forall|m: int| steps0.len() <= m < c.steps().len() && !((#[trigger] c.steps()[m]).kind is Park) implies
                    mine@.dom().contains(c.steps()[m].h) && mine@[c.steps()[m].h] == c.steps()[m].before.toks@@[c.steps()[m].h] by {
                    if m < steps_before.len() {
                        assert(c.steps()[m] == steps_before[m]);
                        let hm = steps_before[m].h;
                        assert(m_before.dom().contains(hm) && m_before[hm] == steps_before[m].before.toks@@[hm]);
                        if collected_now {
                            // an earlier hash: not this one (the hashes scanned are increasing)
                            assert(hm == l0.hashes()[l0.owned_count + (m - steps0.len())]);
                            assert(hm < key_hash);
                            lemma_toks_union_dom(m_before, tv, mine@);
                        }
                    } else {
                        assert(c.steps()[m] == st);
                    }
                }
            }
            handle.release_write(SlotCell { latch, half: Tracked(half) });
            if !broke {
                i += 1;
            }
        }
        lock.owned_count += acquired_count;
        let r = lock.acquired();
        proof {
            if r { assert(lock.owned_count == l0.hashes().len()); } else { assert(broke); }
            assert(lock.owned() == l0.hashes().take(i as int));
        }
        r
    }

    /// [T2-3b] A woken command whose deadline has passed takes the pending hash as owned without re-acquiring
    /// (as `Latches::collect_pending`, under the slot's lock): the token of that hash moves to the command; the
    /// queue does not change.
    pub fn collect_pending<C: LatchClient>(&self, lock: &Lock, who: u64, Tracked(mine): Tracked<&mut Toks>, Tracked(c): Tracked<&mut C>)
        requires
            self.wf(), lock.wf(), lock.owned_count < lock.hashes().len(),
            old(mine).id() == self.tok_id@, old(mine)@.dom() == hash_set(lock.owned()),
            old(c).ok(self), old(c).who() == who, old(c).lock() == *lock, old(c).mode() == PreKind::Collect,
            old(c).pos() == lock.owned_count, old(c).live(), old(c).bound() == lock.owned_count + 1,
        ensures
            c.ok(self), c.who() == who, c.lock() == *lock, c.mode() == PreKind::Collect, c.pos() == lock.owned_count + 1, !c.live(),
            c.bound() == old(c).bound(), c.frozen() == old(c).frozen(),
            mine.id() == old(mine).id(), mine@.dom() == hash_set(lock.hashes().take(lock.owned_count + 1)),
            forall|h: u64| old(mine)@.dom().contains(h) ==> #[trigger] mine@[h] == old(mine)@[h],
            c.steps().len() == old(c).steps().len() + 1,
            forall|k: int| 0 <= k < old(c).steps().len() ==> #[trigger] c.steps()[k] == old(c).steps()[k],
            ({
                let st = c.steps().last();
                &&& st.who == who && st.h == lock.hashes()[lock.owned_count as int] && st.kind is Collect
                &&& valid_step(st)
                &&& mine@[st.h] == st.before.toks@@[st.h]
            }),
    {
        let ghost m0 = mine@;
        let key_hash = lock.required_hashes[lock.owned_count];
        let idx = self.slot_index(key_hash);
        let ghost s = idx as int;
        let (cell, handle) = self.slots[idx].acquire_write();
        let SlotCell { latch: mut latch, half: Tracked(mut half) } = cell;
        let ghost before = latch;
        let tracked cred1 = create_open_invariant_credit();
        let tracked cred2 = create_open_invariant_credit();
        proof {
            assert(self.slots@[s].pred() == (SlotPred { size: self.size, tok_id: self.tok_id@, s, var_id: self.var_ids@[s] }));
            c.observe(&half, self, StepPre { s, h: key_hash, who, kind: PreKind::Collect }, cred1);
        }
        let ghost c0 = before.collected@;
        let ghost mut tv = IMap::<u64, HashSlice>::empty();
        proof {
            assert(LView::slot_wf(self.size, self.tok_id@, s, before));
            assert(before.toks@@.dom().contains(key_hash));
            let tracked t = latch.toks.borrow_mut().split(ISet::empty().insert(key_hash));
            tv = t@;
            mine.combine(t);
            lemma_toks_union_dom(m0, tv, mine@);
        }
        latch.collected = Ghost(c0.insert(key_hash));
        let ghost st = SlotStep { s, h: key_hash, who, kind: StepKind::Collect, before, after: latch };
        proof {
            assert forall|h2: u64| #[trigger] latch.toks@@.dom().contains(h2) == (before.toks@@.dom().contains(h2) && h2 != key_hash) by {}
            assert forall|h2: u64| h2 != key_hash && before.toks@@.dom().contains(h2) implies #[trigger] latch.toks@@[h2] == before.toks@@[h2] by {
                lemma_toks_union_dom(latch.toks@@, tv, before.toks@@);
            }
            assert(valid_step(st));
            lemma_step_slot_wf(self.size, self.tok_id@, st);
            c.step(&mut half, self, st, cred2);
            assert forall|h: u64| #[trigger] mine@.dom().contains(h) == hash_set(lock.hashes().take(lock.owned_count + 1)).contains(h) by {
                LView::lemma_take_push_contains(lock.hashes(), lock.owned_count as int, h);
            }
            assert(mine@.dom() =~= hash_set(lock.hashes().take(lock.owned_count + 1)));
            assert forall|h: u64| m0.dom().contains(h) implies #[trigger] mine@[h] == m0[h] by {
                let j = choose|j: int| 0 <= j < lock.owned().len() && lock.owned()[j] == h;
                assert(lock.hashes()[j] == h);
                assert(lock.hashes()[j] < lock.hashes()[lock.owned_count as int]);
                assert(!tv.dom().contains(h));
            }
            lemma_toks_union_right(m0, tv, mine@);
            assert(tv[key_hash] == before.toks@@[key_hash]);
        }
        handle.release_write(SlotCell { latch, half: Tracked(half) });
    }

    /// Releases all latches owned by the `lock` of command with ID `who` and returns the wake-up list (as
    /// `Latches::release`, slot by slot under the slot's lock); optionally keeps the latches of
    /// `keep_latches_for_next_cmd` for that command (pushed at their fronts).
    /// [port, T2-4a, T9-ghost] `mine`: the tokens `who` holds, returned to the slots; `c`: the client, told every step
    pub fn release<C: LatchClient>(
        &self,
        lock: &Lock,
        who: u64,
        keep_latches_for_next_cmd: Option<(u64, &Lock)>,
        Tracked(mine): Tracked<Toks>,
        Tracked(c): Tracked<&mut C>,
    ) -> (wakeup_list: Vec<u64>)
        requires
            self.wf(), lock.wf(), mine.id() == self.tok_id@, mine@.dom() == hash_set(lock.owned()),
            old(c).ok(self), old(c).who() == who, old(c).lock() == *lock, old(c).pos() == 0, old(c).live(),
            old(c).bound() == lock.owned_count,
            old(c).mode() == (PreKind::Rel { next: (if keep_latches_for_next_cmd is Some { Some(keep_latches_for_next_cmd.unwrap().0) } else { None::<u64> }) }),
            keep_latches_for_next_cmd is Some ==> {
                let (next, kl) = keep_latches_for_next_cmd.unwrap();
                &&& kl.wf() && next != who
                &&& forall|k: int| 0 <= k < kl.hashes().len() ==> lock.owned().contains(#[trigger] kl.hashes()[k])
            },
        ensures
            c.ok(self), c.who() == who, c.lock() == *lock, c.mode() == old(c).mode(), c.pos() == lock.owned_count, c.live(),
            c.bound() == old(c).bound(), c.frozen() == old(c).frozen(),
            rel_steps(old(c).steps(), c.steps(), *lock, LView::keep_view(keep_latches_for_next_cmd), who, lock.owned_count as int),
            wakeup_list@ == wakes_of(c.steps(), old(c).steps().len() as int, lock.owned_count as int),
    {
        let ghost keep = LView::keep_view(keep_latches_for_next_cmd);
        let ghost steps0 = c.steps();
        let ghost mode0 = c.mode();
        let ghost next_opt = if keep_latches_for_next_cmd is Some { Some(keep_latches_for_next_cmd.unwrap().0) } else { None::<u64> };
        proof { assert(mode0 == (PreKind::Rel { next: next_opt })); }
        let tracked mut mine = mine;
        proof { assert(lock.owned().skip(0) =~= lock.owned()); }
        // [port, T-slice, T3] the peekable iterator over the kept hashes as an index (`ki`)
        let mut ki: usize = 0;
        let mut wakeup_list: Vec<u64> = vec![];
        // [port, T-slice, T3] `for &key_hash in &lock.required_hashes[..lock.owned_count]` as an index loop
        let mut j: usize = 0;
        while j < lock.owned_count
            invariant
                self.wf(), lock.wf(), j <= lock.owned_count, c.ok(self),
                c.who() == who, c.lock() == *lock, c.mode() == mode0, c.pos() == j, c.live(), c.bound() == lock.owned_count,
                c.frozen() == old(c).frozen(),
                mode0 == (PreKind::Rel { next: next_opt }),
                next_opt == (if keep_latches_for_next_cmd is Some { Some(keep_latches_for_next_cmd.unwrap().0) } else { None::<u64> }),
                keep == LView::keep_view(keep_latches_for_next_cmd),
                keep is Some ==> {
                    let (next, kl) = keep.unwrap();
                    &&& kl.wf() && next != who
                    &&& forall|k: int| 0 <= k < kl.hashes().len() ==> lock.owned().contains(#[trigger] kl.hashes()[k])
                },
                keep is None ==> ki == 0,
                LView::keep_index_ok(*lock, keep, ki as int, j as int),
                mine.id() == self.tok_id@, mine@.dom() == hash_set(lock.owned().skip(j as int)),
                rel_steps(steps0, c.steps(), *lock, keep, who, j as int),
                wakeup_list@ == wakes_of(c.steps(), steps0.len() as int, j as int),
            decreases lock.owned_count - j,
        {
            let key_hash = lock.required_hashes[j];
            let idx = self.slot_index(key_hash);
            let ghost s = idx as int;
            let (cell, handle) = self.slots[idx].acquire_write();
            let SlotCell { latch: mut latch, half: Tracked(mut half) } = cell;
            let ghost before = latch;
            let tracked cred1 = create_open_invariant_credit();
            let tracked cred2 = create_open_invariant_credit();
            proof {
                assert(self.slots@[s].pred() == (SlotPred { size: self.size, tok_id: self.tok_id@, s, var_id: self.var_ids@[s] }));
                c.observe(&half, self, StepPre { s, h: key_hash, who, kind: mode0 }, cred1);
            }
            let ghost q = before@;
            let ghost c0 = before.collected@;
            let ghost steps_before = c.steps();
            proof { lemma_remove_first(q, key_hash); }
            let popped = latch.pop_front(key_hash);
            let (v, front) = popped.unwrap();
            // [port, T-slice, T3] `assert_eq!` as the verifier's assertions
            assert(front == who);
            assert(v == key_hash);
            let ghost q1 = latch@;
            let ghost m_before = mine@;
            let ghost slot_before = latch.toks@@;
            let ghost mut tv = IMap::<u64, HashSlice>::empty();
            proof {
                // the token of the hash returns to the slot
                assert(lock.owned().skip(j as int)[0] == key_hash);
                assert(lock.owned().skip(j as int).contains(key_hash));
                let tracked t = mine.split(ISet::empty().insert(key_hash));
                tv = t@;
                latch.toks.borrow_mut().combine(t);
                lemma_toks_union_dom(slot_before, tv, latch.toks@@);
            }
            latch.collected = Ghost(c0.remove(key_hash));

            let keep_for_next_cmd = match keep_latches_for_next_cmd {
                Some((_, kl)) => {
                    if ki < kl.required_hashes.len() {
                        let next_keep_hash = kl.required_hashes[ki];
                        proof { LView::lemma_keep_at_or_after(*lock, keep, ki as int, j as int); }
                        assert(next_keep_hash >= key_hash);
                        if next_keep_hash == key_hash {
                            ki += 1;
                            true
                        } else {
                            false
                        }
                    } else {
                        false
                    }
                }
                None => false,
            };
            proof {
                LView::lemma_keep_index_step(*lock, keep, (ki - (if keep_for_next_cmd { 1int } else { 0int })) as int, j as int, keep_for_next_cmd);
            }

            let mut new_owner: Option<u64> = None;
            if !keep_for_next_cmd {
                if let Some(wakeup) = latch.get_first_req_by_hash(key_hash) {
                    wakeup_list.push(wakeup);
                    new_owner = Some(wakeup);
                }
            } else {
                let next_cid = keep_latches_for_next_cmd.unwrap().0;
                proof {
                    assert(!q1.contains((key_hash, next_cid)));
                    lemma_push_front_nodup(q1, (key_hash, next_cid));
                }
                latch.push_preemptive(key_hash, next_cid);
            }
            let ghost kept_cid = if keep_for_next_cmd { next_opt } else { None::<u64> };
            let ghost st = SlotStep { s, h: key_hash, who, kind: StepKind::Release { keep: kept_cid, wake: new_owner }, before, after: latch };
            proof {
                // the step's shape: the token moved in (the combine's domains and values)
                assert forall|h2: u64| #[trigger] latch.toks@@.dom().contains(h2) == (before.toks@@.dom().contains(h2) || h2 == key_hash) by {}
                assert forall|h2: u64| h2 != key_hash && before.toks@@.dom().contains(h2) implies #[trigger] latch.toks@@[h2] == before.toks@@[h2] by {}
                assert(valid_step(st));
                lemma_step_slot_wf(self.size, self.tok_id@, st);
                assert(kind_in_mode(mode0, st.kind));
                c.step(&mut half, self, st, cred2);
                // the tokens still held: those of the owned hashes not yet released
                assert forall|h: u64| #[trigger] mine@.dom().contains(h) == hash_set(lock.owned().skip(j + 1)).contains(h) by {
                    LView::lemma_owned_skip(*lock, j as int, h);
                    assert(mine@.dom().contains(h) == (m_before.dom().contains(h) && h != key_hash));
                }
                assert(mine@.dom() =~= hash_set(lock.owned().skip(j + 1)));
                // the steps: one more, for this hash; the wake-up list reads it
                assert(c.steps() == steps_before.push(st));
                assert forall|m: int| steps0.len() <= m < c.steps().len() implies rel_step_ok(#[trigger] c.steps()[m], *lock, keep, who, m - steps0.len()) by {
                    if m < steps_before.len() { assert(c.steps()[m] == steps_before[m]); } else { assert(c.steps()[m] == st); }
                }
                lemma_wakes_of_last(steps_before, st, steps0.len() as int, j as int);
            }
            handle.release_write(SlotCell { latch, half: Tracked(half) });
            j += 1;
        }
        proof {
            if keep is Some {
                let (next, kl) = keep.unwrap();
                assert forall|k: int| 0 <= k < kl.hashes().len() && lock.owned().contains(#[trigger] kl.hashes()[k]) implies k < ki by {
                    let m = choose|m: int| 0 <= m < lock.owned().len() && lock.owned()[m] == kl.hashes()[k];
                    assert(lock.hashes()[m] == kl.hashes()[k]);
                }
                if ki < kl.hashes().len() {
                    assert(lock.owned().contains(kl.hashes()[ki as int]));
                }
            }
        }
        // [port, T-slice, T3] `assert!(keep_latches_it.next().is_none())`
        match keep_latches_for_next_cmd {
            Some((_, kl)) => { assert(ki == kl.required_hashes.len()); },
            None => {},
        }
        wakeup_list
    }
}

// ---------------------------------------------------------------------------------------------------
// The steps of a call
// ---------------------------------------------------------------------------------------------------

/// The `k`th step of an `acquire` by `who` with lock `l0`: for the `k`th hash after the owned ones, of an acquire kind.
pub open spec fn acq_step_ok(st: SlotStep, l0: Lock, k: int, who: u64) -> bool {
    &&& st.who == who && 0 <= k && l0.owned_count + k < l0.hashes().len() && st.h == l0.hashes()[l0.owned_count + k]
    &&& valid_step(st)
    &&& (st.kind is Own || st.kind is Wake || st.kind is Park)
}

/// The steps an `acquire` has appended after scanning the hashes before index `i`: one per hash in order, each owning
/// its hash; if the scan parked (`!going`), one more, parking at hash `i`.
pub open spec fn acq_steps(s0: Seq<SlotStep>, s1: Seq<SlotStep>, l0: Lock, i: int, who: u64, going: bool) -> bool {
    let n = i - l0.owned_count + (if going { 0int } else { 1int });
    &&& s1.len() == s0.len() + n
    &&& forall|k: int| 0 <= k < s0.len() ==> #[trigger] s1[k] == s0[k]
    &&& forall|m: int| s0.len() <= m < s1.len() ==> acq_step_ok(#[trigger] s1[m], l0, m - s0.len(), who)
    &&& forall|m: int| s0.len() <= m < s0.len() + (i - l0.owned_count) ==> (#[trigger] s1[m]).kind is Own || s1[m].kind is Wake
    &&& !going ==> s1[s0.len() + (i - l0.owned_count)].kind is Park
}

/// The `j`th step of a `release` by `who` of `lock`: for its `j`th owned hash, releasing it, kept iff `keep` names it.
pub open spec fn rel_step_ok(st: SlotStep, lock: Lock, keep: Option<(u64, Lock)>, who: u64, j: int) -> bool {
    &&& st.who == who && 0 <= j < lock.owned_count && st.h == lock.hashes()[j]
    &&& valid_step(st)
    &&& st.kind is Release
    &&& step_keep(st.kind) == (if LView::kept(keep, lock.hashes()[j]) { Some(keep.unwrap().0) } else { None::<u64> })
}

/// The steps a `release` has appended after its first `j` owned hashes.
pub open spec fn rel_steps(s0: Seq<SlotStep>, s1: Seq<SlotStep>, lock: Lock, keep: Option<(u64, Lock)>, who: u64, j: int) -> bool {
    &&& s1.len() == s0.len() + j
    &&& forall|k: int| 0 <= k < s0.len() ==> #[trigger] s1[k] == s0[k]
    &&& forall|m: int| s0.len() <= m < s1.len() ==> rel_step_ok(#[trigger] s1[m], lock, keep, who, m - s0.len())
}

/// The wake-ups of the steps `from .. from + n`, in order (a release step's new front, if any).
pub open spec fn wakes_of(steps: Seq<SlotStep>, from: int, n: int) -> Seq<u64>
    decreases n,
{
    if n <= 0 { Seq::<u64>::empty() } else {
        let prev = wakes_of(steps, from, n - 1);
        let w = step_wake(steps[from + n - 1].kind);
        if w is Some { prev.push(w.unwrap()) } else { prev }
    }
}

/// The wake-ups over a range of steps read only that range: a step pushed after it changes nothing.
pub proof fn lemma_wakes_of_push(steps: Seq<SlotStep>, st: SlotStep, from: int, n: int)
    requires 0 <= from, 0 <= n, from + n <= steps.len(),
    ensures wakes_of(steps.push(st), from, n) == wakes_of(steps, from, n),
    decreases n,
{
    if n > 0 {
        lemma_wakes_of_push(steps, st, from, n - 1);
        assert(steps.push(st)[from + n - 1] == steps[from + n - 1]);
    }
}

/// One more step at the end of the range: its wake-up, if any, is appended.
pub proof fn lemma_wakes_of_last(steps: Seq<SlotStep>, st: SlotStep, from: int, n: int)
    requires 0 <= from, 0 <= n, from + n == steps.len(),
    ensures
        wakes_of(steps.push(st), from, n + 1) ==
            (if step_wake(st.kind) is Some { wakes_of(steps, from, n).push(step_wake(st.kind).unwrap()) } else { wakes_of(steps, from, n) }),
{
    lemma_wakes_of_push(steps, st, from, n);
    assert(steps.push(st)[from + n] == st);
}

} // verus!
