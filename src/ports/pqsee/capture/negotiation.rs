//! When the record of an IKEv2 negotiation is written.
//!
//! From the crate root, run `verus --crate-type lib src/capture/negotiation.rs`
//! with Verus 0.2026.12.13.c2ee748 and Rust 1.100.1. Cargo builds the same
//! functions without the specifications. A capture can have the messages of
//! a negotiation twice, in another order, or only one side of them. The
//! proofs cover any order of these events:
//!
//! - a negotiation gives at most one record;
//! - it gives one if a response accepted it, at the latest when the wait
//!   ends, and none if no response did;
//! - the record has the first response that accepted, or a better copy of it;
//! - a response that waits is never lost, and only a better copy replaces it.
//!
//! `ike.rs` keeps the messages, and tells whether a request and a response
//! belong together, and whether a response is a better copy of another. How long a response waits is there as well.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub enum Event {
    /// A request. `fits`: it is the one that the waiting response answers.
    Request { fits: bool },
    /// A response. `accepts`: it takes a proposal. `better`: the capture has more of it than of the
    /// waiting response, which is the same one. `fits`: it answers the last request.
    Response { accepts: bool, better: bool, fits: bool },
    /// The wait is over, or the capture.
    End,
}

/// What to do about an event: `keep` the response, then `write` the record of the one that is kept.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub struct Action {
    pub keep: bool,
    pub write: bool,
}

/// How far the negotiation is.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy)]
pub enum Progress {
    /// No response has accepted it.
    Open,
    /// One has, and its request has not come yet.
    Waiting,
    /// The record is written.
    Written,
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn next(p: Progress, e: Event) -> (Progress, Action) {
        let keep = e matches Event::Response { accepts, better, .. } && ((p is Open && accepts) || (p is Waiting && better));
        let write = match e {
            Event::Request { fits } => p is Waiting && fits,
            Event::Response { fits, .. } => keep && fits,
            Event::End => p is Waiting,
        };
        let after = if write { Progress::Written } else if keep { Progress::Waiting } else { p };
        (after, Action { keep, write })
    }

    pub open spec fn accepting(e: Event) -> bool {
        e matches Event::Response { accepts, .. } && accepts
    }

    /// The state after the events of a negotiation.
    pub open spec fn after(es: Seq<Event>) -> Progress
        decreases es.len(),
    {
        if es.len() == 0 { Progress::Open } else { next(after(es.drop_last()), es.last()).0 }
    }

    pub open spec fn action(es: Seq<Event>, i: int) -> Action {
        next(after(es.take(i)), es[i]).1
    }

    /// How many records the events give.
    pub open spec fn records(es: Seq<Event>) -> nat
        decreases es.len(),
    {
        if es.len() == 0 {
            0
        } else {
            records(es.drop_last()) + if next(after(es.drop_last()), es.last()).1.write { 1nat } else { 0nat }
        }
    }

    pub open spec fn accepted(es: Seq<Event>) -> bool {
        exists|i: int| 0 <= i < es.len() && accepting(#[trigger] es[i])
    }

    /// The state says how many records there are, and whether a response accepted.
    pub proof fn counted(es: Seq<Event>)
        ensures
            records(es) == if after(es) is Written { 1nat } else { 0nat },
            accepted(es) == !(after(es) is Open),
        decreases es.len(),
    {
        if es.len() > 0 {
            let before = es.drop_last();
            counted(before);
            if accepted(before) {
                let i = choose|i: int| 0 <= i < before.len() && accepting(#[trigger] before[i]);
                assert(accepting(es[i]));
            }
            if accepting(es.last()) {
                assert(accepting(es[es.len() - 1]));
            }
            if accepted(es) && !accepting(es.last()) {
                let i = choose|i: int| 0 <= i < es.len() && accepting(#[trigger] es[i]);
                assert(accepting(before[i]));
            }
        }
    }

    /// Never two records, and at the end one for a negotiation that was accepted.
    pub proof fn one_record(es: Seq<Event>)
        ensures
            records(es) <= 1,
            es.len() > 0 && es.last() is End ==> records(es) == if accepted(es) { 1nat } else { 0nat },
    {
        counted(es);
    }

    /// Only the first response that accepts is kept, and then better copies of it until the record is written.
    pub proof fn first_response(es: Seq<Event>, i: int)
        requires 0 <= i < es.len(),
        ensures action(es, i).keep == {
            ||| accepting(es[i]) && forall|j: int| 0 <= j < i ==> !accepting(#[trigger] es[j])
            ||| after(es.take(i)) is Waiting && (es[i] matches Event::Response { better, .. } && better)
        },
    {
        let before = es.take(i);
        counted(before);
        if accepted(before) {
            let j = choose|j: int| 0 <= j < before.len() && accepting(#[trigger] before[j]);
            assert(accepting(es[j]));
        } else {
            assert forall|j: int| 0 <= j < i implies !accepting(#[trigger] es[j]) by {
                assert(!accepting(before[j]));
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Progress {
    /// One event. The caller has to do what the action says.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures (*final(self), r) == next(*old(self), event),
    ))]
    pub fn step(&mut self, event: Event) -> Action {
        let (open, waiting) = match self {
            Progress::Open => (true, false),
            Progress::Waiting => (false, true),
            Progress::Written => (false, false),
        };
        let action = match event {
            Event::Request { fits } => Action { keep: false, write: waiting && fits },
            Event::Response { accepts, better, fits } => {
                let keep = (open && accepts) || (waiting && better);
                Action { keep, write: keep && fits }
            }
            Event::End => Action { keep: false, write: waiting },
        };
        if action.write {
            *self = Progress::Written;
        } else if action.keep {
            *self = Progress::Waiting;
        }
        action
    }

    /// Whether a response waits.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == (*self is Waiting),
    ))]
    pub fn waits(&self) -> bool {
        matches!(self, Progress::Waiting)
    }
}
