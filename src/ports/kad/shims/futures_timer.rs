//! `futures_timer::Delay`: a deadline; polling reports whether it has passed (no waker is registered:
//! the timer wheel is a mechanism, KG6). [K2] Opaque to the verifier; `delay_fired` is whether a poll
//! would report it ready, and a fresh delay of positive length has not fired (KG6). Creating a delay
//! computes `Instant::now() + d`, which panics on overflow, as futures-timer's `Delay::new` does: `d`
//! must be bounded.
use std::pin::Pin;
use std::task::{Context, Poll};
use std::time::{Duration, Instant};
use vstd::prelude::*;

verus! {

#[verifier::external_body]
#[derive(Debug)]
#[verifier::external_derive] // Verus 0.2026.12 checks derives on opaque types; these stay outside verification, as before
pub struct Delay { deadline: Instant }

pub uninterp spec fn delay_fired(d: Delay) -> bool;

impl Delay {
    #[verifier::external_body]
    pub fn new(d: Duration) -> (r: Delay)
        requires super::web_time::bounded_dur(d),
        ensures super::web_time::dur_ticks(d) > 0 ==> !delay_fired(r),
    { Delay { deadline: Instant::now() + d } }
}

} // verus!

impl Delay {
    pub fn reset(&mut self, d: Duration) { self.deadline = Instant::now() + d }
}
impl std::future::Future for Delay {
    type Output = ();
    fn poll(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<()> {
        if Instant::now() >= self.deadline { Poll::Ready(()) } else { Poll::Pending }
    }
}
