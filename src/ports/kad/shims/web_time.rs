//! `web_time`: on native targets `web_time::Instant` is `std::time::Instant`. [K2] Here it is a newtype
//! around it, so that its order can be specified for the verifier: an instant is a point `ticks(i)` on a
//! line, and `==` / `<` / `>=` compare those points. The bodies are std's; the specification is trusted
//! (KG3: the clock is monotonic and instants compare as points in time).
use vstd::prelude::*;
use vstd::std_specs::cmp::{PartialEqSpecImpl, PartialOrdSpecImpl};
pub use std::time::{Duration, SystemTime};

verus! {

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExStdInstant(std::time::Instant);

#[verifier::external_body]
#[derive(Clone, Copy, Debug, Hash)]
#[verifier::external_derive] // Verus 0.2026.12 checks derives on opaque types; these stay outside verification, as before
pub struct Instant(std::time::Instant);

/// The instant as a point in time (abstract units).
pub uninterp spec fn ticks(i: Instant) -> int;

impl PartialEqSpecImpl for Instant {
    open spec fn obeys_eq_spec() -> bool { true }
    open spec fn eq_spec(&self, other: &Instant) -> bool { ticks(*self) == ticks(*other) }
}
impl PartialEq for Instant {
    #[verifier::external_body]
    fn eq(&self, other: &Instant) -> (r: bool) { self.0 == other.0 }
}
impl Eq for Instant {}
/// The order of the tick counts.
pub open spec fn instant_cmp(a: Instant, b: Instant) -> std::cmp::Ordering {
    if ticks(a) < ticks(b) { std::cmp::Ordering::Less }
    else if ticks(a) == ticks(b) { std::cmp::Ordering::Equal }
    else { std::cmp::Ordering::Greater }
}
impl PartialOrdSpecImpl for Instant {
    open spec fn obeys_partial_cmp_spec() -> bool { true }
    open spec fn partial_cmp_spec(&self, other: &Instant) -> Option<std::cmp::Ordering> {
        Some(instant_cmp(*self, *other))
    }
}
/// [K3] `Ord` by the same tick order (so that `Option<Instant>::min` has its specification).
impl vstd::std_specs::cmp::OrdSpecImpl for Instant {
    open spec fn obeys_cmp_spec() -> bool { true }
    open spec fn cmp_spec(&self, other: &Instant) -> std::cmp::Ordering { instant_cmp(*self, *other) }
}
impl Ord for Instant {
    #[verifier::external_body]
    fn cmp(&self, other: &Instant) -> (r: std::cmp::Ordering) { self.0.cmp(&other.0) }
}
impl PartialOrd for Instant {
    #[verifier::external_body]
    fn partial_cmp(&self, other: &Instant) -> (r: Option<std::cmp::Ordering>) { self.0.partial_cmp(&other.0) }
}

/// A duration short enough to add to any instant the clock reports (KG3: the configured intervals and
/// TTLs are; `Duration::MAX` is not, and std panics on the addition).
pub open spec fn bounded_dur(d: Duration) -> bool { dur_secs(d) <= max_dur_secs() }

/// A duration's whole seconds (what `as_secs` returns).
pub uninterp spec fn dur_secs(d: Duration) -> nat;

/// The largest number of whole seconds that can be added to a clock reading: trusted (KG3) to be at
/// least `u32::MAX` (about 136 years), which holds for std's and `web_time`'s `Instant`.
pub uninterp spec fn max_dur_secs() -> nat;

pub broadcast proof fn axiom_max_dur_secs()
    ensures #[trigger] max_dur_secs() >= u32::MAX,
{ admit(); }

impl Instant {
    #[verifier::external_body]
    pub fn now() -> (r: Instant)
        ensures forall|d: Duration| bounded_dur(d) ==> #[trigger] instant_add_ok(r, d),
    { Instant(std::time::Instant::now()) }
}

/// The length of a duration, in the same units as `ticks`.
pub uninterp spec fn dur_ticks(d: Duration) -> nat;

/// A reading of the clock: every bounded duration can be added to it (what `now()` ensures).
pub open spec fn clock_reading(now: Instant) -> bool {
    forall|d: Duration| bounded_dur(d) ==> #[trigger] instant_add_ok(now, d)
}
/// `i + d`, when representable.
pub uninterp spec fn instant_add(i: Instant, d: Duration) -> Instant;
/// `i + d` is representable (std panics otherwise: "overflow when adding duration to instant").
pub uninterp spec fn instant_add_ok(i: Instant, d: Duration) -> bool;

/// Adding a duration moves an instant forward by its length (KG3).
pub broadcast proof fn axiom_instant_add(i: Instant, d: Duration)
    ensures #[trigger] ticks(instant_add(i, d)) == ticks(i) + dur_ticks(d),
{ admit() }

impl vstd::std_specs::ops::AddSpecImpl<Duration> for Instant {
    open spec fn obeys_add_spec() -> bool { true }
    open spec fn add_req(self, rhs: Duration) -> bool { instant_add_ok(self, rhs) }
    open spec fn add_spec(self, rhs: Duration) -> Instant { instant_add(self, rhs) }
}
impl std::ops::Add<Duration> for Instant {
    type Output = Instant;
    #[verifier::external_body]
    fn add(self, d: Duration) -> (r: Instant) { Instant(self.0 + d) }
}

/// `later - earlier` as a duration. std saturates at zero (since Rust 1.60), as does `web_time`, so
/// the subtraction has no precondition.
pub uninterp spec fn instant_sub(i: Instant, j: Instant) -> Duration;

impl vstd::std_specs::ops::SubSpecImpl<Instant> for Instant {
    open spec fn obeys_sub_spec() -> bool { true }
    open spec fn sub_req(self, rhs: Instant) -> bool { true }
    open spec fn sub_spec(self, rhs: Instant) -> Duration { instant_sub(self, rhs) }
}
impl std::ops::Sub<Instant> for Instant {
    type Output = Duration;
    #[verifier::external_body]
    fn sub(self, other: Instant) -> Duration { self.0 - other.0 }
}

} // verus!

impl Instant {
    pub fn checked_add(&self, d: Duration) -> Option<Instant> { self.0.checked_add(d).map(Instant) }
    pub fn checked_sub(&self, d: Duration) -> Option<Instant> { self.0.checked_sub(d).map(Instant) }
    pub fn duration_since(&self, earlier: Instant) -> Duration { self.0.duration_since(earlier.0) }
    pub fn saturating_duration_since(&self, earlier: Instant) -> Duration { self.0.saturating_duration_since(earlier.0) }
    pub fn checked_duration_since(&self, earlier: Instant) -> Option<Duration> { self.0.checked_duration_since(earlier.0) }
    pub fn elapsed(&self) -> Duration { self.0.elapsed() }
}
impl std::ops::Sub<Duration> for Instant {
    type Output = Instant;
    fn sub(self, d: Duration) -> Instant { Instant(self.0 - d) }
}
impl std::ops::AddAssign<Duration> for Instant {
    fn add_assign(&mut self, d: Duration) { self.0 += d }
}
