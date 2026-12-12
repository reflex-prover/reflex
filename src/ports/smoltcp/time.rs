//! Port of smoltcp `src/time.rs` (pinned: third_party/smoltcp.lock).
//! Seeded by scripts/port_seed_smoltcp.py (import re-anchoring, feature resolution,
//! test module not carried); every further edit is logged in
//! docs/ghost-log/smoltcp/port-audit.md. Measure with scripts/port_diff_smoltcp.sh.

/*! Time structures.

The `time` module contains structures used to represent both
absolute and relative time.

 - [Instant] is used to represent absolute time.
 - [Duration] is used to represent relative time.

[Instant]: struct.Instant.html
[Duration]: struct.Duration.html
*/

use core::{fmt, ops};
use vstd::prelude::*;

// [port, N2] The module is inside `verus!`; every operator carries a vstd `*SpecImpl` (added lines,
// [N2] markers) whose `*_req` is exactly the condition under which the original does not overflow or
// panic, and whose spec is the original's arithmetic. Formatting and the host-clock conversions
// stay outside (`verus!` is closed around them, the code unmoved).
verus! {

/// A representation of an absolute time value.
///
/// The `Instant` type is a wrapper around a `i64` value that
/// represents a number of microseconds, monotonically increasing
/// since an arbitrary moment in time, such as system startup.
///
/// * A value of `0` is inherently arbitrary.
/// * A value less than `0` indicates a time before the starting
///   point.
#[derive(Debug, Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Structural)] // [port, NT6] `Structural`: `==` is structural equality for Verus
#[verifier::external_derive(PartialOrd)] // the derived impls stay trusted against their hand-written specs (Verus 0.2026.12 verifies derives)
pub struct Instant {
    pub micros: i64, // [port, NT5] public so that specifications can name it
}

impl Instant {
    pub exec const ZERO: Instant ensures Self::ZERO.micros == 0 { Instant::from_micros_const(0) } // [port, T3] an associated const as an `exec const`, its value as `ensures`

    /// Create a new `Instant` from a number of microseconds.
    pub fn from_micros<T: Into<i64>>(micros: T) -> (r: Instant)
        // [N2] the conversion's value, as vstd specifies it for the integer types
        requires call_requires(T::into, (micros,)),
        ensures exists|v: i64| call_ensures(T::into, (micros,), v) && r.micros == v,
    {
        Instant {
            micros: micros.into(),
        }
    }

    pub const fn from_micros_const(micros: i64) -> (r: Instant)
        ensures r.micros == micros, // [N2]
    {
        Instant { micros }
    }

    /// Create a new `Instant` from a number of milliseconds.
    pub fn from_millis<T: Into<i64>>(millis: T) -> (r: Instant)
        // [N2] the conversion's value times 1000 fits an `i64`
        requires call_requires(T::into, (millis,)),
            forall|v: i64| call_ensures(T::into, (millis,), v) ==> i64::MIN <= v * 1000 <= i64::MAX,
        ensures exists|v: i64| call_ensures(T::into, (millis,), v) && r.micros == v * 1000,
    {
        Instant {
            micros: millis.into() * 1000,
        }
    }

    /// Create a new `Instant` from a number of milliseconds.
    pub const fn from_millis_const(millis: i64) -> (r: Instant)
        requires i64::MIN <= millis * 1000 <= i64::MAX, // [N2]
        ensures r.micros == millis * 1000,
    {
        Instant {
            micros: millis * 1000,
        }
    }

    /// Create a new `Instant` from a number of seconds.
    pub fn from_secs<T: Into<i64>>(secs: T) -> (r: Instant)
        // [N2] the conversion's value times 10^6 fits an `i64`
        requires call_requires(T::into, (secs,)),
            forall|v: i64| call_ensures(T::into, (secs,), v) ==> i64::MIN <= v * 1000000 <= i64::MAX,
        ensures exists|v: i64| call_ensures(T::into, (secs,), v) && r.micros == v * 1000000,
    {
        Instant {
            micros: secs.into() * 1000000,
        }
    }

    /// Create a new `Instant` from the current [std::time::SystemTime].
    ///
    /// See [std::time::SystemTime::now]
    ///
    /// [std::time::SystemTime]: https://doc.rust-lang.org/std/time/struct.SystemTime.html
    /// [std::time::SystemTime::now]: https://doc.rust-lang.org/std/time/struct.SystemTime.html#method.now
    #[cfg(feature = "std")]
    pub fn now() -> Instant {
        Self::from(::std::time::SystemTime::now())
    }

    /// The fractional number of milliseconds that have passed
    /// since the beginning of time.
    pub const fn millis(&self) -> (r: i64)
        ensures self.micros >= 0 ==> r == self.micros % 1000000 / 1000, // [N2] (Rust truncates toward zero; the spec's division is Euclidean)
    {
        self.micros % 1000000 / 1000
    }

    /// The fractional number of microseconds that have passed
    /// since the beginning of time.
    pub const fn micros(&self) -> (r: i64)
        ensures self.micros >= 0 ==> r == self.micros % 1000000, // [N2] (Rust truncates toward zero; the spec's division is Euclidean)
    {
        self.micros % 1000000
    }

    /// The number of whole seconds that have passed since the
    /// beginning of time.
    pub const fn secs(&self) -> (r: i64)
        ensures self.micros >= 0 ==> r == self.micros / 1000000, // [N2] (Rust truncates toward zero; the spec's division is Euclidean)
    {
        self.micros / 1000000
    }

    /// The total number of milliseconds that have passed since
    /// the beginning of time.
    pub const fn total_millis(&self) -> (r: i64)
        ensures self.micros >= 0 ==> r == self.micros / 1000, // [N2] (Rust truncates toward zero; the spec's division is Euclidean)
    {
        self.micros / 1000
    }
    /// The total number of milliseconds that have passed since
    /// the beginning of time.
    pub const fn total_micros(&self) -> (r: i64)
        ensures r == self.micros, // [N2]
    {
        self.micros
    }
}

} // verus! [port, T8] the host clock (std, off) and formatting stay outside

#[cfg(feature = "std")]
impl From<::std::time::Instant> for Instant {
    fn from(other: ::std::time::Instant) -> Instant {
        static REFERENTIAL: ::std::sync::LazyLock<::std::time::Instant> =
            ::std::sync::LazyLock::new(::std::time::Instant::now);

        let n = other.saturating_duration_since(*REFERENTIAL);
        Self::from_micros(n.as_secs() as i64 * 1000000 + n.subsec_micros() as i64)
    }
}

#[cfg(feature = "std")]
impl From<::std::time::SystemTime> for Instant {
    fn from(other: ::std::time::SystemTime) -> Instant {
        let n = other
            .duration_since(::std::time::UNIX_EPOCH)
            .expect("start time must not be before the unix epoch");
        Self::from_micros(n.as_secs() as i64 * 1000000 + n.subsec_micros() as i64)
    }
}

#[cfg(feature = "std")]
impl From<Instant> for ::std::time::SystemTime {
    fn from(val: Instant) -> Self {
        ::std::time::UNIX_EPOCH + ::std::time::Duration::from_micros(val.micros as u64)
    }
}

impl fmt::Display for Instant {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}.{:0>3}s", self.secs(), self.millis())
    }
}

#[cfg(feature = "defmt")]
impl defmt::Format for Instant {
    fn format(&self, f: defmt::Formatter) {
        defmt::write!(f, "{}.{:03}s", self.secs(), self.millis());
    }
}

verus! { // [port, T8]

impl ops::Add<Duration> for Instant {
    type Output = Instant;

    fn add(self, rhs: Duration) -> Instant {
        Instant::from_micros(self.micros + rhs.total_micros() as i64)
    }
}

// [N2] `Instant + Duration`: the sum fits an `i64` (the original overflows otherwise).
impl vstd::std_specs::ops::AddSpecImpl<Duration> for Instant {
    open spec fn obeys_add_spec() -> bool { true }
    open spec fn add_req(self, rhs: Duration) -> bool { rhs.micros <= i64::MAX && self.micros + rhs.micros <= i64::MAX }
    open spec fn add_spec(self, rhs: Duration) -> Instant { Instant { micros: (self.micros + rhs.micros) as i64 } }
}

impl ops::AddAssign<Duration> for Instant {
    fn add_assign(&mut self, rhs: Duration) {
        self.micros += rhs.total_micros() as i64;
    }
}

// [N2]
impl vstd::std_specs::ops::AddAssignSpecImpl<Duration> for Instant {
    open spec fn obeys_add_assign_spec() -> bool { true }
    open spec fn add_assign_req(&self, rhs: Duration) -> bool { rhs.micros <= i64::MAX && self.micros + rhs.micros <= i64::MAX }
    open spec fn add_assign_spec(&self, rhs: Duration) -> &Instant { &Instant { micros: (self.micros + rhs.micros) as i64 } }
}

impl ops::Sub<Duration> for Instant {
    type Output = Instant;

    fn sub(self, rhs: Duration) -> Instant {
        Instant::from_micros(self.micros - rhs.total_micros() as i64)
    }
}

// [N2] `Instant - Duration`: the difference fits an `i64`.
impl vstd::std_specs::ops::SubSpecImpl<Duration> for Instant {
    open spec fn obeys_sub_spec() -> bool { true }
    open spec fn sub_req(self, rhs: Duration) -> bool { rhs.micros <= i64::MAX && self.micros - rhs.micros >= i64::MIN }
    open spec fn sub_spec(self, rhs: Duration) -> Instant { Instant { micros: (self.micros - rhs.micros) as i64 } }
}

impl ops::SubAssign<Duration> for Instant {
    fn sub_assign(&mut self, rhs: Duration) {
        self.micros -= rhs.total_micros() as i64;
    }
}

// [N2]
impl vstd::std_specs::ops::SubAssignSpecImpl<Duration> for Instant {
    open spec fn obeys_sub_assign_spec() -> bool { true }
    open spec fn sub_assign_req(&self, rhs: Duration) -> bool { rhs.micros <= i64::MAX && self.micros - rhs.micros >= i64::MIN }
    open spec fn sub_assign_spec(&self, rhs: Duration) -> &Instant { &Instant { micros: (self.micros - rhs.micros) as i64 } }
}

impl ops::Sub<Instant> for Instant {
    type Output = Duration;

    fn sub(self, rhs: Instant) -> Duration {
        Duration::from_micros((self.micros - rhs.micros).unsigned_abs())
    }
}

// [N2] `Instant - Instant` is the absolute difference; it fits an `i64` before `unsigned_abs`.
impl vstd::std_specs::ops::SubSpecImpl<Instant> for Instant {
    open spec fn obeys_sub_spec() -> bool { true }
    open spec fn sub_req(self, rhs: Instant) -> bool { i64::MIN <= self.micros - rhs.micros <= i64::MAX }
    open spec fn sub_spec(self, rhs: Instant) -> Duration {
        Duration { micros: (if self.micros >= rhs.micros { self.micros - rhs.micros } else { rhs.micros - self.micros }) as u64 }
    }
}

/// A relative amount of time.
#[derive(Debug, Default, Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Structural)] // [port, NT6] `Structural`: `==` is structural equality for Verus
pub struct Duration {
    pub micros: u64, // [port, NT5] public so that specifications can name it
}

// [N3, T7] `Instant`'s derived `PartialOrd` compares its one field, as `Duration`'s below (trusted:
// Verus does not check a `*SpecImpl` against a derived impl). The coupling reads timer expiry through it.
#[verifier::assume_external_impl]
impl vstd::std_specs::cmp::PartialOrdSpecImpl for Instant {
    open spec fn obeys_partial_cmp_spec() -> bool { true }
    open spec fn partial_cmp_spec(&self, other: &Instant) -> Option<core::cmp::Ordering> {
        if self.micros < other.micros { Some(core::cmp::Ordering::Less) }
        else if self.micros == other.micros { Some(core::cmp::Ordering::Equal) }
        else { Some(core::cmp::Ordering::Greater) }
    }
}

// [N2, T7] `Duration`'s derived `Ord` orders by its one field. Verus does not check a `*SpecImpl`
// against a derived impl, so this states (trusted) what the derive does; `.min()` / `.max()` rely on it.
impl vstd::std_specs::cmp::OrdSpecImpl for Duration {
    open spec fn obeys_cmp_spec() -> bool { true }
    open spec fn cmp_spec(&self, other: &Duration) -> core::cmp::Ordering {
        if self.micros < other.micros { core::cmp::Ordering::Less }
        else if self.micros == other.micros { core::cmp::Ordering::Equal }
        else { core::cmp::Ordering::Greater }
    }
}

// [T7] The derived `PartialOrd`, the same order as `Ord` above (trusted, as `Instant`'s). Since Verus
// 0.2026.10.18, vstd's `Ord::min` / `Ord::max` specify the result only when both specs are given and agree.
impl vstd::std_specs::cmp::PartialOrdSpecImpl for Duration {
    open spec fn obeys_partial_cmp_spec() -> bool { true }
    open spec fn partial_cmp_spec(&self, other: &Duration) -> Option<core::cmp::Ordering> {
        if self.micros < other.micros { Some(core::cmp::Ordering::Less) }
        else if self.micros == other.micros { Some(core::cmp::Ordering::Equal) }
        else { Some(core::cmp::Ordering::Greater) }
    }
}

impl Duration {
    pub exec const ZERO: Duration ensures Self::ZERO.micros == 0 { Duration::from_micros(0) } // [port, T3]
    /// The longest possible duration we can encode.
    pub exec const MAX: Duration ensures Self::MAX.micros == u64::MAX { Duration::from_micros(u64::MAX) } // [port, T3]
    /// Create a new `Duration` from a number of microseconds.
    pub const fn from_micros(micros: u64) -> (r: Duration)
        ensures r.micros == micros, // [N2]
    {
        Duration { micros }
    }

    /// Create a new `Duration` from a number of milliseconds.
    pub const fn from_millis(millis: u64) -> (r: Duration)
        requires millis * 1000 <= u64::MAX, // [N2]
        ensures r.micros == millis * 1000,
    {
        Duration {
            micros: millis * 1000,
        }
    }

    /// Create a new `Duration` from a number of seconds.
    pub const fn from_secs(secs: u64) -> (r: Duration)
        requires secs * 1000000 <= u64::MAX, // [N2]
        ensures r.micros == secs * 1000000,
    {
        Duration {
            micros: secs * 1000000,
        }
    }

    /// The fractional number of milliseconds in this `Duration`.
    pub const fn millis(&self) -> (r: u64)
        ensures r == self.micros / 1000 % 1000, // [N2]
    {
        self.micros / 1000 % 1000
    }

    /// The fractional number of milliseconds in this `Duration`.
    pub const fn micros(&self) -> (r: u64)
        ensures r == self.micros % 1000000, // [N2]
    {
        self.micros % 1000000
    }

    /// The number of whole seconds in this `Duration`.
    pub const fn secs(&self) -> (r: u64)
        ensures r == self.micros / 1000000, // [N2]
    {
        self.micros / 1000000
    }

    /// The total number of milliseconds in this `Duration`.
    pub const fn total_millis(&self) -> (r: u64)
        ensures r == self.micros / 1000, // [N2]
    {
        self.micros / 1000
    }

    /// The total number of microseconds in this `Duration`.
    pub const fn total_micros(&self) -> (r: u64)
        ensures r == self.micros, // [N2]
    {
        self.micros
    }
}

} // verus! [port, T8]

impl fmt::Display for Duration {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}.{:03}s", self.secs(), self.millis())
    }
}

#[cfg(feature = "defmt")]
impl defmt::Format for Duration {
    fn format(&self, f: defmt::Formatter) {
        defmt::write!(f, "{}.{:03}s", self.secs(), self.millis());
    }
}

verus! { // [port, T8]

impl ops::Add<Duration> for Duration {
    type Output = Duration;

    fn add(self, rhs: Duration) -> Duration {
        Duration::from_micros(self.micros + rhs.total_micros())
    }
}

// [N2]
impl vstd::std_specs::ops::AddSpecImpl<Duration> for Duration {
    open spec fn obeys_add_spec() -> bool { true }
    open spec fn add_req(self, rhs: Duration) -> bool { self.micros + rhs.micros <= u64::MAX }
    open spec fn add_spec(self, rhs: Duration) -> Duration { Duration { micros: (self.micros + rhs.micros) as u64 } }
}

impl ops::AddAssign<Duration> for Duration {
    fn add_assign(&mut self, rhs: Duration) {
        self.micros += rhs.total_micros();
    }
}

// [N2]
impl vstd::std_specs::ops::AddAssignSpecImpl<Duration> for Duration {
    open spec fn obeys_add_assign_spec() -> bool { true }
    open spec fn add_assign_req(&self, rhs: Duration) -> bool { self.micros + rhs.micros <= u64::MAX }
    open spec fn add_assign_spec(&self, rhs: Duration) -> &Duration { &Duration { micros: (self.micros + rhs.micros) as u64 } }
}

impl ops::Sub<Duration> for Duration {
    type Output = Duration;

    fn sub(self, rhs: Duration) -> Duration {
        Duration::from_micros(
            self.micros
                .checked_sub(rhs.total_micros())
                .expect("overflow when subtracting durations"),
        )
    }
}

// [N2] the original panics ("overflow when subtracting durations") unless `rhs <= self`.
impl vstd::std_specs::ops::SubSpecImpl<Duration> for Duration {
    open spec fn obeys_sub_spec() -> bool { true }
    open spec fn sub_req(self, rhs: Duration) -> bool { rhs.micros <= self.micros }
    open spec fn sub_spec(self, rhs: Duration) -> Duration { Duration { micros: (self.micros - rhs.micros) as u64 } }
}

impl ops::SubAssign<Duration> for Duration {
    fn sub_assign(&mut self, rhs: Duration) {
        self.micros = self
            .micros
            .checked_sub(rhs.total_micros())
            .expect("overflow when subtracting durations");
    }
}

// [N2]
impl vstd::std_specs::ops::SubAssignSpecImpl<Duration> for Duration {
    open spec fn obeys_sub_assign_spec() -> bool { true }
    open spec fn sub_assign_req(&self, rhs: Duration) -> bool { rhs.micros <= self.micros }
    open spec fn sub_assign_spec(&self, rhs: Duration) -> &Duration { &Duration { micros: (self.micros - rhs.micros) as u64 } }
}

impl ops::Mul<u32> for Duration {
    type Output = Duration;

    fn mul(self, rhs: u32) -> Duration {
        Duration::from_micros(self.micros * rhs as u64)
    }
}

// [N2]
impl vstd::std_specs::ops::MulSpecImpl<u32> for Duration {
    open spec fn obeys_mul_spec() -> bool { true }
    open spec fn mul_req(self, rhs: u32) -> bool { self.micros * rhs <= u64::MAX }
    open spec fn mul_spec(self, rhs: u32) -> Duration { Duration { micros: (self.micros * rhs) as u64 } }
}

impl ops::MulAssign<u32> for Duration {
    fn mul_assign(&mut self, rhs: u32) {
        self.micros *= rhs as u64;
    }
}

// [N2]
impl vstd::std_specs::ops::MulAssignSpecImpl<u32> for Duration {
    open spec fn obeys_mul_assign_spec() -> bool { true }
    open spec fn mul_assign_req(&self, rhs: u32) -> bool { self.micros * rhs <= u64::MAX }
    open spec fn mul_assign_spec(&self, rhs: u32) -> &Duration { &Duration { micros: (self.micros * rhs) as u64 } }
}

impl ops::Div<u32> for Duration {
    type Output = Duration;

    fn div(self, rhs: u32) -> Duration {
        Duration::from_micros(self.micros / rhs as u64)
    }
}

// [N2]
impl vstd::std_specs::ops::DivSpecImpl<u32> for Duration {
    open spec fn obeys_div_spec() -> bool { true }
    open spec fn div_req(self, rhs: u32) -> bool { rhs != 0 }
    open spec fn div_spec(self, rhs: u32) -> Duration { Duration { micros: (self.micros / (rhs as u64)) as u64 } }
}

impl ops::DivAssign<u32> for Duration {
    fn div_assign(&mut self, rhs: u32) {
        self.micros /= rhs as u64;
    }
}

// [N2]
impl vstd::std_specs::ops::DivAssignSpecImpl<u32> for Duration {
    open spec fn obeys_div_assign_spec() -> bool { true }
    open spec fn div_assign_req(&self, rhs: u32) -> bool { rhs != 0 }
    open spec fn div_assign_spec(&self, rhs: u32) -> &Duration { &Duration { micros: (self.micros / (rhs as u64)) as u64 } }
}

impl ops::Shl<u32> for Duration {
    type Output = Duration;

    fn shl(self, rhs: u32) -> Duration {
        Duration::from_micros(self.micros << rhs)
    }
}

// [N2] a shift by 64 or more panics in the original (debug) and is unspecified in release.
impl vstd::std_specs::ops::ShlSpecImpl<u32> for Duration {
    open spec fn obeys_shl_spec() -> bool { true }
    open spec fn shl_req(self, rhs: u32) -> bool { rhs < 64 }
    open spec fn shl_spec(self, rhs: u32) -> Duration { Duration { micros: (self.micros << rhs) as u64 } }
}

impl ops::ShlAssign<u32> for Duration {
    fn shl_assign(&mut self, rhs: u32) {
        self.micros <<= rhs;
    }
}

// [N2]
impl vstd::std_specs::ops::ShlAssignSpecImpl<u32> for Duration {
    open spec fn obeys_shl_assign_spec() -> bool { true }
    open spec fn shl_assign_req(&self, rhs: u32) -> bool { rhs < 64 }
    open spec fn shl_assign_spec(&self, rhs: u32) -> &Duration { &Duration { micros: (self.micros << rhs) as u64 } }
}

impl ops::Shr<u32> for Duration {
    type Output = Duration;

    fn shr(self, rhs: u32) -> Duration {
        Duration::from_micros(self.micros >> rhs)
    }
}

// [N2]
impl vstd::std_specs::ops::ShrSpecImpl<u32> for Duration {
    open spec fn obeys_shr_spec() -> bool { true }
    open spec fn shr_req(self, rhs: u32) -> bool { rhs < 64 }
    open spec fn shr_spec(self, rhs: u32) -> Duration { Duration { micros: (self.micros >> rhs) as u64 } }
}

impl ops::ShrAssign<u32> for Duration {
    fn shr_assign(&mut self, rhs: u32) {
        self.micros >>= rhs;
    }
}

// [N2]
impl vstd::std_specs::ops::ShrAssignSpecImpl<u32> for Duration {
    open spec fn obeys_shr_assign_spec() -> bool { true }
    open spec fn shr_assign_req(&self, rhs: u32) -> bool { rhs < 64 }
    open spec fn shr_assign_spec(&self, rhs: u32) -> &Duration { &Duration { micros: (self.micros >> rhs) as u64 } }
}

} // verus! [port, T8] the conversions to and from `core::time::Duration` are the host's

impl From<::core::time::Duration> for Duration {
    fn from(other: ::core::time::Duration) -> Duration {
        Duration::from_micros(other.as_secs() * 1000000 + other.subsec_micros() as u64)
    }
}

impl From<Duration> for ::core::time::Duration {
    fn from(val: Duration) -> Self {
        ::core::time::Duration::from_micros(val.total_micros())
    }
}
