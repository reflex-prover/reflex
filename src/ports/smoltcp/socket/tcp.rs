//! Port of smoltcp `src/socket/tcp.rs` (pinned: third_party/smoltcp.lock).
//! Seeded by scripts/port_seed_smoltcp.py (import re-anchoring, feature resolution,
//! test module not carried); every further edit is logged in
//! docs/ghost-log/smoltcp/port-audit.md. Measure with scripts/port_diff_smoltcp.sh.

// Heads up! Before working on this file you should read, at least, RFC 793 and
// the parts of RFC 1122 that discuss TCP, as well as RFC 7323 for some of the TCP options.
// Consult RFC 7414 when implementing a new feature.

use core::fmt::Display;
#[cfg(feature = "async")]
use core::task::Waker;
use core::{fmt, mem};

use crate::ports::smoltcp::shims::phy::PacketMeta;
#[cfg(feature = "async")]
use crate::ports::smoltcp::socket::WakerRegistration;
use crate::ports::smoltcp::socket::{Context, PollAt};
use crate::ports::smoltcp::storage::{Assembler, RingBuffer};
use crate::ports::smoltcp::time::{Duration, Instant};
use crate::ports::smoltcp::wire::{
    IpAddress, IpEndpoint, IpListenEndpoint, IpProtocol, IpRepr, TCP_HEADER_LEN, TcpControl,
    TcpRepr, TcpSeqNumber, TcpTimestampGenerator, TcpTimestampRepr,
};

mod congestion;

macro_rules! tcp_trace {
    ($($arg:expr),*) => (net_log!(trace, $($arg),*));
}

use vstd::prelude::*;
use crate::ports::smoltcp::wire::tcp::wrap32; // [N2]
use crate::protocol::Tcp::types::{range, Segment, seg_len, seg_end, data_start, data_end}; // [N3] the endpoint spec and its ghost log (coupling.md)
use crate::protocol::Tcp::endpoint::{Endpoint, Open, fin_slot, rcv_point, emit_ok, window_ok, text_end, mark_done, store};
use crate::protocol::Tcp::ghost_log::{Rec, chain_ok, run_end, lemma_chain_concat, Entry, replay, log_inv, last_now, lemma_push,
    lemma_push_chain, lemma_replay_concat, lemma_empty_log, rec_entries, entries_of}; // [N10-2] the log on the shared core
use crate::protocol::Tcp::ghost_log::{grows_by, rec_sends, sent_seq, no_recv, consumes_seg, lemma_grows_nil, lemma_grows_push,
    lemma_grows_concat, lemma_replay_rec, lemma_rec_sends_concat, app_recs, lemma_app_none, lemma_app_recs, lemma_app_one}; // [N10-3] what a call's records say about its I/O
use crate::ports::smoltcp::socket::{WireSeg, wire_of, TcpIo}; // [N10-3], [A24]
use crate::protocol::Tcp::ghost_log::consumed_at; // [A24]
use crate::protocol::ghost_log_core::sends_between; // [A24]
use crate::protocol::ghost_log_io::{IoRec, sent_gains, sent_same, recvd_gains, recvd_same, sent_equal, recvd_among, gain, lemma_gain_of}; // [A24] the I/O records and their step predicates
use crate::protocol::Tcp::endpoint::{Step, endpoint_step, fresh};
use crate::protocol::Tcp::view::{wrapm, tcp_cfg, unacked, ep_ok, unwrap};
use crate::protocol::Tcp::compose::{streams_ok, count, nsegs, sched_ok, causal, certs_ok, ds_at, lemma_ds_props, lemma_seg_pre_end,
    theorem_compose_streams}; // [N10-4] the composition on the shared library
use crate::ports::smoltcp::shims::config::ASSEMBLER_MAX_SEGMENT_COUNT; // [port, T3] the SACK loops

// [port, N2] The module is inside `verus!` (formatting and `Error` impls outside, the code unmoved).
// [N2 R1] marks a body not yet verified: trusted until N2 removes the mark (port-audit.md §5).
verus! {

use crate::protocol::ghost_log_handle::GLog; // [A21]
use crate::protocol::Tcp::ghost_log::TcpP; // [A21]
broadcast use {crate::ports::smoltcp::shims::std_specs::lemma_usize_leading_zeros_bounds, crate::ports::smoltcp::storage::RingBuffer::lemma_content_len, crate::protocol::ghost_log_handle::GLog::lemma_spec_of, crate::protocol::ghost_log_handle::GLog::lemma_spec_of_from, crate::protocol::ghost_log_handle::GLog::lemma_of_view}; // [N3]; [A21] a handle is its records

/// Error returned by [`Socket::listen`]
#[derive(Debug, PartialEq, Eq, Clone, Copy, Structural)] // [port, NT6] `Structural`: `==` is structural equality for Verus
#[cfg_attr(feature = "defmt", derive(defmt::Format))]
pub enum ListenError {
    InvalidState,
    Unaddressable,
}

} // verus! [port, T8]

impl Display for ListenError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match *self {
            ListenError::InvalidState => write!(f, "invalid state"),
            ListenError::Unaddressable => write!(f, "unaddressable destination"),
        }
    }
}

verus! { // [port, T8]

} // verus! [port, T8]

impl core::error::Error for ListenError {}

verus! { // [port, T8]

/// Error returned by [`Socket::connect`]
#[derive(Debug, PartialEq, Eq, Clone, Copy, Structural)] // [port, NT6] `Structural`: `==` is structural equality for Verus
#[cfg_attr(feature = "defmt", derive(defmt::Format))]
pub enum ConnectError {
    InvalidState,
    Unaddressable,
}

} // verus! [port, T8]

impl Display for ConnectError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match *self {
            ConnectError::InvalidState => write!(f, "invalid state"),
            ConnectError::Unaddressable => write!(f, "unaddressable destination"),
        }
    }
}

verus! { // [port, T8]

} // verus! [port, T8]

impl core::error::Error for ConnectError {}

verus! { // [port, T8]

/// Error returned by [`Socket::send`]
#[derive(Debug, PartialEq, Eq, Clone, Copy, Structural)] // [port, NT6] `Structural`: `==` is structural equality for Verus
#[cfg_attr(feature = "defmt", derive(defmt::Format))]
pub enum SendError {
    InvalidState,
}

} // verus! [port, T8]

impl Display for SendError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match *self {
            SendError::InvalidState => write!(f, "invalid state"),
        }
    }
}

verus! { // [port, T8]

} // verus! [port, T8]

impl core::error::Error for SendError {}

verus! { // [port, T8]

/// Error returned by [`Socket::recv`]
#[derive(Debug, PartialEq, Eq, Clone, Copy, Structural)] // [port, NT6] `Structural`: `==` is structural equality for Verus
#[cfg_attr(feature = "defmt", derive(defmt::Format))]
pub enum RecvError {
    InvalidState,
    Finished,
}

} // verus! [port, T8]

impl Display for RecvError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match *self {
            RecvError::InvalidState => write!(f, "invalid state"),
            RecvError::Finished => write!(f, "operation finished"),
        }
    }
}

verus! { // [port, T8]

} // verus! [port, T8]

impl core::error::Error for RecvError {}

verus! { // [port, T8]

/// A TCP socket ring buffer.
pub type SocketBuffer<'a> = RingBuffer<'a, u8>;

/// The state of a TCP socket, according to [RFC 793].
///
/// [RFC 793]: https://tools.ietf.org/html/rfc793
#[derive(Debug, PartialEq, Eq, Clone, Copy, Structural)] // [port, NT6] `Structural`: `==` is structural equality for Verus
#[cfg_attr(feature = "defmt", derive(defmt::Format))]
pub enum State {
    Closed,
    Listen,
    SynSent,
    SynReceived,
    Established,
    FinWait1,
    FinWait2,
    CloseWait,
    Closing,
    LastAck,
    TimeWait,
}

} // verus! [port, T8]

impl fmt::Display for State {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match *self {
            State::Closed => write!(f, "CLOSED"),
            State::Listen => write!(f, "LISTEN"),
            State::SynSent => write!(f, "SYN-SENT"),
            State::SynReceived => write!(f, "SYN-RECEIVED"),
            State::Established => write!(f, "ESTABLISHED"),
            State::FinWait1 => write!(f, "FIN-WAIT-1"),
            State::FinWait2 => write!(f, "FIN-WAIT-2"),
            State::CloseWait => write!(f, "CLOSE-WAIT"),
            State::Closing => write!(f, "CLOSING"),
            State::LastAck => write!(f, "LAST-ACK"),
            State::TimeWait => write!(f, "TIME-WAIT"),
        }
    }
}

verus! { // [port, T8]

// [N2] The bounds the exec obligations rest on (roadmap §5):
// - NG-clock: the host's clock `cx.now()` is in [0, 2^62] microseconds (146,000 years);
// - NG-config: a duration the application configures is at most 2^60 microseconds (36,500 years);
// - every instant the socket stores is then at most `NOW_MAX + 2 * DUR_MAX`, far from `i64::MAX`.
pub open spec fn now_max() -> int { 0x4000_0000_0000_0000 }
pub open spec fn dur_max() -> int { 0x1000_0000_0000_0000 }
pub open spec fn instant_ok(t: Instant) -> bool { 0 <= t.micros <= now_max() + 2 * dur_max() }
pub open spec fn now_ok(t: Instant) -> bool { 0 <= t.micros <= now_max() }
pub open spec fn duration_ok(d: Duration) -> bool { d.micros <= dur_max() }
pub open spec fn opt_duration_ok(d: Option<Duration>) -> bool { d matches Some(x) ==> duration_ok(x) }

/// [fix TCP-02] The longest timer setting: 2^60 microseconds (about 36,000 years), `dur_max()`. A
/// longer duration is clamped to it, so that a clock reading plus a setting stays within `Instant`.
const MAX_TIMER_DURATION_MICROS: u64 = 0x1000_0000_0000_0000;

/// [fix TCP-02] A timer setting clamped to `MAX_TIMER_DURATION_MICROS`.
fn clamp_timer_duration(d: Option<Duration>) -> (r: Option<Duration>)
    ensures opt_duration_ok(r), d is None ==> r is None, opt_duration_ok(d) ==> r == d,
{
    match d {
        Some(x) => if x.total_micros() > MAX_TIMER_DURATION_MICROS {
            Some(Duration::from_micros(MAX_TIMER_DURATION_MICROS))
        } else {
            Some(x)
        },
        None => None,
    }
}

/// [N2] The largest RTT sample the estimator's `u32` arithmetic takes without overflow:
/// `srtt * 7 + sample` must fit, so `8 * 2^29 = 2^32`.
pub const RTT_SAMPLE_MAX: u32 = 0x1FFF_FFFF;

/// [N2, NG-clock] An RTT sample (the time from a segment's first transmission to its
/// acknowledgment, in milliseconds, truncated to `u32`) is at most `RTT_SAMPLE_MAX` (6.2 days). An
/// unretransmitted segment is acknowledged within an RTO (at most 60 s) unless the host stops
/// polling; a longer stall overflows `RttEstimator::sample` (failure-log.md #1).
#[verifier::external_body]
pub proof fn axiom_rtt_sample_bounded(sample: u32)
    ensures sample <= RTT_SAMPLE_MAX,
{
}

/// RFC 6298: (2.1) Until a round-trip time (RTT) measurement has been made for a
/// segment sent between the sender and receiver, the sender SHOULD
/// set RTO <- 1 second,
const RTTE_INITIAL_RTO: u16 = 1000;

// Minimum "safety margin" for the RTO that kicks in when the
// variance gets very low.
const RTTE_MIN_MARGIN: u32 = 5;

/// K, according to RFC 6298
const RTTE_K: u32 = 4;

// RFC 6298 (2.4): Whenever RTO is computed, if it is less than 1 second, then the
// RTO SHOULD be rounded up to 1 second.
const RTTE_MIN_RTO: u16 = 1000;

// RFC 6298 (2.5) A maximum value MAY be placed on RTO provided it is at least 60
// seconds
const RTTE_MAX_RTO: u16 = 60_000;

/// Convert a user-supplied RTO to milliseconds, clamped to a usable range.
fn rto_millis(duration: Duration) -> (r: u16)
    ensures 1 <= r <= RTTE_MAX_RTO, // [N2]
{
    duration.total_millis().clamp(1, RTTE_MAX_RTO as u64) as u16
}

#[derive(Debug, Clone, Copy)]
#[cfg_attr(feature = "defmt", derive(defmt::Format))]
struct RttEstimator {
    /// true if we have made at least one rtt measurement.
    have_measurement: bool,
    // Using u32 instead of Duration to save space (Duration is i64)
    /// Smoothed RTT
    srtt: u32,
    /// RTT variance.
    rttvar: u32,
    /// Retransmission Time-Out
    rto: u16,
    /// Lower bound for the computed RTO.
    min_rto: u16,
    /// RTO used until the first RTT measurement has been made.
    initial_rto: u16,
    timestamp: Option<(Instant, TcpSeqNumber)>,
    max_seq_sent: Option<TcpSeqNumber>,
    rto_count: u8,
}

impl Default for RttEstimator {
    fn default() -> (r: Self)
        ensures r.inv(), // [N2]
    {
        Self {
            have_measurement: false,
            srtt: 0,   // ignored, will be overwritten on first measurement.
            rttvar: 0, // ignored, will be overwritten on first measurement.
            rto: RTTE_INITIAL_RTO,
            min_rto: RTTE_MIN_RTO,
            initial_rto: RTTE_INITIAL_RTO,
            timestamp: None,
            max_seq_sent: None,
            rto_count: 0,
        }
    }
}

impl RttEstimator {
    /// [N2] The estimator's state stays where its `u32` / `u16` arithmetic cannot overflow.
    pub closed spec fn inv(&self) -> bool {
        &&& self.srtt <= RTT_SAMPLE_MAX && self.rttvar <= RTT_SAMPLE_MAX
        &&& self.rto <= RTTE_MAX_RTO && self.min_rto <= RTTE_MAX_RTO && self.initial_rto <= RTTE_MAX_RTO
        &&& self.rto_count < 3
        &&& self.timestamp matches Some((t, _)) ==> instant_ok(t)
    }

    /// Discard the current estimate, keeping the configured RTO bounds.
    fn reset(&mut self)
        requires old(self).inv(), // [N2]
        ensures self.inv(),
    {
        *self = Self {
            rto: self.initial_rto,
            min_rto: self.min_rto,
            initial_rto: self.initial_rto,
            ..Self::default()
        };
    }

    fn retransmission_timeout(&self) -> (r: Duration)
        requires self.inv(), // [N2]
        ensures r.micros == self.rto * 1000, r.micros <= RTTE_MAX_RTO * 1000,
    {
        Duration::from_millis(self.rto as _)
    }

    fn smoothed_rtt(&self) -> (r: u32)
        requires self.inv(), // [N2]
        ensures r <= RTT_SAMPLE_MAX,
    {
        if self.have_measurement { self.srtt } else { 0 }
    }

    fn sample(&mut self, new_rtt: u32)
        requires old(self).inv(), new_rtt <= RTT_SAMPLE_MAX, // [N2]
        ensures self.inv(), self.timestamp == old(self).timestamp,
    {
        if self.have_measurement {
            // RFC 6298 (2.3) When a subsequent RTT measurement R' is made, a host MUST set (...)
            let diff = (self.srtt as i32 - new_rtt as i32).unsigned_abs();
            self.rttvar = (self.rttvar * 3 + diff).div_ceil(4);
            self.srtt = (self.srtt * 7 + new_rtt).div_ceil(8);
        } else {
            // RFC 6298 (2.2) When the first RTT measurement R is made, the host MUST set (...)
            self.have_measurement = true;
            self.srtt = new_rtt;
            self.rttvar = new_rtt / 2;
        }

        // RFC 6298 (2.2), (2.3)
        let margin = RTTE_MIN_MARGIN.max(self.rttvar * RTTE_K);
        self.rto = (self.srtt + margin).clamp(self.min_rto as u32, RTTE_MAX_RTO as u32) as u16;

        self.rto_count = 0;

        tcp_trace!(
            "rtte: sample={:?} srtt={:?} rttvar={:?} rto={:?}",
            new_rtt,
            self.srtt,
            self.rttvar,
            self.rto
        );
    }

    fn on_send(&mut self, timestamp: Instant, seq: TcpSeqNumber)
        requires old(self).inv(), instant_ok(timestamp), // [N2]
        ensures self.inv(),
    {
        if self
            .max_seq_sent
            .map(|max_seq_sent| seq > max_seq_sent)
            .unwrap_or(true)
        {
            self.max_seq_sent = Some(seq);
            if self.timestamp.is_none() {
                self.timestamp = Some((timestamp, seq));
                tcp_trace!("rtte: sampling at seq={:?}", seq);
            }
        }
    }

    fn on_ack(&mut self, timestamp: Instant, seq: TcpSeqNumber)
        requires old(self).inv(), instant_ok(timestamp), // [N2]
        ensures self.inv(),
    {
        if let Some((sent_timestamp, sent_seq)) = self.timestamp { // [port, T3] let chain (edition 2021): `if a && let p = e` as nested `if`
            if seq >= sent_seq {
            let sample = (timestamp - sent_timestamp).total_millis() as u32; // [port, T3] the sample named for the axiom below (was the call's argument)
            proof { axiom_rtt_sample_bounded(sample); } // [N2, NG-clock]
            self.sample(sample);
            self.timestamp = None;
        } } // [port, T3] let chain (edition 2021)
    }

    fn on_rto(&mut self)
        requires old(self).inv(), // [N2]
        ensures self.inv(),
    {
        // RFC 6298 (5.5) The host MUST set RTO <- RTO * 2 ("back off the timer").  The
        // maximum value discussed in (2.5) above may be used to provide
        // an upper bound to this doubling operation.
        self.rto = (self.rto as u32 * 2).min(RTTE_MAX_RTO as u32) as u16;
        tcp_trace!("rtte: doubling rto to {:?}", self.rto);

        // RFC 6298: a TCP implementation MAY clear SRTT and RTTVAR after
        // backing off the timer multiple times as it is likely that the current
        // SRTT and RTTVAR are bogus in this situation.  Once SRTT and RTTVAR
        // are cleared, they should be initialized with the next RTT sample
        // taken per (2.2) rather than using (2.3).
        self.rto_count += 1;
        if self.rto_count >= 3 {
            self.rto_count = 0;
            self.have_measurement = false;
            tcp_trace!("rtte: too many retransmissions, clearing srtt, rttvar.");
        }
    }

    fn on_retransmit(&mut self)
        requires old(self).inv(), // [N2]
        ensures self.inv(),
    {
        if self.timestamp.is_some() {
            tcp_trace!("rtte: abort sampling due to retransmit");
        }
        self.timestamp = None;
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Structural)] // [port, NT6] `Structural`: `==` is structural equality for Verus
#[cfg_attr(feature = "defmt", derive(defmt::Format))]
enum Timer {
    Idle {
        keep_alive_at: Option<Instant>,
    },
    Retransmit {
        expires_at: Instant,
    },
    FastRetransmit,
    ZeroWindowProbe {
        expires_at: Instant,
        delay: Duration,
    },
    Close {
        expires_at: Instant,
    },
}

exec const ACK_DELAY_DEFAULT: Duration ensures ACK_DELAY_DEFAULT.micros == 10_000 { Duration::from_millis(10) } // [port, T3]
exec const CLOSE_DELAY: Duration ensures CLOSE_DELAY.micros == 10_000_000 { Duration::from_millis(10_000) } // [port, T3]

impl Timer {
    /// [N2] Every instant the timer holds is in range; a probe's delay is at most the maximum RTO.
    spec fn inv(&self) -> bool {
        match *self {
            Timer::Idle { keep_alive_at } => keep_alive_at matches Some(t) ==> instant_ok(t),
            Timer::Retransmit { expires_at } => instant_ok(expires_at),
            Timer::FastRetransmit => true,
            Timer::ZeroWindowProbe { expires_at, delay } => instant_ok(expires_at) && delay.micros <= RTTE_MAX_RTO * 1000,
            Timer::Close { expires_at } => instant_ok(expires_at),
        }
    }

    fn new() -> (r: Timer)
        ensures r.inv(), !(r is Close), // [N2], [N3]
    {
        Timer::Idle {
            keep_alive_at: None,
        }
    }

    fn should_keep_alive(&self, timestamp: Instant) -> (r: bool)
        ensures r == (*self matches Timer::Idle { keep_alive_at: Some(k) } && k.micros <= timestamp.micros), // [N3]
    {
        match *self {
            Timer::Idle {
                keep_alive_at: Some(keep_alive_at),
            } if timestamp >= keep_alive_at => true,
            _ => false,
        }
    }

    fn should_retransmit(&self, timestamp: Instant) -> (r: bool)
        ensures r == ((*self matches Timer::Retransmit { expires_at } && expires_at.micros <= timestamp.micros)
            || *self is FastRetransmit), // [N3]
    {
        match *self {
            Timer::Retransmit { expires_at } if timestamp >= expires_at => true,
            Timer::FastRetransmit => true,
            _ => false,
        }
    }

    fn should_close(&self, timestamp: Instant) -> (r: bool)
        ensures r ==> (*self matches Timer::Close { expires_at } && expires_at.micros <= timestamp.micros), // [N3]
    {
        match *self {
            Timer::Close { expires_at } if timestamp >= expires_at => true,
            _ => false,
        }
    }

    fn should_zero_window_probe(&self, timestamp: Instant) -> (r: bool)
        ensures r ==> *self is ZeroWindowProbe, // [N3]
    {
        match *self {
            Timer::ZeroWindowProbe { expires_at, .. } if timestamp >= expires_at => true,
            _ => false,
        }
    }

    fn poll_at(&self) -> PollAt {
        match *self {
            Timer::Idle {
                keep_alive_at: Some(keep_alive_at),
            } => PollAt::Time(keep_alive_at),
            Timer::Idle {
                keep_alive_at: None,
            } => PollAt::Ingress,
            Timer::ZeroWindowProbe { expires_at, .. } => PollAt::Time(expires_at),
            Timer::Retransmit { expires_at, .. } => PollAt::Time(expires_at),
            Timer::FastRetransmit => PollAt::Now,
            Timer::Close { expires_at } => PollAt::Time(expires_at),
        }
    }

    fn set_for_idle(&mut self, timestamp: Instant, interval: Option<Duration>)
        requires now_ok(timestamp), opt_duration_ok(interval), // [N2]
        ensures self.inv(), *self is Idle, // [N3]
    {
        *self = Timer::Idle {
            keep_alive_at: interval.map(|interval: Duration| -> (r: Instant)
                requires now_ok(timestamp), duration_ok(interval), // [N2] the closure's contract
                ensures instant_ok(r),
            { timestamp + interval }),
        }
    }

    fn set_keep_alive(&mut self)
        requires old(self).inv(), // [N2]
        ensures self.inv(), (*self is Close) == (*old(self) is Close), // [N3]
    {
        if let Timer::Idle { keep_alive_at } = self { // [port, T3] let chain (edition 2021): `if a && let p = e` as nested `if`
            if keep_alive_at.is_none() {
            *keep_alive_at = Some(Instant::from_millis(0))
        } } // [port, T3] let chain (edition 2021)
    }

    fn rewind_keep_alive(&mut self, timestamp: Instant, interval: Option<Duration>)
        requires old(self).inv(), now_ok(timestamp), opt_duration_ok(interval), // [N2]
        ensures self.inv(), (*self is Close) == (*old(self) is Close), // [N3]
    {
        if let Timer::Idle { keep_alive_at } = self {
            *keep_alive_at = interval.map(|interval: Duration| -> (r: Instant)
                requires now_ok(timestamp), duration_ok(interval), // [N2] the closure's contract
                ensures instant_ok(r),
            { timestamp + interval })
        }
    }

    fn set_for_retransmit(&mut self, timestamp: Instant, delay: Duration)
        requires old(self).inv(), now_ok(timestamp), duration_ok(delay), // [N2]
        ensures self.inv(), (*self is Close) == (*old(self) is Close), // [N3]
    {
        match *self {
            Timer::Idle { .. }
            | Timer::FastRetransmit
            | Timer::Retransmit { .. }
            | Timer::ZeroWindowProbe { .. } => {
                *self = Timer::Retransmit {
                    expires_at: timestamp + delay,
                }
            }
            Timer::Close { .. } => (),
        }
    }

    fn set_for_fast_retransmit(&mut self)
        ensures self.inv(), !(*self is Close), // [N2], [N3]
    {
        *self = Timer::FastRetransmit
    }

    fn set_for_close(&mut self, timestamp: Instant)
        requires now_ok(timestamp), // [N2]
        ensures self.inv(), *self is Close, // [N3]
    {
        *self = Timer::Close {
            expires_at: timestamp + CLOSE_DELAY,
        }
    }

    fn set_for_zero_window_probe(&mut self, timestamp: Instant, delay: Duration)
        requires now_ok(timestamp), delay.micros <= RTTE_MAX_RTO * 1000, // [N2]
        ensures self.inv(), !(*self is Close), // [N3]
    {
        *self = Timer::ZeroWindowProbe {
            expires_at: timestamp + delay,
            delay,
        }
    }

    fn rewind_zero_window_probe(&mut self, timestamp: Instant)
        requires old(self).inv(), now_ok(timestamp), // [N2]
        ensures self.inv(), (*self is Close) == (*old(self) is Close), // [N3]
    {
        if let Timer::ZeroWindowProbe { mut delay, .. } = *self {
            delay = (delay * 2).min(Duration::from_millis(RTTE_MAX_RTO as _));
            *self = Timer::ZeroWindowProbe {
                expires_at: timestamp + delay,
                delay,
            }
        }
    }

    fn is_idle(&self) -> (r: bool)
        ensures r == (*self is Idle), // [N3]
    {
        matches!(self, Timer::Idle { .. })
    }

    fn is_zero_window_probe(&self) -> (r: bool)
        ensures r == (*self is ZeroWindowProbe), // [N3]
    {
        matches!(self, Timer::ZeroWindowProbe { .. })
    }

    fn is_retransmit(&self) -> bool {
        matches!(self, Timer::Retransmit { .. } | Timer::FastRetransmit)
    }
}

#[derive(Debug, PartialEq, Eq, Clone, Copy, Structural)] // [port, NT6] `Structural`: `==` is structural equality for Verus
enum AckDelayTimer {
    Idle,
    Waiting(Instant),
    Immediate,
}

#[derive(Debug, Copy, Clone, Eq, PartialEq, Structural)] // [port, NT6] `Structural`: `==` is structural equality for Verus
#[cfg_attr(feature = "defmt", derive(defmt::Format))]
struct Tuple {
    local: IpEndpoint,
    remote: IpEndpoint,
}

} // verus! [port, T8]

impl Display for Tuple {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}", self.local, self.remote)
    }
}

verus! { // [port, T8]

/// A congestion control algorithm.
#[derive(Debug, Copy, Clone, Eq, PartialEq, Structural)] // [port, NT6] `Structural`: `==` is structural equality for Verus
#[cfg_attr(feature = "defmt", derive(defmt::Format))]
pub enum CongestionControl {
    None,

    Reno,

    Cubic,
}

/// A Transmission Control Protocol socket.
///
/// A TCP socket may passively listen for connections or actively connect to another endpoint.
/// Note that, for listening sockets, there is no "backlog"; to be able to simultaneously
/// accept several connections, as many sockets must be allocated, or any new connection
/// attempts will be reset.
#[derive(Debug)]
pub struct Socket<'a> {
    state: State,
    timer: Timer,
    rtte: RttEstimator,
    assembler: Assembler,
    rx_buffer: SocketBuffer<'a>,
    rx_fin_received: bool,
    /// [fix TCP-10] Set when `close()` is called in SYN-RECEIVED: our SYN is not yet acknowledged,
    /// so the FIN waits until it is (RFC 9293 §3.10.4) and the socket then moves to FIN-WAIT-1.
    close_pending: bool,
    tx_buffer: SocketBuffer<'a>,
    /// Interval after which, if no inbound packets are received, the connection is aborted.
    timeout: Option<Duration>,
    /// Interval at which keep-alive packets will be sent.
    keep_alive: Option<Duration>,
    /// The time-to-live (IPv4) or hop limit (IPv6) value used in outgoing packets.
    hop_limit: Option<u8>,
    /// Address passed to listen(). Listen address is set when listen() is called and
    /// used every time the socket is reset back to the LISTEN state.
    listen_endpoint: IpListenEndpoint,
    /// Current 4-tuple (local and remote endpoints).
    tuple: Option<Tuple>,
    /// The sequence number corresponding to the beginning of the transmit buffer.
    /// I.e. an ACK(local_seq_no+n) packet removes n bytes from the transmit buffer.
    local_seq_no: TcpSeqNumber,
    /// The sequence number corresponding to the beginning of the receive buffer.
    /// I.e. userspace reading n bytes adds n to remote_seq_no.
    remote_seq_no: TcpSeqNumber,
    /// The last sequence number sent.
    /// I.e. in an idle socket, local_seq_no+tx_buffer.len().
    remote_last_seq: TcpSeqNumber,
    /// [fix TCP-13] One past the highest sequence number sent so far (SND.MAX). Unlike
    /// `remote_last_seq`, a retransmission timeout does not rewind it.
    remote_max_seq: TcpSeqNumber,
    /// The last acknowledgement number sent.
    /// I.e. in an idle socket, remote_seq_no+rx_buffer.len().
    remote_last_ack: Option<TcpSeqNumber>,
    /// The last window length sent.
    remote_last_win: u16,
    /// The sending window scaling factor advertised to remotes which support RFC 1323.
    /// It is zero if the window <= 64KiB and/or the remote does not support it.
    remote_win_shift: u8,
    /// The remote window size, relative to local_seq_no
    /// I.e. we're allowed to send octets until local_seq_no+remote_win_len
    remote_win_len: usize,
    /// The receive window scaling factor for remotes which support RFC 1323, None if unsupported.
    remote_win_scale: Option<u8>,
    /// Whether or not the remote supports selective ACK as described in RFC 2018.
    remote_has_sack: bool,
    /// The maximum number of data octets that the remote side may receive.
    remote_mss: usize,
    /// The timestamp of the last packet received.
    remote_last_ts: Option<Instant>,
    /// The sequence number of the last packet received, used for sACK
    local_rx_last_seq: Option<TcpSeqNumber>,
    /// The ACK number of the last packet received.
    local_rx_last_ack: Option<TcpSeqNumber>,
    /// The number of packets received directly after
    /// each other which have the same ACK number.
    local_rx_dup_acks: u8,
    /// If a fast retransmit needs to occur
    pending_fast_retransmit: bool,

    /// Duration for Delayed ACK. If None no ACKs will be delayed.
    ack_delay: Option<Duration>,
    /// Delayed ack timer. If set, packets containing exclusively
    /// ACK or window updates (ie, no data) won't be sent until expiry.
    ack_delay_timer: AckDelayTimer,

    /// Used for rate-limiting: No more challenge ACKs will be sent until this instant.
    challenge_ack_timer: Instant,

    /// Nagle's Algorithm enabled.
    nagle: bool,

    /// The congestion control algorithm.
    congestion_controller: congestion::AnyController,

    /// tsval generator - if some, tcp timestamp is enabled
    tsval_generator: Option<TcpTimestampGenerator>,

    /// 0 if not seen or timestamp not enabled
    last_remote_tsval: u32,

    #[cfg(feature = "async")]
    rx_waker: WakerRegistration,
    #[cfg(feature = "async")]
    tx_waker: WakerRegistration,

    /// If this is set, we will not send a SYN|ACK until this is unset.
    synack_paused: bool,

    // [N3] The ghost part (coupling.md §1–§2), erased at compile time.
    gh: SocketGhost,
}

/// [N3] The ghost log of the endpoint spec, and the two initial sequence numbers that turn the
/// wire's sequence numbers into the spec's offsets.
/// [A21] The socket's log handle is bound to the TCP configuration, holds no certification (the socket records
/// whole closed segments) and its records satisfy the log invariant.
pub open spec fn hlog_inv(g: GLog<TcpP>) -> bool {
    &&& g.consts() == tcp_cfg()
    &&& g.perm() is None
    &&& g.start() == crate::protocol::Tcp::endpoint::init_endpoint()
    &&& log_inv(tcp_cfg(), g@)
}

pub struct SocketGhost {
    pub log: Tracked<GLog<TcpP>>, // [A21] changed only through the handle's operations
    pub iss: Ghost<int>,
    pub irs: Ghost<int>,
    /// [A24] The packets the socket handed out, as they crossed (smoltcp/coupling.md §13): extended by
    /// `emit_recorded` (what `emit` took) and `process` (the reply it returns) only (`scripts/io_boundary_lint.py`).
    pub sent: Tracked<IoRec<TcpIo>>,
    /// [A24] The segments the socket was handed, as they crossed: extended by `process`, at entry, only.
    pub recvd: Tracked<IoRec<TcpIo>>,
}

const DEFAULT_MSS: usize = 536;

/// Minimum MSS we accept from the remote, same value as Linux's `TCP_MIN_SND_MSS`.
/// Without it, a peer advertising a tiny MSS could force segments to carry little
/// or no payload once the TCP options length is subtracted from the effective MSS,
/// stalling the connection in an endless stream of empty segments.
///
/// Must exceed the maximum possible length of the TCP options (currently 12, for
/// timestamps) so that every segment carries some payload.
const MIN_REMOTE_MSS: usize = 48;

// [N2] What every socket method preserves: the parts' own invariants and the bounds the exec
// obligations need. It grows as N2 brings more of the socket in (port-audit.md §5).
impl<'a> Socket<'a> {
    pub closed spec fn spec_state(&self) -> State {
        self.state
    }

    /// Everything but the receive-window relation, which `process` breaks for a moment (taking text
    /// the assembler held beyond the right edge) and `ack_reply` re-establishes.
    pub closed spec fn wf_core(&self) -> bool {
        &&& self.rx_buffer.wf() && self.tx_buffer.wf()
        &&& self.rx_buffer.spec_capacity() <= 0x4000_0000
        &&& self.tx_buffer.spec_capacity() <= 0x4000_0000
        &&& self.assembler.wf()
        &&& self.rtte.inv() && self.timer.inv() && self.congestion_controller.inv()
        &&& self.remote_win_shift <= 15
        &&& self.remote_win_scale matches Some(sc) ==> sc <= 14
        &&& opt_duration_ok(self.timeout) && opt_duration_ok(self.keep_alive) && opt_duration_ok(self.ack_delay)
        &&& self.remote_last_ts matches Some(t) ==> instant_ok(t)
        &&& instant_ok(self.challenge_ack_timer)
        &&& self.ack_delay_timer matches AckDelayTimer::Waiting(t) ==> instant_ok(t)
        &&& MIN_REMOTE_MSS <= self.remote_mss <= u16::MAX
        &&& self.hop_limit != Some(0u8)
        // SND.NXT is not behind SND.UNA (`remote_last_seq - local_seq_no` is defined), and what is in
        // flight is queued text plus at most a SYN and a FIN (so SND.NXT cannot wrap past SND.UNA)
        &&& 0 <= wrap32(self.remote_last_seq.0 - self.local_seq_no.0) <= self.tx_buffer.spec_len() + 2
        // the peer's window, a 16-bit field scaled by at most 14
        &&& self.remote_win_len <= 0x3FFF_C000
        // the reassembler holds data only in the free part of the receive buffer
        &&& self.assembler.spec_extent() <= self.rx_buffer.spec_capacity() - self.rx_buffer.spec_len()
    }

    /// From RCV.NXT to the right edge of the window last advertised (ACK `a`), modulo 2^32.
    pub closed spec fn rwin_rel(&self, a: TcpSeqNumber) -> i32 {
        wrap32(self.rwin_end(a) - wrap32(self.remote_seq_no.0 + self.rx_buffer.spec_len()))
    }

    /// The receive window as `process` measures it: from RCV.NXT to the right edge last advertised
    /// (0 before any ACK was sent).
    pub closed spec fn rcv_wnd(&self) -> int {
        match self.remote_last_ack { Some(a) => self.rwin_rel(a) as int, None => 0 }
    }

    /// What `process`'s ACK check establishes: an acceptable ACK acknowledges at most the octets
    /// sent (the transmit buffer, and the FIN if one was sent).
    pub closed spec fn spec_ack_ok(&self, repr: &TcpRepr, sent_syn: bool, sent_fin: bool) -> bool {
        repr.control != TcpControl::Rst ==> (repr.ack_number matches Some(ack) ==> {
            &&& 0 <= wrap32(ack.0 - self.local_seq_no.0)
            &&& wrap32(ack.0 - self.remote_max_seq.0) <= 0 // [fix TCP-13] not past SND.MAX
            &&& wrap32(ack.0 - wrap32(self.local_seq_no.0 + (sent_syn as usize))) >= 0 ==> {
                &&& wrap32(ack.0 - wrap32(self.local_seq_no.0 + (sent_syn as usize)))
                    <= self.tx_buffer.spec_len() + (sent_fin as usize)
                &&& wrap32(ack.0 - wrap32(self.local_seq_no.0 + (sent_syn as usize)))
                    <= wrap32(ack.0 - self.local_seq_no.0)
            }
        })
    }

    /// The right edge of the window last advertised (ACK `a`).
    pub closed spec fn rwin_end(&self, a: TcpSeqNumber) -> i32 {
        wrap32(a.0 + ((self.remote_last_win as usize) << self.remote_win_shift))
    }

    /// [fix TCP-05 to TCP-08] The receive-window relation reads only the receive side's fields.
    proof fn lemma_rwin_frame(a: Socket<'a>, b: Socket<'a>)
        requires a.rwin_ok(), b.rx_buffer == a.rx_buffer, b.remote_seq_no == a.remote_seq_no,
            b.remote_last_ack == a.remote_last_ack, b.remote_last_win == a.remote_last_win,
            b.remote_win_shift == a.remote_win_shift, b.rx_fin_received == a.rx_fin_received,
        ensures b.rwin_ok(),
    {
    }

    /// [fix TCP-05] After a segment is sent: it acknowledges RCV.NXT (or nothing: smoltcp's SYN), and the
    /// window it records, read with the shift, fits the free buffer.
    proof fn lemma_rwin_sent(b: Socket<'a>)
        requires b.rx_buffer.wf(), b.rx_buffer.spec_capacity() <= 0x4000_0000,
            b.remote_last_ack is None || b.remote_last_ack == Some(TcpSeqNumber(wrap32(b.remote_seq_no.0 + b.rx_buffer.spec_len()))),
            ((b.remote_last_win as usize) << b.remote_win_shift) <= b.rx_buffer.spec_capacity() - b.rx_buffer.spec_len(),
        ensures b.rwin_ok(),
    {
        b.rx_buffer.lemma_len_bound();
        if b.remote_last_ack is Some {
            lemma_wrap32_add_sub(wrap32(b.remote_seq_no.0 + b.rx_buffer.spec_len()) as int,
                ((b.remote_last_win as usize) << b.remote_win_shift) as int);
        }
    }

    /// The receive-window relation.
    pub closed spec fn rwin_ok(&self) -> bool {
        // RCV.NXT has not passed the right edge of the window last advertised (smoltcp accepts only
        // in-window text), so `last_scaled_window`'s subtraction is defined; and the window fits
        // the free part of the receive buffer, where in-window text is written
        // (failure-log #8: a FIN just past the right edge is taken, so RCV.NXT can pass it by one;
        // `last_scaled_window` is not called after a FIN)
        // [fix TCP-05 to TCP-08] RCV.NXT may pass the right edge by one: the peer's SYN taken in SYN-SENT
        // moves RCV.NXT to its ISN + 1 against an edge of its ISN plus the window smoltcp's SYN advertised
        // (0 before that SYN left), and a FIN taken at the edge passes it by one more. `process` reads
        // such a window as empty and `last_scaled_window` saturates, so the relation is not needed there
        &&& self.remote_last_ack matches Some(a) ==> -1 - (if self.rx_fin_received { 1int } else { 0int }) <= self.rwin_rel(a)
                && self.rwin_rel(a) <= self.rx_buffer.spec_capacity() - self.rx_buffer.spec_len()
        // [fix TCP-05] the window recorded, read with the shift, fits the receive buffer (a SYN's is recorded
        // in the scaled unit): the peer's SYN taken in SYN-SENT makes it the window past its ISN
        &&& self.remote_last_win == 0
                || ((self.remote_last_win as usize) << self.remote_win_shift) <= self.rx_buffer.spec_capacity()
    }

    pub closed spec fn wf(&self) -> bool {
        &&& self.wf_core()
        &&& self.rwin_ok()
        // [fix TCP-07] LISTEN has sent no ACK: a SYN taken there starts the window relation afresh
        &&& self.state == State::Listen ==> self.remote_last_ack is None
        // [fix TCP-05, TCP-06] SYN-SENT has received nothing
        &&& self.state == State::SynSent ==> self.rx_buffer.spec_len() == 0
        // a FIN is taken only on the way to CLOSE-WAIT, CLOSING or TIME-WAIT
        &&& self.rx_fin_received ==> post_fin(self.state)
    }
}

// [N3] The coupling to the endpoint spec (coupling.md §2, §12): the ghost log replays to the endpoint
// `ep()`, every closed segment of it is a step of the spec (`log_inv`), the view is the replay (StateMatch,
// `coupled`), and the fields the view reads off the replay are tied to the code (`replay_fields_inv`).
impl<'a> Socket<'a> {
    pub closed spec fn ep(&self) -> Endpoint {
        replay(self.gh.log@@)
    }

    /// [StateMatch, coupling.md §2, theory/contract-framework.md §8.4] α: the endpoint the socket reads as. `open`
    /// reads the code; every other field reads the replay, and its tie in `replay_fields_inv` connects it to the code.
    pub closed spec fn view(&self) -> Endpoint {
        let e = self.ep();
        Endpoint {
            open: open_of(self.state), // [code]
            incarnation: e.incarnation, // [replay]
            peer_syn: e.peer_syn, // [replay]
            out: e.out, // [replay]
            fin_queued: e.fin_queued, // [replay]
            una: e.una, // [replay]
            max_sent: e.max_sent, // [replay]
            snd_edge: e.snd_edge, // [replay]
            rcvd: e.rcvd, // [replay]
            rcv_nxt: e.rcv_nxt, // [replay]
            consumed: e.consumed, // [replay]
            peer_fin: e.peer_fin, // [replay]
            app_in: e.app_in, // [replay]
            passive: e.passive, // [replay]
            both_done_at: e.both_done_at, // [replay]
            reset: e.reset, // [replay]
        }
    }

    /// [StateMatch, coupling.md §12] The view is the replay of the ghost log.
    pub closed spec fn coupled(&self) -> bool {
        self.view() == self.ep()
    }

    // ---- [StateMatch, coupling.md §2.2, theory/contract-framework.md §8.4] The ties: for each field `view` reads off
    // the replay, the clauses that connect it to the code. Each clause's condition is written in it, and its doc line
    // says when it holds and the relation. "open" is `open_of(self.state) == Open::Active` (neither CLOSED nor LISTEN).
    // In LISTEN the endpoint is fresh (`fresh(e.incarnation, Listen)`), one field per tie. "Also `f`": the clause
    // reads another replayed field `f` too; that field's tie names it.

    /// The fields that read the replay, tied to the code (coupling.md §2.2). The node invariant reaches the ties
    /// only through this conjunction.
    pub closed spec fn replay_fields_inv(&self, e: Endpoint) -> bool {
        &&& self.tie_incarnation(e)
        &&& self.tie_peer_syn(e)
        &&& self.tie_out(e)
        &&& self.tie_fin_queued(e)
        &&& self.tie_una(e)
        &&& self.tie_max_sent(e)
        &&& self.tie_snd_edge(e)
        &&& self.tie_rcvd(e)
        &&& self.tie_rcv_nxt(e)
        &&& self.tie_consumed(e)
        &&& self.tie_peer_fin(e)
        &&& self.tie_app_in(e)
        &&& self.tie_passive(e)
        &&& self.tie_both_done_at(e)
        &&& self.tie_reset(e)
    }

    /// `incarnation`: no clause.
    /// reason: the code keeps no count of the `Listen` and `Connect` steps; the spec uses it only to tell
    /// incarnations apart.
    pub closed spec fn tie_incarnation(&self, e: Endpoint) -> bool {
        true
    }

    /// `peer_syn`: the peer's SYN is in.
    /// - when LISTEN: eq, false (fresh).
    /// - when the SYN is not in: eq, the receive buffer and the reassembler are empty (`rx_len == 0`, `extent == 0`).
    /// - when open: eq, in exactly past SYN-SENT.
    pub closed spec fn tie_peer_syn(&self, e: Endpoint) -> bool {
        &&& self.state == State::Listen ==> !e.peer_syn
        &&& !e.peer_syn ==> self.rx_buffer.spec_len() == 0 && self.assembler.spec_extent() == 0
        &&& open_of(self.state) == Open::Active ==> e.peer_syn == (self.state != State::SynSent)
    }

    /// `out`: the bytes the application wrote.
    /// - when LISTEN: eq, empty (fresh).
    /// - when open: window-eq, the transmit buffer is `out` from `una_data(e)` on (`unacked`); the acknowledged
    ///   prefix is history. Also `una`.
    /// - when open and `una == 0`: eq, `out` is empty (the application writes only in ESTABLISHED and CLOSE-WAIT).
    ///   Also `una`.
    /// Named in `tie_una`: whether the FIN is acknowledged reads `fin_slot(e)`, from `out`'s length.
    pub closed spec fn tie_out(&self, e: Endpoint) -> bool {
        &&& self.state == State::Listen ==> e.out == Seq::<u8>::empty()
        &&& open_of(self.state) == Open::Active ==> {
                &&& self.tx_buffer.spec_content() =~= unacked(e)
                &&& e.una == 0 ==> e.out.len() == 0
            }
    }

    /// `fin_queued`: the application closed.
    /// - when LISTEN: eq, false (fresh).
    /// - when open: eq, `fin_state(state)`, or SYN-RECEIVED with a close pending [fix TCP-10].
    pub closed spec fn tie_fin_queued(&self, e: Endpoint) -> bool {
        &&& self.state == State::Listen ==> !e.fin_queued
        &&& open_of(self.state) == Open::Active ==>
                e.fin_queued == (fin_state(self.state) || (self.state == State::SynReceived && self.close_pending))
    }

    /// `una`: SND.UNA.
    /// - when LISTEN: eq, 0 (fresh).
    /// - when open: eq modulo 2^32 through the ghost constant `iss`, `local_seq_no == iss + una`.
    /// - when SYN-SENT or SYN-RECEIVED: eq, 0.
    /// - when open and `una == 0`: eq, the state is SYN-SENT or SYN-RECEIVED [fix TCP-10] (FIN-WAIT-1 no longer).
    /// - when open: eq, `una > fin_slot(e)` exactly in FIN-WAIT-2 and TIME-WAIT (the FIN is acknowledged). Also `out`.
    /// Named in `tie_out` (the window from SND.UNA, nothing written before `una` moves), `tie_max_sent` (SND.NXT
    /// from SND.UNA) and `tie_snd_edge` (the window from SND.UNA).
    pub closed spec fn tie_una(&self, e: Endpoint) -> bool {
        &&& self.state == State::Listen ==> e.una == 0
        &&& open_of(self.state) == Open::Active ==> {
                &&& self.local_seq_no.0 == wrapm(self.gh.iss@ + e.una)
                &&& (self.state == State::SynSent || self.state == State::SynReceived) ==> e.una == 0
                &&& e.una == 0 ==> (self.state == State::SynSent || self.state == State::SynReceived)
                &&& (e.una > fin_slot(e)) == (self.state == State::FinWait2 || self.state == State::TimeWait)
            }
    }

    /// `max_sent`: one past the highest offset ever emitted.
    /// - when LISTEN: eq, 0 (fresh).
    /// - when open: ge, `max_sent >= una + d`, `d` the distance from SND.UNA to SND.NXT; or `una == 0 && d <= 1`
    ///   (before the SYN is acknowledged SND.NXT may count a SYN not yet emitted: `process` sets it in SYN-SENT
    ///   when the peer's SYN arrives first). Also `una`.
    /// - when open: eq modulo 2^32 through `iss`, `remote_max_seq == iss + max_sent` [fix TCP-13].
    pub closed spec fn tie_max_sent(&self, e: Endpoint) -> bool {
        let d = wrap32(self.remote_last_seq.0 - self.local_seq_no.0);
        &&& self.state == State::Listen ==> e.max_sent == 0
        &&& open_of(self.state) == Open::Active ==> {
                &&& e.una + d <= e.max_sent || (e.una == 0 && d <= 1)
                &&& max_ok(self.remote_max_seq, self.gh.iss@, e.max_sent)
            }
    }

    /// `snd_edge`: the right edge of the largest window the peer advertised.
    /// - when LISTEN: eq, 0 (fresh).
    /// - when open and `una >= 1` and the window is not empty: ge, `snd_edge >= una + remote_win_len`. Also `una`.
    /// - when open and SND.NXT is not past the text: ge, `max(snd_edge, una) >= una + d`. Also `una`.
    pub closed spec fn tie_snd_edge(&self, e: Endpoint) -> bool {
        let d = wrap32(self.remote_last_seq.0 - self.local_seq_no.0);
        &&& self.state == State::Listen ==> e.snd_edge == 0
        &&& open_of(self.state) == Open::Active ==> {
                &&& e.una >= 1 && self.remote_win_len > 0 ==> e.una + self.remote_win_len <= e.snd_edge
                &&& d <= self.tx_buffer.spec_len() ==> e.una + d <= (if e.snd_edge >= e.una { e.snd_edge } else { e.una })
            }
    }

    /// `rcvd`: the bytes received, by stream index.
    /// - when LISTEN: eq, empty (fresh).
    /// - when the peer's SYN is in (CLOSED included: the application may read what is left after a reset):
    ///   window-eq, the receive buffer is `rcvd` on `[consumed, consumed + rx_len)`; the rest is history. Also
    ///   `consumed`.
    /// - when the peer's SYN is in and not CLOSED: subset, the reassembler's data at `k` is `rcvd[rcv_nxt + k]`,
    ///   in the receive buffer's free part. Also `rcv_nxt`.
    pub closed spec fn tie_rcvd(&self, e: Endpoint) -> bool {
        &&& self.state == State::Listen ==> e.rcvd == Map::<nat, u8>::empty()
        &&& e.peer_syn ==> self.rx_buffer.spec_content() =~= range(e.rcvd, e.consumed, self.rx_buffer.spec_len())
        &&& e.peer_syn && self.state != State::Closed ==>
                forall|k: nat| #[trigger] self.assembler.spec_has(k as int) ==> e.rcvd.contains_key(e.rcv_nxt + k)
                    && self.rx_buffer.spec_free(k) == e.rcvd[e.rcv_nxt + k]
    }

    /// `rcv_nxt`: RCV.NXT, as a stream index.
    /// - when LISTEN: eq, 0 (fresh).
    /// - when the peer's SYN is in and CLOSED: ge, `rcv_nxt >= consumed + rx_len` (`reset()`, at TIME-WAIT's end or
    ///   a lost source address, discards the buffer; the application then reads less than the spec allows, never
    ///   something else). Also `consumed`.
    /// - when the peer's SYN is in and not CLOSED: eq, `rcv_nxt == consumed + rx_len`. Also `consumed`.
    /// - when SYN-SENT or SYN-RECEIVED: eq, 0 (nothing is received before the handshake completes).
    /// Named in `tie_rcvd` (the reassembler's data from RCV.NXT) and `tie_peer_fin` (the FIN's index).
    pub closed spec fn tie_rcv_nxt(&self, e: Endpoint) -> bool {
        &&& self.state == State::Listen ==> e.rcv_nxt == 0
        &&& e.peer_syn && self.state == State::Closed ==> e.consumed + self.rx_buffer.spec_len() <= e.rcv_nxt
        &&& e.peer_syn && self.state != State::Closed ==> e.rcv_nxt == e.consumed + self.rx_buffer.spec_len()
        &&& (self.state == State::SynSent || self.state == State::SynReceived) ==> e.rcv_nxt == 0
    }

    /// `consumed`: the bytes the application read.
    /// - when LISTEN: eq, 0 (fresh).
    /// - when the peer's SYN is in and not CLOSED: eq modulo 2^32 through the ghost constant `irs`,
    ///   `remote_seq_no == irs + 1 + consumed (+ 1 once the FIN is in)`. Also `peer_fin`.
    /// Named in `tie_rcvd` (the buffer's window starts at it) and `tie_rcv_nxt`.
    pub closed spec fn tie_consumed(&self, e: Endpoint) -> bool {
        &&& self.state == State::Listen ==> e.consumed == 0
        &&& e.peer_syn && self.state != State::Closed ==>
                self.remote_seq_no.0 == wrapm(self.gh.irs@ + 1 + e.consumed + (if e.peer_fin.is_some() { 1int } else { 0int }))
    }

    /// `peer_fin`: the peer's FIN, at its stream index.
    /// - when LISTEN: eq, none (fresh).
    /// - when not CLOSED: eq, some exactly when `rx_fin_received`.
    /// - when the peer's SYN is in and not CLOSED: eq, at `rcv_nxt`. Also `rcv_nxt`.
    /// - when CLOSE-WAIT, LAST-ACK, CLOSING or TIME-WAIT: eq, some.
    /// Named in `tie_consumed` (RCV.NXT counts the FIN).
    pub closed spec fn tie_peer_fin(&self, e: Endpoint) -> bool {
        &&& self.state == State::Listen ==> e.peer_fin is None
        &&& self.state != State::Closed ==> e.peer_fin.is_some() == self.rx_fin_received
        &&& e.peer_syn && self.state != State::Closed ==> (e.peer_fin matches Some(f) ==> f == e.rcv_nxt)
        &&& (self.state == State::CloseWait || self.state == State::LastAck || self.state == State::Closing
                || self.state == State::TimeWait) ==> e.peer_fin is Some
    }

    /// `app_in`: everything the application read in this incarnation.
    /// - when LISTEN: eq, empty (fresh).
    /// Elsewhere no clause: the code keeps nothing of what the application read.
    pub closed spec fn tie_app_in(&self, e: Endpoint) -> bool {
        self.state == State::Listen ==> e.app_in == Seq::<u8>::empty()
    }

    /// `passive`: the peer's FIN came before the application closed.
    /// - when LISTEN: eq, false (fresh).
    /// - when open: eq, exactly CLOSE-WAIT and LAST-ACK.
    pub closed spec fn tie_passive(&self, e: Endpoint) -> bool {
        &&& self.state == State::Listen ==> !e.passive
        &&& open_of(self.state) == Open::Active ==> e.passive == (self.state == State::CloseWait || self.state == State::LastAck)
    }

    /// `both_done_at`: when both FINs were done.
    /// - when LISTEN: eq, none (fresh).
    /// - when TIME-WAIT: eq, some (TIME-WAIT follows both FINs).
    /// Elsewhere no clause: the code keeps no time of it.
    pub closed spec fn tie_both_done_at(&self, e: Endpoint) -> bool {
        &&& self.state == State::Listen ==> e.both_done_at is None
        &&& self.state == State::TimeWait ==> e.both_done_at.is_some()
    }

    /// `reset`: the connection was reset.
    /// - when LISTEN: eq, false (fresh).
    /// Elsewhere no clause: the code keeps no flag of a reset.
    pub closed spec fn tie_reset(&self, e: Endpoint) -> bool {
        self.state == State::Listen ==> !e.reset
    }

    /// [coupling.md §12.4] The clauses on the code alone (no spec field): they are not StateMatch, and sit in
    /// the node invariant beside it. LISTEN has nothing queued and no pending close [fix TCP-10]; the close
    /// timer runs only in TIME-WAIT (or after an abort from it); a close is pending only in SYN-RECEIVED; the SYN
    /// states have nothing reassembled.
    pub closed spec fn code_inv(&self) -> bool {
        &&& self.state == State::Listen ==> self.tx_buffer.spec_len() == 0 && !self.close_pending
        &&& self.timer is Close ==> self.state == State::TimeWait || self.state == State::Closed
        &&& open_of(self.state) == Open::Active ==> (self.close_pending ==> self.state == State::SynReceived)
        &&& (self.state == State::SynSent || self.state == State::SynReceived) ==> self.assembler.spec_extent() == 0
    }

    /// [N4] The ghost log, the ISNs and the window shifts, for statements outside the socket.
    pub closed spec fn ghost_log(&self) -> Seq<Entry> { self.gh.log@@ }
    /// [A24] The send record: the packets handed out, in order.
    pub closed spec fn sent_io(&self) -> Seq<TcpIo> { self.gh.sent@@ }
    /// [A24] The receive record: the segments handed in, in order.
    pub closed spec fn recvd_io(&self) -> Seq<TcpIo> { self.gh.recvd@@ }
    pub closed spec fn iss(&self) -> int { self.gh.iss@ }
    pub closed spec fn irs(&self) -> int { self.gh.irs@ }
    pub closed spec fn adv_shift(&self) -> u8 { self.remote_win_shift }
    pub closed spec fn peer_scale(&self) -> u8 { match self.remote_win_scale { Some(sc) => sc, None => 0u8 } }

    /// [N3] The node invariant (coupling.md §12): the log is well formed (`hlog_inv`), the replayed endpoint
    /// is one the spec reaches (`ep_ok`), StateMatch (`coupled`), the fields the view reads off the replay are
    /// tied to the code (`replay_fields_inv`), and the clauses on the code alone (`code_inv`). Until 2026-11-20
    /// this was `coupled`, with the ties and the code's clauses in one relation `rel`.
    pub closed spec fn node_inv(&self) -> bool {
        &&& hlog_inv(self.gh.log@)
        &&& ep_ok(self.ep())
        &&& self.coupled()
        &&& self.replay_fields_inv(self.ep())
        &&& self.code_inv()
    }

    /// [A20-8] What the coupling certifies of the log, for the run model (`ports/smoltcp/exec_bridge.rs`).
    pub proof fn lemma_exec_cert(&self)
        requires self.node_inv(),
        ensures log_inv(tcp_cfg(), self.ghost_log()),
    {
    }
}

impl<'a> Socket<'a> {
    /// [N3] Close one segment of the ghost log: the spec step `r` from the current endpoint. Ghost
    /// only (compiles to nothing).
    fn log_step(&mut self, Ghost(r): Ghost<Rec>)
        requires hlog_inv(old(self).gh.log@), ep_ok(old(self).ep()), last_now(old(self).gh.log@@) <= r.now,
            endpoint_step(tcp_cfg(), r.now, old(self).ep(), r.post, r.recv, r.sent, r.step),
        ensures *self == (Socket { gh: SocketGhost { log: Tracked(GLog::spec_of(old(self).gh.log@@ + rec_entries(r), tcp_cfg())), ..old(self).gh }, ..*old(self) }),
            hlog_inv(self.gh.log@), ep_ok(self.ep()), self.ep() == r.post, last_now(self.gh.log@@) == r.now,
    {
        proof {
            lemma_push(tcp_cfg(), self.gh.log@@, r);
            crate::protocol::Tcp::view::lemma_ep_ok_step(tcp_cfg(), r.now, self.ep(), r.post, r.recv, r.sent, r.step);
        }
        proof { record_segment(self.gh.log.borrow_mut(), r); } // [experiment] permission at the open, every record checked against it
    }

    /// [N3] Close a run of segments (possibly none). Ghost only.
    fn log_steps(&mut self, Ghost(rs): Ghost<Seq<Rec>>)
        requires hlog_inv(old(self).gh.log@), ep_ok(old(self).ep()),
            chain_ok(tcp_cfg(), old(self).ep(), old(self).log_now(), rs),
        ensures *self == (Socket { gh: SocketGhost { log: Tracked(GLog::spec_of(old(self).gh.log@@ + entries_of(rs), tcp_cfg())), ..old(self).gh }, ..*old(self) }),
            hlog_inv(self.gh.log@), ep_ok(self.ep()),
            self.ep() == (if rs.len() == 0 { old(self).ep() } else { rs.last().post }),
            self.log_now() == (if rs.len() == 0 { old(self).log_now() } else { rs.last().now }),
            old(self).wf() ==> self.wf(),
    {
        proof {
            lemma_push_chain(tcp_cfg(), self.gh.log@@, rs);
            crate::protocol::Tcp::view::lemma_ep_ok_chain(tcp_cfg(), self.ep(), self.log_now(), rs);
        }
        proof { // [experiment] the run's segments, each recorded event by event under its permission
            crate::protocol::ghost_log_stepwise::record_closed::<TcpP>(self.gh.log.borrow_mut(), entries_of(rs));
        }
    }

    /// [N3] Close what `process` closes when it returns early (`lemma_early`). Ghost only.
    fn log_early<'r>(&mut self, Ghost(s0): Ghost<Socket<'a>>, Ghost(sb): Ghost<Socket<'a>>, Ghost(repr): Ghost<TcpRepr<'r>>,
        Ghost(reply): Ghost<Option<(IpRepr, TcpRepr<'static>)>>, Ghost(t): Ghost<nat>)
        requires s0.wf(), s0.node_inv(), old(self).wf(), s0.log_now() <= t, s0.state != State::Closed,
            sb == (Socket { local_rx_last_seq: sb.local_rx_last_seq, ..s0 }),
            old(self).drop_frame(sb, reply) || old(self).reset_frame(sb, repr, reply),
        ensures self.wf(), self.node_inv(),
            // [N10-3] the records consume the segment received, and their one `Send`, if any, is the reply
            exists|rs: Seq<Rec>| #[trigger] grows_by(old(self).gh.log@@, self.gh.log@@, rs) && consumes_seg(rs, s0.in_seg(repr))
                && rec_sends(rs) == self.reply_sends(reply),
            *self == (Socket { gh: SocketGhost { log: self.gh.log, ..old(self).gh }, ..*old(self) }),
            old(self).gh == s0.gh, // [N10-3] nothing was logged since `s0`
    {
        proof { s0.lemma_early(sb, *self, repr, reply, t); s0.lemma_node_inv_elim(); }
        let ghost s1 = *self; // [N10-3]
        self.log_steps(Ghost(s0.early_recs(*self, repr, reply, t)));
        proof {
            self.lemma_node_inv_intro();
            s0.lemma_early_io(s1, *self, repr, reply, t); // [N10-3]
        }
    }

    /// [N10-3] The segments a reply puts on the wire, as this socket reads them.
    pub closed spec fn reply_sends(&self, reply: Option<(IpRepr, TcpRepr)>) -> Seq<Segment> {
        match reply { Some(p) => seq![self.out_seg(p.1)], None => Seq::<Segment>::empty() }
    }

    /// [N10-3] What `early_recs` says about the I/O: its records consume the segment received (the first
    /// one does), and their one `Send`, if any, is the reply as the socket after them reads it.
    proof fn lemma_early_io(&self, s1: Socket<'a>, s2: Socket<'a>, repr: TcpRepr, reply: Option<(IpRepr, TcpRepr)>, t: nat)
        requires s1.gh == self.gh,
            s2 == (Socket { gh: SocketGhost { log: Tracked(GLog::spec_of(s1.gh.log@@ + entries_of(self.early_recs(s1, repr, reply, t)), tcp_cfg())), ..s1.gh }, ..s1 }),
        ensures grows_by(s1.gh.log@@, s2.gh.log@@, self.early_recs(s1, repr, reply, t)),
            consumes_seg(self.early_recs(s1, repr, reply, t), self.in_seg(repr)),
            rec_sends(self.early_recs(s1, repr, reply, t)) == s2.reply_sends(reply),
    {
        let rs = self.early_recs(s1, repr, reply, t);
        let seg = self.in_seg(repr);
        let e = self.ep();
        reveal_with_fuel(rec_sends, 4);
        assert(rs[0].recv == Some(seg));
        assert forall|i: int| 0 <= i < rs.len() implies ((#[trigger] rs[i]).recv is Some ==> rs[i].recv == Some(seg)) by {}
        assert(consumes_seg(rs, seg));
        assert(s1.ep() == e);
        lemma_replay_concat(s1.gh.log@@, rs);
        if let Some(p) = reply {
            assert(rs.last() == s1.emit_rec(s1.out_seg(p.1), t));
            assert(s2.ep() == rs.last().post);
            assert(s2.out_seg(p.1) == s1.out_seg(p.1));
            if rs.len() == 2 {
                assert(rs.drop_first().drop_first() =~= Seq::<Rec>::empty());
            } else {
                assert(rs.drop_first().drop_first().drop_first() =~= Seq::<Rec>::empty());
            }
            assert(rec_sends(rs) =~= seq![s1.out_seg(p.1)]);
        } else {
            if rs.len() == 1 {
                assert(rs.drop_first() =~= Seq::<Rec>::empty());
            } else {
                assert(rs.drop_first().drop_first() =~= Seq::<Rec>::empty());
            }
            assert(rec_sends(rs) =~= Seq::<Segment>::empty());
        }
    }


    /// [N3] Close what `process`'s main path closes (`lemma_main`). Ghost only.
    fn log_main<'r>(&mut self, Ghost(s0): Ghost<Socket<'a>>, Ghost(s_cw): Ghost<Socket<'a>>, Ghost(s_us): Ghost<Socket<'a>>,
        Ghost(s_ur): Ghost<Socket<'a>>, Ghost(repr): Ghost<TcpRepr<'r>>, Ghost(sent_syn): Ghost<bool>, Ghost(sent_fin): Ghost<bool>,
        Ghost(ws): Ghost<TcpSeqNumber>, Ghost(ss): Ghost<TcpSeqNumber>, Ghost(ack_len): Ghost<usize>, Ghost(payload): Ghost<Seq<u8>>,
        Ghost(off): Ghost<int>, Ghost(reply): Ghost<Option<(IpRepr, TcpRepr<'static>)>>, Ghost(t): Ghost<nat>)
        requires
            s0.ap_pre(s_cw, s_us, s_ur, repr, sent_syn, sent_fin, ws, ss, ack_len, t),
            s_ur.state == s_us.state, s_ur.rx_buffer == s_us.rx_buffer, s_ur.assembler == s_us.assembler,
            s_ur.remote_seq_no == s_us.remote_seq_no, s_ur.rx_fin_received == s_us.rx_fin_received,
            old(self).pl_post(s_ur, payload, off, reply), old(self).wf(),
            0 <= off, payload.len() > 0 ==> off <= 0x4000_0000, repr.payload@.len() <= 0xFFFF,
            s0.state != State::Listen && s0.state != State::SynSent && !s0.rx_fin_received ==> { // [fix TCP-14]
                let we = s0.win_end(); // [fix TCP-06, TCP-08] the window as `process` tests it
                let se = wrap32(ss.0 + repr.payload@.len());
                let os = if wrap32(ws.0 - ss.0) > 0 { ws } else { ss };
                let oe = if wrap32(we - se) < 0 { we } else { se };
                payload.len() == wrap32(oe - ss.0) - wrap32(os.0 - ss.0)
            },
            payload.len() > 0 ==> {
                let os = if wrap32(ws.0 - ss.0) > 0 { ws } else { ss };
                &&& s0.state != State::Listen && s0.state != State::SynSent
                &&& !s0.rx_fin_received // [fix TCP-14]
                &&& off == wrap32(os.0 - ws.0)
                &&& 0 <= wrap32(os.0 - ss.0)
                &&& wrap32(os.0 - ss.0) + payload.len() <= repr.payload@.len()
                &&& payload =~= repr.payload@.subrange(wrap32(os.0 - ss.0) as int, wrap32(os.0 - ss.0) + payload.len())
            },
        ensures self.wf(), self.node_inv(),
            // [N10-3] the records consume the segment received, and their one `Send`, if any, is the reply
            exists|rs: Seq<Rec>| #[trigger] grows_by(old(self).gh.log@@, self.gh.log@@, rs) && consumes_seg(rs, s0.in_seg(repr))
                && rec_sends(rs) == self.reply_sends(reply),
            *self == (Socket { gh: SocketGhost { log: self.gh.log, ..old(self).gh }, ..*old(self) }),
            old(self).gh.log == s0.gh.log, // [N10-3] nothing was logged since `s0`
    {
        proof {
            s0.lemma_main(s_cw, s_us, s_ur, *self, repr, sent_syn, sent_fin, ws, ss, ack_len, payload, off, reply, t);
            assert(s0.ap_pre(s_cw, s_us, s_ur, repr, sent_syn, sent_fin, ws, ss, ack_len, t));
            s0.lemma_ap_log_ok(s_cw, s_us, s_ur, repr, sent_syn, sent_fin, ws, ss, ack_len, t);
        }
        let ghost s_pl = *self; // [N10-3]
        proof { // [N10-3] the main path's segment is a SYN (LISTEN, SYN-SENT) or carries an ACK (elsewhere)
            assert(s_us.us_post(s_cw, repr, sent_syn, sent_fin, ws, ss, ack_len));
            assert(s_cw.state == s0.state);
            assert(Self::eff_ctl(repr, ws, ss, s0.fin_fits(repr)) == TcpControl::Syn || repr.ack_number is Some);
            assert(Self::eff_ctl(repr, ws, ss, s0.fin_fits(repr)) == TcpControl::Syn || s0.in_seg(repr).ack is Some);
        }
        self.log_steps(Ghost(s0.main_recs(s_ur, *self, repr, ws, ss, payload, off, reply, t)));
        proof {
            self.lemma_node_inv_intro();
            s0.lemma_main_io(s_ur, s_pl, *self, repr, ws, ss, payload, off, reply, t); // [N10-3]
        }
    }

    /// [N10-3] `ack_recs`' records all consume the segment received and send nothing; there is one when the
    /// segment is a SYN or carries an ACK.
    proof fn lemma_ack_recs_io(&self, repr: TcpRepr, ctl: TcpControl, t: nat)
        ensures forall|i: int| 0 <= i < self.ack_recs(repr, ctl, t).len() ==> (#[trigger] self.ack_recs(repr, ctl, t)[i]).recv == Some(self.in_seg(repr)),
            rec_sends(self.ack_recs(repr, ctl, t)) == Seq::<Segment>::empty(),
            ctl == TcpControl::Syn || self.in_seg(repr).ack is Some ==> self.ack_recs(repr, ctl, t).len() > 0,
    {
        reveal_with_fuel(rec_sends, 4);
        let rs = self.ack_recs(repr, ctl, t);
        if rs.len() == 0 {
            assert(rec_sends(rs) =~= Seq::<Segment>::empty());
        } else if rs.len() == 1 {
            assert(rs.drop_first() =~= Seq::<Rec>::empty());
            assert(rec_sends(rs) =~= Seq::<Segment>::empty());
        } else if rs.len() == 2 {
            assert(rs.drop_first().drop_first() =~= Seq::<Rec>::empty());
            assert(rec_sends(rs) =~= Seq::<Segment>::empty());
        } else {
            assert(rs.drop_first().drop_first().drop_first() =~= Seq::<Rec>::empty());
            assert(rec_sends(rs) =~= Seq::<Segment>::empty());
        }
    }

    /// [N10-3] What `main_recs` says about the I/O: the ACK phase's and the data phase's records consume the
    /// segment received (one does, as the segment is a SYN or carries an ACK), and their one `Send`, if any,
    /// is the reply as the socket after them reads it.
    proof fn lemma_main_io(&self, s_ur: Socket<'a>, s_pl: Socket<'a>, s2: Socket<'a>, repr: TcpRepr, ws: TcpSeqNumber,
        ss: TcpSeqNumber, payload: Seq<u8>, off: int, reply: Option<(IpRepr, TcpRepr)>, t: nat)
        requires s_pl.gh.log == self.gh.log,
            s2 == (Socket { gh: SocketGhost { log: Tracked(GLog::spec_of(s_pl.gh.log@@ + entries_of(self.main_recs(s_ur, s_pl, repr, ws, ss, payload, off, reply, t)), tcp_cfg())), ..s_pl.gh }, ..s_pl }),
            Self::eff_ctl(repr, ws, ss, self.fin_fits(repr)) == TcpControl::Syn || self.in_seg(repr).ack is Some,
        ensures grows_by(s_pl.gh.log@@, s2.gh.log@@, self.main_recs(s_ur, s_pl, repr, ws, ss, payload, off, reply, t)),
            consumes_seg(self.main_recs(s_ur, s_pl, repr, ws, ss, payload, off, reply, t), self.in_seg(repr)),
            rec_sends(self.main_recs(s_ur, s_pl, repr, ws, ss, payload, off, reply, t)) == s2.reply_sends(reply),
    {
        let seg = self.in_seg(repr);
        let ctl = Self::eff_ctl(repr, ws, ss, self.fin_fits(repr));
        let rsa = self.ack_recs(repr, ctl, t);
        let e3 = run_end(self.ep(), rsa);
        let stored = !(s_pl.rx_buffer == s_ur.rx_buffer && s_pl.assembler == s_ur.assembler);
        let c = s_pl.rx_buffer.spec_len() - s_ur.rx_buffer.spec_len();
        let lo = (e3.rcv_nxt + off) as nat;
        let hi = (lo + payload.len()) as nat;
        let nxt = (e3.rcv_nxt + c) as nat;
        let closing = s_pl.state == State::Closed;
        let fin_in = ctl == TcpControl::Fin;
        let e6 = dr_e6(dr_e5(dr_e4(e3, seg, stored, lo, hi, nxt), fin_in, t), closing);
        let out = match reply { Some(p) => Some(s_pl.out_seg_e(e6, p.1)), None => None };
        let rsb = data_recs_e(e3, seg, stored, lo, hi, nxt, fin_in, closing, out, t);
        let rs = rsa + rsb;
        assert(rsb == self.data_recs(e3, s_ur, s_pl, repr, fin_in, payload, off, reply, t));
        assert(rs == self.main_recs(s_ur, s_pl, repr, ws, ss, payload, off, reply, t));
        self.lemma_ack_recs_io(repr, ctl, t);
        lemma_data_recs_e_io(e3, seg, stored, lo, hi, nxt, fin_in, closing, out, t);
        // the receptions: every one is the segment's, and the ACK phase has one
        assert forall|i: int| 0 <= i < rs.len() implies ((#[trigger] rs[i]).recv is Some ==> rs[i].recv == Some(seg)) by {
            if i < rsa.len() { assert(rs[i] == rsa[i]); } else { assert(rs[i] == rsb[i - rsa.len()]); }
        }
        assert(rs[0] == rsa[0]);
        assert(consumes_seg(rs, seg));
        // the sends: the reply, as the socket after the records reads it
        lemma_rec_sends_concat(rsa, rsb);
        assert(rec_sends(rs) =~= rec_sends(rsb));
        lemma_replay_concat(s_pl.gh.log@@, rs);
        lemma_run_end_concat(self.ep(), rsa, rsb);
        if let Some(p) = reply {
            assert(s2.ep() == Socket::emit_rec_e(e6, s_pl.out_seg_e(e6, p.1), t).post);
            assert(s2.out_seg(p.1) == s_pl.out_seg_e(e6, p.1));
            assert(rec_sends(rs) =~= s2.reply_sends(reply));
        } else {
            assert(rec_sends(rs) =~= s2.reply_sends(reply));
        }
    }

    /// [N3] Leaving TIME-WAIT early for a new open is the application's `Abort` (the spec's `Listen`
    /// and `Connect` start from CLOSED); from CLOSED there is nothing to close first.
    pub closed spec fn reopen_prefix(&self) -> Seq<Rec> {
        if self.state == State::TimeWait { seq![self.abort_rec()] } else { Seq::empty() }
    }

    pub closed spec fn reopen_from(&self) -> Endpoint {
        if self.state == State::TimeWait { self.abort_rec().post } else { self.ep() }
    }

    /// [N3] The run `open_recs` is a chain from the current endpoint, when the socket is not open.
    /// [N10-3] Opening records nothing that receives or sends.
    proof fn lemma_open_recs_quiet(&self, step: Step, open: Open)
        ensures forall|i: int| 0 <= i < self.open_recs(step, open).len() ==>
            (#[trigger] self.open_recs(step, open)[i]).recv is None && self.open_recs(step, open)[i].sent is None,
    {
    }

    proof fn lemma_open_recs(&self, step: Step, open: Open)
        requires self.node_inv(), self.state == State::Closed || self.state == State::TimeWait,
            step == Step::Listen || step == Step::Connect, step == Step::Listen <==> open == Open::Listen,
            step == Step::Connect <==> open == Open::Active,
        ensures chain_ok(tcp_cfg(), self.ep(), self.log_now(), self.open_recs(step, open)),
    {
        reveal_with_fuel(chain_ok, 3);
        let rs = self.open_recs(step, open);
        if self.state == State::TimeWait {
            assert(rs.drop_first() =~= seq![rs[1]]);
            assert(rs.drop_first().drop_first() =~= Seq::<Rec>::empty());
        } else {
            assert(rs.drop_first() =~= Seq::<Rec>::empty());
        }
    }

    /// [N3] `Listen` or `Connect` after `reopen_prefix`.
    pub closed spec fn open_recs(&self, step: Step, open: Open) -> Seq<Rec> {
        self.reopen_prefix().push(Rec { step, now: self.log_now(), recv: None, sent: None,
            post: fresh(self.reopen_from().incarnation + 1, open) })
    }

    /// [N3] The time of the last closed segment (an application call, which has no clock, reuses it).
    pub closed spec fn log_now(&self) -> nat {
        last_now(self.gh.log@@)
    }

    /// [N3] The spec's `Abort` from the current endpoint.
    pub closed spec fn abort_rec(&self) -> Rec {
        Rec { step: Step::Abort, now: self.log_now(), recv: None, sent: None,
            post: Endpoint { open: Open::Closed, reset: true, ..self.ep() } }
    }

    /// [N3] The spec's `Write` of `bytes` from the current endpoint.
    pub closed spec fn write_rec(&self, bytes: Seq<u8>) -> Rec {
        Rec { step: Step::Write { bytes }, now: self.log_now(), recv: None, sent: None,
            post: Endpoint { out: self.ep().out + bytes, ..self.ep() } }
    }

    /// [N3] The spec's `Read` of the next `n` bytes from the current endpoint.
    pub closed spec fn read_rec(&self, n: nat) -> Rec {
        let e = self.ep();
        let bytes = range(e.rcvd, e.consumed, n);
        Rec { step: Step::Read { n, bytes }, now: self.log_now(), recv: None, sent: None,
            post: Endpoint { consumed: e.consumed + n, app_in: e.app_in + bytes, ..e } }
    }

    /// [N3, failure-log #9, P4, NG-tw] TIME-WAIT ends `CLOSE_DELAY` (10 s) after the timer starts (at
    /// the peer's FIN); the spec's `Finish` waits 2·MSL after the last emission. Premise: when the
    /// close timer has expired, 2·MSL have passed since both FINs were done (and the last emission).
    pub closed spec fn ng_tw(&self, now: int) -> bool {
        (self.state == State::TimeWait && (self.timer matches Timer::Close { expires_at } && expires_at.micros <= now))
            ==> (self.ep().both_done_at matches Some(t) && now >= t + 2 * crate::protocol::Tcp::view::msl())
    }

    /// [N3] The spec's `Finish` at time `now` (the end of TIME-WAIT or of LAST-ACK).
    pub closed spec fn finish_rec(&self, now: nat) -> Rec {
        Rec { step: Step::Finish, now, recv: None, sent: None,
            post: Endpoint { open: Open::Closed, ..self.ep() } }
    }

    /// [N3] A segment the socket emits, as the spec sees it (coupling.md §2): the sequence number as
    /// an offset from SND.UNA, the acknowledgment as an offset from RCV.NXT.
    pub closed spec fn out_seg(&self, repr: TcpRepr) -> Segment {
        let e = self.ep();
        Segment {
            syn: repr.control == TcpControl::Syn,
            fin: repr.control == TcpControl::Fin,
            rst: repr.control == TcpControl::Rst,
            seq: e.una + wrap32(repr.seq_number.0 - self.local_seq_no.0),
            ack: match repr.ack_number {
                Some(a) => Some(rcv_point(e) + wrap32(a.0 - wrapm(self.gh.irs@ + rcv_point(e)))),
                None => None,
            },
            // the window as the peer reads it: scaled by the shift this endpoint advertised, but in a SYN
            wnd: ((repr.window_len as usize) << (if repr.control == TcpControl::Syn { 0usize } else { self.remote_win_shift as usize })) as nat,
            payload: repr.payload@,
        }
    }

    /// [N3] The spec's `Emit` of `seg` at time `now` from the current endpoint.
    /// [N10-3] `out_seg` of a wire record: the segment this socket reads in a packet the interface put on
    /// the wire for it.
    pub closed spec fn out_seg_w(&self, w: WireSeg) -> Segment {
        let e = self.ep();
        Segment {
            syn: w.control == TcpControl::Syn,
            fin: w.control == TcpControl::Fin,
            rst: w.control == TcpControl::Rst,
            seq: e.una + wrap32(w.seq_number.0 - self.local_seq_no.0),
            ack: match w.ack_number {
                Some(a) => Some(rcv_point(e) + wrap32(a.0 - wrapm(self.gh.irs@ + rcv_point(e)))),
                None => None,
            },
            wnd: ((w.window_len as usize) << (if w.control == TcpControl::Syn { 0usize } else { self.remote_win_shift as usize })) as nat,
            payload: w.payload,
        }
    }

    /// [N10-3] A packet's wire record reads as the packet.
    pub proof fn lemma_out_seg_w(&self, ip: IpRepr, r: TcpRepr)
        ensures self.out_seg(r) == self.out_seg_w(wire_of(ip, r)),
    {
    }

    /// [A24] IOMatch at `dispatch`, on the send record (it was `wire_ok`, on `Context::wire`): the record gained
    /// what `emit` took (`s1` after `s0`: nothing, or one packet), and the packet, read as this socket reads it, is
    /// exactly what the call's records add as `Send`s (`sends`).
    /// [§8.6] The two halves: the record's change (nothing, or one packet, read as this socket reads it:
    /// `emitted_gain`), and, against the log, the library's `sent_equal`: the record's gain, each packet read as its
    /// segment (`io_seg`), is the call's new `Send`s, in order.
    pub open spec fn emitted(&self, s0: Seq<TcpIo>, s1: Seq<TcpIo>, sends: Seq<Segment>) -> bool {
        &&& self.emitted_gain(s0, s1)
        &&& sent_equal(s0, s1, io_seg(), sends)
    }

    /// [§8.6] Half 1 at `dispatch`: the send record is as it was, or gained one packet, which reads as this socket
    /// reads its wire record.
    pub open spec fn emitted_gain(&self, s0: Seq<TcpIo>, s1: Seq<TcpIo>) -> bool {
        ||| sent_same(s0, s1)
        ||| exists|io: TcpIo| #[trigger] sent_gains(s0, s1, seq![io]) && io.seg == self.out_seg_w(io.wire)
    }

    /// [§8.6] `emitted` as it was written until the library's form (what the proofs work with).
    pub open spec fn emitted_parts(&self, s0: Seq<TcpIo>, s1: Seq<TcpIo>, sends: Seq<Segment>) -> bool {
        ||| sent_same(s0, s1) && sends == Seq::<Segment>::empty()
        ||| exists|io: TcpIo| #[trigger] sent_gains(s0, s1, seq![io]) && sends == seq![io.seg] && io.seg == self.out_seg_w(io.wire)
    }

    /// [§8.6] The two are the same.
    pub broadcast proof fn lemma_emitted_parts(&self, s0: Seq<TcpIo>, s1: Seq<TcpIo>, sends: Seq<Segment>)
        ensures #[trigger] self.emitted(s0, s1, sends) <==> self.emitted_parts(s0, s1, sends),
    {
        if self.emitted_parts(s0, s1, sends) {
            if sent_same(s0, s1) {
                assert(s0 =~= s1.subrange(0, s0.len() as int));
                assert(gain(s0, s1).map_values(io_seg()) =~= sends);
            } else {
                let io = choose|io: TcpIo| #[trigger] sent_gains(s0, s1, seq![io]) && sends == seq![io.seg] && io.seg == self.out_seg_w(io.wire);
                lemma_gain_of(s0, s1, seq![io]);
                assert(gain(s0, s1).map_values(io_seg()) =~= sends);
            }
        }
        if self.emitted(s0, s1, sends) {
            if sent_same(s0, s1) {
                assert(gain(s0, s1) =~= Seq::<TcpIo>::empty());
                assert(sends =~= Seq::<Segment>::empty());
            } else {
                let io = choose|io: TcpIo| #[trigger] sent_gains(s0, s1, seq![io]) && io.seg == self.out_seg_w(io.wire);
                lemma_gain_of(s0, s1, seq![io]);
                assert(sends =~= seq![io.seg]);
            }
        }
    }

    /// [§8.6] IOMatch at `process` against the log, from what each return establishes: the send record's gain, each
    /// packet read as its segment, is the call's new `Send`s (`sent_equal`: the reply); and every receipt the log
    /// gained reads the segment handed in (`recvd_among`). That the segment handed in was consumed (by at least one
    /// record) stays in `consumes_seg`, beside it.
    proof fn lemma_process_log(o: Socket<'a>, b: Socket<'a>, ip_repr: IpRepr, repr: TcpRepr, r: Option<(IpRepr, TcpRepr)>)
        requires
            exists|rs: Seq<Rec>| #[trigger] grows_by(o.ghost_log(), b.ghost_log(), rs)
                && consumes_seg(rs, o.in_seg(repr)) && rec_sends(rs) == b.reply_sends(r),
            b.process_io(o, ip_repr, repr, r),
        ensures
            exists|rs: Seq<Rec>| #[trigger] grows_by(o.ghost_log(), b.ghost_log(), rs)
                && consumes_seg(rs, o.in_seg(repr)) && rec_sends(rs) == b.reply_sends(r)
                && sent_equal(o.sent_io(), b.sent_io(), io_seg(), rec_sends(rs)),
            recvd_among(o.recvd_io(), b.recvd_io(), o.ghost_log().len() as int, b.ghost_log(), rx_reads()),
    {
        let rs = choose|rs: Seq<Rec>| #[trigger] grows_by(o.ghost_log(), b.ghost_log(), rs)
            && consumes_seg(rs, o.in_seg(repr)) && rec_sends(rs) == b.reply_sends(r);
        let l0 = o.ghost_log();
        let l1 = b.ghost_log();
        lemma_gain_of(o.sent_io(), b.sent_io(), b.reply_io(r));
        assert(gain(o.sent_io(), b.sent_io()).map_values(io_seg()) =~= b.reply_sends(r));
        let x = TcpIo { wire: wire_of(ip_repr, repr), seg: o.in_seg(repr) };
        lemma_gain_of(o.recvd_io(), b.recvd_io(), o.seg_io(ip_repr, repr));
        let g = gain(o.recvd_io(), b.recvd_io());
        assert(g[0] == x);
        crate::protocol::Tcp::ghost_log::lemma_consumed_entries(l0, rs);
        assert forall|q: int| l0.len() as int <= q < l1.len() && rx_reads()(#[trigger] l1[q], None) implies
            exists|t: int| 0 <= t < g.len() && rx_reads()(l1[q], Some(#[trigger] g[t])) by {
            assert(consumed_at(l1, q) is Some);
            let i = choose|i: int| 0 <= i < rs.len() && #[trigger] rs[i].recv == consumed_at(l0 + entries_of(rs), q);
            assert(rs[i].recv == Some(x.seg));
            assert(rx_reads()(l1[q], Some(g[0])));
        }
    }

    /// [A24] What a reply `process` returns adds to the send record: the packet, read as this socket reads it
    /// (the segments of `reply_sends`).
    pub closed spec fn reply_io(&self, reply: Option<(IpRepr, TcpRepr)>) -> Seq<TcpIo> {
        match reply { Some(p) => seq![TcpIo { wire: wire_of(p.0, p.1), seg: self.out_seg(p.1) }], None => Seq::<TcpIo>::empty() }
    }

    /// [A24] IOMatch at `process` (`o` the socket on entry): the send record gains the reply it returns, the
    /// receive record the segment it was handed, each as it crossed.
    pub closed spec fn process_io(&self, o: Socket<'a>, ip_repr: IpRepr, repr: TcpRepr, r: Option<(IpRepr, TcpRepr)>) -> bool {
        &&& sent_gains(o.sent_io(), self.sent_io(), self.reply_io(r))
        &&& recvd_gains(o.recvd_io(), self.recvd_io(), o.seg_io(ip_repr, repr))
    }

    /// [A24] `process`'s two crossings at a return (`a` before them, `b` after; the records were as on entry `o`):
    /// IOMatch holds, and nothing else reads the records (the node invariant, the log, the reply's reading).
    proof fn lemma_process_cross(o: Socket<'a>, a: Socket<'a>, b: Socket<'a>, ip_repr: IpRepr, repr: TcpRepr,
        r: Option<(IpRepr, TcpRepr)>)
        requires a.io_kept(o),
            b == (Socket { gh: SocketGhost { sent: b.gh.sent, recvd: b.gh.recvd, ..a.gh }, ..a }),
            b.gh.sent@@ == a.gh.sent@@ + a.reply_io(r), b.gh.recvd@@ == a.gh.recvd@@ + o.seg_io(ip_repr, repr),
        ensures a.node_inv() ==> b.node_inv(), a.wf() ==> b.wf(), b.ghost_log() == a.ghost_log(),
            b.reply_sends(r) == a.reply_sends(r), b.process_io(o, ip_repr, repr, r),
    {
        assert(b.ep() == a.ep());
    }

    /// [A24] What a segment `process` is handed adds to the receive record: the packet, read as this socket reads it.
    pub closed spec fn seg_io(&self, ip_repr: IpRepr, repr: TcpRepr) -> Seq<TcpIo> {
        seq![TcpIo { wire: wire_of(ip_repr, repr), seg: self.in_seg(repr) }]
    }

    /// [A24] The I/O records are as in `o` (a step's helpers that do no I/O).
    pub closed spec fn io_kept(&self, o: Socket<'a>) -> bool {
        self.gh.sent == o.gh.sent && self.gh.recvd == o.gh.recvd
    }

    /// [N10-3] After an emission is recorded, the socket still reads the packet as the recorded segment:
    /// `Emit` moves neither SND.UNA nor RCV.NXT, and the fields the reading uses are untouched.
    proof fn lemma_wire_view(&self, s1: Socket<'a>, seg: Segment, t: nat, w: WireSeg)
        requires seg == s1.out_seg_w(w), self.gh.log@@ == s1.gh.log@@ + rec_entries(s1.emit_rec(seg, t)),
            self.local_seq_no == s1.local_seq_no, self.gh.irs == s1.gh.irs, self.remote_win_shift == s1.remote_win_shift,
        ensures self.out_seg_w(w) == seg,
    {
        lemma_replay_rec(s1.gh.log@@, s1.emit_rec(seg, t));
    }

    pub closed spec fn emit_rec(&self, seg: Segment, now: nat) -> Rec {
        let s = self.ep();
        let s1 = if seg.rst || seg_len(seg) == 0 || seg_end(seg) <= s.max_sent { s } else {
            Endpoint { max_sent: seg_end(seg) as nat, ..s }
        };
        Rec { step: Step::Emit, now, recv: None, sent: Some(seg),
            post: Endpoint { both_done_at: if s.both_done_at.is_some() { Some(now) } else { None }, ..s1 } }
    }

    /// [N3] What `dispatch_send` built before `emit`, field by field from the socket's state. `seq_b`
    /// and `pl_b` are the sequence number and payload before a keep-alive rewrote them (`ka`); `off`
    /// is where the text starts in the transmit buffer; `fr` a fast retransmit, `zwp` a zero-window
    /// probe.
    pub closed spec fn built(&self, repr: TcpRepr, off: int, fr: bool, zwp: bool, ka: bool, seq_b: i32,
        pl_b: Seq<u8>) -> bool
    {
        let lsn = self.local_seq_no.0;
        let d = wrap32(self.remote_last_seq.0 - lsn);
        let rcv_nxt = Some(TcpSeqNumber(wrap32(self.remote_seq_no.0 + self.rx_buffer.spec_len())));
        &&& if ka {
                &&& repr.seq_number.0 == wrap32(lsn - 1) && repr.payload@ == seq![0u8] // [fix TCP-12] SND.UNA − 1
                &&& pl_b.len() == 0 && (repr.control == TcpControl::None || repr.control == TcpControl::Psh)
            } else {
                repr.seq_number.0 == seq_b && repr.payload@ == pl_b
            }
        &&& match self.state {
            State::Closed => repr.control == TcpControl::Rst,
            State::Listen => false,
            State::SynSent | State::SynReceived => {
                &&& repr.control == TcpControl::Syn && seq_b == lsn && pl_b.len() == 0
                &&& repr.ack_number == (if self.state == State::SynSent { None } else { rcv_nxt })
            },
            State::FinWait2 | State::TimeWait => {
                &&& repr.control == TcpControl::None && seq_b == self.remote_last_seq.0 && pl_b.len() == 0
                &&& repr.ack_number == rcv_nxt
            },
            _ => {
                &&& repr.ack_number == rcv_nxt
                &&& repr.control == TcpControl::None || repr.control == TcpControl::Psh || repr.control == TcpControl::Fin
                &&& wrap32(seq_b - lsn) == off && 0 <= off
                &&& if fr { off == 0 && !zwp && pl_b.len() <= d } else { off == d } // [fix TCP-11] pl_b.len() <= d
                &&& off <= self.tx_buffer.spec_len() ==> off + pl_b.len() <= self.tx_buffer.spec_len()
                        && pl_b =~= self.tx_buffer.spec_content().subrange(off, off + pl_b.len())
                &&& off > self.tx_buffer.spec_len() ==> pl_b.len() == 0
                &&& !fr && !zwp && pl_b.len() > 0 ==> d + pl_b.len() <= self.remote_win_len
                &&& zwp ==> pl_b.len() <= 1
                &&& repr.control == TcpControl::Fin ==> off + pl_b.len() == self.tx_buffer.spec_len()
                        && (self.state == State::FinWait1 || self.state == State::LastAck || self.state == State::Closing)
            },
        }
    }

    /// [N3] Clearing `pending_fast_retransmit` keeps the coupling (the spec has no such flag).
    proof fn lemma_frame_pfr(a: Socket<'a>, b: Socket<'a>)
        requires a.node_inv(), b == (Socket { pending_fast_retransmit: b.pending_fast_retransmit, ..a }),
        ensures b.node_inv(),
    {
    }

    /// [N3] An allowed segment closes as the spec's `Emit`, at a time not before the log's.
    proof fn lemma_emit_step(&self, seg: Segment, t: nat)
        requires self.node_inv(), emit_ok(self.ep(), seg), self.log_now() <= t,
        ensures ({ let r = self.emit_rec(seg, t);
                &&& endpoint_step(tcp_cfg(), r.now, self.ep(), r.post, r.recv, r.sent, r.step)
                &&& hlog_inv(self.gh.log@) && ep_ok(self.ep()) && last_now(self.gh.log@@) <= r.now }),
    {
    }

    /// [N3] What `dispatch_send` built is a segment the spec allows.
    proof fn lemma_emit_ok(&self, repr: TcpRepr, off: int, fr: bool, zwp: bool, ka: bool, seq_b: i32, pl_b: Seq<u8>)
        requires self.wf(), self.node_inv(), self.built(repr, off, fr, zwp, ka, seq_b, pl_b),
            // NG-send (`ng_send`) is gone:
            // [fix TCP-10] #10 gone: FIN-WAIT-1 is no longer entered with the SYN unacknowledged
            // [fix TCP-11] #11 gone: `built` bounds a fast retransmission by what is in flight
            // [fix TCP-12] #12 gone: a keep-alive is SND.UNA − 1, in acknowledged sequence space
        ensures emit_ok(self.ep(), self.out_seg(repr)),
    {
        let e = self.ep();
        let seg = self.out_seg(repr);
        let lsn = self.local_seq_no.0;
        let d = wrap32(self.remote_last_seq.0 - lsn);
        let txl = self.tx_buffer.spec_len() as int;
        self.rx_buffer.lemma_len_bound();
        self.tx_buffer.lemma_len_bound();
        if self.state == State::Closed {
            return; // an RST
        }
        if e.peer_syn {
            let x = self.gh.irs@ + 1 + e.consumed + (if e.peer_fin.is_some() { 1int } else { 0int });
            lemma_wrapm_add(x, self.rx_buffer.spec_len() as int);
            assert(x + self.rx_buffer.spec_len() == self.gh.irs@ + rcv_point(e));
        }
        assert(seg.ack matches Some(a) ==> e.peer_syn && a <= rcv_point(e));
        assert(e.open == Open::Active && !seg.rst);
        match self.state {
            State::SynSent | State::SynReceived => {
                assert(seg.seq == 0 && seg.syn && !seg.fin && seg.payload.len() == 0);
                assert(data_start(seg) == 0 && data_end(seg) == 0);
                assert(seg.payload =~= e.out.subrange(0, 0));
                assert(emit_ok(e, seg));
            },
            State::FinWait2 | State::TimeWait => {
                if ka {
                    lemma_wrap32_dec(lsn, lsn); // [fix TCP-12]
                    assert(seg_end(seg) <= e.una);
                } else {
                    assert(seg_len(seg) == 0);
                }
                assert(emit_ok(e, seg));
            },
            _ => {
                // [fix TCP-10] the SYN is acknowledged in every state that sends text or a FIN
                assert(e.una >= 1);
                {
                    let tx = self.tx_buffer.spec_content();
                    assert(e.una - 1 <= e.out.len());
                    assert(tx =~= e.out.subrange(e.una - 1, e.out.len() as int));
                    assert(txl == e.out.len() - (e.una - 1));
                    if ka {
                        lemma_wrap32_dec(lsn, lsn); // [fix TCP-12]
                        assert(seg.seq == e.una - 1 && seg.payload.len() == 1 && !seg.fin);
                        assert(seg_end(seg) <= e.una);
                    } else {
                        assert(seg.seq == e.una + off && seg.payload == pl_b);
                        if off > txl {
                            assert(pl_b.len() == 0 && !seg.fin);
                            assert(seg_len(seg) == 0);
                        } else {
                            assert(data_start(seg) == e.una - 1 + off);
                            assert(data_end(seg) == e.una - 1 + off + pl_b.len());
                            assert(data_end(seg) <= e.out.len());
                            assert(seg.payload =~= e.out.subrange(data_start(seg), data_end(seg)));
                            assert(seg.fin ==> data_end(seg) == e.out.len());
                            if pl_b.len() > 0 {
                                assert(text_end(seg) == e.una + off + pl_b.len());
                                if fr {
                                    // [fix TCP-11] only text in flight is resent
                                    assert(off == 0 && pl_b.len() <= txl && pl_b.len() <= d);
                                    assert(text_end(seg) <= e.max_sent);
                                } else if zwp {
                                    assert(off == d && d < txl && pl_b.len() == 1);
                                    assert(e.una + d <= (if e.snd_edge >= e.una { e.snd_edge } else { e.una }));
                                } else {
                                    assert(off == d && d + pl_b.len() <= self.remote_win_len);
                                    assert(text_end(seg) <= e.snd_edge);
                                }
                            }
                            assert(window_ok(e, seg));
                        }
                    }
                }
                assert(emit_ok(e, seg));
            },
        }
    }

    /// [N3] The states that send text and a FIN.
    pub open spec fn data_state(s: State) -> bool {
        s == State::Established || s == State::FinWait1 || s == State::Closing || s == State::CloseWait
            || s == State::LastAck
    }

    /// [N3] After the segment is emitted (and, unless it was a probe or a keep-alive, SND.NXT moved
    /// past it), the coupling holds with the endpoint after the spec's `Emit`.
    #[verifier::rlimit(120)] // [fix TCP-13] passes at 60
    proof fn lemma_send_post(&self, s2: Socket<'a>, repr: TcpRepr, off: int, fr: bool, zwp: bool, ka: bool,
        seq_b: i32, pl_b: Seq<u8>, t: nat)
        requires self.wf(), self.node_inv(), self.built(repr, off, fr, zwp, ka, seq_b, pl_b),
            emit_ok(self.ep(), self.out_seg(repr)), // [fix TCP-11] (#11 gone)
            hlog_inv(s2.gh.log@), ep_ok(s2.ep()), s2.ep() == self.emit_rec(self.out_seg(repr), t).post,
            s2.gh.iss == self.gh.iss, s2.gh.irs == self.gh.irs, s2.state == self.state,
            s2.local_seq_no == self.local_seq_no, s2.tx_buffer == self.tx_buffer, s2.rx_buffer == self.rx_buffer,
            s2.assembler == self.assembler, s2.remote_seq_no == self.remote_seq_no,
            s2.remote_win_len == self.remote_win_len, s2.rx_fin_received == self.rx_fin_received,
            s2.close_pending == self.close_pending, // [fix TCP-10]
            (s2.timer is Close) == (self.timer is Close),
            // [fix TCP-13] SND.MAX moved past a segment that occupies sequence space
            ({ let n = seg_len(self.out_seg(repr)); let m = TcpSeqNumber(wrap32(repr.seq_number.0 + n));
               s2.remote_max_seq == (if n == 0 || wrap32(self.remote_max_seq.0 - m.0) > 0 { self.remote_max_seq } else { m }) }),
            s2.remote_last_seq == (if ka || zwp { self.remote_last_seq } else {
                let m = TcpSeqNumber(wrap32(seq_b + (pl_b.len()
                    + (if repr.control == TcpControl::Syn || repr.control == TcpControl::Fin { 1int } else { 0int }))));
                if wrap32(self.remote_last_seq.0 - m.0) > 0 { self.remote_last_seq } else { m }
            }),
        ensures s2.node_inv(),
    {
        let e = self.ep();
        let e2 = s2.ep();
        let seg = self.out_seg(repr);
        let lsn = self.local_seq_no.0;
        let d = wrap32(self.remote_last_seq.0 - lsn);
        self.tx_buffer.lemma_len_bound();
        if self.state != State::Closed && seg_len(seg) > 0 {
            // [fix TCP-13] the segment's end, as a sequence number, is the offset `seg_end`; SND.MAX
            // takes the larger of it and `max_sent`, as the spec's `Emit` does
            self.lemma_max_sent_bound();
            reveal(max_ok);
            let n = seg_len(seg) as int;
            let w = wrap32(repr.seq_number.0 - lsn);
            let b = wrap32(repr.seq_number.0 + n);
            assert(seg.seq == e.una + w);
            assert(-1 <= w <= self.tx_buffer.spec_len() + 2);
            assert(n <= self.tx_buffer.spec_len() + 2);
            lemma_wrap32_plus_big(repr.seq_number.0, lsn, n);
            lemma_wrapm_shift(b, self.gh.iss@ + e.una, w + n);
            assert(b == wrapm(self.gh.iss@ + seg_end(seg)));
            lemma_wrapm_diff(self.gh.iss@ + e.max_sent, self.gh.iss@ + seg_end(seg));
            assert(max_ok(s2.remote_max_seq, s2.gh.iss@, e2.max_sent));
        }
        if self.state != State::Closed && !ka && !zwp {
            let n = seg_len(seg) as int;
            assert(n == pl_b.len() + (if repr.control == TcpControl::Syn || repr.control == TcpControl::Fin { 1int } else { 0int }));
            lemma_wrap32_max(self.remote_last_seq.0, lsn, seq_b, n);
            let d2 = wrap32(s2.remote_last_seq.0 - lsn);
            assert(d2 == (if d >= wrap32(seq_b - lsn) + n { d as int } else { wrap32(seq_b - lsn) + n }));
        }
    }

    /// [N3] A received segment as the spec sees it (coupling.md §3): the sequence number as an offset
    /// from RCV.NXT in the peer's space (0 for the SYN that fixes it), the acknowledgment as an offset
    /// from SND.UNA, the window scaled as `process` scales it.
    pub closed spec fn in_seg(&self, repr: TcpRepr) -> Segment {
        let e = self.ep();
        let scale: u8 = if repr.control == TcpControl::Syn { 0 } else {
            match self.remote_win_scale { Some(sc) => sc, None => 0 } };
        Segment {
            syn: repr.control == TcpControl::Syn,
            fin: repr.control == TcpControl::Fin,
            rst: repr.control == TcpControl::Rst,
            seq: if e.peer_syn { rcv_point(e) + wrap32(repr.seq_number.0 - wrapm(self.gh.irs@ + rcv_point(e))) } else { 0 },
            ack: match repr.ack_number { Some(a) => Some(e.una + wrap32(a.0 - self.local_seq_no.0)), None => None },
            wnd: ((repr.window_len as usize) << (scale as usize)) as nat,
            payload: repr.payload@,
        }
    }

    /// [N3] A reply `process` returns: an RST, or an empty ACK of RCV.NXT in a synchronized state.
    pub closed spec fn ok_reply(&self, p: TcpRepr) -> bool {
        p.control == TcpControl::Rst
        || (p.control == TcpControl::None && p.payload@.len() == 0
            && p.ack_number == Some(TcpSeqNumber(wrap32(self.remote_seq_no.0 + self.rx_buffer.spec_len())))
            && self.state != State::Listen && self.state != State::SynSent && self.state != State::Closed)
    }

    /// [N3] The fields the coupling reads, but the state (and the log, in `gh`).
    pub closed spec fn same_rel_fields(&self, o: Socket<'a>) -> bool {
        &&& self.local_seq_no == o.local_seq_no && self.remote_last_seq == o.remote_last_seq
        &&& self.remote_max_seq == o.remote_max_seq // [fix TCP-13]
        &&& self.close_pending == o.close_pending // [fix TCP-10]
        &&& self.tx_buffer == o.tx_buffer && self.rx_buffer == o.rx_buffer && self.assembler == o.assembler
        &&& self.remote_seq_no == o.remote_seq_no && self.remote_win_len == o.remote_win_len
        &&& self.rx_fin_received == o.rx_fin_received && self.timer == o.timer && self.gh == o.gh
    }

    /// [N3] `self` is `o` after a dropped segment: no field the coupling reads changed but the timer
    /// in TIME-WAIT (restarted); the reply, if any, is an RST or an ACK of RCV.NXT.
    pub closed spec fn drop_frame(&self, o: Socket<'a>, reply: Option<(IpRepr, TcpRepr)>) -> bool {
        &&& *self == (Socket { remote_last_ack: self.remote_last_ack, remote_last_win: self.remote_last_win,
                challenge_ack_timer: self.challenge_ack_timer, timer: self.timer, local_rx_last_seq: self.local_rx_last_seq, ..o })
        &&& self.timer == o.timer || (self.state == State::TimeWait && self.timer is Close)
        &&& reply matches Some(p) ==> self.ok_reply(p.1)
    }

    /// [N3] `self` is `o` after an RST: CLOSED, or LISTEN again from a passive SYN-RECEIVED.
    pub closed spec fn reset_frame(&self, o: Socket<'a>, repr: TcpRepr, reply: Option<(IpRepr, TcpRepr)>) -> bool {
        &&& reply is None && repr.control == TcpControl::Rst && self.same_rel_fields(o)
        &&& self.state == State::Closed || (self.state == State::Listen && o.state == State::SynReceived
                && !o.close_pending) // [fix TCP-10] a socket closed in SYN-RECEIVED does not listen again
    }

    /// [N3] The control flag `process_update_state` acts on: PSH is none, and a FIN behind a hole in
    /// the sequence space (`ws < ss`) is disregarded, [fix TCP-09] as is a FIN whose text does not fit
    /// (`!fe`, `fin_fits`).
    pub open spec fn eff_ctl(repr: TcpRepr, ws: TcpSeqNumber, ss: TcpSeqNumber, fe: bool) -> TcpControl {
        let c = if repr.control == TcpControl::Psh { TcpControl::None } else { repr.control };
        if c == TcpControl::Fin && (wrap32(ws.0 - ss.0) < 0 || !fe) { TcpControl::None } else { c }
    }

    /// [fix TCP-06, TCP-08] The right edge `process` tests a segment against: the one last advertised,
    /// or RCV.NXT when that edge lies before RCV.NXT (an empty window).
    pub closed spec fn win_end(&self) -> i32 {
        let ws = wrap32(self.remote_seq_no.0 + self.rx_buffer.spec_len());
        let we = match self.remote_last_ack { Some(a) => self.rwin_end(a), None => ws };
        if wrap32(we - ws) < 0 { ws } else { we }
    }

    /// [fix TCP-09] A FIN's text fits: the segment ends within the window and the reassembler holds
    /// nothing, so no text past the FIN is buffered. (In LISTEN and SYN-SENT no text is taken.)
    pub closed spec fn fin_fits(&self, repr: TcpRepr) -> bool {
        Self::fin_fits_at(self.state, self.remote_seq_no, self.rx_buffer.spec_len(), self.remote_last_ack,
            self.remote_last_win, self.remote_win_shift, self.assembler.spec_extent(), repr)
    }

    /// [fix TCP-09] `fin_fits` on the fields it reads, so that two sockets that agree on them agree on it
    /// without unfolding it (opaque: revealed where the FIN's text is taken, `process_check_window` and
    /// `lemma_fin_phase`). `we` is `win_end`.
    #[verifier::opaque]
    pub open spec fn fin_fits_at(state: State, rsn: TcpSeqNumber, rxl: nat, rla: Option<TcpSeqNumber>, rlw: u16,
        sh: u8, extent: int, repr: TcpRepr) -> bool
    {
        let ws = wrap32(rsn.0 + rxl);
        let we0 = match rla { Some(a) => wrap32(a.0 + ((rlw as usize) << sh)), None => ws };
        let we = if wrap32(we0 - ws) < 0 { ws } else { we0 };
        let se = wrap32(repr.seq_number.0 + repr.payload@.len());
        state == State::Listen || state == State::SynSent || (wrap32(se - we) <= 0 && extent == 0)
    }

    /// [fix TCP-13] `max_sent` lies within SND.UNA plus the queued text, the SYN and the FIN.
    proof fn lemma_max_sent_bound(&self)
        requires self.wf(), self.node_inv(), self.state != State::Closed, self.state != State::Listen,
        ensures self.ep().una <= self.ep().max_sent <= self.ep().una + 0x4000_0004,
            max_ok(self.remote_max_seq, self.gh.iss@, self.ep().max_sent),
    {
        self.tx_buffer.lemma_len_bound();
        let e = self.ep();
        assert(e.open == Open::Active);
        assert(self.tie_max_sent(e) && self.tie_out(e));
        assert(e.max_sent <= e.out.len() + 2);
        if e.una >= 1 {
            assert(self.tx_buffer.spec_content() =~= unacked(e));
        }
    }

    /// [N3] The octets an ACK covers past the first byte of the transmit buffer (SYN and FIN included).
    pub closed spec fn acked(o: Socket<'a>, repr: TcpRepr, sent_syn: bool) -> int {
        let tbs = wrap32(o.local_seq_no.0 + (if sent_syn { 1int } else { 0int }));
        match repr.ack_number {
            Some(a) => if repr.control != TcpControl::Rst && wrap32(a.0 - tbs) >= 0 { wrap32(a.0 - tbs) as int } else { 0 },
            None => 0,
        }
    }

    /// [N3] The ACK covers the FIN this endpoint sent.
    pub closed spec fn ack_of_fin(o: Socket<'a>, repr: TcpRepr, sent_syn: bool, sent_fin: bool) -> bool {
        &&& sent_fin && repr.ack_number is Some && repr.control != TcpControl::Rst
        &&& wrap32(repr.ack_number.unwrap().0 - wrap32(o.local_seq_no.0 + (if sent_syn { 1int } else { 0int }))) >= 0
        &&& o.tx_buffer.spec_len() + 1 == Self::acked(o, repr, sent_syn)
    }

    /// [N3] The state `process_update_state` moves to on an accepted segment.
    pub closed spec fn next_state(o: Socket<'a>, repr: TcpRepr, ctl: TcpControl, aof: bool) -> State {
        if o.state == State::Listen { State::SynReceived }
        else if o.state == State::SynSent { if repr.ack_number is Some { State::Established } else { State::SynReceived } }
        // [fix TCP-10] a close requested in SYN-RECEIVED takes effect once the SYN is acknowledged
        else if o.state == State::SynReceived {
            if ctl == TcpControl::Fin { if o.close_pending { State::Closing } else { State::CloseWait } }
            else if o.close_pending { State::FinWait1 } else { State::Established }
        }
        else if o.state == State::Established { if ctl == TcpControl::Fin { State::CloseWait } else { State::Established } }
        else if o.state == State::FinWait1 {
            if ctl == TcpControl::Fin { if aof { State::TimeWait } else { State::Closing } }
            else if aof { State::FinWait2 } else { State::FinWait1 }
        }
        else if o.state == State::FinWait2 { if ctl == TcpControl::Fin { State::TimeWait } else { State::FinWait2 } }
        else if o.state == State::Closing { if aof { State::TimeWait } else { State::Closing } }
        else if o.state == State::LastAck { if aof { State::Closed } else { State::LastAck } }
        else { o.state }
    }

    /// [N3] `process_update_state`'s effect when it accepts the segment.
    pub closed spec fn us_post(&self, o: Socket<'a>, repr: TcpRepr, sent_syn: bool, sent_fin: bool,
        ws: TcpSeqNumber, ss: TcpSeqNumber, ack_len: usize) -> bool
    {
        let ctl = Self::eff_ctl(repr, ws, ss, o.fin_fits(repr));
        let aof = Self::ack_of_fin(o, repr, sent_syn, sent_fin);
        let syn_in = ctl == TcpControl::Syn;
        let fin_in = ctl == TcpControl::Fin;
        &&& ack_len == (if aof { Self::acked(o, repr, sent_syn) - 1 } else { Self::acked(o, repr, sent_syn) })
        &&& self.tx_buffer == o.tx_buffer && self.rx_buffer == o.rx_buffer && self.assembler == o.assembler
        &&& self.remote_win_len == o.remote_win_len && self.gh.log == o.gh.log
        &&& !syn_in ==> self.remote_win_scale == o.remote_win_scale
        &&& self.rx_fin_received == (o.rx_fin_received || fin_in)
        &&& self.remote_seq_no == (if syn_in { TcpSeqNumber(wrap32(repr.seq_number.0 + 1)) }
                else if fin_in { TcpSeqNumber(wrap32(o.remote_seq_no.0 + 1)) } else { o.remote_seq_no })
        &&& self.state == Self::next_state(o, repr, ctl, aof)
        &&& self.close_pending == (o.close_pending && o.state != State::SynReceived) // [fix TCP-10]
        // the arms that accept: a SYN only in LISTEN and SYN-SENT, nothing else there; a FIN only
        // before the peer's FIN; LAST-ACK only with something acknowledged
        &&& (o.state == State::Listen || o.state == State::SynSent) == syn_in
        &&& fin_in ==> (o.state == State::SynReceived || o.state == State::Established || o.state == State::FinWait1
                || o.state == State::FinWait2)
        &&& ctl != TcpControl::Rst && o.state != State::TimeWait && o.state != State::Closed
        &&& o.state == State::LastAck && !aof ==> ack_len > 0
        &&& if o.state == State::Listen {
                &&& self.remote_last_seq == self.local_seq_no
                &&& self.remote_max_seq == self.local_seq_no // [fix TCP-13]
                &&& self.gh.iss@ == self.local_seq_no.0 && self.gh.irs@ == repr.seq_number.0
                &&& !(self.timer is Close)
            } else {
                &&& self.local_seq_no == o.local_seq_no
                &&& self.remote_last_seq == (if syn_in { TcpSeqNumber(wrap32(o.local_seq_no.0 + 1)) } else { o.remote_last_seq })
                &&& self.remote_max_seq == o.remote_max_seq // [fix TCP-13]
                &&& self.gh.iss == o.gh.iss && self.gh.irs@ == (if syn_in { repr.seq_number.0 as int } else { o.gh.irs@ })
                &&& self.timer == o.timer || (self.state == State::TimeWait && self.timer is Close)
            }
    }

    /// [N3] `process_update_remote`'s effect: the peer's window, SND.UNA moved to the ACK (and SND.NXT
    /// with it, when the ACK passed it), the acknowledged octets dequeued.
    pub closed spec fn ur_post(&self, o: Socket<'a>, repr: TcpRepr, ack_len: usize) -> bool {
        let scale: u8 = if repr.control == TcpControl::Syn { 0 } else {
            match o.remote_win_scale { Some(sc) => sc, None => 0 } };
        &&& self.remote_win_len == ((repr.window_len as usize) << (scale as usize))
        &&& self.tx_buffer.spec_content() =~= o.tx_buffer.spec_content().skip(ack_len as int)
        &&& self.tx_buffer.spec_len() == o.tx_buffer.spec_len() - ack_len
        &&& self.local_seq_no == (match repr.ack_number { Some(a) => a, None => o.local_seq_no })
        &&& self.remote_last_seq == (match repr.ack_number {
                Some(a) => if wrap32(o.remote_last_seq.0 - a.0) < 0 { a } else { o.remote_last_seq },
                None => o.remote_last_seq })
        &&& self.remote_max_seq == o.remote_max_seq // [fix TCP-13]
        &&& self.close_pending == o.close_pending // [fix TCP-10]
        &&& (self.timer is Close) == (o.timer is Close)
        &&& self.gh == o.gh
    }

    /// [N3] What `process_payload` writes at receive-buffer offset `j` (past the queue): the text at
    /// `off`, else what was there.
    pub closed spec fn written(o: Socket<'a>, payload: Seq<u8>, off: int, j: int) -> u8 {
        if off <= j < off + payload.len() { payload[j - off] } else { o.rx_buffer.spec_free(j as nat) }
    }

    /// [N3] `process_payload`'s effect: the text written into the receive buffer's free part at `off`,
    /// the contiguous front (`c` octets) moved into the queue and out of the reassembler; or nothing
    /// (no text, or too many holes). A reply is an ACK of the new RCV.NXT.
    pub closed spec fn pl_post(&self, o: Socket<'a>, payload: Seq<u8>, off: int, reply: Option<(IpRepr, TcpRepr)>) -> bool {
        let c = self.rx_buffer.spec_len() - o.rx_buffer.spec_len();
        &&& *self == (Socket { rx_buffer: self.rx_buffer, assembler: self.assembler, ack_delay_timer: self.ack_delay_timer,
                remote_last_ack: self.remote_last_ack, remote_last_win: self.remote_last_win, ..o })
        &&& self.rx_buffer.spec_capacity() == o.rx_buffer.spec_capacity()
        &&& ({
            ||| self.rx_buffer == o.rx_buffer && self.assembler == o.assembler && reply is None
            ||| {
                &&& payload.len() > 0 && 0 <= c
                &&& self.assembler.spec_added(&o.assembler, c, off, payload.len() as int)
                &&& !self.assembler.spec_has(0)
                &&& self.assembler.spec_extent() + c == (if o.assembler.spec_extent() >= off + payload.len() {
                        o.assembler.spec_extent() } else { off + payload.len() })
                    || (self.assembler.spec_extent() == 0 && c == 0)
                &&& self.rx_buffer.spec_content() =~= o.rx_buffer.spec_content()
                        + Seq::new(c as nat, |j: int| Self::written(o, payload, off, j))
                &&& forall|j: nat| j < self.rx_buffer.spec_capacity() - self.rx_buffer.spec_len()
                        ==> #[trigger] self.rx_buffer.spec_free(j) == Self::written(o, payload, off, j + c)
            }
        })
        &&& reply matches Some(p) ==> p.1.control == TcpControl::None && p.1.payload@.len() == 0
                && p.1.ack_number == Some(TcpSeqNumber(wrap32(self.remote_seq_no.0 + self.rx_buffer.spec_len())))
        // the next expected text is always stored
        &&& payload.len() > 0 && off == 0 ==> !(self.rx_buffer == o.rx_buffer && self.assembler == o.assembler)
    }

    // [fix TCP-13] `ng_ack` (failure-log #13) is gone: `process` takes no ACK past SND.MAX.

    // [fix TCP-10] `ng_fw1_syn` (failure-log #10, `process`'s side) is gone: a close in SYN-RECEIVED
    // waits for the ACK of the SYN.

    // [fix TCP-14] `ng_after_fin` (failure-log #14) is gone: `process` takes no text after the peer's FIN.

    // [fix TCP-09] `ng_fin_text` (failure-log #15) is gone: a FIN whose text does not fit is disregarded
    // (`fin_fits`, `eff_ctl`).

    /// [N3] The endpoint at the end of a run.
    pub open spec fn after(e: Endpoint, rs: Seq<Rec>) -> Endpoint {
        if rs.len() == 0 { e } else { rs.last().post }
    }

    /// [N3] An accepted segment's SYN, ACK and window, from the endpoint on entry.
    pub closed spec fn ack_recs(&self, repr: TcpRepr, ctl: TcpControl, t: nat) -> Seq<Rec> {
        let seg = self.in_seg(repr);
        let e0 = self.ep();
        let e1 = if ctl == TcpControl::Syn { Endpoint { peer_syn: true, open: Open::Active, ..e0 } } else { e0 };
        let rs1 = if ctl == TcpControl::Syn {
            seq![Rec { step: Step::SynIn, now: t, recv: Some(seg), sent: None, post: e1 }] } else { Seq::empty() };
        match seg.ack {
            Some(a) => {
                let x = Endpoint { una: a as nat, ..e1 };
                let e2 = if a > e1.una { Endpoint { both_done_at: mark_done(x, t), ..x } } else { e1 };
                let rs2 = if a > e1.una {
                    rs1.push(Rec { step: Step::AckIn, now: t, recv: Some(seg), sent: None, post: e2 }) } else { rs1 };
                let e3 = Endpoint { snd_edge: if a + seg.wnd > e2.snd_edge { (a + seg.wnd) as nat } else { e2.snd_edge }, ..e2 };
                rs2.push(Rec { step: Step::WndIn, now: t, recv: Some(seg), sent: None, post: e3 })
            },
            None => rs1,
        }
    }

    /// [N3] Every step of `ack_recs` is at time `t`.
    proof fn lemma_ack_recs_now(&self, repr: TcpRepr, ctl: TcpControl, t: nat)
        ensures self.ack_recs(repr, ctl, t).len() > 0 ==> self.ack_recs(repr, ctl, t).last().now == t,
    {
    }

    /// [N3] `process_update_state` and `process_update_remote` leave the log alone.
    proof fn lemma_us_ur_log(s_cw: Socket<'a>, s_us: Socket<'a>, s_ur: Socket<'a>, repr: TcpRepr, sent_syn: bool,
        sent_fin: bool, ws: TcpSeqNumber, ss: TcpSeqNumber, ack_len: usize)
        requires s_us.us_post(s_cw, repr, sent_syn, sent_fin, ws, ss, ack_len), s_ur.ur_post(s_us, repr, ack_len),
        ensures s_ur.gh.log == s_cw.gh.log,
    {
    }

    /// [N3] `process`'s first three steps on an accepted segment (the SYN, the ACK and the window)
    /// close `ack_recs`; after them the send side holds against the socket `update_remote` leaves.
    /// [N3] The requires of `lemma_ack_phase`, bundled.
    pub closed spec fn ap_pre(&self, s_cw: Socket<'a>, s_us: Socket<'a>, s_ur: Socket<'a>, repr: TcpRepr,
        sent_syn: bool, sent_fin: bool, ws: TcpSeqNumber, ss: TcpSeqNumber, ack_len: usize, t: nat) -> bool {
        &&& (self.wf())
        &&& (self.node_inv())
        &&& (self.log_now() <= t)
        &&& (self.state != State::Closed)
        &&& (sent_syn == (self.state == State::SynSent || self.state == State::SynReceived))
        &&& (sent_fin == (self.state == State::FinWait1 || self.state == State::LastAck || self.state == State::Closing))
        &&& (self.spec_ack_ok(&repr, sent_syn, sent_fin))
        &&& (sent_syn && repr.control != TcpControl::Rst ==>
                (repr.ack_number matches Some(a) ==> a.0 == wrap32(self.local_seq_no.0 + 1)))
        &&& (self.state == State::Listen ==> repr.ack_number is None)
        &&& (self.state != State::Listen && self.state != State::SynSent && repr.control != TcpControl::Rst
                ==> repr.ack_number is Some)
        &&& (ws == TcpSeqNumber(wrap32(self.remote_seq_no.0 + self.rx_buffer.spec_len())))
        &&& (ss == repr.seq_number)
        &&& (s_cw == (Socket { local_rx_last_seq: s_cw.local_rx_last_seq, ..*self }))
        &&& (s_us.us_post(s_cw, repr, sent_syn, sent_fin, ws, ss, ack_len))
        &&& (s_ur.ur_post(s_us, repr, ack_len))
        &&& (s_ur.state == s_us.state)
    }

    /// [N3] The ensures of `lemma_ack_phase`, bundled.
    pub closed spec fn ap_post(&self, s_cw: Socket<'a>, s_us: Socket<'a>, s_ur: Socket<'a>, repr: TcpRepr,
        sent_syn: bool, sent_fin: bool, ws: TcpSeqNumber, ss: TcpSeqNumber, ack_len: usize, t: nat) -> bool {
            let rs = self.ack_recs(repr, Self::eff_ctl(repr, ws, ss, self.fin_fits(repr)), t);
            let e3 = Self::after(self.ep(), rs);
            &&& chain_ok(tcp_cfg(), self.ep(), self.log_now(), rs)
            &&& s_ur.tie_una(e3) && s_ur.tie_max_sent(e3) && s_ur.tie_out(e3) && s_ur.tie_snd_edge(e3)
            &&& e3 == (Endpoint { peer_syn: e3.peer_syn, open: e3.open, una: e3.una, snd_edge: e3.snd_edge,
                    both_done_at: e3.both_done_at, ..self.ep() })
            &&& e3.open == Open::Active && e3.peer_syn
            &&& s_us.state != State::Closed ==> (e3.una > fin_slot(e3)) == (s_us.state == State::FinWait2 || s_us.state == State::TimeWait)
            &&& (e3.una == 0) == (s_us.state == State::SynReceived)
            &&& self.ep().both_done_at is Some ==> e3.both_done_at is Some
            &&& (s_us.state == State::Closed || (s_us.state == State::TimeWait && self.state == State::Closing))
                    ==> e3.both_done_at is Some
}

    /// [N3] The ACK phase starts from a well-formed log and a reachable endpoint.
    proof fn lemma_ap_log_ok(&self, s_cw: Socket<'a>, s_us: Socket<'a>, s_ur: Socket<'a>, repr: TcpRepr,
        sent_syn: bool, sent_fin: bool, ws: TcpSeqNumber, ss: TcpSeqNumber, ack_len: usize, t: nat)
        requires self.ap_pre(s_cw, s_us, s_ur, repr, sent_syn, sent_fin, ws, ss, ack_len, t),
        ensures hlog_inv(self.gh.log@), ep_ok(self.ep()),
    {
    }

    proof fn lemma_ack_phase(&self, s_cw: Socket<'a>, s_us: Socket<'a>, s_ur: Socket<'a>, repr: TcpRepr,
        sent_syn: bool, sent_fin: bool, ws: TcpSeqNumber, ss: TcpSeqNumber, ack_len: usize, t: nat)
        requires self.ap_pre(s_cw, s_us, s_ur, repr, sent_syn, sent_fin, ws, ss, ack_len, t),
        ensures self.ap_post(s_cw, s_us, s_ur, repr, sent_syn, sent_fin, ws, ss, ack_len, t),
    {
        hide(Socket::ap_pre); hide(Socket::ap_post);
        if self.state == State::Listen { self.lemma_ack_listen(s_cw, s_us, s_ur, repr, sent_syn, sent_fin, ws, ss, ack_len, t); }
        else if self.state == State::SynSent { self.lemma_ack_synsent(s_cw, s_us, s_ur, repr, sent_syn, sent_fin, ws, ss, ack_len, t); }
        else { self.lemma_ack_sync(s_cw, s_us, s_ur, repr, sent_syn, sent_fin, ws, ss, ack_len, t); }
    }

    proof fn lemma_ack_listen(&self, s_cw: Socket<'a>, s_us: Socket<'a>, s_ur: Socket<'a>, repr: TcpRepr,
        sent_syn: bool, sent_fin: bool, ws: TcpSeqNumber, ss: TcpSeqNumber, ack_len: usize, t: nat)
        requires self.ap_pre(s_cw, s_us, s_ur, repr, sent_syn, sent_fin, ws, ss, ack_len, t), self.state == State::Listen,
        ensures self.ap_post(s_cw, s_us, s_ur, repr, sent_syn, sent_fin, ws, ss, ack_len, t),
    {
        let ctl = Self::eff_ctl(repr, ws, ss, self.fin_fits(repr));
        let rs = self.ack_recs(repr, ctl, t);
        let e0 = self.ep();
        let seg = self.in_seg(repr);
        let lsn = self.local_seq_no.0;
        let d0 = wrap32(self.remote_last_seq.0 - lsn);
        reveal_with_fuel(chain_ok, 4);
        self.tx_buffer.lemma_len_bound();
        let e3 = Self::after(e0, rs);
            assert(ctl == TcpControl::Syn && repr.ack_number is None);
            assert(rs.len() == 1 && rs.drop_first().len() == 0);
            crate::protocol::Tcp::view::lemma_wrapm_id(s_ur.local_seq_no.0 as int);
            reveal(max_ok); // [fix TCP-13] SND.MAX starts at the ISS
            assert(self.tx_buffer.spec_content().len() == 0);
            assert(unacked(e3) =~= Seq::<u8>::empty());
    }

    proof fn lemma_ack_synsent(&self, s_cw: Socket<'a>, s_us: Socket<'a>, s_ur: Socket<'a>, repr: TcpRepr,
        sent_syn: bool, sent_fin: bool, ws: TcpSeqNumber, ss: TcpSeqNumber, ack_len: usize, t: nat)
        requires self.ap_pre(s_cw, s_us, s_ur, repr, sent_syn, sent_fin, ws, ss, ack_len, t), self.state == State::SynSent,
        ensures self.ap_post(s_cw, s_us, s_ur, repr, sent_syn, sent_fin, ws, ss, ack_len, t),
    {
        let ctl = Self::eff_ctl(repr, ws, ss, self.fin_fits(repr));
        let rs = self.ack_recs(repr, ctl, t);
        let e0 = self.ep();
        let seg = self.in_seg(repr);
        let lsn = self.local_seq_no.0;
        let d0 = wrap32(self.remote_last_seq.0 - lsn);
        reveal_with_fuel(chain_ok, 4);
        self.tx_buffer.lemma_len_bound();
        let e3 = Self::after(e0, rs);
            assert(ctl == TcpControl::Syn);
            lemma_wrapm_add(self.gh.iss@, 1);
            crate::protocol::Tcp::view::lemma_wrapm_id(lsn as int);
            assert(self.tx_buffer.spec_content().len() == 0);
            if let Some(a) = repr.ack_number {
                assert(seg.ack == Some(1int));
                // [fix TCP-13] the SYN was emitted: the ACK of it is not past SND.MAX (was `ng_ack`)
                self.lemma_max_sent_bound();
                lemma_ack_le_max_sent(0, e0.max_sent as int, self.gh.iss@, 1, a.0, self.remote_max_seq);
                assert(1 <= e0.max_sent);
                assert(rs.len() == 3);
                assert(rs.drop_first().drop_first().drop_first().len() == 0);
                assert(unacked(e3) =~= Seq::<u8>::empty());
            } else {
                assert(rs.len() == 1 && rs.drop_first().len() == 0);
                assert(unacked(e3) =~= Seq::<u8>::empty());
            }
    }

    #[verifier::rlimit(30)] // [fix TCP-10] the pending close adds a case to every state transition
    proof fn lemma_ack_sync(&self, s_cw: Socket<'a>, s_us: Socket<'a>, s_ur: Socket<'a>, repr: TcpRepr,
        sent_syn: bool, sent_fin: bool, ws: TcpSeqNumber, ss: TcpSeqNumber, ack_len: usize, t: nat)
        requires self.ap_pre(s_cw, s_us, s_ur, repr, sent_syn, sent_fin, ws, ss, ack_len, t), self.state != State::Listen, self.state != State::SynSent,
        ensures self.ap_post(s_cw, s_us, s_ur, repr, sent_syn, sent_fin, ws, ss, ack_len, t),
    {
        let ctl = Self::eff_ctl(repr, ws, ss, self.fin_fits(repr));
        let rs = self.ack_recs(repr, ctl, t);
        let e0 = self.ep();
        let seg = self.in_seg(repr);
        let lsn = self.local_seq_no.0;
        let d0 = wrap32(self.remote_last_seq.0 - lsn);
        reveal_with_fuel(chain_ok, 4);
        self.tx_buffer.lemma_len_bound();
        let e3 = Self::after(e0, rs);
            let a = repr.ack_number.unwrap();
            let k = wrap32(a.0 - lsn);
            assert(0 <= k);
            assert(seg.ack == Some(e0.una + k));
            let big_a = e0.una + k;
            // SND.UNA lands on the ACK
            lemma_wrapm_add(self.gh.iss@ + e0.una, k as int);
            lemma_wrap32_to(lsn, a.0);
            assert(s_ur.local_seq_no.0 == wrapm(s_ur.gh.iss@ + big_a));
            // [fix TCP-13] the ACK is not past SND.MAX (`process_check_ack`), which is `max_sent`
            // (`tie_max_sent`); was the premise `ng_ack` (#13)
            self.lemma_max_sent_bound();
            lemma_ack_le_max_sent(e0.una as int, e0.max_sent as int, self.gh.iss@, k as int, a.0, self.remote_max_seq);
            assert(big_a <= e0.max_sent);
            if k > 0 {
                assert(rs.len() == 2 && rs.drop_first().len() == 1 && rs.drop_first().drop_first().len() == 0);
            } else {
                assert(rs.len() == 1 && rs.drop_first().len() == 0);
            }
            let txl0 = self.tx_buffer.spec_len() as int;
            let aof = Self::ack_of_fin(s_cw, repr, sent_syn, sent_fin);
            if sent_syn {
                // SYN-RECEIVED: the ACK of the SYN
                assert(e0.una == 0 && e0.out.len() == 0 && txl0 == 0);
                assert(k == 1 && ack_len == 0);
                assert(unacked(e3) =~= Seq::<u8>::empty());
                assert(s_ur.tx_buffer.spec_content() =~= Seq::<u8>::empty());
            } else {
                assert(e0.una >= 1);
                if self.state == State::FinWait2 {
                    assert(e0.una == fin_slot(e0) + 1);
                    assert(k == 0 && ack_len == 0);
                    assert(unacked(e0) =~= Seq::<u8>::empty());
                } else {
                    assert(e0.una <= fin_slot(e0));
                    assert(txl0 == e0.out.len() - (e0.una - 1));
                    assert(aof == (big_a == e0.out.len() + 2));
                    if aof {
                        assert(ack_len == txl0);
                    } else {
                        assert(ack_len == k);
                    }
                }
                assert(s_ur.tx_buffer.spec_content() =~= unacked(e3));
            }
            // SND.NXT
            let r = self.remote_last_seq.0;
            if wrap32(r - a.0) >= 0 {
                lemma_sub_chain(r, lsn, a.0);
                assert(wrap32(s_ur.remote_last_seq.0 - s_ur.local_seq_no.0) == d0 - k);
            } else {
                assert(wrap32(s_ur.remote_last_seq.0 - s_ur.local_seq_no.0) == 0);
            }
            assert(chain_ok(tcp_cfg(), self.ep(), self.log_now(), rs));
            assert(s_ur.local_seq_no.0 == wrapm(s_ur.gh.iss@ + e3.una));
            assert(e3.una + wrap32(s_ur.remote_last_seq.0 - s_ur.local_seq_no.0) <= e3.max_sent);
            assert(e3.una >= 1 && s_ur.remote_win_len > 0 ==> e3.una + s_ur.remote_win_len <= e3.snd_edge);
            assert(e3.open == Open::Active && e3.peer_syn);
            assert(s_us.state != State::Closed ==> (e3.una > fin_slot(e3)) == (s_us.state == State::FinWait2 || s_us.state == State::TimeWait));
            assert((e3.una == 0) == (s_us.state == State::SynReceived));
            assert(s_us.state != State::Listen && s_us.state != State::SynSent); // `next_state`
            assert(s_ur.tie_una(e3) && s_ur.tie_max_sent(e3) && s_ur.tie_out(e3) && s_ur.tie_snd_edge(e3));
            assert((s_us.state == State::Closed || (s_us.state == State::TimeWait && self.state == State::Closing))
                    ==> e3.both_done_at is Some);
    }

    /// [N3] `out_seg` from a given endpoint (the reply `process` returns, after the segment's steps).
    pub closed spec fn out_seg_e(&self, e: Endpoint, repr: TcpRepr) -> Segment {
        Segment {
            syn: repr.control == TcpControl::Syn,
            fin: repr.control == TcpControl::Fin,
            rst: repr.control == TcpControl::Rst,
            seq: e.una + wrap32(repr.seq_number.0 - self.local_seq_no.0),
            ack: match repr.ack_number {
                Some(a) => Some(rcv_point(e) + wrap32(a.0 - wrapm(self.gh.irs@ + rcv_point(e)))),
                None => None,
            },
            // the window as the peer reads it: scaled by the shift this endpoint advertised, but in a SYN
            wnd: ((repr.window_len as usize) << (if repr.control == TcpControl::Syn { 0usize } else { self.remote_win_shift as usize })) as nat,
            payload: repr.payload@,
        }
    }

    /// [N3] `emit_rec` from a given endpoint.
    pub open spec fn emit_rec_e(s: Endpoint, seg: Segment, now: nat) -> Rec {
        let s1 = if seg.rst || seg_len(seg) == 0 || seg_end(seg) <= s.max_sent { s } else {
            Endpoint { max_sent: seg_end(seg) as nat, ..s }
        };
        Rec { step: Step::Emit, now, recv: None, sent: Some(seg),
            post: Endpoint { both_done_at: if s.both_done_at.is_some() { Some(now) } else { None }, ..s1 } }
    }

    /// [N3] An accepted segment's text, its FIN, the end of LAST-ACK and the reply, from the endpoint
    /// `e3` the ACK phase left. `self` is the socket on entry (the segment's view), `s_ur` the socket
    /// before the text, `s_pl` after it.
    pub closed spec fn data_recs(&self, e3: Endpoint, s_ur: Socket<'a>, s_pl: Socket<'a>, repr: TcpRepr,
        fin_in: bool, payload: Seq<u8>, off: int, reply: Option<(IpRepr, TcpRepr)>, t: nat) -> Seq<Rec>
    {
        let seg = self.in_seg(repr);
        let stored = !(s_pl.rx_buffer == s_ur.rx_buffer && s_pl.assembler == s_ur.assembler);
        let c = s_pl.rx_buffer.spec_len() - s_ur.rx_buffer.spec_len();
        let lo = (e3.rcv_nxt + off) as nat;
        let hi = (lo + payload.len()) as nat;
        let nxt = (e3.rcv_nxt + c) as nat;
        let closing = s_pl.state == State::Closed;
        let e6 = dr_e6(dr_e5(dr_e4(e3, seg, stored, lo, hi, nxt), fin_in, t), closing);
        let out = match reply { Some(p) => Some(s_pl.out_seg_e(e6, p.1)), None => None };
        data_recs_e(e3, seg, stored, lo, hi, nxt, fin_in, closing, out, t)
    }

    /// [N3] Where `data_recs` ends.
    pub closed spec fn data_ef(&self, e3: Endpoint, s_ur: Socket<'a>, s_pl: Socket<'a>, repr: TcpRepr,
        fin_in: bool, payload: Seq<u8>, off: int, reply: Option<(IpRepr, TcpRepr)>, t: nat) -> Endpoint
    {
        let seg = self.in_seg(repr);
        let stored = !(s_pl.rx_buffer == s_ur.rx_buffer && s_pl.assembler == s_ur.assembler);
        let c = s_pl.rx_buffer.spec_len() - s_ur.rx_buffer.spec_len();
        let lo = (e3.rcv_nxt + off) as nat;
        let hi = (lo + payload.len()) as nat;
        let nxt = (e3.rcv_nxt + c) as nat;
        let closing = s_pl.state == State::Closed;
        let e6 = dr_e6(dr_e5(dr_e4(e3, seg, stored, lo, hi, nxt), fin_in, t), closing);
        let out = match reply { Some(p) => Some(s_pl.out_seg_e(e6, p.1)), None => None };
        dr_e7(e6, out, t)
    }

    /// [N3] The text: from `self` (the socket on entry, synchronized) and `e3` (its endpoint after
    /// the ACK phase, the receive side untouched), `s_pl` after `process_payload` holds the receive
    /// side against `e4`, the endpoint after the spec's `DataIn` (when anything was stored).
    proof fn lemma_text_phase(&self, e3: Endpoint, s_ur: Socket<'a>, s_pl: Socket<'a>, repr: TcpRepr,
        ws: TcpSeqNumber, ss: TcpSeqNumber, payload: Seq<u8>, off: int, reply: Option<(IpRepr, TcpRepr)>, t: nat)
        requires
            self.wf(), self.node_inv(), self.state != State::Closed, self.state != State::Listen,
            self.state != State::SynSent, repr.control != TcpControl::Syn, repr.control != TcpControl::Rst,
            e3.rcvd == self.ep().rcvd && e3.rcv_nxt == self.ep().rcv_nxt && e3.consumed == self.ep().consumed
                && e3.peer_fin == self.ep().peer_fin && e3.open == Open::Active && e3.peer_syn,
            s_ur.rx_buffer == self.rx_buffer && s_ur.assembler == self.assembler && s_ur.gh.irs == self.gh.irs,
            s_pl.pl_post(s_ur, payload, off, reply), s_pl.wf(),
            ws == TcpSeqNumber(wrap32(self.remote_seq_no.0 + self.rx_buffer.spec_len())), ss == repr.seq_number,
            0 <= off, payload.len() > 0 ==> off <= 0x4000_0000, repr.payload@.len() <= 0xFFFF,
            payload.len() > 0 ==> {
                let os = if wrap32(ws.0 - ss.0) > 0 { ws } else { ss };
                &&& off == wrap32(os.0 - ws.0)
                &&& 0 <= wrap32(os.0 - ss.0)
                &&& wrap32(os.0 - ss.0) + payload.len() <= repr.payload@.len()
                &&& payload =~= repr.payload@.subrange(wrap32(os.0 - ss.0) as int, wrap32(os.0 - ss.0) + payload.len())
            },
            payload.len() > 0 ==> !self.rx_fin_received, // [fix TCP-14] (was the premise `ng_after_fin`, #14)
        ensures ({
            let e0 = self.ep();
            let seg = self.in_seg(repr);
            let stored = !(s_pl.rx_buffer == s_ur.rx_buffer && s_pl.assembler == s_ur.assembler);
            let c = s_pl.rx_buffer.spec_len() - s_ur.rx_buffer.spec_len();
            let lo = (e3.rcv_nxt + off) as nat;
            let hi = (lo + payload.len()) as nat;
            let nxt = (e3.rcv_nxt + c) as nat;
            let e4 = Endpoint { rcvd: store(e3.rcvd, seg.payload, data_start(seg), lo, hi), rcv_nxt: nxt, ..e3 };
            let e4b = if stored { e4 } else { e3 };
            &&& stored ==> endpoint_step(tcp_cfg(), t, e3, e4, Some(seg), None, Step::DataIn { lo, hi, nxt })
            &&& e4b.rcv_nxt == e4b.consumed + s_pl.rx_buffer.spec_len()
            &&& s_pl.rx_buffer.spec_content() =~= range(e4b.rcvd, e4b.consumed, s_pl.rx_buffer.spec_len())
            &&& forall|k: nat| #[trigger] s_pl.assembler.spec_has(k as int) ==> e4b.rcvd.contains_key(e4b.rcv_nxt + k)
                    && s_pl.rx_buffer.spec_free(k) == e4b.rcvd[e4b.rcv_nxt + k]
            &&& seg.seq == rcv_point(e0) + wrap32(ss.0 - ws.0) && seg.payload == repr.payload@
            &&& ws.0 == wrapm(self.gh.irs@ + rcv_point(e0))
            &&& payload.len() > 0 ==> e0.peer_fin is None
            &&& e0.peer_fin is Some ==> !stored
        }),
    {
        let e0 = self.ep();
        let seg = self.in_seg(repr);
        let fin0: int = if e0.peer_fin.is_some() { 1 } else { 0 };
        let len0 = self.rx_buffer.spec_len() as int;
        self.rx_buffer.lemma_len_bound();
        lemma_wrapm_add(self.gh.irs@ + 1 + e0.consumed + fin0, len0);
        assert(ws.0 == wrapm(self.gh.irs@ + rcv_point(e0)));
        let stored = !(s_pl.rx_buffer == s_ur.rx_buffer && s_pl.assembler == s_ur.assembler);
        let o = s_ur;
        let len = payload.len() as int;
        let big_l = repr.payload@.len() as int;
        let delta = wrap32(ss.0 - ws.0);
        let os = if wrap32(ws.0 - ss.0) > 0 { ws } else { ss };
        let k = wrap32(os.0 - ss.0) as int;
        if payload.len() > 0 {
            // where the text taken starts in the segment (`k`) and past RCV.NXT (`off`)
            if wrap32(ws.0 - ss.0) > 0 { assert(off == 0 && delta == -k); } else { assert(k == 0 && off == delta); }
            assert(off - delta == k);
            // [fix TCP-14] no text is taken after the peer's FIN
            assert(!self.rx_fin_received);
        }
        assert(e0.peer_fin is Some ==> !stored);
        if stored {
            let c = s_pl.rx_buffer.spec_len() - s_ur.rx_buffer.spec_len();
            assert(payload.len() > 0 && 0 <= c);
            assert(e0.peer_fin is None && rcv_point(e0) == 1 + e0.rcv_nxt);
            let lo = (e3.rcv_nxt + off) as nat;
            let hi = (lo + len) as nat;
            let nxt = (e3.rcv_nxt + c) as nat;
            let d0 = data_start(seg);
            assert(d0 == e0.rcv_nxt + delta);
            let rcvd2 = store(e3.rcvd, seg.payload, d0, lo, hi);
            crate::protocol::Tcp::robust::lemma_store(e3.rcvd, seg.payload, d0, lo, hi);
            assert(d0 <= lo && hi <= data_end(seg));
            // the bytes stored are the text taken
            assert forall|j: int| off <= j < off + len implies #[trigger] rcvd2[(e0.rcv_nxt + j) as nat] == payload[j - off]
                && rcvd2.contains_key((e0.rcv_nxt + j) as nat) by {
                let q = (e0.rcv_nxt + j) as nat;
                assert(lo <= q < hi);
                crate::protocol::Tcp::robust::lemma_store(e3.rcvd, seg.payload, d0, lo, hi);
                assert(rcvd2.contains_key(q));
                assert(rcvd2[q] == seg.payload[q - d0]);
                assert(q - d0 == k + (j - off));
                assert(payload[j - off] == repr.payload@.subrange(k, k + len)[j - off]);
            }
            // what lies past RCV.NXT, up to the new RCV.NXT and in the reassembler
            assert forall|j: int| 0 <= j && !(off <= j < off + len) && #[trigger] o.assembler.spec_has(j) implies
                rcvd2.contains_key((e0.rcv_nxt + j) as nat) && rcvd2[(e0.rcv_nxt + j) as nat] == o.rx_buffer.spec_free(j as nat) by {
                assert(self.assembler.spec_has(j as nat as int));
            }
            assert forall|q: nat| e3.rcv_nxt <= q < nxt implies #[trigger] rcvd2.contains_key(q) by {
                let j = q - e0.rcv_nxt;
                assert(o.assembler.spec_has(j) || (off <= j < off + len));
            }
            assert(endpoint_step(tcp_cfg(), t, e3, Endpoint { rcvd: rcvd2, rcv_nxt: nxt, ..e3 }, Some(seg), None,
                Step::DataIn { lo, hi, nxt }));
            let len0 = self.rx_buffer.spec_len() as int;
            assert forall|i: int| 0 <= i < len0 + c implies #[trigger] s_pl.rx_buffer.spec_content()[i]
                == range(rcvd2, e0.consumed, (len0 + c) as nat)[i] by {
                let q = (e0.consumed + i) as nat;
                if i >= len0 {
                    let j = i - len0;
                    assert(q == (e0.rcv_nxt + j) as nat);
                    assert(o.assembler.spec_has(j) || (off <= j < off + len));
                    assert(s_pl.rx_buffer.spec_content()[i] == Self::written(o, payload, off, j));
                } else {
                    assert(q < e0.rcv_nxt && !(lo <= q < hi));
                    assert(e3.rcvd.contains_key(q));
                    assert(rcvd2.contains_key(q));
                    assert(rcvd2[q] == e3.rcvd[q]);
                    assert(s_pl.rx_buffer.spec_content()[i] == o.rx_buffer.spec_content()[i]);
                    assert(o.rx_buffer.spec_content()[i] == range(e0.rcvd, e0.consumed, len0 as nat)[i]);
                }
            }
            assert(s_pl.rx_buffer.spec_content() =~= range(rcvd2, e0.consumed, (len0 + c) as nat));
            assert forall|q: nat| #[trigger] s_pl.assembler.spec_has(q as int) implies rcvd2.contains_key(nxt + q)
                && s_pl.rx_buffer.spec_free(q) == rcvd2[nxt + q] by {
                let j = q + c;
                assert(o.assembler.spec_has(j) || (off <= j < off + len));
                assert(nxt + q == (e0.rcv_nxt + j) as nat);
                s_pl.assembler.lemma_has_below_extent(q as int);
                assert(q < s_pl.rx_buffer.spec_capacity() - s_pl.rx_buffer.spec_len());
                assert(s_pl.rx_buffer.spec_free(q) == Self::written(o, payload, off, j));
            }
        }
    }

    /// [N3] `process`'s text, FIN, end of LAST-ACK and reply close `data_recs` from the endpoint the
    /// ACK phase left; the coupling holds after them (`log` is the log they end).
    /// [N3] What the data phase starts from (the requires of `lemma_data_phase`, bundled).
    pub closed spec fn dp_pre(&self, e3: Endpoint, s_cw: Socket<'a>, s_us: Socket<'a>, s_ur: Socket<'a>,
        s_pl: Socket<'a>, repr: TcpRepr, sent_syn: bool, sent_fin: bool, ws: TcpSeqNumber, ss: TcpSeqNumber,
        ack_len: usize, payload: Seq<u8>, off: int, reply: Option<(IpRepr, TcpRepr)>, t: nat, log: Seq<Entry>) -> bool {
        &&& (self.wf())
        &&& (self.node_inv())
        &&& (self.state != State::Closed)
        &&& (sent_syn == (self.state == State::SynSent || self.state == State::SynReceived))
        &&& (sent_fin == (self.state == State::FinWait1 || self.state == State::LastAck || self.state == State::Closing))
        &&& (s_cw == (Socket { local_rx_last_seq: s_cw.local_rx_last_seq, ..*self }))
        &&& (s_us.us_post(s_cw, repr, sent_syn, sent_fin, ws, ss, ack_len))
        &&& (s_ur.ur_post(s_us, repr, ack_len))
        &&& (s_ur.state == s_us.state)
        &&& (s_ur.rx_buffer == s_us.rx_buffer)
        &&& (s_ur.assembler == s_us.assembler)
        &&& (s_ur.remote_seq_no == s_us.remote_seq_no)
        &&& (s_ur.rx_fin_received == s_us.rx_fin_received)
        &&& (s_pl.pl_post(s_ur, payload, off, reply))
        &&& (s_pl.wf())
        &&& (s_ur.tie_una(e3) && s_ur.tie_max_sent(e3) && s_ur.tie_out(e3) && s_ur.tie_snd_edge(e3))
        &&& (e3 == (Endpoint { peer_syn: e3.peer_syn, open: e3.open, una: e3.una, snd_edge: e3.snd_edge,
                both_done_at: e3.both_done_at, ..self.ep() }))
        &&& (e3.open == Open::Active && e3.peer_syn)
        &&& (s_us.state != State::Closed ==> (e3.una > fin_slot(e3)) == (s_us.state == State::FinWait2 || s_us.state == State::TimeWait))
        &&& ((e3.una == 0) == (s_us.state == State::SynReceived))
        &&& (self.ep().both_done_at is Some ==> e3.both_done_at is Some)
        &&& ((s_us.state == State::Closed || (s_us.state == State::TimeWait && self.state == State::Closing))
                ==> e3.both_done_at is Some)
        &&& (ws == TcpSeqNumber(wrap32(self.remote_seq_no.0 + self.rx_buffer.spec_len())))
        &&& (ss == repr.seq_number)
        &&& (0 <= off)
        &&& (payload.len() > 0 ==> off <= 0x4000_0000)
        &&& (repr.payload@.len() <= 0xFFFF)
        &&& (self.state != State::Listen && self.state != State::SynSent && !self.rx_fin_received ==> { // [fix TCP-14]
                let we = self.win_end(); // [fix TCP-06, TCP-08] the window as `process` tests it
                let se = wrap32(ss.0 + repr.payload@.len());
                let os = if wrap32(ws.0 - ss.0) > 0 { ws } else { ss };
                let oe = if wrap32(we - se) < 0 { we } else { se };
                payload.len() == wrap32(oe - ss.0) - wrap32(os.0 - ss.0)
            })
        &&& (payload.len() > 0 ==> {
                let os = if wrap32(ws.0 - ss.0) > 0 { ws } else { ss };
                &&& self.state != State::Listen && self.state != State::SynSent
                &&& !self.rx_fin_received // [fix TCP-14]
                &&& off == wrap32(os.0 - ws.0)
                &&& 0 <= wrap32(os.0 - ss.0)
                &&& wrap32(os.0 - ss.0) + payload.len() <= repr.payload@.len()
                &&& payload =~= repr.payload@.subrange(wrap32(os.0 - ss.0) as int, wrap32(os.0 - ss.0) + payload.len())
            })
        &&& (replay(log) == run_end(e3, self.data_recs(e3, s_ur, s_pl, repr,
                Self::eff_ctl(repr, ws, ss, self.fin_fits(repr)) == TcpControl::Fin, payload, off, reply, t)))
    }

    pub closed spec fn dp_post(&self, e3: Endpoint, s_cw: Socket<'a>, s_us: Socket<'a>, s_ur: Socket<'a>,
        s_pl: Socket<'a>, repr: TcpRepr, sent_syn: bool, sent_fin: bool, ws: TcpSeqNumber, ss: TcpSeqNumber,
        ack_len: usize, payload: Seq<u8>, off: int, reply: Option<(IpRepr, TcpRepr)>, t: nat, log: Seq<Entry>) -> bool {
        let rs = self.data_recs(e3, s_ur, s_pl, repr, Self::eff_ctl(repr, ws, ss, self.fin_fits(repr)) == TcpControl::Fin, payload, off, reply, t);
        &&& chain_ok(tcp_cfg(), e3, t, rs)
        &&& ({ let post = Socket { gh: SocketGhost { log: Tracked(GLog::spec_of(log, tcp_cfg())), ..s_pl.gh }, ..s_pl }; post.coupled() && post.replay_fields_inv(post.ep()) && post.code_inv() })
        &&& s_pl.gh.log == self.gh.log
    }

    /// [N3] `process`'s text, FIN, end of LAST-ACK and reply close `data_recs` from the endpoint the
    /// ACK phase left; the coupling holds after them (`log` is the log they end).
    proof fn lemma_data_phase(&self, e3: Endpoint, s_cw: Socket<'a>, s_us: Socket<'a>, s_ur: Socket<'a>,
        s_pl: Socket<'a>, repr: TcpRepr, sent_syn: bool, sent_fin: bool, ws: TcpSeqNumber, ss: TcpSeqNumber,
        ack_len: usize, payload: Seq<u8>, off: int, reply: Option<(IpRepr, TcpRepr)>, t: nat, log: Seq<Entry>)
        requires self.dp_pre(e3, s_cw, s_us, s_ur, s_pl, repr, sent_syn, sent_fin, ws, ss, ack_len, payload, off, reply, t, log),
        ensures self.dp_post(e3, s_cw, s_us, s_ur, s_pl, repr, sent_syn, sent_fin, ws, ss, ack_len, payload, off, reply, t, log),
    {
        hide(Socket::dp_pre); hide(Socket::dp_post);
        if self.state == State::Listen || self.state == State::SynSent {
            self.lemma_data_syn(e3, s_cw, s_us, s_ur, s_pl, repr, sent_syn, sent_fin, ws, ss, ack_len, payload, off, reply, t, log);
        } else {
            self.lemma_data_sync(e3, s_cw, s_us, s_ur, s_pl, repr, sent_syn, sent_fin, ws, ss, ack_len, payload, off, reply, t, log);
        }
    }

    /// [N3] The data phase after a SYN in LISTEN or SYN-SENT: nothing to close.
    proof fn lemma_data_syn(&self, e3: Endpoint, s_cw: Socket<'a>, s_us: Socket<'a>, s_ur: Socket<'a>,
        s_pl: Socket<'a>, repr: TcpRepr, sent_syn: bool, sent_fin: bool, ws: TcpSeqNumber, ss: TcpSeqNumber,
        ack_len: usize, payload: Seq<u8>, off: int, reply: Option<(IpRepr, TcpRepr)>, t: nat, log: Seq<Entry>)
        requires self.dp_pre(e3, s_cw, s_us, s_ur, s_pl, repr, sent_syn, sent_fin, ws, ss, ack_len, payload, off, reply, t, log), self.state == State::Listen || self.state == State::SynSent,
        ensures self.dp_post(e3, s_cw, s_us, s_ur, s_pl, repr, sent_syn, sent_fin, ws, ss, ack_len, payload, off, reply, t, log),
    {
        let fin_in = Self::eff_ctl(repr, ws, ss, self.fin_fits(repr)) == TcpControl::Fin;
        let rs = self.data_recs(e3, s_ur, s_pl, repr, fin_in, payload, off, reply, t);
        let e0 = self.ep();
        let seg = self.in_seg(repr);
        let post = Socket { gh: SocketGhost { log: Tracked(GLog::spec_of(log, tcp_cfg())), ..s_pl.gh }, ..s_pl };
        let ef = run_end(e3, rs);
        reveal_with_fuel(chain_ok, 5);
        self.rx_buffer.lemma_len_bound();
        s_pl.rx_buffer.lemma_len_bound();
        let stored = !(s_pl.rx_buffer == s_ur.rx_buffer && s_pl.assembler == s_ur.assembler);
            assert(payload.len() == 0 && !stored && !fin_in && reply is None);
            assert(rs.len() == 0);
            assert(ef == e3);
            // the receive side starts at the peer's ISN
            assert(e0.rcv_nxt == 0 && e0.consumed == 0 && e0.peer_fin is None);
            assert(self.rx_buffer.spec_len() == 0 && self.assembler.spec_extent() == 0);
            lemma_wrapm_add(repr.seq_number.0 as int, 1);
            crate::protocol::Tcp::view::lemma_wrapm_id(repr.seq_number.0 as int);
            assert(post.remote_seq_no.0 == wrapm(post.gh.irs@ + 1 + ef.consumed + 0));
            assert(post.rx_buffer.spec_content() =~= range(ef.rcvd, ef.consumed, 0));
            assert forall|k: nat| #[trigger] post.assembler.spec_has(k as int) implies false by {
                post.assembler.lemma_has_below_extent(k as int);
            }
            assert(post.tie_rcvd(ef) && post.tie_rcv_nxt(ef) && post.tie_consumed(ef) && post.tie_peer_fin(ef));
            assert(post.tie_una(ef) && post.tie_max_sent(ef) && post.tie_out(ef) && post.tie_snd_edge(ef));
            assert(post.tie_peer_syn(ef) && post.tie_fin_queued(ef) && post.tie_passive(ef) && post.tie_both_done_at(ef));
    }

    /// [N3] The data phase in a synchronized state.
    #[verifier::spinoff_prover] // [N10-3] its own solver: the shared context grew with the wire record
    #[verifier::rlimit(30)] // [A21] the log is read through its handle
    proof fn lemma_data_sync(&self, e3: Endpoint, s_cw: Socket<'a>, s_us: Socket<'a>, s_ur: Socket<'a>,
        s_pl: Socket<'a>, repr: TcpRepr, sent_syn: bool, sent_fin: bool, ws: TcpSeqNumber, ss: TcpSeqNumber,
        ack_len: usize, payload: Seq<u8>, off: int, reply: Option<(IpRepr, TcpRepr)>, t: nat, log: Seq<Entry>)
        requires self.dp_pre(e3, s_cw, s_us, s_ur, s_pl, repr, sent_syn, sent_fin, ws, ss, ack_len, payload, off, reply, t, log), self.state != State::Listen, self.state != State::SynSent,
        ensures self.dp_post(e3, s_cw, s_us, s_ur, s_pl, repr, sent_syn, sent_fin, ws, ss, ack_len, payload, off, reply, t, log),
    {
        let fin_in = Self::eff_ctl(repr, ws, ss, self.fin_fits(repr)) == TcpControl::Fin;
        let e0 = self.ep();
        let seg = self.in_seg(repr);
        let stored = !(s_pl.rx_buffer == s_ur.rx_buffer && s_pl.assembler == s_ur.assembler);
        let c = s_pl.rx_buffer.spec_len() - s_ur.rx_buffer.spec_len();
        let lo = (e3.rcv_nxt + off) as nat;
        let hi = (lo + payload.len()) as nat;
        let nxt = (e3.rcv_nxt + c) as nat;
        let closing = s_pl.state == State::Closed;
        let e4 = dr_e4(e3, seg, stored, lo, hi, nxt);
        let e5 = dr_e5(e4, fin_in, t);
        let e6 = dr_e6(e5, closing);
        let out = match reply { Some(p) => Some(s_pl.out_seg_e(e6, p.1)), None => None };
        self.rx_buffer.lemma_len_bound();
        s_pl.rx_buffer.lemma_len_bound();
        self.lemma_text_phase(e3, s_ur, s_pl, repr, ws, ss, payload, off, reply, t);
        if fin_in {
            self.lemma_fin_phase(s_ur, s_pl, repr, ws, ss, payload, off, reply);
            assert(endpoint_step(tcp_cfg(), t, e4, e5, Some(seg), None, Step::FinIn));
        }
        if closing {
            // LAST-ACK, its FIN acknowledged: the passive side's end (no TIME-WAIT)
            assert(self.state == State::LastAck && !fin_in && e0.passive);
            assert(endpoint_step(tcp_cfg(), t, e5, e6, None, None, Step::Finish));
        }
        if let Some(p) = reply {
            assert(payload.len() > 0 && e0.peer_fin is None && !closing);
            // the reply acknowledges RCV.NXT
            let fin_f: int = if fin_in { 1 } else { 0 };
            let x = self.gh.irs@ + 1 + e0.consumed;
            if fin_in { lemma_wrapm_add(x, 1); }
            assert(s_pl.remote_seq_no.0 == wrapm(x + fin_f));
            lemma_wrapm_add(x + fin_f, s_pl.rx_buffer.spec_len() as int);
            assert(x + fin_f + s_pl.rx_buffer.spec_len() == s_pl.gh.irs@ + rcv_point(e6));
            assert(emit_ok(e6, s_pl.out_seg_e(e6, p.1)));
        }
        lemma_data_chain(e3, seg, stored, lo, hi, nxt, fin_in, closing, out, t);
        assert(replay(log) == self.data_ef(e3, s_ur, s_pl, repr, fin_in, payload, off, reply, t));
        self.lemma_data_match(e3, s_cw, s_us, s_ur, s_pl, repr, sent_syn, sent_fin, ws, ss, ack_len, payload, off, reply, t, log);
    }

    /// [N3] After the data phase in a synchronized state the coupling holds.
    #[verifier::rlimit(30)] // [fix TCP-10] the pending close adds a case to every state transition
    proof fn lemma_data_match(&self, e3: Endpoint, s_cw: Socket<'a>, s_us: Socket<'a>, s_ur: Socket<'a>,
        s_pl: Socket<'a>, repr: TcpRepr, sent_syn: bool, sent_fin: bool, ws: TcpSeqNumber, ss: TcpSeqNumber,
        ack_len: usize, payload: Seq<u8>, off: int, reply: Option<(IpRepr, TcpRepr)>, t: nat, log: Seq<Entry>)
        requires self.dp_pre(e3, s_cw, s_us, s_ur, s_pl, repr, sent_syn, sent_fin, ws, ss, ack_len, payload, off, reply, t, log), self.state != State::Listen, self.state != State::SynSent,
            replay(log) == self.data_ef(e3, s_ur, s_pl, repr, Self::eff_ctl(repr, ws, ss, self.fin_fits(repr)) == TcpControl::Fin, payload, off, reply, t),
        ensures ({ let post = Socket { gh: SocketGhost { log: Tracked(GLog::spec_of(log, tcp_cfg())), ..s_pl.gh }, ..s_pl }; post.coupled() && post.replay_fields_inv(post.ep()) && post.code_inv() }),
    {
        let fin_in = Self::eff_ctl(repr, ws, ss, self.fin_fits(repr)) == TcpControl::Fin;
        let e0 = self.ep();
        let seg = self.in_seg(repr);
        let stored = !(s_pl.rx_buffer == s_ur.rx_buffer && s_pl.assembler == s_ur.assembler);
        let c = s_pl.rx_buffer.spec_len() - s_ur.rx_buffer.spec_len();
        let lo = (e3.rcv_nxt + off) as nat;
        let hi = (lo + payload.len()) as nat;
        let nxt = (e3.rcv_nxt + c) as nat;
        let closing = s_pl.state == State::Closed;
        let e4 = dr_e4(e3, seg, stored, lo, hi, nxt);
        let e5 = dr_e5(e4, fin_in, t);
        let e6 = dr_e6(e5, closing);
        let post = Socket { gh: SocketGhost { log: Tracked(GLog::spec_of(log, tcp_cfg())), ..s_pl.gh }, ..s_pl };
        let ef = post.ep();
        self.lemma_text_phase(e3, s_ur, s_pl, repr, ws, ss, payload, off, reply, t);
        if fin_in { self.lemma_fin_phase(s_ur, s_pl, repr, ws, ss, payload, off, reply); }
        // the endpoint at the end: e6, and a reply's emission only moves `both_done_at`
        assert(ef.rcvd == e6.rcvd && ef.rcv_nxt == e6.rcv_nxt && ef.consumed == e6.consumed && ef.peer_fin == e6.peer_fin
            && ef.una == e6.una && ef.max_sent == e6.max_sent && ef.out == e6.out && ef.snd_edge == e6.snd_edge
            && ef.fin_queued == e6.fin_queued && ef.passive == e6.passive && ef.open == e6.open && ef.peer_syn == e6.peer_syn
            && (e6.both_done_at is Some ==> ef.both_done_at is Some));
        // the socket's fields
        assert(post.state == s_us.state && post.rx_fin_received == s_us.rx_fin_received
            && post.remote_seq_no == s_us.remote_seq_no && post.gh.irs == self.gh.irs);
        assert(post.state != State::Listen && post.state != State::SynSent && post.state != State::SynReceived);
        assert(closing == (post.state == State::Closed));
        // the receive side
        let fin_f: int = if ef.peer_fin is Some { 1 } else { 0 };
        if post.state != State::Closed {
            let x = self.gh.irs@ + 1 + e0.consumed;
            if fin_in { lemma_wrapm_add(x, 1); }
            assert(post.remote_seq_no.0 == wrapm(self.gh.irs@ + 1 + ef.consumed + fin_f));
        }
        assert(post.tie_rcvd(ef) && post.tie_rcv_nxt(ef) && post.tie_consumed(ef) && post.tie_peer_fin(ef));
        if !closing {
            assert(post.tie_una(ef) && post.tie_max_sent(ef) && post.tie_out(ef) && post.tie_snd_edge(ef));
            // [fix TCP-10] past SYN-RECEIVED no close is pending (a pending one took effect)
            assert(!post.close_pending);
            assert(ef.fin_queued == fin_state(post.state));
            assert(post.tie_peer_syn(ef) && post.tie_fin_queued(ef) && post.tie_passive(ef) && post.tie_both_done_at(ef));
        }
    }

    /// [N3, #15] An in-order FIN is taken with all of its text: RCV.NXT after the text is where the FIN
    /// sits.
    proof fn lemma_fin_phase(&self, s_ur: Socket<'a>, s_pl: Socket<'a>, repr: TcpRepr, ws: TcpSeqNumber,
        ss: TcpSeqNumber, payload: Seq<u8>, off: int, reply: Option<(IpRepr, TcpRepr)>)
        requires
            self.wf(), self.node_inv(), self.state != State::Closed, self.state != State::Listen,
            self.state != State::SynSent, repr.control == TcpControl::Fin, wrap32(ws.0 - ss.0) >= 0,
            s_ur.rx_buffer == self.rx_buffer && s_ur.assembler == self.assembler,
            s_pl.pl_post(s_ur, payload, off, reply), s_pl.wf(), self.rx_fin_received == false,
            ws == TcpSeqNumber(wrap32(self.remote_seq_no.0 + self.rx_buffer.spec_len())), ss == repr.seq_number,
            0 <= off, payload.len() > 0 ==> off <= 0x4000_0000, repr.payload@.len() <= 0xFFFF,
            ({
                let we = self.win_end(); // [fix TCP-06, TCP-08] the window as `process` tests it
                let se = wrap32(ss.0 + repr.payload@.len());
                let os = if wrap32(ws.0 - ss.0) > 0 { ws } else { ss };
                let oe = if wrap32(we - se) < 0 { we } else { se };
                payload.len() == wrap32(oe - ss.0) - wrap32(os.0 - ss.0)
            }),
            payload.len() > 0 ==> off == wrap32((if wrap32(ws.0 - ss.0) > 0 { ws } else { ss }).0 - ws.0),
            self.fin_fits(repr), // [fix TCP-09] (was `ng_fin_text`, #15): the FIN is taken only then
        ensures ({
            let stored = !(s_pl.rx_buffer == s_ur.rx_buffer && s_pl.assembler == s_ur.assembler);
            let c = s_pl.rx_buffer.spec_len() - s_ur.rx_buffer.spec_len();
            &&& self.ep().peer_fin is None
            &&& data_end(self.in_seg(repr)) == self.ep().rcv_nxt + (if stored { c } else { 0 })
        }),
    {
        reveal(Socket::fin_fits_at); // [fix TCP-09]
        let e0 = self.ep();
        let seg = self.in_seg(repr);
        let stored = !(s_pl.rx_buffer == s_ur.rx_buffer && s_pl.assembler == s_ur.assembler);
        let c = s_pl.rx_buffer.spec_len() - s_ur.rx_buffer.spec_len();
        let big_l = repr.payload@.len() as int;
        let delta = wrap32(ss.0 - ws.0);
        self.rx_buffer.lemma_len_bound();
        assert(e0.peer_fin is None);
        lemma_wrapm_add(self.gh.irs@ + 1 + e0.consumed, self.rx_buffer.spec_len() as int);
        assert(ws.0 == wrapm(self.gh.irs@ + rcv_point(e0)));
        lemma_wrap32_plus(ss.0, ws.0, big_l);
        lemma_wrap32_add_sub(ss.0 as int, big_l);
        assert(delta + big_l >= 0);
        assert(data_end(seg) == e0.rcv_nxt + delta + big_l);
        if delta + big_l > 0 {
            assert(payload.len() == delta + big_l && off == 0);
            assert(stored && c >= payload.len()) by {
                assert(!s_pl.assembler.spec_has(0));
                assert(s_pl.assembler.spec_has(0) == (s_ur.assembler.spec_has(c) || (0 <= c < payload.len())));
            }
            s_pl.assembler.lemma_extent_nonneg();
            assert(s_ur.assembler.spec_extent() <= payload.len());
            assert(c == payload.len());
        } else {
            assert(payload.len() == 0 && !stored);
        }
    }

    /// [N3] The steps of an accepted segment: its SYN, ACK and window, then its text, FIN, the end of
    /// LAST-ACK and the reply.
    pub closed spec fn main_recs(&self, s_ur: Socket<'a>, s_pl: Socket<'a>, repr: TcpRepr, ws: TcpSeqNumber,
        ss: TcpSeqNumber, payload: Seq<u8>, off: int, reply: Option<(IpRepr, TcpRepr)>, t: nat) -> Seq<Rec>
    {
        let rsa = self.ack_recs(repr, Self::eff_ctl(repr, ws, ss, self.fin_fits(repr)), t);
        rsa + self.data_recs(run_end(self.ep(), rsa), s_ur, s_pl, repr, Self::eff_ctl(repr, ws, ss, self.fin_fits(repr)) == TcpControl::Fin,
            payload, off, reply, t)
    }

    /// [N3] `process`'s main path closes `main_recs`, and the coupling holds after it.
    proof fn lemma_main(&self, s_cw: Socket<'a>, s_us: Socket<'a>, s_ur: Socket<'a>, s_pl: Socket<'a>, repr: TcpRepr,
        sent_syn: bool, sent_fin: bool, ws: TcpSeqNumber, ss: TcpSeqNumber, ack_len: usize, payload: Seq<u8>, off: int,
        reply: Option<(IpRepr, TcpRepr)>, t: nat)
        requires
            self.ap_pre(s_cw, s_us, s_ur, repr, sent_syn, sent_fin, ws, ss, ack_len, t),
            s_ur.state == s_us.state, s_ur.rx_buffer == s_us.rx_buffer, s_ur.assembler == s_us.assembler,
            s_ur.remote_seq_no == s_us.remote_seq_no, s_ur.rx_fin_received == s_us.rx_fin_received,
            s_pl.pl_post(s_ur, payload, off, reply), s_pl.wf(),
            0 <= off, payload.len() > 0 ==> off <= 0x4000_0000, repr.payload@.len() <= 0xFFFF,
            self.state != State::Listen && self.state != State::SynSent && !self.rx_fin_received ==> { // [fix TCP-14]
                let we = self.win_end(); // [fix TCP-06, TCP-08] the window as `process` tests it
                let se = wrap32(ss.0 + repr.payload@.len());
                let os = if wrap32(ws.0 - ss.0) > 0 { ws } else { ss };
                let oe = if wrap32(we - se) < 0 { we } else { se };
                payload.len() == wrap32(oe - ss.0) - wrap32(os.0 - ss.0)
            },
            payload.len() > 0 ==> {
                let os = if wrap32(ws.0 - ss.0) > 0 { ws } else { ss };
                &&& self.state != State::Listen && self.state != State::SynSent
                &&& !self.rx_fin_received // [fix TCP-14]
                &&& off == wrap32(os.0 - ws.0)
                &&& 0 <= wrap32(os.0 - ss.0)
                &&& wrap32(os.0 - ss.0) + payload.len() <= repr.payload@.len()
                &&& payload =~= repr.payload@.subrange(wrap32(os.0 - ss.0) as int, wrap32(os.0 - ss.0) + payload.len())
            },
        ensures ({
            let rs = self.main_recs(s_ur, s_pl, repr, ws, ss, payload, off, reply, t);
            &&& chain_ok(tcp_cfg(), self.ep(), self.log_now(), rs)
            &&& ({ let post = Socket { gh: SocketGhost { log: Tracked(GLog::spec_of(self.gh.log@@ + entries_of(rs), tcp_cfg())), ..s_pl.gh }, ..s_pl }; post.coupled() && post.replay_fields_inv(post.ep()) && post.code_inv() })
            &&& s_pl.gh.log == self.gh.log
        }),
    {
        let ctl = Self::eff_ctl(repr, ws, ss, self.fin_fits(repr));
        let fin_in = ctl == TcpControl::Fin;
        self.lemma_ack_phase(s_cw, s_us, s_ur, repr, sent_syn, sent_fin, ws, ss, ack_len, t);
        Self::lemma_us_ur_log(s_cw, s_us, s_ur, repr, sent_syn, sent_fin, ws, ss, ack_len);
        self.lemma_ack_recs_now(repr, ctl, t);
        let rsa = self.ack_recs(repr, ctl, t);
        let e3 = run_end(self.ep(), rsa);
        let rsb = self.data_recs(e3, s_ur, s_pl, repr, fin_in, payload, off, reply, t);
        let lg = self.gh.log@@ + entries_of(rsa + rsb);
        lemma_replay_concat(self.gh.log@@, rsa + rsb);
        lemma_run_end_concat(self.ep(), rsa, rsb);
        self.lemma_data_phase(e3, s_cw, s_us, s_ur, s_pl, repr, sent_syn, sent_fin, ws, ss, ack_len, payload, off, reply, t, lg);
        lemma_chain_concat(tcp_cfg(), self.ep(), self.log_now(), rsa, t, rsb);
    }

    /// [N3] Before `process_update_remote`: a TIME-WAIT timer comes only with everything acknowledged.
    proof fn lemma_us_timer(&self, s_cw: Socket<'a>, s_us: Socket<'a>, repr: TcpRepr, sent_syn: bool, sent_fin: bool,
        ws: TcpSeqNumber, ss: TcpSeqNumber, ack_len: usize)
        requires
            self.wf(), self.node_inv(), self.state != State::Closed,
            sent_syn == (self.state == State::SynSent || self.state == State::SynReceived),
            sent_fin == (self.state == State::FinWait1 || self.state == State::LastAck || self.state == State::Closing),
            self.spec_ack_ok(&repr, sent_syn, sent_fin),
            self.state != State::Listen && self.state != State::SynSent && repr.control != TcpControl::Rst
                ==> repr.ack_number is Some,
            s_cw == (Socket { local_rx_last_seq: s_cw.local_rx_last_seq, ..*self }),
            s_us.us_post(s_cw, repr, sent_syn, sent_fin, ws, ss, ack_len),
        ensures
            s_us.timer is Close ==> ack_len == s_us.tx_buffer.spec_len()
                && (repr.ack_number matches Some(a) ==> wrap32(a.0 - s_us.remote_last_seq.0) >= 0),
    {
        let e0 = self.ep();
        self.tx_buffer.lemma_len_bound();
        if s_us.timer is Close {
            assert(s_us.state == State::TimeWait);
            let a = repr.ack_number.unwrap();
            let lsn = self.local_seq_no.0;
            let k = wrap32(a.0 - lsn);
            let d0 = wrap32(self.remote_last_seq.0 - lsn);
            assert(e0.una >= 1 && e0.una + d0 <= e0.max_sent);
            assert(e0.max_sent <= e0.out.len() + 2);
            if self.state == State::FinWait2 {
                assert(k == 0 && d0 == 0);
            } else {
                assert(e0.una + k == e0.out.len() + 2);
            }
            lemma_sub_chain(a.0, lsn, self.remote_last_seq.0);
        }
    }

    /// [N3] What `process` closes when it returns early, from `self` (the socket on entry) to `s1`
    /// (the socket on return): the segment is ignored, or resets the connection (back to LISTEN from a
    /// passive SYN-RECEIVED, RFC 9293 §3.10.7.4); a reply is then emitted.
    pub closed spec fn early_recs(&self, s1: Socket<'a>, repr: TcpRepr, reply: Option<(IpRepr, TcpRepr)>, t: nat) -> Seq<Rec> {
        let seg = self.in_seg(repr);
        let e = self.ep();
        let reset = Rec { step: Step::ResetIn, now: t, recv: Some(seg), sent: None,
            post: Endpoint { open: Open::Closed, reset: true, ..e } };
        let base = if s1.state == State::Closed { seq![reset] }
            else if s1.state == State::Listen && self.state == State::SynReceived {
                seq![reset, Rec { step: Step::Listen, now: t, recv: None, sent: None, post: fresh(e.incarnation + 1, Open::Listen) }]
            } else { seq![Rec { step: Step::Ignore, now: t, recv: Some(seg), sent: None, post: e }] };
        match reply { Some(p) => base.push(s1.emit_rec(s1.out_seg(p.1), t)), None => base }
    }

    /// [N3] A reply is a segment the spec allows.
    proof fn lemma_reply_ok(&self, p: TcpRepr)
        requires self.wf(), self.node_inv(), self.ok_reply(p),
        ensures emit_ok(self.ep(), self.out_seg(p)), seg_len(self.out_seg(p)) == 0 || self.out_seg(p).rst,
    {
        let e = self.ep();
        if p.control != TcpControl::Rst {
            self.rx_buffer.lemma_len_bound();
            let x = self.gh.irs@ + 1 + e.consumed + (if e.peer_fin.is_some() { 1int } else { 0int });
            lemma_wrapm_add(x, self.rx_buffer.spec_len() as int);
            assert(x + self.rx_buffer.spec_len() == self.gh.irs@ + rcv_point(e));
        }
    }

    /// [N3] The coupling from its parts (for callers that hide it).
    proof fn lemma_node_inv_intro(&self)
        requires hlog_inv(self.gh.log@), ep_ok(self.ep()), self.coupled(), self.replay_fields_inv(self.ep()), self.code_inv(),
        ensures self.node_inv(),
    {
    }

    /// [N3] The coupling's parts.
    proof fn lemma_node_inv_elim(&self)
        requires self.node_inv(),
        ensures hlog_inv(self.gh.log@), ep_ok(self.ep()), self.coupled(), self.replay_fields_inv(self.ep()), self.code_inv(),
    {
    }

    /// [N3] `process`'s early returns close `early_recs`, and the coupling holds after them.
    proof fn lemma_early(&self, sb: Socket<'a>, s1: Socket<'a>, repr: TcpRepr, reply: Option<(IpRepr, TcpRepr)>, t: nat)
        requires self.wf(), self.node_inv(), s1.wf(), self.log_now() <= t, self.state != State::Closed,
            sb == (Socket { local_rx_last_seq: sb.local_rx_last_seq, ..*self }),
            s1.drop_frame(sb, reply) || s1.reset_frame(sb, repr, reply),
        ensures ({ let rs = self.early_recs(s1, repr, reply, t);
            &&& chain_ok(tcp_cfg(), self.ep(), self.log_now(), rs)
            &&& ({ let post = Socket { gh: SocketGhost { log: Tracked(GLog::spec_of(s1.gh.log@@ + entries_of(rs), tcp_cfg())), ..s1.gh }, ..s1 }; post.coupled() && post.replay_fields_inv(post.ep()) && post.code_inv() })
            &&& rs.len() > 0 && s1.gh == self.gh }),
    {
        let rs = self.early_recs(s1, repr, reply, t);
        let e = self.ep();
        let s2 = Socket { gh: SocketGhost { log: Tracked(GLog::spec_of(s1.gh.log@@ + entries_of(rs), tcp_cfg())), ..s1.gh }, ..s1 };
        reveal_with_fuel(chain_ok, 4);
        assert(s1.ep() == e);
        if let Some(p) = reply {
            assert(s1.node_inv());
            s1.lemma_reply_ok(p.1);
        }
        assert(rs.len() > 0);
        assert(s2.ep() == rs.last().post) by { lemma_replay_concat(s1.gh.log@@, rs); }
        if rs.len() > 1 { assert(rs.drop_first().drop_first().len() == rs.len() - 2); }
        if s1.state == State::Listen && self.state == State::SynReceived {
            self.tx_buffer.lemma_len_bound();
            assert(self.tx_buffer.spec_content().len() == 0);
        }
    }

    /// [N3] The spec's `Close` from the current endpoint.
    pub closed spec fn close_rec(&self) -> Rec {
        Rec { step: Step::Close, now: self.log_now(), recv: None, sent: None,
            post: Endpoint { fin_queued: true, ..self.ep() } }
    }
}

/// [N3] Moving `m` forward by its distance to `a` lands on `a`, modulo 2^32.
pub proof fn lemma_wrap32_to(m: i32, a: i32)
    requires 0 <= wrap32(a - m),
    ensures wrap32(m + wrap32(a - m)) == a,
{
}

/// [N3] The data phase of an accepted segment, at the endpoint level: the text stored (`DataIn`), the
/// FIN (`FinIn`), the end of LAST-ACK (`Finish`), the reply (`Emit`), each at most once.
pub open spec fn dr_e4(e3: Endpoint, seg: Segment, stored: bool, lo: nat, hi: nat, nxt: nat) -> Endpoint {
    if stored { Endpoint { rcvd: store(e3.rcvd, seg.payload, data_start(seg), lo, hi), rcv_nxt: nxt, ..e3 } } else { e3 }
}

pub open spec fn dr_e5(e4: Endpoint, fin_in: bool, t: nat) -> Endpoint {
    if fin_in {
        let x5 = Endpoint { peer_fin: Some(e4.rcv_nxt), passive: !e4.fin_queued, ..e4 };
        Endpoint { both_done_at: mark_done(x5, t), ..x5 }
    } else { e4 }
}

pub open spec fn dr_e6(e5: Endpoint, closing: bool) -> Endpoint {
    if closing { Endpoint { open: Open::Closed, ..e5 } } else { e5 }
}

pub open spec fn dr_e7(e6: Endpoint, out: Option<Segment>, t: nat) -> Endpoint {
    match out { Some(o) => Socket::emit_rec_e(e6, o, t).post, None => e6 }
}

pub open spec fn opt_rec(b: bool, r: Rec) -> Seq<Rec> {
    if b { seq![r] } else { Seq::empty() }
}

pub open spec fn data_recs_e(e3: Endpoint, seg: Segment, stored: bool, lo: nat, hi: nat, nxt: nat, fin_in: bool,
    closing: bool, out: Option<Segment>, t: nat) -> Seq<Rec>
{
    let e4 = dr_e4(e3, seg, stored, lo, hi, nxt);
    let e5 = dr_e5(e4, fin_in, t);
    let e6 = dr_e6(e5, closing);
    opt_rec(stored, Rec { step: Step::DataIn { lo, hi, nxt }, now: t, recv: Some(seg), sent: None, post: e4 })
        + opt_rec(fin_in, Rec { step: Step::FinIn, now: t, recv: Some(seg), sent: None, post: e5 })
        + opt_rec(closing, Rec { step: Step::Finish, now: t, recv: None, sent: None, post: e6 })
        + (match out { Some(o) => seq![Socket::emit_rec_e(e6, o, t)], None => Seq::empty() })
}

/// [N10-3] `data_recs_e`'s receptions are the segment's, and its one send, if any, is `out`, by its last record.
pub proof fn lemma_data_recs_e_io(e3: Endpoint, seg: Segment, stored: bool, lo: nat, hi: nat, nxt: nat, fin_in: bool,
    closing: bool, out: Option<Segment>, t: nat)
    ensures
        forall|i: int| 0 <= i < data_recs_e(e3, seg, stored, lo, hi, nxt, fin_in, closing, out, t).len() ==>
            ((#[trigger] data_recs_e(e3, seg, stored, lo, hi, nxt, fin_in, closing, out, t)[i]).recv is Some
                ==> data_recs_e(e3, seg, stored, lo, hi, nxt, fin_in, closing, out, t)[i].recv == Some(seg)),
        rec_sends(data_recs_e(e3, seg, stored, lo, hi, nxt, fin_in, closing, out, t))
            == (match out { Some(o) => seq![o], None => Seq::<Segment>::empty() }),
        out matches Some(o) ==> data_recs_e(e3, seg, stored, lo, hi, nxt, fin_in, closing, out, t).len() > 0
            && data_recs_e(e3, seg, stored, lo, hi, nxt, fin_in, closing, out, t).last()
                == Socket::emit_rec_e(dr_e6(dr_e5(dr_e4(e3, seg, stored, lo, hi, nxt), fin_in, t), closing), o, t),
{
    let e4 = dr_e4(e3, seg, stored, lo, hi, nxt);
    let e5 = dr_e5(e4, fin_in, t);
    let e6 = dr_e6(e5, closing);
    let a = opt_rec(stored, Rec { step: Step::DataIn { lo, hi, nxt }, now: t, recv: Some(seg), sent: None, post: e4 });
    let b = opt_rec(fin_in, Rec { step: Step::FinIn, now: t, recv: Some(seg), sent: None, post: e5 });
    let c = opt_rec(closing, Rec { step: Step::Finish, now: t, recv: None, sent: None, post: e6 });
    let d: Seq<Rec> = match out { Some(o) => seq![Socket::emit_rec_e(e6, o, t)], None => Seq::empty() };
    let rs = data_recs_e(e3, seg, stored, lo, hi, nxt, fin_in, closing, out, t);
    assert(rs == a + b + c + d);
    reveal_with_fuel(rec_sends, 2);
    assert(rec_sends(a) =~= Seq::<Segment>::empty()) by { if stored { assert(a.drop_first() =~= Seq::<Rec>::empty()); } }
    assert(rec_sends(b) =~= Seq::<Segment>::empty()) by { if fin_in { assert(b.drop_first() =~= Seq::<Rec>::empty()); } }
    assert(rec_sends(c) =~= Seq::<Segment>::empty()) by { if closing { assert(c.drop_first() =~= Seq::<Rec>::empty()); } }
    assert(rec_sends(d) =~= (match out { Some(o) => seq![o], None => Seq::<Segment>::empty() })) by {
        if out is Some { assert(d.drop_first() =~= Seq::<Rec>::empty()); }
    }
    lemma_rec_sends_concat(a, b);
    lemma_rec_sends_concat(a + b, c);
    lemma_rec_sends_concat(a + b + c, d);
    assert(rec_sends(rs) =~= rec_sends(d));
    assert forall|i: int| 0 <= i < rs.len() implies ((#[trigger] rs[i]).recv is Some ==> rs[i].recv == Some(seg)) by {
        let ab = a + b;
        let abc = ab + c;
        if i < abc.len() {
            assert(rs[i] == abc[i]);
            if i < ab.len() {
                assert(abc[i] == ab[i]);
                if i < a.len() { assert(ab[i] == a[i]); } else { assert(ab[i] == b[i - a.len()]); }
            } else { assert(abc[i] == c[i - ab.len()]); }
        } else { assert(rs[i] == d[i - abc.len()]); }
    }
    if let Some(o) = out { assert(rs.last() == d.last()); }
}

/// [N3] A run's end, after two runs.
pub proof fn lemma_run_end_concat(s: Endpoint, a: Seq<Rec>, b: Seq<Rec>)
    ensures run_end(s, a + b) == run_end(run_end(s, a), b),
{
    if b.len() == 0 { assert(a + b =~= a); } else { assert((a + b).last() == b.last()); }
}

/// [N3] Extending a run by an optional step.
pub proof fn lemma_opt_step(s: Endpoint, t0: nat, rs: Seq<Rec>, b: bool, r: Rec)
    requires chain_ok(tcp_cfg(), s, t0, rs), b ==> endpoint_step(tcp_cfg(), r.now, run_end(s, rs), r.post, r.recv, r.sent, r.step),
        rs.len() > 0 ==> rs.last().now <= r.now, rs.len() == 0 ==> t0 <= r.now,
    ensures chain_ok(tcp_cfg(), s, t0, rs + opt_rec(b, r)), run_end(s, rs + opt_rec(b, r)) == (if b { r.post } else { run_end(s, rs) }),
        (rs + opt_rec(b, r)).len() > 0 ==> (rs + opt_rec(b, r)).last().now <= r.now || !b,
{
    reveal_with_fuel(chain_ok, 2);
    if b {
        lemma_chain_concat(tcp_cfg(), s, t0, rs, r.now, seq![r]);
        assert((rs + seq![r]).last() == r);
    } else {
        assert(rs + opt_rec(b, r) =~= rs);
    }
}

/// [N3] The data phase is a run of the spec when each step it takes is one.
pub proof fn lemma_data_chain(e3: Endpoint, seg: Segment, stored: bool, lo: nat, hi: nat, nxt: nat, fin_in: bool,
    closing: bool, out: Option<Segment>, t: nat)
    requires ({
        let e4 = dr_e4(e3, seg, stored, lo, hi, nxt);
        let e5 = dr_e5(e4, fin_in, t);
        let e6 = dr_e6(e5, closing);
        &&& stored ==> endpoint_step(tcp_cfg(), t, e3, e4, Some(seg), None, Step::DataIn { lo, hi, nxt })
        &&& fin_in ==> endpoint_step(tcp_cfg(), t, e4, e5, Some(seg), None, Step::FinIn)
        &&& closing ==> endpoint_step(tcp_cfg(), t, e5, e6, None, None, Step::Finish)
        &&& out matches Some(o) ==> emit_ok(e6, o)
    }),
    ensures chain_ok(tcp_cfg(), e3, t, data_recs_e(e3, seg, stored, lo, hi, nxt, fin_in, closing, out, t)),
        run_end(e3, data_recs_e(e3, seg, stored, lo, hi, nxt, fin_in, closing, out, t))
            == dr_e7(dr_e6(dr_e5(dr_e4(e3, seg, stored, lo, hi, nxt), fin_in, t), closing), out, t),
{
    let e4 = dr_e4(e3, seg, stored, lo, hi, nxt);
    let e5 = dr_e5(e4, fin_in, t);
    let e6 = dr_e6(e5, closing);
    let r4 = Rec { step: Step::DataIn { lo, hi, nxt }, now: t, recv: Some(seg), sent: None, post: e4 };
    let r5 = Rec { step: Step::FinIn, now: t, recv: Some(seg), sent: None, post: e5 };
    let r6 = Rec { step: Step::Finish, now: t, recv: None, sent: None, post: e6 };
    let a0 = Seq::<Rec>::empty();
    assert(chain_ok(tcp_cfg(), e3, t, a0));
    lemma_opt_step(e3, t, a0, stored, r4);
    let a1 = a0 + opt_rec(stored, r4);
    assert(a1 =~= opt_rec(stored, r4));
    lemma_opt_step(e3, t, a1, fin_in, r5);
    let a2 = a1 + opt_rec(fin_in, r5);
    lemma_opt_step(e3, t, a2, closing, r6);
    let a3 = a2 + opt_rec(closing, r6);
    match out {
        Some(o) => {
            let r7 = Socket::emit_rec_e(e6, o, t);
            lemma_opt_step(e3, t, a3, true, r7);
            assert(opt_rec(true, r7) =~= seq![r7]);
        },
        None => { assert(a3 + Seq::<Rec>::empty() =~= a3); },
    }
}

/// [N3] `len` octets past `a`, relative to `b`, modulo 2^32.
pub proof fn lemma_wrap32_plus(a: i32, b: i32, len: int)
    requires 0 <= len <= 0xFFFF, -0x8000_0000 <= wrap32(a - b) + len < 0x8000_0000,
    ensures wrap32(wrap32(a + len) - b) == wrap32(a - b) + len,
{
}

/// [N3] A keep-alive's `seq - 1` is one octet before `seq` (relative to SND.UNA), modulo 2^32.
pub proof fn lemma_wrap32_dec(a: i32, l: i32)
    requires 0 <= wrap32(a - l) <= 0x4000_0002,
    ensures wrap32(wrap32(a - 1) - l) == wrap32(a - l) - 1,
{
}

/// [N3] SND.NXT after sending `n` octets at `s` (not past SND.NXT `r`): `max(r, s + n)`, relative to
/// SND.UNA `l`.
pub proof fn lemma_wrap32_max(r: i32, l: i32, s: i32, n: int)
    requires 0 <= wrap32(r - l) <= 0x4000_0002, 0 <= wrap32(s - l) <= wrap32(r - l), 0 <= n,
        wrap32(s - l) + n <= 0x4000_0002,
    ensures wrap32(wrap32(s + n) - l) == wrap32(s - l) + n,
        wrap32(r - wrap32(s + n)) == wrap32(r - l) - wrap32(s - l) - n,
{
}

/// [N3] The room left in the peer's window: the right edge `l + w` less SND.NXT `r`, modulo 2^32.
pub proof fn lemma_wrap32_edge(l: i32, r: i32, w: int)
    requires 0 <= w <= 0x4000_0000, 0 <= wrap32(r - l) <= 0x4000_0002,
    ensures wrap32(wrap32(l + w) - r) == w - wrap32(r - l),
{
}

/// [experiment] One spec step recorded event by event under a permission given at the open: the permission
/// is the step (its label, its end state, the segment it sends, its one write), shown to be an action from
/// the current endpoint before anything is recorded; the write and the send are then the permission's next
/// ones, and the close has nothing left to show.
proof fn record_segment(tracked g: &mut GLog<TcpP>, r: Rec)
    requires hlog_inv(*old(g)),
        endpoint_step(tcp_cfg(), r.now, replay(old(g)@), r.post, r.recv, r.sent, r.step),
    ensures *g == GLog::<TcpP>::spec_of(old(g)@ + rec_entries(r), tcp_cfg()),
{
    let l0 = g@;
    g.lemma_ok();
    crate::protocol::ghost_log_local::lemma_fully_closed_props::<TcpP>(l0);
    let sends = match r.sent { Some(seg) => seq![seg], None => Seq::<Segment>::empty() };
    let perm = crate::protocol::ghost_log_node::Perm::<TcpP> { label: crate::protocol::Tcp::ghost_log::label_of(r), post: r.post, sends: sends };
    let sets = seq![(crate::protocol::Tcp::ghost_log::Field::Ep(r.post), ())];
    assert(crate::protocol::Tcp::ghost_log::opt_sent(sends) == r.sent);
    assert(sets.drop_first() =~= Seq::<(crate::protocol::Tcp::ghost_log::Field, ())>::empty());
    assert(crate::protocol::ghost_log_handle::apply_all::<TcpP>(replay(l0), sets) == r.post) by {
        reveal_with_fuel(crate::protocol::ghost_log_handle::apply_all, 2);
    }
    g.open_with(Entry::Tick, perm, sets);
    g.set_next(crate::protocol::Tcp::ghost_log::Field::Ep(r.post), ());
    if let Some(seg) = r.sent {
        crate::protocol::ghost_log_local::lemma_seg_open_from::<TcpP>(g.start(), l0, Entry::Tick, tcp_cfg());
        crate::protocol::ghost_log_local::lemma_seg_set_from::<TcpP>(g.start(), l0.push(Entry::Tick), crate::protocol::Tcp::ghost_log::Field::Ep(r.post), (), tcp_cfg());
        assert(sends.take(0) =~= Seq::<Segment>::empty());
        g.send(crate::protocol::Tcp::ghost_log::peer_dst(), seg);
        crate::protocol::ghost_log_local::lemma_seg_send_from::<TcpP>(g.start(), l0.push(Entry::Tick).push(Entry::Set(crate::protocol::Tcp::ghost_log::Field::Ep(r.post), ())), crate::protocol::Tcp::ghost_log::peer_dst(), seg, tcp_cfg());
        assert(crate::protocol::ghost_log_local::seg_sends::<TcpP>(g@) =~= sends);
    } else {
        crate::protocol::ghost_log_local::lemma_seg_open_from::<TcpP>(g.start(), l0, Entry::Tick, tcp_cfg());
        crate::protocol::ghost_log_local::lemma_seg_set_from::<TcpP>(g.start(), l0.push(Entry::Tick), crate::protocol::Tcp::ghost_log::Field::Ep(r.post), (), tcp_cfg());
        assert(crate::protocol::ghost_log_local::seg_sends::<TcpP>(g@) =~= sends);
    }
    g.close_done();
    assert(g@ =~= l0 + rec_entries(r));
    GLog::<TcpP>::lemma_of_view(*g);
}

/// [N3] `Socket::log_step` on the ghost field alone, for a caller that holds a borrow of another
/// field. Ghost only.
fn log_push(gh: &mut SocketGhost, Ghost(r): Ghost<Rec>)
    requires hlog_inv(old(gh).log@), ep_ok(replay(old(gh).log@@)), last_now(old(gh).log@@) <= r.now,
        endpoint_step(tcp_cfg(), r.now, replay(old(gh).log@@), r.post, r.recv, r.sent, r.step),
    ensures *gh == (SocketGhost { log: Tracked(GLog::spec_of(old(gh).log@@ + rec_entries(r), tcp_cfg())), ..*old(gh) }),
        hlog_inv(gh.log@), ep_ok(replay(gh.log@@)), replay(gh.log@@) == r.post, last_now(gh.log@@) == r.now,
{
    proof {
        lemma_push(tcp_cfg(), gh.log@@, r);
        crate::protocol::Tcp::view::lemma_ep_ok_step(tcp_cfg(), r.now, replay(gh.log@@), r.post, r.recv, r.sent, r.step);
    }
    proof { record_segment(gh.log.borrow_mut(), r); } // [experiment]
}

/// [N4, N10-4] The network contract (NG-host, NG-net), over the two sockets' logs and a schedule of their
/// segments (the library's): every entry names a socket with a segment left to run, a segment received
/// is in the network from the other socket, each socket opens once (one connection; S4 is N0c's), and the
/// schedule runs every segment of both logs. Since A18-2 it is a consequence of the run's per-packet
/// contracts (`theorem_port_run`).
pub open spec fn net_contract(logs: Seq<Seq<Entry>>, sched: Seq<int>) -> bool {
    &&& sched_ok(logs, sched)
    &&& causal(tcp_cfg(), logs, sched)
    &&& forall|i: int| 0 <= i < 2 ==> count(sched, i, sched.len() as int) == nsegs(#[trigger] logs[i])
}

/// [N4, N10-4] `theorem_port_compose`: two smoltcp sockets whose segments are interleaved by a schedule
/// that meets the network contract satisfy S1–S3 in both directions (the library's composition theorem,
/// `glog_compose::theorem_compose`). With `recv_slice`'s and `send_slice`'s output coupling (§7.3 of
/// coupling.md), S1 says: what the application read from `a` is a prefix of what `b`'s application wrote.
pub proof fn theorem_port_compose<'x, 'y>(a: Socket<'x>, b: Socket<'y>, sched: Seq<int>)
    requires a.node_inv(), b.node_inv(), net_contract(seq![a.ghost_log(), b.ghost_log()], sched),
    ensures streams_ok(a.ep(), b.ep()), streams_ok(b.ep(), a.ep()),
{
    let logs = seq![a.ghost_log(), b.ghost_log()];
    let k = sched.len() as int;
    assert(log_inv(tcp_cfg(), logs[0]) && log_inv(tcp_cfg(), logs[1]));
    assert(certs_ok(tcp_cfg(), logs));
    lemma_ds_props(tcp_cfg(), logs, sched, k);
    lemma_seg_pre_end(tcp_cfg(), logs[0]);
    lemma_seg_pre_end(tcp_cfg(), logs[1]);
    assert(count(sched, 0, k) == nsegs(logs[0]) && count(sched, 1, k) == nsegs(logs[1]));
    assert(ds_at(tcp_cfg(), logs, sched, k).eps[0] == a.ep());
    assert(ds_at(tcp_cfg(), logs, sched, k).eps[1] == b.ep());
    theorem_compose_streams(tcp_cfg(), logs, sched, k, 0);
    theorem_compose_streams(tcp_cfg(), logs, sched, k, 1);
}

/// [A18-2] `theorem_port_run`: two smoltcp sockets whose run meets the per-packet contracts of
/// `ghost_log_run::run_ok` satisfy S1–S3 in both directions. The contracts: each socket runs one segment
/// at a time (C1); every segment one socket consumed, the other emitted in a segment that began earlier
/// (C2: the network delivers only what was sent, to the other socket, after it was sent, and the two
/// sockets read it alike, `lemma_view_agree`); each socket opens once. No premise over the whole schedule
/// is left: the schedule is the library's `theorem_run`, and `net_contract` follows.
pub proof fn theorem_port_run<'x, 'y>(a: Socket<'x>, b: Socket<'y>, stamp: Seq<Seq<int>>)
    requires a.node_inv(), b.node_inv(),
        crate::protocol::ghost_log_run::run_ok::<crate::protocol::Tcp::ghost_log::TcpP>(tcp_cfg(), seq![a.ghost_log(), b.ghost_log()], stamp),
    ensures streams_ok(a.ep(), b.ep()), streams_ok(b.ep(), a.ep()),
{
    let logs = seq![a.ghost_log(), b.ghost_log()];
    assert(log_inv(tcp_cfg(), logs[0]) && log_inv(tcp_cfg(), logs[1]));
    assert(certs_ok(tcp_cfg(), logs));
    let sched = crate::protocol::Tcp::compose::theorem_run_streams(tcp_cfg(), logs, stamp);
    assert(net_contract(logs, sched));
    theorem_port_compose(a, b, sched);
}

/// [N4] When the network contract's "same view" holds: the segment `a` emits reads the same at `b`
/// when `b`'s ISN of `a` is `a`'s ISN (and the other way for the ACK), each reading lies within 2^31
/// of the other end's reference point (NG-net: fewer than 2^31 octets apart), and `b` scales `a`'s
/// window by the shift `a` advertised. Before `b` has `a`'s SYN, only the SYN (offset 0) is read.
pub proof fn lemma_view_agree<'x, 'y>(a: Socket<'x>, b: Socket<'y>, repr: TcpRepr)
    requires a.node_inv(), b.node_inv(), a.ep().open == Open::Active,
        b.ep().peer_syn ==> b.irs() == a.iss()
            && rcv_point(b.ep()) - 0x8000_0000 <= a.out_seg(repr).seq < rcv_point(b.ep()) + 0x8000_0000,
        !b.ep().peer_syn ==> a.out_seg(repr).seq == 0,
        repr.ack_number is Some ==> b.ep().open == Open::Active && a.irs() == b.iss()
            && b.ep().una - 0x8000_0000 <= a.out_seg(repr).ack.unwrap() < b.ep().una + 0x8000_0000,
        repr.control != TcpControl::Syn ==> b.peer_scale() == a.adv_shift(),
    ensures a.out_seg(repr) == b.in_seg(repr),
{
    let ea = a.ep();
    let eb = b.ep();
    let sa = a.out_seg(repr);
    let sb = b.in_seg(repr);
    let v = repr.seq_number.0 as int;
    assert(a.tie_una(ea));
    assert(sa.seq == unwrap(a.gh.iss@, ea.una as int, v));
    if eb.peer_syn {
        crate::protocol::Tcp::view::lemma_unwrap_agree(a.gh.iss@, ea.una as int, rcv_point(eb) as int, v);
        assert(sb.seq == unwrap(b.gh.irs@, rcv_point(eb) as int, v));
    }
    if let Some(n) = repr.ack_number {
        assert(b.tie_una(eb));
        let w = n.0 as int;
        assert(sa.ack == Some(unwrap(a.gh.irs@, rcv_point(ea) as int, w)));
        crate::protocol::Tcp::view::lemma_unwrap_agree(a.gh.irs@, rcv_point(ea) as int, eb.una as int, w);
        assert(sb.ack == Some(unwrap(b.gh.iss@, eb.una as int, w)));
    }
}

// ---------------------------------------------------------------
// [A24] IOMatch over a run: the I/O records against the log (smoltcp/coupling.md §13)
// ---------------------------------------------------------------

/// [A24] The segments of a run of crossings, as the socket read them.
pub open spec fn io_segs(ios: Seq<TcpIo>) -> Seq<Segment> {
    Seq::new(ios.len(), |k: int| ios[k].seg)
}

/// [§8.6] How a packet of an I/O record is read against the log: as its segment.
pub open spec fn io_seg() -> spec_fn(TcpIo) -> Segment {
    |io: TcpIo| io.seg
}

/// [§8.6] The log's receipts and what they read: a `Close` whose label consumed a segment is a receipt
/// (`rx_reads(e, None)`), and it reads a packet handed in whose segment that is.
pub open spec fn rx_reads() -> spec_fn(Entry, Option<TcpIo>) -> bool {
    |e: Entry, m: Option<TcpIo>| match e {
        crate::protocol::ghost_log_core::Entry::Close(lab) => lab.recv is Some && (m is Some ==> lab.recv == Some(m->Some_0.seg)),
        _ => false,
    }
}

/// [A24] The send record against the log: its segments are the log's `Send`s, in order. Every packet handed out was
/// recorded first, and every recorded send was handed out.
pub open spec fn sent_logged(sent: Seq<TcpIo>, l: Seq<Entry>) -> bool {
    io_segs(sent) == sends_between::<TcpP>(l, 0, l.len() as int)
}

/// [A24] The receive record against the log: every segment the log consumed was handed in, and every segment handed
/// in was consumed. (Not in order: one segment is consumed by up to five records.)
pub open spec fn recvd_logged(recvd: Seq<TcpIo>, l: Seq<Entry>) -> bool {
    &&& forall|q: int| #![trigger consumed_at(l, q)] consumed_at(l, q) is Some
            ==> exists|t: int| 0 <= t < recvd.len() && consumed_at(l, q) == Some((#[trigger] recvd[t]).seg)
    &&& forall|t: int| #![trigger recvd[t]] 0 <= t < recvd.len()
            ==> exists|q: int| #[trigger] consumed_at(l, q) == Some(recvd[t].seg)
}

/// [A24] Both.
pub open spec fn io_logged(sent: Seq<TcpIo>, recvd: Seq<TcpIo>, l: Seq<Entry>) -> bool {
    sent_logged(sent, l) && recvd_logged(recvd, l)
}

/// [A24] A call whose records send `io_segs(ios)` and whose send record gains `ios` keeps the send record logged.
proof fn lemma_sent_logged_step(s0: Seq<TcpIo>, s1: Seq<TcpIo>, ios: Seq<TcpIo>, l0: Seq<Entry>, l1: Seq<Entry>, rs: Seq<Rec>)
    requires sent_logged(s0, l0), s1 == s0 + ios, grows_by(l0, l1, rs), rec_sends(rs) == io_segs(ios),
    ensures sent_logged(s1, l1),
{
    crate::protocol::Tcp::ghost_log::lemma_sends_entries(l0, rs, 0);
    assert(io_segs(s1) =~= io_segs(s0) + io_segs(ios));
}

/// [A24] A call whose records receive nothing and whose receive record is as it was keeps it logged.
proof fn lemma_recvd_logged_quiet(r: Seq<TcpIo>, l0: Seq<Entry>, l1: Seq<Entry>, rs: Seq<Rec>)
    requires recvd_logged(r, l0), grows_by(l0, l1, rs), no_recv(rs),
    ensures recvd_logged(r, l1),
{
    crate::protocol::Tcp::ghost_log::lemma_consumed_entries(l0, rs);
    assert forall|q: int| #![trigger consumed_at(l1, q)] consumed_at(l1, q) is Some
        implies exists|t: int| 0 <= t < r.len() && consumed_at(l1, q) == Some((#[trigger] r[t]).seg) by {
        if q >= l0.len() {
            let i = choose|i: int| 0 <= i < rs.len() && #[trigger] rs[i].recv == consumed_at(l0 + entries_of(rs), q);
            assert(rs[i].recv is None);
        }
        assert(consumed_at(l1, q) == consumed_at(l0, q));
    }
    assert forall|t: int| #![trigger r[t]] 0 <= t < r.len() implies exists|q: int| #[trigger] consumed_at(l1, q) == Some(r[t].seg) by {
        let q = choose|q: int| #[trigger] consumed_at(l0, q) == Some(r[t].seg);
        assert(0 <= q < l0.len());
        assert(consumed_at(l1, q) == consumed_at(l0, q));
    }
}

/// [A24] A call whose records consume the segment `x.seg` (and nothing else), and whose receive record gains `x`,
/// keeps it logged.
proof fn lemma_recvd_logged_one(r0: Seq<TcpIo>, r1: Seq<TcpIo>, x: TcpIo, l0: Seq<Entry>, l1: Seq<Entry>, rs: Seq<Rec>)
    requires recvd_logged(r0, l0), r1 == r0 + seq![x], grows_by(l0, l1, rs), consumes_seg(rs, x.seg),
    ensures recvd_logged(r1, l1),
{
    lemma_recvd_logged_one_fwd(r0, r1, x, l0, l1, rs);
    lemma_recvd_logged_one_bwd(r0, r1, x, l0, l1, rs);
}

/// [experiment] The first half of `lemma_recvd_logged_one`, apart (the two together went over the resource limit
/// once the log handle's definition changed).
proof fn lemma_recvd_logged_one_fwd(r0: Seq<TcpIo>, r1: Seq<TcpIo>, x: TcpIo, l0: Seq<Entry>, l1: Seq<Entry>, rs: Seq<Rec>)
    requires recvd_logged(r0, l0), r1 == r0 + seq![x], grows_by(l0, l1, rs), consumes_seg(rs, x.seg),
    ensures forall|q: int| #![trigger consumed_at(l1, q)] consumed_at(l1, q) is Some
        ==> exists|t: int| 0 <= t < r1.len() && consumed_at(l1, q) == Some((#[trigger] r1[t]).seg),
{
    crate::protocol::Tcp::ghost_log::lemma_consumed_entries(l0, rs);
    assert(r1[r0.len() as int] == x);
    assert forall|q: int| #![trigger consumed_at(l1, q)] consumed_at(l1, q) is Some
        implies exists|t: int| 0 <= t < r1.len() && consumed_at(l1, q) == Some((#[trigger] r1[t]).seg) by {
        if q >= l0.len() {
            let i = choose|i: int| 0 <= i < rs.len() && #[trigger] rs[i].recv == consumed_at(l0 + entries_of(rs), q);
            assert(rs[i].recv == Some(x.seg));
            assert(consumed_at(l1, q) == Some(r1[r0.len() as int].seg));
        } else {
            assert(consumed_at(l1, q) == consumed_at(l0, q));
            let t = choose|t: int| 0 <= t < r0.len() && consumed_at(l0, q) == Some((#[trigger] r0[t]).seg);
            assert(r1[t] == r0[t]);
        }
    }
}

/// [experiment] The second half.
proof fn lemma_recvd_logged_one_bwd(r0: Seq<TcpIo>, r1: Seq<TcpIo>, x: TcpIo, l0: Seq<Entry>, l1: Seq<Entry>, rs: Seq<Rec>)
    requires recvd_logged(r0, l0), r1 == r0 + seq![x], grows_by(l0, l1, rs), consumes_seg(rs, x.seg),
    ensures forall|t: int| #![trigger r1[t]] 0 <= t < r1.len() ==> exists|q: int| #[trigger] consumed_at(l1, q) == Some(r1[t].seg),
{
    crate::protocol::Tcp::ghost_log::lemma_consumed_entries(l0, rs);
    assert(r1[r0.len() as int] == x);
    assert forall|t: int| #![trigger r1[t]] 0 <= t < r1.len() implies exists|q: int| #[trigger] consumed_at(l1, q) == Some(r1[t].seg) by {
        if t < r0.len() {
            assert(r1[t] == r0[t]);
            let q = choose|q: int| #[trigger] consumed_at(l0, q) == Some(r0[t].seg);
            assert(0 <= q < l0.len());
            assert(consumed_at(l1, q) == consumed_at(l0, q));
        } else {
            let i = choose|i: int| 0 <= i < rs.len() && (#[trigger] rs[i]).recv == Some(x.seg);
            let q = choose|q: int| l0.len() <= q && #[trigger] consumed_at(l0 + entries_of(rs), q) == rs[i].recv;
            assert(consumed_at(l1, q) == Some(r1[t].seg));
        }
    }
}

impl<'a> Socket<'a> {
    /// [A24] IOMatch over the socket's lifetime: its I/O records against its log. Not a part of `node_inv`: it
    /// holds at the boundaries of a run's calls, from the fresh socket (`lemma_io_inv_fresh`) and each call's own
    /// I/O equations (`io_step`, `lemma_io_inv_step`), coupling.md §13.
    pub closed spec fn io_inv(&self) -> bool {
        io_logged(self.gh.sent@@, self.gh.recvd@@, self.gh.log@@)
    }

    /// [A24] What a verified call ensures of its I/O records against its log, by kind (the run model's calls): an
    /// application call or a setter records nothing that crosses and nothing crosses; `dispatch` records no receipt
    /// and the send record gains what `emit` took, read as the records' `Send`; `process` records the consumption of
    /// the segment it was handed and the reply it returns, and the records gain both.
    pub closed spec fn io_step(a: Socket<'a>, b: Socket<'a>) -> bool {
        ||| app_recs(a.ghost_log(), b.ghost_log()) && sent_same(a.sent_io(), b.sent_io()) && recvd_same(a.recvd_io(), b.recvd_io())
        ||| exists|rs: Seq<Rec>| #[trigger] grows_by(a.ghost_log(), b.ghost_log(), rs) && no_recv(rs)
                && b.emitted(a.sent_io(), b.sent_io(), rec_sends(rs)) && recvd_same(a.recvd_io(), b.recvd_io())
        ||| exists|ip: IpRepr, repr: TcpRepr<'static>, r: Option<(IpRepr, TcpRepr<'static>)>| #[trigger] b.process_io(a, ip, repr, r)
                && exists|rs: Seq<Rec>| #[trigger] grows_by(a.ghost_log(), b.ghost_log(), rs)
                    && consumes_seg(rs, a.in_seg(repr)) && rec_sends(rs) == b.reply_sends(r)
    }

    /// [A24] A fresh socket: nothing logged, nothing crossed.
    pub proof fn lemma_io_inv_fresh(&self)
        requires self.ghost_log() == Seq::<Entry>::empty(), self.sent_io() == Seq::<TcpIo>::empty(),
            self.recvd_io() == Seq::<TcpIo>::empty(),
        ensures self.io_inv(),
    {
        let l = self.gh.log@@;
        assert(io_segs(self.gh.sent@@) =~= sends_between::<TcpP>(l, 0, l.len() as int));
    }

    /// [A24] Every verified call keeps IOMatch over the lifetime.
    pub proof fn lemma_io_inv_step(a: Socket<'a>, b: Socket<'a>)
        requires a.io_inv(), Socket::io_step(a, b),
        ensures b.io_inv(),
    {
        broadcast use Socket::lemma_emitted_parts; // [§8.6] `emitted` in the form the proof works with
        let (la, lb) = (a.gh.log@@, b.gh.log@@);
        let (sa, sb, ra, rb) = (a.gh.sent@@, b.gh.sent@@, a.gh.recvd@@, b.gh.recvd@@);
        if app_recs(la, lb) && sent_same(sa, sb) && recvd_same(ra, rb) {
            reveal(app_recs);
            let rs = choose|rs: Seq<Rec>| #[trigger] grows_by(la, lb, rs) && no_recv(rs) && rec_sends(rs) == Seq::<Segment>::empty();
            assert(sb =~= sa + Seq::<TcpIo>::empty());
            assert(io_segs(Seq::<TcpIo>::empty()) =~= Seq::<Segment>::empty());
            lemma_sent_logged_step(sa, sb, Seq::<TcpIo>::empty(), la, lb, rs);
            lemma_recvd_logged_quiet(ra, la, lb, rs);
        } else if exists|rs: Seq<Rec>| #[trigger] grows_by(la, lb, rs) && no_recv(rs)
                && b.emitted(sa, sb, rec_sends(rs)) && recvd_same(ra, rb) {
            let rs = choose|rs: Seq<Rec>| #[trigger] grows_by(la, lb, rs) && no_recv(rs)
                && b.emitted(sa, sb, rec_sends(rs)) && recvd_same(ra, rb);
            if sent_same(sa, sb) && rec_sends(rs) == Seq::<Segment>::empty() {
                assert(sb =~= sa + Seq::<TcpIo>::empty());
                assert(io_segs(Seq::<TcpIo>::empty()) =~= Seq::<Segment>::empty());
                lemma_sent_logged_step(sa, sb, Seq::<TcpIo>::empty(), la, lb, rs);
            } else {
                let io = choose|io: TcpIo| #[trigger] sent_gains(sa, sb, seq![io]) && rec_sends(rs) == seq![io.seg] && io.seg == b.out_seg_w(io.wire);
                assert(io_segs(seq![io]) =~= seq![io.seg]);
                lemma_sent_logged_step(sa, sb, seq![io], la, lb, rs);
            }
            lemma_recvd_logged_quiet(ra, la, lb, rs);
        } else {
            let (ip, repr, r) = choose|ip: IpRepr, repr: TcpRepr<'static>, r: Option<(IpRepr, TcpRepr<'static>)>| #[trigger] b.process_io(a, ip, repr, r)
                && exists|rs: Seq<Rec>| #[trigger] grows_by(la, lb, rs) && consumes_seg(rs, a.in_seg(repr)) && rec_sends(rs) == b.reply_sends(r);
            let rs = choose|rs: Seq<Rec>| #[trigger] grows_by(la, lb, rs) && consumes_seg(rs, a.in_seg(repr)) && rec_sends(rs) == b.reply_sends(r);
            let out = b.reply_io(r);
            assert(io_segs(out) =~= b.reply_sends(r));
            lemma_sent_logged_step(sa, sb, out, la, lb, rs);
            let x = TcpIo { wire: wire_of(ip, repr), seg: a.in_seg(repr) };
            assert(a.seg_io(ip, repr) == seq![x]);
            lemma_recvd_logged_one(ra, rb, x, la, lb, rs);
        }
    }

    /// [A24] What the run model reads of IOMatch at a boundary: every packet handed out is a `Send` of the log, and
    /// every segment the log consumed is one handed in; the records only grow along a call.
    pub proof fn lemma_io_inv_bound(&self)
        requires self.io_inv(),
        ensures
            forall|u: int| 0 <= u < self.sent_io().len() ==> exists|t: int| 0 <= t < self.ghost_log().len()
                && #[trigger] self.ghost_log()[t] is Send && self.ghost_log()[t]->Send_1 == (#[trigger] self.sent_io()[u]).seg,
            forall|q: int| 0 <= q < self.ghost_log().len() && (#[trigger] self.ghost_log()[q]) is Close
                && self.ghost_log()[q]->Close_0.recv is Some ==> exists|t: int| 0 <= t < self.recvd_io().len()
                    && Some((#[trigger] self.recvd_io()[t]).seg) == self.ghost_log()[q]->Close_0.recv,
    {
        let l = self.gh.log@@;
        assert forall|u: int| 0 <= u < self.sent_io().len() implies exists|t: int| 0 <= t < self.ghost_log().len()
            && #[trigger] self.ghost_log()[t] is Send && self.ghost_log()[t]->Send_1 == (#[trigger] self.sent_io()[u]).seg by {
            assert(io_segs(self.gh.sent@@)[u] == self.sent_io()[u].seg);
            crate::protocol::Tcp::ghost_log::lemma_sends_between_from(l, 0, l.len() as int, u);
        }
        assert forall|q: int| 0 <= q < self.ghost_log().len() && (#[trigger] self.ghost_log()[q]) is Close
            && self.ghost_log()[q]->Close_0.recv is Some implies exists|t: int| 0 <= t < self.recvd_io().len()
                && Some((#[trigger] self.recvd_io()[t]).seg) == self.ghost_log()[q]->Close_0.recv by {
            assert(consumed_at(l, q) == self.ghost_log()[q]->Close_0.recv);
            let rr = self.gh.recvd@@;
            assert(recvd_logged(rr, l));
            let t = choose|t: int| 0 <= t < rr.len() && consumed_at(l, q) == Some((#[trigger] rr[t]).seg);
            assert(self.recvd_io()[t] == rr[t]);
        }
    }

    /// [A24] A call's records only grow, and its log grows by whole records.
    pub proof fn lemma_io_step_grows(a: Socket<'a>, b: Socket<'a>)
        requires Socket::io_step(a, b),
        ensures app_recs(a.ghost_log(), b.ghost_log()) || exists|rs: Seq<Rec>| #[trigger] grows_by(a.ghost_log(), b.ghost_log(), rs),
            a.sent_io().len() <= b.sent_io().len() && b.sent_io().take(a.sent_io().len() as int) == a.sent_io(),
            a.recvd_io().len() <= b.recvd_io().len() && b.recvd_io().take(a.recvd_io().len() as int) == a.recvd_io(),
    {
        broadcast use Socket::lemma_emitted_parts; // [§8.6] `emitted` in the form the proof works with
        let (sa, sb, ra, rb) = (a.sent_io(), b.sent_io(), a.recvd_io(), b.recvd_io());
        if app_recs(a.ghost_log(), b.ghost_log()) && sent_same(sa, sb) && recvd_same(ra, rb) {
        } else if exists|rs: Seq<Rec>| #[trigger] grows_by(a.ghost_log(), b.ghost_log(), rs) && no_recv(rs)
                && b.emitted(sa, sb, rec_sends(rs)) && recvd_same(ra, rb) {
            let rs = choose|rs: Seq<Rec>| #[trigger] grows_by(a.ghost_log(), b.ghost_log(), rs) && no_recv(rs)
                && b.emitted(sa, sb, rec_sends(rs)) && recvd_same(ra, rb);
            if !(sent_same(sa, sb) && rec_sends(rs) == Seq::<Segment>::empty()) {
                let io = choose|io: TcpIo| #[trigger] sent_gains(sa, sb, seq![io]) && rec_sends(rs) == seq![io.seg] && io.seg == b.out_seg_w(io.wire);
                assert(sb.take(sa.len() as int) =~= sa);
            }
        } else {
            let (ip, repr, r) = choose|ip: IpRepr, repr: TcpRepr<'static>, r: Option<(IpRepr, TcpRepr<'static>)>| #[trigger] b.process_io(a, ip, repr, r)
                && exists|rs: Seq<Rec>| #[trigger] grows_by(a.ghost_log(), b.ghost_log(), rs) && consumes_seg(rs, a.in_seg(repr)) && rec_sends(rs) == b.reply_sends(r);
            assert(sb.take(sa.len() as int) =~= sa);
            assert(rb.take(ra.len() as int) =~= ra);
        }
        assert(sa.take(sa.len() as int) =~= sa);
        assert(ra.take(ra.len() as int) =~= ra);
    }
}

/// [N3] The code's 32-bit `+` (one wrap at most) is addition modulo 2^32 on the spec's offsets.
/// [fix TCP-13] SND.MAX, as a sequence number, is the spec's `max_sent` past the ISS (opaque: the
/// proofs that need it reveal it, the others carry it along).
#[verifier::opaque]
pub open spec fn max_ok(rmax: TcpSeqNumber, iss: int, max_sent: nat) -> bool {
    rmax.0 == wrapm(iss + max_sent)
}

/// [fix TCP-13] An ACK `k` past SND.UNA that is not past SND.MAX acknowledges at most `max_sent`.
pub proof fn lemma_ack_le_max_sent(una: int, max_sent: int, iss: int, k: int, a: i32, rmax: TcpSeqNumber)
    requires 0 <= una <= max_sent <= una + 0x4000_0004, 0 <= k <= 0x4000_0002,
        a == wrapm(iss + una + k), max_ok(rmax, iss, max_sent as nat), wrap32(a - rmax.0) <= 0,
    ensures una + k <= max_sent,
{
    reveal(max_ok);
    lemma_wrapm_diff(iss + una + k, iss + max_sent);
}

/// [fix TCP-13] A wrapped sum stays the sum of the offsets, for a length up to the buffer's.
pub proof fn lemma_wrap32_plus_big(a: i32, b: i32, len: int)
    requires 0 <= len <= 0x4000_0002, -0x8000_0000 <= wrap32(a - b) + len < 0x8000_0000,
    ensures wrap32(wrap32(a + len) - b) == wrap32(a - b) + len,
{
}

/// [fix TCP-13] The wrapped difference of two wrapped offsets is their difference, when that is small.
pub proof fn lemma_wrapm_diff(x: int, y: int)
    requires -0x8000_0000 < x - y < 0x8000_0000,
    ensures wrap32(wrapm(x) - wrapm(y)) == x - y,
{
    vstd::arithmetic::div_mod::lemma_mod_bound(x, 0x1_0000_0000);
    vstd::arithmetic::div_mod::lemma_mod_bound(y, 0x1_0000_0000);
    if x >= y {
        lemma_wrapm_add(y, x - y);
        assert(wrap32(wrapm(y) + (x - y)) == wrapm(x));
    } else {
        lemma_wrapm_add(x, y - x);
        assert(wrap32(wrapm(x) + (y - x)) == wrapm(y));
    }
}

/// [fix TCP-13] A sequence number `k` past the wrapped offset `x` is the wrapped offset `x + k`.
pub proof fn lemma_wrapm_shift(a: i32, x: int, k: int)
    requires -0x8000_0000 < k < 0x8000_0000, wrap32(a - wrapm(x)) == k,
    ensures a == wrapm(x + k),
{
    vstd::arithmetic::div_mod::lemma_mod_bound(x, 0x1_0000_0000);
    vstd::arithmetic::div_mod::lemma_mod_bound(x + k, 0x1_0000_0000);
    if k >= 0 {
        lemma_wrapm_add(x, k);
    } else {
        lemma_wrapm_add(x + k, -k);
    }
}

pub proof fn lemma_wrapm_add(x: int, n: int)
    requires 0 <= n < 0x8000_0000,
    ensures wrap32(wrapm(x) + n) == wrapm(x + n),
{
    let d = 0x1_0000_0000int;
    vstd::arithmetic::div_mod::lemma_add_mod_noop(x, n, d);
    vstd::arithmetic::div_mod::lemma_small_mod(n as nat, d as nat);
    vstd::arithmetic::div_mod::lemma_mod_bound(x, d);
    let m = x % d;
    if m + n < d { vstd::arithmetic::div_mod::lemma_small_mod((m + n) as nat, d as nat); }
    else { vstd::arithmetic::div_mod::lemma_mod_sub_multiples_vanish(m + n, d);
        vstd::arithmetic::div_mod::lemma_small_mod((m + n - d) as nat, d as nat); }
}

/// [StateMatch, coupling.md §12] The spec's `open` read off the socket's state: CLOSED, LISTEN, any other state.
pub open spec fn open_of(s: State) -> Open {
    if s == State::Closed { Open::Closed } else if s == State::Listen { Open::Listen } else { Open::Active }
}

/// [N3] The states after the application closed its side (a FIN is queued).
pub open spec fn fin_state(s: State) -> bool {
    s == State::FinWait1 || s == State::FinWait2 || s == State::Closing || s == State::TimeWait || s == State::LastAck
}

/// [N2] The states after a FIN was received (or after the socket closed).
pub open spec fn post_fin(s: State) -> bool {
    s == State::CloseWait || s == State::LastAck || s == State::Closing || s == State::TimeWait || s == State::Closed
}

/// [N2, NG-host] What the interface guarantees: its clock is in range (NG-clock), and its IP MTU
/// leaves room for the IP and TCP headers (at least 68, IPv4's minimum, and at most 65535).
pub open spec fn ctx_ok(cx: &Context) -> bool {
    now_ok(cx.now) && 68 <= cx.ip_mtu <= 0xFFFF && 68 <= cx.max_transmission_unit <= 0xFFFF
}

/// [N2] Moving `s` octets from the buffer's length into its start sequence number leaves the end
/// (`start + len`) where it was, modulo 2^32.
pub proof fn lemma_wrap32_shift(a: int, s: int, l_after: int)
    requires i32::MIN <= a <= i32::MAX, 0 <= s <= i32::MAX, 0 <= l_after <= i32::MAX,
    ensures wrap32(wrap32(a + s) + l_after) == wrap32(a + (s + l_after)),
{
}

/// [N2] Adding `x` and taking it away again, modulo 2^32, leaves `x` when it fits an `i32`.
pub proof fn lemma_wrap32_add_sub(n: int, x: int)
    requires i32::MIN <= n <= i32::MAX, 0 <= x <= i32::MAX,
    ensures wrap32(wrap32(n + x) - n) == x,
{
}

/// [N2] `wrap32` is the identity on `i32` (for callers that hide `wrap32`).
pub proof fn lemma_wrap32_id(x: int)
    requires i32::MIN <= x <= i32::MAX,
    ensures wrap32(x) == x,
{
}

/// [N2] `process`'s acceptability test (RFC 9293 §3.10.7.4 as smoltcp codes it), the cases that take
/// the segment. The window is `[ws, we)`, the segment `[ss, ss + l)`; comparisons are serial-number
/// comparisons (`wrap32` of the difference), as `SeqNumber`'s `PartialOrd`.
pub open spec fn in_window(ws: i32, we: i32, ss: i32, l: int) -> bool {
    let se = wrap32(ss + l);
    ||| (ss == se && ws == we && ws == ss)
    ||| (ss == se && ws != we && wrap32(ws - ss) <= 0 && wrap32(ss - we) < 0)
    ||| (ss != se && ws != we && ((wrap32(ws - ss) <= 0 && wrap32(ss - we) < 0)
            || (wrap32(ws - se) < 0 && wrap32(se - we) <= 0)))
}

/// [N2] For a taken segment, the overlap `process` slices out (`max` of the starts, `min` of the
/// ends) lies in the segment and in the window, and fits the window: its offset past `ws` plus its
/// length is at most the window.
pub proof fn lemma_overlap(ws: i32, we: i32, ss: i32, l: int)
    requires 0 <= wrap32(we - ws) <= 0x4000_0000, 0 <= l <= 0xFFFF, in_window(ws, we, ss, l),
    ensures ({
        let se = wrap32(ss + l);
        let os = if wrap32(ws - ss) > 0 { ws } else { ss };
        let oe = if wrap32(we - se) < 0 { we } else { se };
        &&& wrap32(os - oe) <= 0
        &&& 0 <= wrap32(os - ss) <= wrap32(oe - ss) <= l
        &&& 0 <= wrap32(os - ws)
        &&& wrap32(os - ws) + (wrap32(oe - ss) - wrap32(os - ss)) <= wrap32(we - ws)
    }),
{
}

/// [N2, failure-log #8] With the right edge one behind RCV.NXT (after a FIN past the window), the test
/// takes only a segment that starts or ends 2^31 − 1 or 2^31 past RCV.NXT (serial arithmetic wraps).
pub open spec fn far_from(ws: i32, x: i32) -> bool {
    wrap32(x - ws) == i32::MAX || wrap32(x - ws) == i32::MIN
}

pub proof fn lemma_overlap_neg(ws: i32, we: i32, ss: i32, l: int)
    requires wrap32(we - ws) == -1, 0 <= l <= 0xFFFF, in_window(ws, we, ss, l),
    ensures far_from(ws, ss) || far_from(ws, wrap32(ss + l)),
{
}

/// [N2] An acceptable ACK (`lsn + s <= ack <= lsn + u`, serial) acknowledges at most `u - s` octets
/// past `lsn + s`.
pub proof fn lemma_ack_len(lsn: i32, ack: i32, s: int, u: int)
    requires 0 <= s <= 1, s <= u <= 0x4000_0002,
        wrap32(ack - wrap32(lsn + s)) >= 0, wrap32(ack - wrap32(lsn + u)) <= 0,
    ensures wrap32(ack - wrap32(lsn + s)) <= u - s, 0 <= wrap32(ack - lsn) <= u,
        wrap32(ack - wrap32(lsn + s)) == wrap32(ack - lsn) - s,
{
}

/// [N2] SND.NXT − ACK is SND.NXT − SND.UNA less what the ACK acknowledges, when the ACK is not past
/// SND.NXT.
pub proof fn lemma_sub_chain(r: i32, l: i32, a: i32)
    requires 0 <= wrap32(r - l) <= 0x4000_0002, 0 <= wrap32(a - l), wrap32(r - a) >= 0,
    ensures wrap32(r - a) == wrap32(r - l) - wrap32(a - l),
{
}

/// [N2] Advancing RCV.NXT (`r + len`) by `k` takes `k` off the window relation (`e` is the right edge).
pub proof fn lemma_rcv_advance(e: i32, r: i32, len: int, k: int)
    requires 0 <= len, 0 <= k, len + k <= 0x4000_0002, -1 <= wrap32(e - wrap32(r + len)) <= 0x4000_0000,
    ensures wrap32(e - wrap32(r + (len + k))) == wrap32(e - wrap32(r + len)) - k,
{
}

/// [N2] A FIN advances RCV.NXT through `remote_seq_no` (`r + 1`), taking 1 off the window relation.
/// [fix TCP-05] A 16-bit window shifted left by at most 15 does not shrink; shifted down and back up,
/// it does not grow.
pub proof fn lemma_shl_win(w: usize, s: usize)
    requires w <= 65535, s <= 15,
    ensures w <= w << s, w << 0usize == w, (w >> s) << s <= w, w == 0 ==> w << s == 0,
{
    assert(w == 0 ==> w << s == 0) by (bit_vector);
    assert(w <= w << s) by (bit_vector) requires w <= 65535usize, s <= 15usize;
    assert(w << 0usize == w) by (bit_vector);
    assert((w >> s) << s <= w) by (bit_vector);
}

/// [fix TCP-05, TCP-06] The peer's SYN taken in SYN-SENT: RCV.NXT is its ISN + 1 and the right edge its
/// ISN plus the window recorded (`x` octets), so RCV.NXT is `x - 1` before the edge.
pub proof fn lemma_syn_rel(irs: i32, x: int)
    requires 0 <= x <= 0x4000_0001,
    ensures wrap32(wrap32(irs + x) - wrap32(wrap32(irs + 1) + 0)) == x - 1,
{
}

pub proof fn lemma_fin_rel(e: i32, r: i32, len: int)
    requires 0 <= len <= 0x4000_0000, -2 <= wrap32(e - wrap32(r + len)) <= 0x4000_0000, // [fix TCP-05 to TCP-08] (was -1)
    ensures wrap32(e - wrap32(wrap32(r + 1) + len)) == wrap32(e - wrap32(r + len)) - 1,
{
}

/// [N2, NG-codec] What the packet codec guarantees about a segment it parsed (`wire/tcp.rs`
/// `Repr::parse`, not carried): a window scale above 14 is clamped to 14, and the payload fits an IP
/// datagram.
pub open spec fn repr_ok(repr: &TcpRepr) -> bool {
    &&& repr.window_scale matches Some(ws) ==> ws <= 14
    &&& repr.payload@.len() <= 0xFFFF
}

impl<'a> Socket<'a> {
    #[allow(unused_comparisons)] // small usize platforms always pass rx_capacity check
    /// Create a socket using the given buffers.
    pub fn new<T>(rx_buffer: T, tx_buffer: T) -> (r: Socket<'a>)
    where
        T: Into<SocketBuffer<'a>>,
        // [N2] The buffers the application hands in are well-formed and at most 1 GiB: the original
        // panics on a larger receive buffer; a transmit buffer beyond 2 GiB overflows the sequence
        // arithmetic (failure-log.md #3), so the same bound is the application's contract (NG-config).
        requires call_requires(T::into, (rx_buffer,)), call_requires(T::into, (tx_buffer,)),
            forall|b: SocketBuffer<'a>| #[trigger] call_ensures(T::into, (rx_buffer,), b)
                ==> b.wf() && b.spec_capacity() <= 0x4000_0000
                    && b.spec_len() == 0, // [N3, NG-app] the receive buffer starts empty
            forall|b: SocketBuffer<'a>| #[trigger] call_ensures(T::into, (tx_buffer,), b)
                ==> b.wf() && b.spec_capacity() <= 0x4000_0000,
        ensures r.wf(), r.spec_state() == State::Closed, r.node_inv(), // [N3]
            r.ghost_log() == Seq::<Entry>::empty(), // [A20-8] a fresh socket's log is empty (the run model's first boundary)
            r.sent_io() == Seq::<TcpIo>::empty(), r.recvd_io() == Seq::<TcpIo>::empty(), // [A24] and nothing crossed
    {
        let (rx_buffer, tx_buffer) = (rx_buffer.into(), tx_buffer.into());
        proof { rx_buffer.lemma_len_bound(); crate::protocol::Tcp::view::lemma_ep_ok_init(); lemma_empty_log(tcp_cfg()); } // [N2], [N3], [N10-2]
        let rx_capacity = rx_buffer.capacity();
        proof { assert(1usize << 30usize == 0x4000_0000) by (bit_vector); } // [N2] the bound the check below compares with

        // From RFC 1323:
        // [...] the above constraints imply that 2 * the max window size must be less
        // than 2**31 [...] Thus, the shift count must be limited to 14 (which allows
        // windows of 2**30 = 1 Gbyte).
        #[cfg(not(target_pointer_width = "16"))] // Prevent overflow
        if rx_capacity > (1 << 30) {
            panic!("receiving buffer too large, cannot exceed 1 GiB")
        }
        let rx_cap_log2 = mem::size_of::<usize>() * 8 - rx_capacity.leading_zeros() as usize;

        Socket {
            state: State::Closed,
            timer: Timer::new(),
            rtte: RttEstimator::default(),
            assembler: Assembler::new(),
            tx_buffer,
            rx_buffer,
            rx_fin_received: false,
            close_pending: false, // [fix TCP-10]
            timeout: None,
            keep_alive: None,
            hop_limit: None,
            listen_endpoint: IpListenEndpoint::default(),
            tuple: None,
            local_seq_no: TcpSeqNumber::default(),
            remote_seq_no: TcpSeqNumber::default(),
            remote_last_seq: TcpSeqNumber::default(),
            remote_max_seq: TcpSeqNumber::default(), // [fix TCP-13]
            remote_last_ack: None,
            remote_last_win: 0,
            remote_win_len: 0,
            remote_win_shift: rx_cap_log2.saturating_sub(16) as u8,
            remote_win_scale: None,
            remote_has_sack: false,
            remote_mss: DEFAULT_MSS,
            remote_last_ts: None,
            local_rx_last_ack: None,
            local_rx_last_seq: None,
            local_rx_dup_acks: 0,
            pending_fast_retransmit: false,
            ack_delay: Some(ACK_DELAY_DEFAULT),
            ack_delay_timer: AckDelayTimer::Idle,
            challenge_ack_timer: Instant::from_secs(0),
            nagle: true,
            tsval_generator: None,
            last_remote_tsval: 0,
            congestion_controller: congestion::AnyController::new(),

            #[cfg(feature = "async")]
            rx_waker: WakerRegistration::new(),
            #[cfg(feature = "async")]
            tx_waker: WakerRegistration::new(),

            synack_paused: false,

            gh: SocketGhost { log: Tracked(GLog::new(tcp_cfg())), iss: Ghost(0int), irs: Ghost(0int),
                sent: Tracked(IoRec::new()), recvd: Tracked(IoRec::new()) }, // [N3], [A24]
        }
    }

    /// Enable or disable TCP Timestamp.
    pub fn set_tsval_generator(&mut self, generator: Option<TcpTimestampGenerator>)
        requires old(self).wf(), // [N2]
        ensures old(self).node_inv() ==> self.node_inv(), // [N3] (no field the coupling reads)
            self.ghost_log() == old(self).ghost_log(), // [N10-3] no records
            sent_same(old(self).sent_io(), self.sent_io()), recvd_same(old(self).recvd_io(), self.recvd_io()), // [A24] nothing crossed
            self.wf(),
    {
        self.tsval_generator = generator;
    }

    /// Return whether TCP Timestamp is enabled.
    pub fn timestamp_enabled(&self) -> bool {
        self.tsval_generator.is_some()
    }

    /// Set an algorithm for congestion control.
    ///
    /// `CongestionControl::None` indicates that no congestion control is applied.
    /// Options `CongestionControl::Cubic` and `CongestionControl::Reno` are also available.
    /// To use Reno and Cubic, please enable the `socket-tcp-reno` and `socket-tcp-cubic` features
    /// in the `smoltcp` crate, respectively.
    ///
    /// `CongestionControl::Reno` is a classic congestion control algorithm valued for its simplicity.
    /// Despite having a lower algorithmic complexity than `Cubic`,
    /// it is less efficient in terms of bandwidth usage.
    ///
    /// `CongestionControl::Cubic` represents a modern congestion control algorithm designed to
    /// be more efficient and fair compared to `CongestionControl::Reno`.
    /// It is the default choice for Linux, Windows, and macOS.
    /// `CongestionControl::Cubic` relies on double precision (`f64`) floating point operations, which may cause issues in some contexts:
    /// * Small embedded processors (such as Cortex-M0, Cortex-M1, and Cortex-M3) do not have an FPU, and floating point operations consume significant amounts of CPU time and Flash space.
    /// * Interrupt handlers should almost always avoid floating-point operations.
    /// * Kernel-mode code on desktop processors usually avoids FPU operations to reduce the penalty of saving and restoring FPU registers.
    ///
    /// In all these cases, `CongestionControl::Reno` is a better choice of congestion control algorithm.
    pub fn set_congestion_control(&mut self, congestion_control: CongestionControl)
        requires old(self).wf(), // [N2]
        ensures old(self).node_inv() ==> self.node_inv(), // [N3] (no field the coupling reads)
            self.ghost_log() == old(self).ghost_log(), // [N10-3] no records
            sent_same(old(self).sent_io(), self.sent_io()), recvd_same(old(self).recvd_io(), self.recvd_io()), // [A24] nothing crossed
            self.wf(),
    {
        use congestion::*;

        self.congestion_controller = match congestion_control {
            CongestionControl::None => AnyController::None(no_control::NoControl),

            CongestionControl::Reno => AnyController::Reno(reno::Reno::new()),

            CongestionControl::Cubic => AnyController::Cubic(cubic::Cubic::new()),
        }
    }

    /// Return the current congestion control algorithm.
    pub fn congestion_control(&self) -> CongestionControl {
        use congestion::*;

        match self.congestion_controller {
            AnyController::None(_) => CongestionControl::None,

            AnyController::Reno(_) => CongestionControl::Reno,

            AnyController::Cubic(_) => CongestionControl::Cubic,
        }
    }

    /// Register a waker for receive operations.
    ///
    /// The waker is woken on state changes that might affect the return value
    /// of `recv` method calls, such as receiving data, or the socket closing.
    ///
    /// Notes:
    ///
    /// - Only one waker can be registered at a time. If another waker was previously registered,
    ///   it is overwritten and will no longer be woken.
    /// - The Waker is woken only once. Once woken, you must register it again to receive more wakes.
    /// - "Spurious wakes" are allowed: a wake doesn't guarantee the result of `recv` has
    ///   necessarily changed.
    #[cfg(feature = "async")]
    #[verifier::external_body] // [N2 R1]
    pub fn register_recv_waker(&mut self, waker: &Waker) {
        self.rx_waker.register(waker)
    }

    /// Register a waker for send operations.
    ///
    /// The waker is woken on state changes that might affect the return value
    /// of `send` method calls, such as space becoming available in the transmit
    /// buffer, or the socket closing.
    ///
    /// Notes:
    ///
    /// - Only one waker can be registered at a time. If another waker was previously registered,
    ///   it is overwritten and will no longer be woken.
    /// - The Waker is woken only once. Once woken, you must register it again to receive more wakes.
    /// - "Spurious wakes" are allowed: a wake doesn't guarantee the result of `send` has
    ///   necessarily changed.
    #[cfg(feature = "async")]
    #[verifier::external_body] // [N2 R1]
    pub fn register_send_waker(&mut self, waker: &Waker) {
        self.tx_waker.register(waker)
    }

    /// Return the timeout duration.
    ///
    /// See also the [set_timeout](#method.set_timeout) method.
    pub fn timeout(&self) -> Option<Duration> {
        self.timeout
    }

    /// Return the ACK delay duration.
    ///
    /// See also the [set_ack_delay](#method.set_ack_delay) method.
    pub fn ack_delay(&self) -> Option<Duration> {
        self.ack_delay
    }

    /// Return the minimum retransmission timeout.
    ///
    /// See also the [set_min_rto](#method.set_min_rto) method.
    pub fn min_rto(&self) -> Duration
        requires self.wf(), // [N2]
    {
        Duration::from_millis(self.rtte.min_rto as u64)
    }

    /// Return the retransmission timeout used before the first RTT measurement.
    ///
    /// See also the [set_initial_rto](#method.set_initial_rto) method.
    pub fn initial_rto(&self) -> Duration
        requires self.wf(), // [N2]
    {
        Duration::from_millis(self.rtte.initial_rto as u64)
    }

    /// Return whether Nagle's Algorithm is enabled.
    ///
    /// See also the [set_nagle_enabled](#method.set_nagle_enabled) method.
    pub fn nagle_enabled(&self) -> bool {
        self.nagle
    }

    /// Pause sending of SYN|ACK packets.
    ///
    /// When this flag is set, the socket will get stuck in `SynReceived` state without sending
    /// any SYN|ACK packets back, until this flag is unset. This is useful for certain niche TCP
    /// proxy usecases.
    pub fn pause_synack(&mut self, pause: bool)
        requires old(self).wf(), // [N2]
        ensures old(self).node_inv() ==> self.node_inv(), // [N3] (no field the coupling reads)
            self.ghost_log() == old(self).ghost_log(), // [N10-3] no records
            sent_same(old(self).sent_io(), self.sent_io()), recvd_same(old(self).recvd_io(), self.recvd_io()), // [A24] nothing crossed
            self.wf(),
    {
        self.synack_paused = pause;
    }

    /// Return the current window field value, including scaling according to RFC 1323.
    ///
    /// Used in internal calculations as well as packet generation.
    #[inline]
    fn scaled_window(&self) -> (r: u16)
        requires self.rx_buffer.wf(), self.remote_win_shift <= 15, // [N2] (what it reads; `ack_reply` calls it mid-update)
        ensures (r as usize) << self.remote_win_shift <= self.rx_buffer.spec_capacity() - self.rx_buffer.spec_len(),
    {
        let r = u16::try_from(self.rx_buffer.window() >> self.remote_win_shift).unwrap_or(u16::MAX);
        proof { // [N2] scaling back what was scaled down, or the clamp, stays within the window
            let (w, sh, rr) = ((self.rx_buffer.spec_capacity() - self.rx_buffer.spec_len()) as usize, self.remote_win_shift as usize, r as usize);
            if w >> sh <= 65535usize {
                assert(rr == w >> sh);
                assert((w >> sh) << sh <= w) by (bit_vector);
            } else {
                assert(rr == 65535usize);
                assert(65535usize << sh <= w) by (bit_vector) requires w >> sh > 65535usize, sh <= 15usize;
            }
        }
        r
    }

    /// Return the last window field value, including scaling according to RFC 1323.
    ///
    /// Used in internal calculations as well as packet generation.
    ///
    /// Unlike `remote_last_win`, we take into account new packets received (but not acknowledged)
    /// since the last window update and adjust the window length accordingly. This ensures a fair
    /// comparison between the last window length and the new window length we're going to
    /// advertise.
    #[inline]
    fn last_scaled_window(&self) -> Option<u16>
        requires self.wf(), !post_fin(self.state), // [N2] `window_to_update` calls it before a FIN
    {
        let last_ack = self.remote_last_ack?;
        let next_ack = self.remote_seq_no + self.rx_buffer.len();

        let last_win = (self.remote_last_win as usize) << self.remote_win_shift;
        proof { // [N2] a 16-bit window shifted by at most 15 stays below `i32::MAX`
            let (w, sh) = (self.remote_last_win as usize, self.remote_win_shift as usize);
            assert(w << sh <= 2147450880usize) by (bit_vector) requires w <= 65535usize, sh <= 15usize;
        }
        // [fix TCP-06, TCP-08] the window left past RCV.NXT is 0 when RCV.NXT is past the right edge (was
        // `last_ack + last_win - next_ack`, which then underflows); upstream 336a1dd saturates the same value
        let last_win_adjusted = if next_ack <= last_ack + last_win { last_ack + last_win - next_ack } else { 0 };

        Some(u16::try_from(last_win_adjusted >> self.remote_win_shift).unwrap_or(u16::MAX))
    }

    /// Set the timeout duration.
    ///
    /// A socket with a timeout duration set will abort the connection if either of the following
    /// occurs:
    ///
    ///   * After a [connect](#method.connect) call, the remote endpoint does not respond within
    ///     the specified duration;
    ///   * After establishing a connection, there is data in the transmit buffer and the remote
    ///     endpoint exceeds the specified duration between any two packets it sends;
    ///   * After enabling [keep-alive](#method.set_keep_alive), the remote endpoint exceeds
    ///     the specified duration between any two packets it sends.
    pub fn set_timeout(&mut self, duration: Option<Duration>)
        requires old(self).wf(), // [fix TCP-02] (was `opt_duration_ok(duration)`, NG-config, failure-log.md #2)
        ensures old(self).node_inv() ==> self.node_inv(), // [N3] (no field the coupling reads)
            self.ghost_log() == old(self).ghost_log(), // [N10-3] no records
            sent_same(old(self).sent_io(), self.sent_io()), recvd_same(old(self).recvd_io(), self.recvd_io()), // [A24] nothing crossed
            self.wf(),
    {
        self.timeout = clamp_timer_duration(duration) // [fix TCP-02]
    }

    /// Set the ACK delay duration.
    ///
    /// By default, the ACK delay is set to 10ms.
    pub fn set_ack_delay(&mut self, duration: Option<Duration>)
        requires old(self).wf(), // [fix TCP-02] (was `opt_duration_ok(duration)`, NG-config, failure-log.md #2)
        ensures old(self).node_inv() ==> self.node_inv(), // [N3] (no field the coupling reads)
            self.ghost_log() == old(self).ghost_log(), // [N10-3] no records
            sent_same(old(self).sent_io(), self.sent_io()), recvd_same(old(self).recvd_io(), self.recvd_io()), // [A24] nothing crossed
            self.wf(),
    {
        self.ack_delay = clamp_timer_duration(duration) // [fix TCP-02]
    }

    /// Set the minimum retransmission timeout.
    ///
    /// The RTO computed from the RTT estimate is never allowed below this value.
    /// By default it is 1s, as recommended by RFC 6298 (2.4).
    ///
    /// On links whose round-trip time is far below a second, such as virtio, TAP, or a local
    /// Ethernet segment, this floor rather than the estimate determines the RTO, so a single lost
    /// segment costs a full second to recover.
    ///
    /// Setting this below the remote peer's delayed-ACK timer turns every delayed
    /// ACK into a spurious retransmission. [set_ack_delay](#method.set_ack_delay)
    /// delays ACKs by 10ms by default.
    ///
    /// The value is clamped to 1ms..=60s, and is preserved across [listen](#method.listen) and
    /// [connect](#method.connect). Raising it takes effect immediately.
    /// Lowering it takes effect at the next RTT measurement.
    pub fn set_min_rto(&mut self, duration: Duration)
        requires old(self).wf(), // [N2]
        ensures old(self).node_inv() ==> self.node_inv(), // [N3] (no field the coupling reads)
            self.ghost_log() == old(self).ghost_log(), // [N10-3] no records
            sent_same(old(self).sent_io(), self.sent_io()), recvd_same(old(self).recvd_io(), self.recvd_io()), // [A24] nothing crossed
            self.wf(),
    {
        self.rtte.min_rto = rto_millis(duration);
        self.rtte.rto = self.rtte.rto.max(self.rtte.min_rto);
    }

    /// Set the retransmission timeout used before the first RTT measurement.
    ///
    /// This is the RTO for the SYN, and for data sent before a round trip has been measured.
    /// By default it is 1s, as recommended by RFC 6298 (2.1).
    ///
    /// The value is clamped to 1ms..=60s, and is preserved across [listen](#method.listen) and
    /// [connect](#method.connect), so the usual place to call it is right after [new](#method.new).
    /// On a connected socket it takes effect only while no RTT measurement has been made and the
    /// retransmit timer has not backed off.
    pub fn set_initial_rto(&mut self, duration: Duration)
        requires old(self).wf(), // [N2]
        ensures old(self).node_inv() ==> self.node_inv(), // [N3] (no field the coupling reads)
            self.ghost_log() == old(self).ghost_log(), // [N10-3] no records
            sent_same(old(self).sent_io(), self.sent_io()), recvd_same(old(self).recvd_io(), self.recvd_io()), // [A24] nothing crossed
            self.wf(),
    {
        let initial_rto = rto_millis(duration);
        if !self.rtte.have_measurement && self.rtte.rto == self.rtte.initial_rto {
            self.rtte.rto = initial_rto;
        }
        self.rtte.initial_rto = initial_rto;
    }

    /// Enable or disable Nagle's Algorithm.
    ///
    /// Also known as "tinygram prevention". By default, it is enabled.
    /// Disabling it is equivalent to Linux's TCP_NODELAY flag.
    ///
    /// When enabled, Nagle's Algorithm prevents sending segments smaller than MSS if
    /// there is data in flight (sent but not acknowledged). In other words, it ensures
    /// at most only one segment smaller than MSS is in flight at a time.
    ///
    /// It ensures better network utilization by preventing sending many very small packets,
    /// at the cost of increased latency in some situations, particularly when the remote peer
    /// has ACK delay enabled.
    pub fn set_nagle_enabled(&mut self, enabled: bool)
        requires old(self).wf(), // [N2]
        ensures old(self).node_inv() ==> self.node_inv(), // [N3] (no field the coupling reads)
            self.ghost_log() == old(self).ghost_log(), // [N10-3] no records
            sent_same(old(self).sent_io(), self.sent_io()), recvd_same(old(self).recvd_io(), self.recvd_io()), // [A24] nothing crossed
            self.wf(),
    {
        self.nagle = enabled
    }

    /// Return the keep-alive interval.
    ///
    /// See also the [set_keep_alive](#method.set_keep_alive) method.
    pub fn keep_alive(&self) -> Option<Duration> {
        self.keep_alive
    }

    /// Set the keep-alive interval.
    ///
    /// An idle socket with a keep-alive interval set will transmit a "keep-alive ACK" packet
    /// every time it receives no communication during that interval. As a result, three things
    /// may happen:
    ///
    ///   * The remote endpoint is fine and answers with an ACK packet.
    ///   * The remote endpoint has rebooted and answers with an RST packet.
    ///   * The remote endpoint has crashed and does not answer.
    ///
    /// The keep-alive functionality together with the timeout functionality allows to react
    /// to these error conditions.
    pub fn set_keep_alive(&mut self, interval: Option<Duration>)
        requires old(self).wf(), // [fix TCP-02] (was `opt_duration_ok(interval)`, NG-config, failure-log.md #2)
        ensures old(self).node_inv() ==> self.node_inv(), // [N3] (no field the coupling reads)
            self.ghost_log() == old(self).ghost_log(), // [N10-3] no records
            sent_same(old(self).sent_io(), self.sent_io()), recvd_same(old(self).recvd_io(), self.recvd_io()), // [A24] nothing crossed
            self.wf(),
    {
        self.keep_alive = clamp_timer_duration(interval); // [fix TCP-02]
        if self.keep_alive.is_some() {
            // If the connection is idle and we've just set the option, it would not take effect
            // until the next packet, unless we wind up the timer explicitly.
            self.timer.set_keep_alive();
        }
    }

    /// Return the time-to-live (IPv4) or hop limit (IPv6) value used in outgoing packets.
    ///
    /// See also the [set_hop_limit](#method.set_hop_limit) method
    pub fn hop_limit(&self) -> Option<u8> {
        self.hop_limit
    }

    /// Set the time-to-live (IPv4) or hop limit (IPv6) value used in outgoing packets.
    ///
    /// A socket without an explicitly set hop limit value uses the default [IANA recommended]
    /// value (64).
    ///
    /// # Panics
    ///
    /// This function panics if a hop limit value of 0 is given. See [RFC 1122 § 3.2.1.7].
    ///
    /// [IANA recommended]: https://www.iana.org/assignments/ip-parameters/ip-parameters.xhtml
    /// [RFC 1122 § 3.2.1.7]: https://tools.ietf.org/html/rfc1122#section-3.2.1.7
    pub fn set_hop_limit(&mut self, hop_limit: Option<u8>)
        requires old(self).wf(), hop_limit != Some(0u8), // [N2] the original panics on a hop limit of 0
        ensures old(self).node_inv() ==> self.node_inv(), // [N3] (no field the coupling reads)
            self.ghost_log() == old(self).ghost_log(), // [N10-3] no records
            sent_same(old(self).sent_io(), self.sent_io()), recvd_same(old(self).recvd_io(), self.recvd_io()), // [A24] nothing crossed
            self.wf(),
    {
        // A host MUST NOT send a datagram with a hop limit value of 0
        if let Some(0) = hop_limit {
            panic!("the time-to-live value of a packet must not be zero")
        }

        self.hop_limit = hop_limit
    }

    /// Return the listen endpoint
    #[inline]
    pub fn listen_endpoint(&self) -> IpListenEndpoint {
        self.listen_endpoint
    }

    /// Return the local endpoint, or None if not connected.
    #[inline]
    pub fn local_endpoint(&self) -> Option<IpEndpoint> {
        Some(self.tuple?.local)
    }

    /// Return the remote endpoint, or None if not connected.
    #[inline]
    pub fn remote_endpoint(&self) -> Option<IpEndpoint> {
        Some(self.tuple?.remote)
    }

    /// Return the connection state, in terms of the TCP state machine.
    #[inline]
    pub fn state(&self) -> (r: State)
        ensures r == self.spec_state(),
            // [N11, query] as a projection of the replay: the spec's endpoint keeps `open` only, so the state is tied to
            // the log by whether the connection is open, not by its eleven values
            self.node_inv() ==> open_of(r) == self.ep().open,
    {
        self.state
    }

    fn reset(&mut self)
        requires old(self).wf(), // [N2]
        ensures self.wf(), self.spec_state() == State::Closed, !self.rx_fin_received, self.remote_last_ack.is_none(),
            !self.close_pending, // [fix TCP-10]
            // [N3] everything the coupling reads is cleared; the ghost part is untouched
            self.tx_buffer.spec_content() =~= Seq::<u8>::empty(), self.rx_buffer.spec_len() == 0,
            self.rx_buffer.spec_content() =~= Seq::<u8>::empty(),
            self.assembler.spec_extent() == 0, self.remote_win_len == 0, self.gh == old(self).gh,
            self.local_seq_no.0 == 0, self.remote_last_seq.0 == 0, !(self.timer is Close),
    {
        let rx_cap_log2 =
            mem::size_of::<usize>() * 8 - self.rx_buffer.capacity().leading_zeros() as usize;

        self.state = State::Closed;
        self.timer = Timer::new();
        self.rtte.reset();
        self.assembler = Assembler::new();
        self.tx_buffer.clear();
        self.rx_buffer.clear();
        self.rx_fin_received = false;
        self.close_pending = false; // [fix TCP-10]
        self.listen_endpoint = IpListenEndpoint::default();
        self.tuple = None;
        self.local_seq_no = TcpSeqNumber::default();
        self.remote_seq_no = TcpSeqNumber::default();
        self.remote_last_seq = TcpSeqNumber::default();
        self.remote_max_seq = TcpSeqNumber::default(); // [fix TCP-13]
        self.remote_last_ack = None;
        self.remote_last_win = 0;
        self.remote_win_len = 0;
        self.remote_win_scale = None;
        self.remote_win_shift = rx_cap_log2.saturating_sub(16) as u8;
        self.remote_mss = DEFAULT_MSS;
        self.remote_last_ts = None;
        self.ack_delay_timer = AckDelayTimer::Idle;
        self.challenge_ack_timer = Instant::from_secs(0);

        #[cfg(feature = "async")]
        {
            self.rx_waker.wake();
            self.tx_waker.wake();
        }
    }

    /// Start listening on the given endpoint.
    ///
    /// This function returns `Err(Error::InvalidState)` if the socket was already open
    /// (see [is_open](#method.is_open)), and `Err(Error::Unaddressable)`
    /// if the port in the given endpoint is zero.
    pub fn listen<T>(&mut self, local_endpoint: T) -> (r: Result<(), ListenError>)
    where
        T: Into<IpListenEndpoint>,
        requires old(self).wf(), call_requires(T::into, (local_endpoint,)), old(self).node_inv(), // [N2], [N3]
        ensures self.wf(), self.node_inv(),
            app_recs(old(self).ghost_log(), self.ghost_log()), // [N10-3] the records neither receive nor send
            sent_same(old(self).sent_io(), self.sent_io()), recvd_same(old(self).recvd_io(), self.recvd_io()), // [A24] IOMatch at the step: nothing crossed
            // [N11] the application's request, named: the log gains the records of a `Listen` (an `Abort` of a finished
            // connection first, `open_recs`), or nothing (a refusal, or the socket listens there already)
            grows_by(old(self).ghost_log(), self.ghost_log(), old(self).open_recs(Step::Listen, Open::Listen))
                || self.ghost_log() == old(self).ghost_log(),
            r is Err ==> self.ghost_log() == old(self).ghost_log(),
    {
        let ghost l0 = self.gh.log@@; // [N10-3]
        proof { lemma_app_none(l0); }
        let local_endpoint = local_endpoint.into();
        if local_endpoint.port == 0 {
            return Err(ListenError::Unaddressable);
        }

        if self.is_open() {
            // If we were already listening to same endpoint there is nothing to do; exit early.
            //
            // In the past listening on an socket that was already listening was an error,
            // however this makes writing an acceptor loop with multiple sockets impossible.
            // Without this early exit, if you tried to listen on a socket that's already listening you'll
            // immediately get an error. The only way around this is to abort the socket first
            // before listening again, but this means that incoming connections can actually
            // get aborted between the abort() and the next listen().
            if matches!(self.state, State::Listen) && self.listen_endpoint == local_endpoint {
                return Ok(());
            } else {
                return Err(ListenError::InvalidState);
            }
        }

        self.reset();
        self.listen_endpoint = local_endpoint;
        self.tuple = None;
        self.set_state(State::Listen);
        proof { old(self).lemma_open_recs(Step::Listen, Open::Listen); }
        self.log_steps(Ghost(old(self).open_recs(Step::Listen, Open::Listen))); // [N3] ⇒ (Abort,) Listen
        proof { old(self).lemma_open_recs_quiet(Step::Listen, Open::Listen); lemma_app_recs(l0, old(self).open_recs(Step::Listen, Open::Listen)); } // [N10-3]
        Ok(())
    }

    /// Connect to a given endpoint.
    ///
    /// The local port must be provided explicitly. Assuming `fn get_ephemeral_port() -> u16`
    /// allocates a port between 49152 and 65535, a connection may be established as follows:
    ///
    /// ```no_run
    /// # #[cfg(all(
    /// #     feature = "medium-ethernet",
    /// #     feature = "proto-ipv4",
    /// # ))]
    /// # {
    /// # use smoltcp::socket::tcp::{Socket, SocketBuffer};
    /// # use smoltcp::iface::Interface;
    /// # use smoltcp::wire::IpAddress;
    /// #
    /// # fn get_ephemeral_port() -> u16 {
    /// #     49152
    /// # }
    /// #
    /// # let mut socket = Socket::new(
    /// #     SocketBuffer::new(vec![0; 1200]),
    /// #     SocketBuffer::new(vec![0; 1200])
    /// # );
    /// #
    /// # let mut iface: Interface = todo!();
    /// #
    /// socket.connect(
    ///     iface.context(),
    ///     (IpAddress::v4(10, 0, 0, 1), 80),
    ///     get_ephemeral_port()
    /// ).unwrap();
    /// # }
    /// ```
    ///
    /// The local address may optionally be provided.
    ///
    /// This function returns an error if the socket was open; see [is_open](#method.is_open).
    /// It also returns an error if the local or remote port is zero, or if the remote address
    /// is unspecified.
    pub fn connect<T, U>(
        &mut self,
        cx: &mut Context,
        remote_endpoint: T,
        local_endpoint: U,
    ) -> (r: Result<(), ConnectError>)
    where
        T: Into<IpEndpoint>,
        U: Into<IpListenEndpoint>,
        requires old(self).wf(), ctx_ok(old(cx)), old(self).node_inv(), // [N2], [N3]
            call_requires(T::into, (remote_endpoint,)), call_requires(U::into, (local_endpoint,)),
        ensures self.wf(), ctx_ok(cx), self.node_inv(),
            app_recs(old(self).ghost_log(), self.ghost_log()), // [N10-3] the records neither receive nor send
            sent_same(old(self).sent_io(), self.sent_io()), recvd_same(old(self).recvd_io(), self.recvd_io()), // [A24] IOMatch at the step: nothing crossed
            // [N11] the application's request, named: on success the log gains the records of a `Connect`
            // (`open_recs`), on a refusal nothing
            r is Ok ==> grows_by(old(self).ghost_log(), self.ghost_log(), old(self).open_recs(Step::Connect, Open::Active)),
            r is Err ==> self.ghost_log() == old(self).ghost_log(),
    {
        let ghost l0 = self.gh.log@@; // [N10-3]
        proof { lemma_app_none(l0); }
        let remote_endpoint: IpEndpoint = remote_endpoint.into();
        let local_endpoint: IpListenEndpoint = local_endpoint.into();

        if self.is_open() {
            return Err(ConnectError::InvalidState);
        }
        if remote_endpoint.port == 0 || remote_endpoint.addr.is_unspecified() {
            return Err(ConnectError::Unaddressable);
        }
        if local_endpoint.port == 0 {
            return Err(ConnectError::Unaddressable);
        }

        // If local address is not provided, choose it automatically.
        let local_endpoint = IpEndpoint {
            addr: match local_endpoint.addr {
                Some(addr) => {
                    if addr.is_unspecified() {
                        return Err(ConnectError::Unaddressable);
                    }
                    addr
                }
                None => cx
                    .get_source_address(&remote_endpoint.addr)
                    .ok_or(ConnectError::Unaddressable)?,
            },
            port: local_endpoint.port,
        };

        if local_endpoint.addr.version() != remote_endpoint.addr.version() {
            return Err(ConnectError::Unaddressable);
        }

        self.reset();
        self.tuple = Some(Tuple {
            local: local_endpoint,
            remote: remote_endpoint,
        });
        self.set_state(State::SynSent);

        let seq = Self::random_seq_no(cx);
        self.local_seq_no = seq;
        self.remote_last_seq = seq;
        self.remote_max_seq = seq; // [fix TCP-13]
        self.gh.iss = Ghost(seq.0 as int); // [N3] the ISS is the spec's offset 0
        proof { old(self).lemma_open_recs(Step::Connect, Open::Active); crate::protocol::Tcp::view::lemma_wrapm_id(seq.0 as int); reveal(max_ok); } // [fix TCP-13] SND.MAX starts at the ISS
        self.log_steps(Ghost(old(self).open_recs(Step::Connect, Open::Active))); // [N3] ⇒ (Abort,) Connect
        proof { old(self).lemma_open_recs_quiet(Step::Connect, Open::Active); lemma_app_recs(l0, old(self).open_recs(Step::Connect, Open::Active)); } // [N10-3]
        Ok(())
    }

    #[cfg(test)]
    #[verifier::external_body] // [N2 R1]
    fn random_seq_no(_cx: &mut Context) -> TcpSeqNumber {
        TcpSeqNumber(10000)
    }

    #[cfg(not(test))]
    fn random_seq_no(cx: &mut Context) -> TcpSeqNumber
        requires ctx_ok(old(cx)), // [N2]
        ensures ctx_ok(cx),
    {
        TcpSeqNumber(cx.rand().rand_u32() as i32)
    }

    /// Close the transmit half of the full-duplex connection.
    ///
    /// Note that there is no corresponding function for the receive half of the full-duplex
    /// connection; only the remote end can close it. If you no longer wish to receive any
    /// data and would like to reuse the socket right away, use [abort](#method.abort).
    pub fn close(&mut self)
        requires old(self).wf(), old(self).node_inv(), // [N2], [N3]
        ensures self.wf(), self.node_inv(),
            app_recs(old(self).ghost_log(), self.ghost_log()), // [N10-3] the records neither receive nor send
            sent_same(old(self).sent_io(), self.sent_io()), recvd_same(old(self).recvd_io(), self.recvd_io()), // [A24] IOMatch at the step: nothing crossed
            // [N11] the application's request, named: the log gains a `Close`, or an `Abort` (LISTEN, SYN-SENT), or
            // nothing (the transmit half is closed already)
            grows_by(old(self).ghost_log(), self.ghost_log(), seq![old(self).close_rec()])
                || grows_by(old(self).ghost_log(), self.ghost_log(), seq![old(self).abort_rec()])
                || self.ghost_log() == old(self).ghost_log(),
    {
        let ghost l0 = self.gh.log@@; // [N10-3]
        proof { lemma_app_none(l0); }
        match self.state {
            // In the LISTEN state there is no established connection.
            State::Listen => { self.set_state(State::Closed); self.log_step(Ghost(old(self).abort_rec())); proof { lemma_app_one(l0, old(self).abort_rec()); } } // [N3] ⇒ Abort
            // In the SYN-SENT state the remote endpoint is not yet synchronized and, upon
            // receiving an RST, will abort the connection.
            State::SynSent => { self.set_state(State::Closed); self.log_step(Ghost(old(self).abort_rec())); proof { lemma_app_one(l0, old(self).abort_rec()); } } // [N3] ⇒ Abort
            // In the SYN-RECEIVED, ESTABLISHED and CLOSE-WAIT states the transmit half
            // of the connection is open, and needs to be explicitly closed with a FIN.
            // [fix TCP-10] In the SYN-RECEIVED state our SYN is not yet acknowledged: the FIN is queued
            // until it is, and the socket then moves to FIN-WAIT-1 (RFC 9293 §3.10.4).
            State::SynReceived => { self.close_pending = true; self.log_step(Ghost(old(self).close_rec())); proof { lemma_app_one(l0, old(self).close_rec()); } } // [N3] ⇒ Close
            State::Established => { self.set_state(State::FinWait1); self.log_step(Ghost(old(self).close_rec())); proof { lemma_app_one(l0, old(self).close_rec()); } } // [N3] ⇒ Close
            State::CloseWait => { self.set_state(State::LastAck); self.log_step(Ghost(old(self).close_rec())); proof { lemma_app_one(l0, old(self).close_rec()); } } // [N3] ⇒ Close
            // In the FIN-WAIT-1, FIN-WAIT-2, CLOSING, LAST-ACK, TIME-WAIT and CLOSED states,
            // the transmit half of the connection is already closed, and no further
            // action is needed.
            State::FinWait1
            | State::FinWait2
            | State::Closing
            | State::TimeWait
            | State::LastAck
            | State::Closed => (),
        }
    }

    /// Aborts the connection, if any.
    ///
    /// This function instantly closes the socket. One reset packet will be sent to the remote
    /// endpoint.
    ///
    /// In terms of the TCP state machine, the socket may be in any state and is moved to
    /// the `CLOSED` state.
    pub fn abort(&mut self)
        requires old(self).wf(), old(self).node_inv(), // [N2], [N3]
        ensures self.wf(), self.node_inv(),
            app_recs(old(self).ghost_log(), self.ghost_log()), // [N10-3] the records neither receive nor send
            sent_same(old(self).sent_io(), self.sent_io()), recvd_same(old(self).recvd_io(), self.recvd_io()), // [A24] IOMatch at the step: nothing crossed
            // [N11] the application's request, named: the log gains the `Abort`
            grows_by(old(self).ghost_log(), self.ghost_log(), seq![old(self).abort_rec()]),
    {
        let ghost l0 = self.gh.log@@; // [N10-3]
        proof { lemma_app_none(l0); }
        self.set_state(State::Closed);
        self.log_step(Ghost(old(self).abort_rec())); // [N3] ⇒ Abort
        proof { lemma_app_one(l0, old(self).abort_rec()); } // [N10-3]
    }

    /// Return whether the socket is passively listening for incoming connections.
    ///
    /// In terms of the TCP state machine, the socket must be in the `LISTEN` state.
    #[inline]
    pub fn is_listening(&self) -> bool {
        match self.state {
            State::Listen => true,
            _ => false,
        }
    }

    /// Return whether the socket is open.
    ///
    /// This function returns true if the socket will process incoming or dispatch outgoing
    /// packets. Note that this does not mean that it is possible to send or receive data through
    /// the socket; for that, use [can_send](#method.can_send) or [can_recv](#method.can_recv).
    ///
    /// In terms of the TCP state machine, the socket must not be in the `CLOSED`
    /// or `TIME-WAIT` states.
    #[inline]
    pub fn is_open(&self) -> (r: bool)
        ensures r == !(self.spec_state() == State::Closed || self.spec_state() == State::TimeWait), // [N3]
    {
        match self.state {
            State::Closed => false,
            State::TimeWait => false,
            _ => true,
        }
    }

    /// Return whether a connection is active.
    ///
    /// This function returns true if the socket is actively exchanging packets with
    /// a remote endpoint. Note that this does not mean that it is possible to send or receive
    /// data through the socket; for that, use [can_send](#method.can_send) or
    /// [can_recv](#method.can_recv).
    ///
    /// If a connection is established, [abort](#method.close) will send a reset to
    /// the remote endpoint.
    ///
    /// In terms of the TCP state machine, the socket must not be in the `CLOSED`, `TIME-WAIT`,
    /// or `LISTEN` state.
    #[inline]
    pub fn is_active(&self) -> bool {
        match self.state {
            State::Closed => false,
            State::TimeWait => false,
            State::Listen => false,
            _ => true,
        }
    }

    /// Return whether the transmit half of the full-duplex connection is open.
    ///
    /// This function returns true if it's possible to send data and have it arrive
    /// to the remote endpoint. However, it does not make any guarantees about the state
    /// of the transmit buffer, and even if it returns true, [send](#method.send) may
    /// not be able to enqueue any octets.
    ///
    /// In terms of the TCP state machine, the socket must be in the `ESTABLISHED` or
    /// `CLOSE-WAIT` state.
    #[inline]
    pub fn may_send(&self) -> (r: bool)
        ensures r == (self.spec_state() == State::Established || self.spec_state() == State::CloseWait), // [N3]
    {
        match self.state {
            State::Established => true,
            // In CLOSE-WAIT, the remote endpoint has closed our receive half of the connection
            // but we still can transmit indefinitely.
            State::CloseWait => true,
            _ => false,
        }
    }

    /// Return whether the receive half of the full-duplex connection is open.
    ///
    /// This function returns true if it's possible to receive data from the remote endpoint.
    /// It will return true while there is data in the receive buffer, and if there isn't,
    /// as long as the remote endpoint has not closed the connection.
    ///
    /// In terms of the TCP state machine, the socket must be in the `ESTABLISHED`,
    /// `FIN-WAIT-1`, or `FIN-WAIT-2` state, or have data in the receive buffer instead.
    #[inline]
    pub fn may_recv(&self) -> bool
        requires self.wf(), // [N2]
    {
        match self.state {
            State::Established => true,
            // In FIN-WAIT-1/2, we have closed our transmit half of the connection but
            // we still can receive indefinitely.
            State::FinWait1 | State::FinWait2 => true,
            // If we have something in the receive buffer, we can receive that.
            _ if self.can_recv() => true,
            _ => false,
        }
    }

    /// Check whether the transmit half of the full-duplex connection is open
    /// (see [may_send](#method.may_send)), and the transmit buffer is not full.
    #[inline]
    pub fn can_send(&self) -> bool
        requires self.wf(), // [N2]
    {
        if !self.may_send() {
            return false;
        }

        !self.tx_buffer.is_full()
    }

    /// Return the maximum number of bytes inside the recv buffer.
    #[inline]
    pub fn recv_capacity(&self) -> usize {
        self.rx_buffer.capacity()
    }

    /// Return the maximum number of bytes inside the transmit buffer.
    #[inline]
    pub fn send_capacity(&self) -> usize {
        self.tx_buffer.capacity()
    }

    /// Check whether the receive buffer is not empty.
    #[inline]
    pub fn can_recv(&self) -> (r: bool)
        ensures // [N11, query] something to read means the replay has received bytes past the read position
            self.node_inv() && r ==> self.ep().peer_syn && self.ep().consumed < self.ep().rcv_nxt,
    {
        !self.rx_buffer.is_empty()
    }

    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    fn send_impl<'b, F, R>(&'b mut self, f: F) -> (r: Result<R, SendError>)
    where
        F: FnOnce(&'b mut SocketBuffer<'a>) -> (usize, R),
        // [N2] `f` enqueues into the transmit buffer: it keeps the buffer well-formed and its capacity
        requires old(self).wf(),
            forall|b: &'b mut SocketBuffer<'a>| b.wf() ==> #[trigger] f.requires((b,)),
            forall|b: &'b mut SocketBuffer<'a>, x: (usize, R)| #[trigger] f.ensures((b,), x)
                ==> final(b).wf() && final(b).spec_capacity() == b.spec_capacity() && final(b).spec_len() >= b.spec_len(),
        ensures final(self).wf(), final(self).gh == old(self).gh, // [A24] the ghost state is untouched
    {
        if !self.may_send() {
            return Err(SendError::InvalidState);
        }

        let old_length = self.tx_buffer.len();
        let (size, result) = f(&mut self.tx_buffer);
        if size > 0 {
            // The connection might have been idle for a long time, and so remote_last_ts
            // would be far in the past. Unless we clear it here, we'll abort the connection
            // down over in dispatch() by erroneously detecting it as timed out.
            if old_length == 0 {
                self.remote_last_ts = None
            }

            // if remote win is zero and we go from having no data to some data pending to
            // send, start the zero window probe timer.
            if self.remote_win_len == 0 && self.timer.is_idle() {
                let delay = self.rtte.retransmission_timeout();
                tcp_trace!("starting zero-window-probe timer for t+{}", delay);

                // We don't have access to the current time here, so use Instant::ZERO instead.
                // this will cause the first ZWP to be sent immediately, but that's okay.
                self.timer.set_for_zero_window_probe(Instant::ZERO, delay);
            }

            #[cfg(any(test, feature = "verbose"))]
            tcp_trace!(
                "tx buffer: enqueueing {} octets (now {})",
                size,
                old_length + size
            );
        }
        Ok(result)
    }

    /// Call `f` with the largest contiguous slice of octets in the transmit buffer,
    /// and enqueue the amount of elements returned by `f`.
    ///
    /// This function returns `Err(Error::Illegal)` if the transmit half of
    /// the connection is not open; see [may_send](#method.may_send).
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub fn send<'b, F, R>(&'b mut self, f: F) -> Result<R, SendError>
    where
        F: FnOnce(&'b mut [u8]) -> (usize, R),
        // [N2, NG-app] the application's `f` takes any slice and returns at most its length (the
        // original asserts it in `enqueue_many_with`)
        requires old(self).wf(), forall|s: &'b mut [u8]| #[trigger] f.requires((s,)),
            forall|s: &'b mut [u8], x: (usize, R)| #[trigger] f.ensures((s,), x) ==> x.0 <= s@.len(),
        ensures final(self).wf(),
            // [A24] no network I/O. Not a step: the application's closure writes (reads) the buffer, which the log
            // does not record, so `node_inv` is not kept, and the run model has no such call
            sent_same(old(self).sent_io(), final(self).sent_io()), recvd_same(old(self).recvd_io(), final(self).recvd_io()),
    {
        self.send_impl(|tx_buffer: &'b mut SocketBuffer<'a>| -> (x: (usize, R))
            requires old(tx_buffer).wf(), // [N2] the closure's contract
            ensures final(tx_buffer).wf(), final(tx_buffer).spec_capacity() == old(tx_buffer).spec_capacity(),
                final(tx_buffer).spec_len() >= old(tx_buffer).spec_len(),
        { tx_buffer.enqueue_many_with(f) })
    }

    /// Enqueue a sequence of octets to be sent, and fill it from a slice.
    ///
    /// This function returns the amount of octets actually enqueued, which is limited
    /// by the amount of free space in the transmit buffer; down to zero.
    ///
    /// See also [send](#method.send).
    pub fn send_slice(&mut self, data: &[u8]) -> (r: Result<usize, SendError>) // [N10-3] the result named, for the contract
        requires old(self).wf(), old(self).node_inv(), // [N2], [N3]
        ensures self.wf(), self.node_inv(),
            app_recs(old(self).ghost_log(), self.ghost_log()), // [N10-3] the records neither receive nor send
            sent_same(old(self).sent_io(), self.sent_io()), recvd_same(old(self).recvd_io(), self.recvd_io()), // [A24] IOMatch at the step: nothing crossed
            // [N10-3] the application's input: the record is the `Write` of the bytes taken
            r matches Ok(n) ==> exists|w: Rec| #[trigger] grows_by(old(self).ghost_log(), self.ghost_log(), seq![w])
                && w.step == (Step::Write { bytes: data@.subrange(0, n as int) }),
    {
        let ghost l0 = self.gh.log@@; // [N10-3]
        proof { lemma_app_none(l0); }
        // [port, T3] The original passes `send_impl` the closure
        // `|tx_buffer| { let size = tx_buffer.enqueue_slice(data); (size, size) }`. `send_impl` lends
        // the transmit buffer to its closure for the socket's whole borrow, after which the proof
        // cannot read it; `send_impl`'s body with that closure inlined, as `recv_slice` does with
        // `recv_impl` (its `cfg(verbose)` trace omitted, as it is compiled out).
        if !self.may_send() {
            return Err(SendError::InvalidState);
        }

        let old_length = self.tx_buffer.len();
        let size = self.tx_buffer.enqueue_slice(data);
        if size > 0 {
            // The connection might have been idle for a long time, and so remote_last_ts
            // would be far in the past. Unless we clear it here, we'll abort the connection
            // down over in dispatch() by erroneously detecting it as timed out.
            if old_length == 0 {
                self.remote_last_ts = None
            }

            // if remote win is zero and we go from having no data to some data pending to
            // send, start the zero window probe timer.
            if self.remote_win_len == 0 && self.timer.is_idle() {
                let delay = self.rtte.retransmission_timeout();
                tcp_trace!("starting zero-window-probe timer for t+{}", delay);

                // We don't have access to the current time here, so use Instant::ZERO instead.
                // this will cause the first ZWP to be sent immediately, but that's okay.
                self.timer.set_for_zero_window_probe(Instant::ZERO, delay);
            }
        }
        proof { // [N3] what was written follows what is not yet acknowledged
            crate::protocol::Tcp::view::lemma_unacked_write(old(self).ep(), data@.subrange(0, size as int));
        }
        self.log_step(Ghost(old(self).write_rec(data@.subrange(0, size as int)))); // [N3] ⇒ Write
        proof { // [N10-3]
            lemma_app_one(l0, old(self).write_rec(data@.subrange(0, size as int)));
            assert(grows_by(old(self).ghost_log(), self.ghost_log(), seq![old(self).write_rec(data@.subrange(0, size as int))]));
        }
        Ok(size)
    }

    fn recv_error_check(&mut self) -> (r: Result<(), RecvError>)
        requires old(self).wf(), // [N2]
        ensures *self == *old(self),
    {
        // We may have received some data inside the initial SYN, but until the connection
        // is fully open we must not dequeue any data, as it may be overwritten by e.g.
        // another (stale) SYN. (We do not support TCP Fast Open.)
        if !self.may_recv() {
            if self.rx_fin_received {
                return Err(RecvError::Finished);
            }
            return Err(RecvError::InvalidState);
        }

        Ok(())
    }

    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    fn recv_impl<'b, F, R>(&'b mut self, f: F) -> (r: Result<R, RecvError>)
    where
        F: FnOnce(&'b mut SocketBuffer<'a>) -> (usize, R),
        // [N2] `f` dequeues `x.0` octets from the receive buffer and nothing else
        requires old(self).wf(),
            forall|b: &'b mut SocketBuffer<'a>| b.wf() ==> #[trigger] f.requires((b,)),
            forall|b: &'b mut SocketBuffer<'a>, x: (usize, R)| #[trigger] f.ensures((b,), x)
                ==> final(b).wf() && final(b).spec_capacity() == b.spec_capacity()
                    && x.0 <= b.spec_len() && final(b).spec_len() == b.spec_len() - x.0,
        ensures final(self).wf(), final(self).gh == old(self).gh, // [A24] the ghost state is untouched
    {
        self.recv_error_check()?;

        let _old_length = self.rx_buffer.len();
        let (size, result) = f(&mut self.rx_buffer);
        proof { lemma_wrap32_shift(self.remote_seq_no.0 as int, size as int, _old_length - size); } // [N2]
        self.remote_seq_no += size;
        if size > 0 {
            #[cfg(any(test, feature = "verbose"))]
            tcp_trace!(
                "rx buffer: dequeueing {} octets (now {})",
                size,
                _old_length - size
            );
        }
        Ok(result)
    }

    /// Call `f` with the largest contiguous slice of octets in the receive buffer,
    /// and dequeue the amount of elements returned by `f`.
    ///
    /// This function errors if the receive half of the connection is not open.
    ///
    /// If the receive half has been gracefully closed (with a FIN packet), `Err(Error::Finished)`
    /// is returned. In this case, the previously received data is guaranteed to be complete.
    ///
    /// In all other cases, `Err(Error::Illegal)` is returned and previously received data (if any)
    /// may be incomplete (truncated).
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub fn recv<'b, F, R>(&'b mut self, f: F) -> Result<R, RecvError>
    where
        F: FnOnce(&'b mut [u8]) -> (usize, R),
        // [N2, NG-app] as for `send`
        requires old(self).wf(), forall|s: &'b mut [u8]| #[trigger] f.requires((s,)),
            forall|s: &'b mut [u8], x: (usize, R)| #[trigger] f.ensures((s,), x) ==> x.0 <= s@.len(),
        ensures final(self).wf(),
            // [A24] no network I/O. Not a step: the application's closure writes (reads) the buffer, which the log
            // does not record, so `node_inv` is not kept, and the run model has no such call
            sent_same(old(self).sent_io(), final(self).sent_io()), recvd_same(old(self).recvd_io(), final(self).recvd_io()),
    {
        self.recv_impl(|rx_buffer: &'b mut SocketBuffer<'a>| -> (x: (usize, R))
            requires old(rx_buffer).wf(), // [N2] the closure's contract
            ensures final(rx_buffer).wf(), final(rx_buffer).spec_capacity() == old(rx_buffer).spec_capacity(),
                x.0 <= old(rx_buffer).spec_len(), final(rx_buffer).spec_len() == old(rx_buffer).spec_len() - x.0,
        { rx_buffer.dequeue_many_with(f) })
    }

    /// Dequeue a sequence of received octets, and fill a slice from it.
    ///
    /// This function returns the amount of octets actually dequeued, which is limited
    /// by the amount of occupied space in the receive buffer; down to zero.
    ///
    /// See also [recv](#method.recv).
    pub fn recv_slice(&mut self, data: &mut [u8]) -> (r: Result<usize, RecvError>)
        requires old(self).wf(), old(self).node_inv(), // [N2], [N3]
        ensures self.wf(), self.node_inv(),
            r matches Ok(n) ==> data@.subrange(0, n as int) == range(old(self).ep().rcvd, old(self).ep().consumed, n as nat), // [N3]
            app_recs(old(self).ghost_log(), self.ghost_log()), // [N10-3] the records neither receive nor send
            sent_same(old(self).sent_io(), self.sent_io()), recvd_same(old(self).recvd_io(), self.recvd_io()), // [A24] IOMatch at the step: nothing crossed
            // [N10-3] the application's output: the record is the `Read` of the bytes handed out
            r matches Ok(n) ==> exists|w: Rec| #[trigger] grows_by(old(self).ghost_log(), self.ghost_log(), seq![w])
                && w.step == (Step::Read { n: n as nat, bytes: data@.subrange(0, n as int) }),
    {
        let ghost l0 = self.gh.log@@; // [N10-3]
        proof { lemma_app_none(l0); }
        // [port, T3] The original passes `recv_impl` a closure that dequeues into the captured
        // `&mut data`, which a Verus closure may not capture mutably; `recv_impl`'s body with that
        // closure inlined (its `cfg(verbose)` trace omitted, as it is compiled out).
        self.recv_error_check()?;
        proof { self.rx_buffer.lemma_len_bound(); }
        let size = self.rx_buffer.dequeue_slice(data);
        proof { lemma_wrap32_shift(self.remote_seq_no.0 as int, size as int, self.rx_buffer.spec_len() as int); }
        self.remote_seq_no += size;
        proof { // [N3] RCV.NXT stays; the application's read moves the start of the unread range
            let e = old(self).ep();
            crate::protocol::Tcp::view::lemma_range_skip(e.rcvd, e.consumed, old(self).rx_buffer.spec_len(), size as nat);
            if e.peer_syn {
                lemma_wrapm_add(self.gh.irs@ + 1 + e.consumed + (if e.peer_fin.is_some() { 1int } else { 0int }), size as int);
                assert forall|k: nat| #[trigger] self.assembler.spec_has(k as int) implies
                    k < old(self).rx_buffer.spec_capacity() - old(self).rx_buffer.spec_len() by {
                    self.assembler.lemma_has_below_extent(k as int);
                }
            }
        }
        self.log_step(Ghost(old(self).read_rec(size as nat))); // [N3] ⇒ Read
        proof { // [N10-3]
            lemma_app_one(l0, old(self).read_rec(size as nat));
            assert(grows_by(old(self).ghost_log(), self.ghost_log(), seq![old(self).read_rec(size as nat)]));
            assert(data@.subrange(0, size as int) =~= range(old(self).ep().rcvd, old(self).ep().consumed, size as nat));
            assert(old(self).read_rec(size as nat).step == (Step::Read { n: size as nat, bytes: data@.subrange(0, size as int) }));
        }
        Ok(size)
    }

    /// Peek at a sequence of received octets without removing them from
    /// the receive buffer, and return a pointer to it.
    ///
    /// This function otherwise behaves identically to [recv](#method.recv).
    pub fn peek(&mut self, size: usize) -> (r: Result<&[u8], RecvError>)
        requires old(self).wf(), // [N2]
        ensures *self == *old(self), // [N3] a stutter
            // [N11, query] what is shown is the replay's: the received bytes from the application's read position
            old(self).node_inv() ==> (r matches Ok(b) ==> b@ == range(old(self).ep().rcvd, old(self).ep().consumed, b@.len())),
    {
        proof { if self.node_inv() { self.lemma_rx_window(); } }
        self.recv_error_check()?;

        let buffer = self.rx_buffer.get_allocated(0, size);
        if !buffer.is_empty() {
            #[cfg(any(test, feature = "verbose"))]
            tcp_trace!("rx buffer: peeking at {} octets", buffer.len());
        }
        proof { if old(self).node_inv() { assert(buffer@ =~= range(old(self).ep().rcvd, old(self).ep().consumed, buffer@.len())); } }
        Ok(buffer)
    }

    /// Peek at a sequence of received octets without removing them from
    /// the receive buffer, and fill a slice from it.
    ///
    /// This function otherwise behaves identically to [recv_slice](#method.recv_slice).
    pub fn peek_slice(&mut self, data: &mut [u8]) -> (r: Result<usize, RecvError>)
        requires old(self).wf(), // [contract audit, 2026-10-31] was `old(data)@.len() <= isize::MAX`: `read_allocated` needs only its offset bounded
        ensures self.wf(), *self == *old(self), // [N3] a stutter
            // [N11, query] what is copied out is the replay's: the received bytes from the application's read position
            old(self).node_inv() ==> (r matches Ok(n) ==> data@.subrange(0, n as int) == range(old(self).ep().rcvd, old(self).ep().consumed, n as nat)),
    {
        proof { if self.node_inv() { self.lemma_rx_window(); } }
        let n = self.rx_buffer.read_allocated(0, data);
        proof { if old(self).node_inv() { assert(data@.subrange(0, n as int) =~= range(old(self).ep().rcvd, old(self).ep().consumed, n as nat)); } }
        Ok(n)
    }

    /// [N11] The receive buffer is the replay's received bytes from the read position, as many as it holds (`tie_rcvd`;
    /// before the peer's SYN it is empty, `tie_peer_syn`).
    proof fn lemma_rx_window(&self)
        requires self.node_inv(),
        ensures self.rx_buffer.spec_content() =~= range(self.ep().rcvd, self.ep().consumed, self.rx_buffer.spec_len()),
            self.rx_buffer.spec_content().len() == self.rx_buffer.spec_len(),
    {
    }

    /// Return the amount of octets queued in the transmit buffer.
    ///
    /// Note that the Berkeley sockets interface does not have an equivalent of this API.
    pub fn send_queue(&self) -> (r: usize)
        ensures // [N11, query] while the connection is open: the bytes written and not yet acknowledged, in the replay
            self.node_inv() && open_of(self.spec_state()) == Open::Active ==> r == unacked(self.ep()).len(),
    {
        self.tx_buffer.len()
    }

    /// Number of octets transmitted but not yet ACKed.
    fn flight_size(&self) -> (r: usize)
        requires 0 <= wrap32(self.remote_last_seq.0 - self.local_seq_no.0), // [N2] (what it reads; `process` calls it mid-update)
        ensures r == wrap32(self.remote_last_seq.0 - self.local_seq_no.0),
    {
        self.remote_last_seq - self.local_seq_no
    }

    fn cwnd_remaining(&self) -> usize
        requires self.wf(), // [N2]
    {
        self.congestion_controller
            .inner()
            .window()
            .saturating_sub(self.flight_size())
    }

    /// Return the amount of octets queued in the receive buffer. This value can be larger than
    /// the slice read by the next `recv` or `peek` call because it includes all queued octets,
    /// and not only the octets that may be returned as a contiguous slice.
    ///
    /// Note that the Berkeley sockets interface does not have an equivalent of this API.
    pub fn recv_queue(&self) -> (r: usize)
        ensures // [N11, query] the received bytes the application has not read: all of them while the socket is not
            // CLOSED, at most that after (a reset discards the buffer); none before the peer's SYN
            self.node_inv() ==> (if self.ep().peer_syn { self.ep().consumed + r <= self.ep().rcv_nxt
                && (self.spec_state() != State::Closed ==> self.ep().consumed + r == self.ep().rcv_nxt) } else { r == 0 }),
    {
        self.rx_buffer.len()
    }

    fn set_state(&mut self, state: State)
        ensures old(self).wf_core() ==> self.wf_core(), self.spec_state() == state, self.rwin_ok() == old(self).rwin_ok(), // [N2]
            self.timer == old(self).timer,
            self.rtte == old(self).rtte,
            self.assembler == old(self).assembler,
            self.rx_buffer == old(self).rx_buffer,
            self.rx_fin_received == old(self).rx_fin_received,
            self.close_pending == old(self).close_pending, // [fix TCP-10]
            self.tx_buffer == old(self).tx_buffer,
            self.timeout == old(self).timeout,
            self.keep_alive == old(self).keep_alive,
            self.hop_limit == old(self).hop_limit,
            self.listen_endpoint == old(self).listen_endpoint,
            self.tuple == old(self).tuple,
            self.local_seq_no == old(self).local_seq_no,
            self.remote_seq_no == old(self).remote_seq_no,
            self.remote_last_seq == old(self).remote_last_seq,
            self.remote_max_seq == old(self).remote_max_seq, // [fix TCP-13]
            self.remote_last_ack == old(self).remote_last_ack,
            self.remote_last_win == old(self).remote_last_win,
            self.remote_win_shift == old(self).remote_win_shift,
            self.remote_win_len == old(self).remote_win_len,
            self.remote_win_scale == old(self).remote_win_scale,
            self.remote_has_sack == old(self).remote_has_sack,
            self.remote_mss == old(self).remote_mss,
            self.remote_last_ts == old(self).remote_last_ts,
            self.local_rx_last_seq == old(self).local_rx_last_seq,
            self.local_rx_last_ack == old(self).local_rx_last_ack,
            self.local_rx_dup_acks == old(self).local_rx_dup_acks,
            self.pending_fast_retransmit == old(self).pending_fast_retransmit,
            self.ack_delay == old(self).ack_delay,
            self.ack_delay_timer == old(self).ack_delay_timer,
            self.challenge_ack_timer == old(self).challenge_ack_timer,
            self.nagle == old(self).nagle,
            self.congestion_controller == old(self).congestion_controller,
            self.tsval_generator == old(self).tsval_generator,
            self.gh == old(self).gh, // [N3]
    {
        if self.state != state {
            tcp_trace!("state={}=>{}", self.state, state);
        }

        self.state = state;

        #[cfg(feature = "async")]
        {
            // Wake all tasks waiting. Even if we haven't received/sent data, this
            // is needed because return values of functions may change depending on the state.
            // For example, a pending read has to fail with an error if the socket is closed.
            self.rx_waker.wake();
            self.tx_waker.wake();
        }
    }

    pub(crate) fn reply(ip_repr: &IpRepr, repr: &TcpRepr) -> (r: (IpRepr, TcpRepr<'static>))
        ensures r.1.payload@.len() == 0, // [N2]
            r.1.control == TcpControl::None, // [N3]
    {
        let reply_repr = TcpRepr {
            src_port: repr.dst_port,
            dst_port: repr.src_port,
            control: TcpControl::None,
            seq_number: TcpSeqNumber(0),
            ack_number: None,
            window_len: 0,
            window_scale: None,
            max_seg_size: None,
            sack_permitted: false,
            sack_ranges: [None, None, None],
            timestamp: None,
            payload: &[],
        };
        let ip_reply_repr = IpRepr::new(
            ip_repr.dst_addr(),
            ip_repr.src_addr(),
            IpProtocol::Tcp,
            reply_repr.buffer_len(),
            64,
        );
        (ip_reply_repr, reply_repr)
    }

    pub(crate) fn rst_reply(ip_repr: &IpRepr, repr: &TcpRepr) -> (r: (IpRepr, TcpRepr<'static>))
        requires repr_ok(repr), repr.control != TcpControl::Rst, // [N2] the original `debug_assert!`s the second
        ensures r.1.control == TcpControl::Rst, // [N3]
    {
        debug_assert!(repr.control != TcpControl::Rst);

        let (ip_reply_repr, mut reply_repr) = Self::reply(ip_repr, repr);

        // See https://www.snellman.net/blog/archive/2016-02-01-tcp-rst/ for explanation
        // of why we sometimes send an RST and sometimes an RST|ACK
        reply_repr.control = TcpControl::Rst;
        reply_repr.seq_number = repr.ack_number.unwrap_or_default();
        if repr.control == TcpControl::Syn && repr.ack_number.is_none() {
            reply_repr.ack_number = Some(repr.seq_number + repr.segment_len());
        }

        (ip_reply_repr, reply_repr)
    }

    fn ack_reply(&mut self, ip_repr: &IpRepr, repr: &TcpRepr) -> (r: (IpRepr, TcpRepr<'static>))
        requires old(self).wf_core(), old(self).rx_fin_received ==> post_fin(old(self).state), // [N2] (not the window relation: `process` calls it to restore that)
            old(self).state != State::Listen, // [fix TCP-07]
            old(self).state == State::SynSent ==> old(self).rx_buffer.spec_len() == 0, // [fix TCP-05, TCP-06]
        ensures self.wf(),
            // [N3] an empty ACK of RCV.NXT; only what was advertised is recorded
            *self == (Socket { remote_last_ack: self.remote_last_ack, remote_last_win: self.remote_last_win, ..*old(self) }),
            r.1.control == TcpControl::None && r.1.payload@.len() == 0,
            r.1.ack_number == Some(TcpSeqNumber(wrap32(self.remote_seq_no.0 + self.rx_buffer.spec_len()))),
    {
        let (mut ip_reply_repr, mut reply_repr) = Self::reply(ip_repr, repr);
        reply_repr.timestamp = repr
            .timestamp
            .and_then(|tcp_ts| tcp_ts.generate_reply(self.tsval_generator));

        // From RFC 793:
        // [...] an empty acknowledgment segment containing the current send-sequence number
        // and an acknowledgment indicating the next sequence number expected
        // to be received.
        reply_repr.seq_number = self.remote_last_seq;
        reply_repr.ack_number = Some(self.remote_seq_no + self.rx_buffer.len());
        self.remote_last_ack = reply_repr.ack_number;

        // From RFC 1323:
        // The window field [...] of every outgoing segment, with the exception of SYN
        // segments, is right-shifted by [advertised scale value] bits[...]
        reply_repr.window_len = self.scaled_window();
        self.remote_last_win = reply_repr.window_len;
        proof { // [N2] the window just advertised starts at RCV.NXT, so the receive-window relation holds
            let (w, sh) = (self.remote_last_win as usize, self.remote_win_shift as usize);
            assert(w << sh <= 2147450880usize) by (bit_vector) requires w <= 65535usize, sh <= 15usize;
            lemma_wrap32_add_sub(wrap32(self.remote_seq_no.0 + self.rx_buffer.spec_len()) as int, (w << sh) as int);
        }

        // If the remote supports selective acknowledgement, add the option to the outgoing
        // segment.
        if self.remote_has_sack {
            net_debug!("sending sACK option with current assembler ranges");

            // RFC 2018: The first SACK block (i.e., the one immediately following the kind and
            // length fields in the option) MUST specify the contiguous block of data containing
            // the segment which triggered this ACK, unless that segment advanced the
            // Acknowledgment Number field in the header.
            reply_repr.sack_ranges[0] = None;

            let ack = reply_repr.ack_number.unwrap_or(TcpSeqNumber(0));

            if let Some(last_seg_seq) = self.local_rx_last_seq {
                // [port, T3] `self.assembler.iter_data().map(|(left, right)| (ack + left, ack + right))
                // .find(|&(left, right)| left <= last_seg_seq && right >= last_seg_seq)
                // .map(|(left, right)| (left.0 as u32, right.0 as u32))` as a loop over the contigs
                let mut found = None;
                let mut i = 0;
                while i < ASSEMBLER_MAX_SEGMENT_COUNT
                    invariant self.wf(), i <= ASSEMBLER_MAX_SEGMENT_COUNT,
                    decreases ASSEMBLER_MAX_SEGMENT_COUNT - i,
                {
                    if let Some((left, right)) = self.assembler.data_range(i) {
                        let (left, right) = (ack + left, ack + right);
                        if left <= last_seg_seq && right >= last_seg_seq {
                            found = Some((left.0 as u32, right.0 as u32));
                            break;
                        }
                    }
                    i += 1;
                }
                reply_repr.sack_ranges[0] = found;
            }

            if reply_repr.sack_ranges[0].is_none() {
                // The matching segment was removed from the assembler, meaning the acknowledgement
                // number has advanced, or there was no previous sACK.
                //
                // While the RFC says we SHOULD keep a list of reported sACK ranges, and iterate
                // through those, that is currently infeasible. Instead, we offer the range with
                // the lowest sequence number (if one exists) to hint at what segments would
                // most quickly advance the acknowledgement number.
                // [port, T3] `self.assembler.iter_data().map(|(left, right)| (ack + left, ack + right))
                // .next().map(|(left, right)| (left.0 as u32, right.0 as u32))` as a loop
                let mut first = None;
                let mut i = 0;
                while i < ASSEMBLER_MAX_SEGMENT_COUNT
                    invariant self.wf(), i <= ASSEMBLER_MAX_SEGMENT_COUNT,
                    decreases ASSEMBLER_MAX_SEGMENT_COUNT - i,
                {
                    if let Some((left, right)) = self.assembler.data_range(i) {
                        let (left, right) = (ack + left, ack + right);
                        first = Some((left.0 as u32, right.0 as u32));
                        break;
                    }
                    i += 1;
                }
                reply_repr.sack_ranges[0] = first;
            }
        }

        // Since the sACK option may have changed the length of the payload, update that.
        ip_reply_repr.set_payload_len(reply_repr.buffer_len());
        (ip_reply_repr, reply_repr)
    }

    fn challenge_ack_reply(
        &mut self,
        cx: &mut Context,
        ip_repr: &IpRepr,
        repr: &TcpRepr,
    ) -> (r: Option<(IpRepr, TcpRepr<'static>)>)
        requires old(self).wf(), ctx_ok(cx), // [N2]
            old(self).state != State::Listen, // [fix TCP-07] (`ack_reply`)
        ensures self.wf(), *cx == *old(cx),
            // [N3]
            *self == (Socket { remote_last_ack: self.remote_last_ack, remote_last_win: self.remote_last_win,
                challenge_ack_timer: self.challenge_ack_timer, ..*old(self) }),
            r matches Some(p) ==> p.1.control == TcpControl::None && p.1.payload@.len() == 0
                && p.1.ack_number == Some(TcpSeqNumber(wrap32(self.remote_seq_no.0 + self.rx_buffer.spec_len()))),
    {
        if cx.now() < self.challenge_ack_timer {
            return None;
        }

        // Rate-limit to 1 per second max.
        self.challenge_ack_timer = cx.now() + Duration::from_secs(1);

        Some(self.ack_reply(ip_repr, repr))
    }

    /// [N2] The spec mirror of `accepts`; `process` requires it (the original `debug_assert!`s it).
    pub(crate) closed spec fn spec_accepts(&self, ip_repr: &IpRepr, repr: &TcpRepr) -> bool {
        &&& self.state != State::Closed
        &&& !(self.state == State::Listen && (repr.ack_number.is_some() || repr.control == TcpControl::Rst))
        &&& match self.tuple {
            Some(tuple) => ip_repr.dst_addr == tuple.local.addr && repr.dst_port == tuple.local.port
                && ip_repr.src_addr == tuple.remote.addr && repr.src_port == tuple.remote.port,
            None => (match self.listen_endpoint.addr { Some(addr) => ip_repr.dst_addr == addr, None => true })
                && repr.dst_port != 0 && repr.dst_port == self.listen_endpoint.port,
        }
    }

    pub(crate) fn accepts(&self, _cx: &mut Context, ip_repr: &IpRepr, repr: &TcpRepr) -> (r: bool)
        ensures r == self.spec_accepts(ip_repr, repr), *_cx == *old(_cx), // [N2]
    {
        if self.state == State::Closed {
            return false;
        }

        // If we're still listening for SYNs and the packet has an ACK or a RST,
        // it cannot be destined to this socket, but another one may well listen
        // on the same local endpoint.
        if self.state == State::Listen
            && (repr.ack_number.is_some() || repr.control == TcpControl::Rst)
        {
            return false;
        }

        if let Some(tuple) = &self.tuple {
            // Reject packets not matching the 4-tuple
            ip_repr.dst_addr() == tuple.local.addr
                && repr.dst_port == tuple.local.port
                && ip_repr.src_addr() == tuple.remote.addr
                && repr.src_port == tuple.remote.port
        } else {
            // We're listening, reject packets not matching the listen endpoint.
            let addr_ok = match self.listen_endpoint.addr {
                Some(addr) => ip_repr.dst_addr() == addr,
                None => true,
            };
            addr_ok && repr.dst_port != 0 && repr.dst_port == self.listen_endpoint.port
        }
    }

    // [port, NT7] `process` is split at its own top-level statement boundaries into five private
    // helpers (`process_check_ack`, `process_check_window`, `process_update_state`,
    // `process_update_remote`, `process_payload`); no statement changed, and an early `return r`
    // inside the first three is `return Err(r)`, which `process` returns. Verus checks a body as one
    // query, and the 700-line original did not converge (port-audit.md §5.12).
    #[verifier::rlimit(60)] // [N3] passes at 30
    // [A24] its own solver: with the I/O records it sits near its limit, and the queries verified before it in the
    // module's solver tipped it over twice (coupling.md §13.4)
    #[verifier::spinoff_prover]
    pub(crate) fn process(
        &mut self,
        cx: &mut Context,
        ip_repr: &IpRepr,
        repr: &TcpRepr,
    ) -> (r: Option<(IpRepr, TcpRepr<'static>)>) // [N10-3] the result named, for the contract
        requires old(self).wf(), ctx_ok(old(cx)), repr_ok(repr), old(self).spec_accepts(ip_repr, repr), // [N2]
            old(self).node_inv(), old(self).log_now() <= old(cx).now.micros, // [N3], NG-clock
            // [N3] NG-peer is gone: [fix TCP-10, TCP-13, TCP-14, TCP-09] (failure-log #10, #13 to #15)
        ensures self.wf(), ctx_ok(cx), self.node_inv(), // [N3]
            // [N10-3] IOMatch: the log grows by this call's records; those that consume a segment consume the
            // one received (and one does); the reply returned for the interface to send is exactly what they
            // add as a `Send`
            // [§8.6] and, against the log in the library's words: the send record's gain, read as segments, is those
            // `Send`s (`sent_equal`); every receipt the log gained reads the segment handed in (`recvd_among`)
            exists|rs: Seq<Rec>| #[trigger] grows_by(old(self).ghost_log(), self.ghost_log(), rs)
                && consumes_seg(rs, old(self).in_seg(*repr)) && rec_sends(rs) == self.reply_sends(r)
                && sent_equal(old(self).sent_io(), self.sent_io(), io_seg(), rec_sends(rs)),
            recvd_among(old(self).recvd_io(), self.recvd_io(), old(self).ghost_log().len() as int, self.ghost_log(), rx_reads()),
            // [A24] IOMatch at the step: the send record gains the reply returned, the receive record the segment
            // handed in, each as it crossed (`sent_gains`, `recvd_gains`)
            self.process_io(*old(self), *ip_repr, *repr, r),
    {
        hide(Socket::node_inv); hide(Socket::replay_fields_inv); hide(Socket::code_inv); // [N3] the coupling goes through the lemmas
        hide(Socket::drop_frame); hide(Socket::reset_frame); // [N3]
        // (A24: `early_recs`, `ack_recs`, `data_recs` and `main_recs` are no longer hidden here: no term of this body or
        // of its callees' contracts reaches them, and in a spun-off solver the dead hides made Verus emit undeclared
        // fuel constants)
        hide(Socket::us_post); hide(Socket::ur_post); hide(Socket::pl_post); // [N3]
        hide(Socket::in_seg); // [N3]
        hide(Socket::tie_una); hide(Socket::tie_max_sent); hide(Socket::tie_out); hide(Socket::tie_snd_edge); // [N3]
        hide(Socket::process_io); // [A24] proved at each return by `lemma_process_cross`
        let ghost s0 = *self; // [N3]
        let ghost t = cx.now.micros as nat; // [N3]
        let (sent_syn, sent_fin) = match self.process_check_ack(cx, ip_repr, repr) { // [port, NT7]
            Ok(v) => v,
            Err(reply) => {
                let ghost s_e = *self; // [N10-3]
                self.log_early(Ghost(s0), Ghost(s0), Ghost(*repr), Ghost(reply), Ghost(t)); // [N3] ⇒ Ignore (+ Emit)
                proof { // [N10-3] the records the early path closed
                    let rs = choose|rs: Seq<Rec>| #[trigger] grows_by(s_e.gh.log@@, self.gh.log@@, rs) && consumes_seg(rs, s0.in_seg(*repr))
                        && rec_sends(rs) == self.reply_sends(reply);
                    assert(grows_by(old(self).ghost_log(), self.ghost_log(), rs));
                }
                proof { let s_x = *self; let out = self.reply_io(reply); let inp = s0.seg_io(*ip_repr, *repr); self.gh.sent.borrow_mut().cross(out); self.gh.recvd.borrow_mut().cross(inp); Self::lemma_process_cross(s0, s_x, *self, *ip_repr, *repr, reply); Self::lemma_process_log(s0, *self, *ip_repr, *repr, reply); } // [A24] the two wrappers: the reply crosses as it is handed to the interface, and the segment the call was handed
                return reply;
            },
        };
        let ghost s_ck = *self; // [N3]
        let (payload, payload_offset, window_start, segment_start, fin_fits) = match self.process_check_window(cx, ip_repr, repr) { // [port, NT7]
            Ok(v) => v,
            Err(reply) => {
                let ghost s_e = *self; // [N10-3]
                self.log_early(Ghost(s0), Ghost(s_ck), Ghost(*repr), Ghost(reply), Ghost(t)); // [N3] ⇒ Ignore (+ Emit)
                proof { // [N10-3] the records the early path closed
                    let rs = choose|rs: Seq<Rec>| #[trigger] grows_by(s_e.gh.log@@, self.gh.log@@, rs) && consumes_seg(rs, s0.in_seg(*repr))
                        && rec_sends(rs) == self.reply_sends(reply);
                    assert(grows_by(old(self).ghost_log(), self.ghost_log(), rs));
                }
                proof { let s_x = *self; let out = self.reply_io(reply); let inp = s0.seg_io(*ip_repr, *repr); self.gh.sent.borrow_mut().cross(out); self.gh.recvd.borrow_mut().cross(inp); Self::lemma_process_cross(s0, s_x, *self, *ip_repr, *repr, reply); Self::lemma_process_log(s0, *self, *ip_repr, *repr, reply); } // [A24] the two wrappers: the reply crosses as it is handed to the interface, and the segment the call was handed
                return reply;
            },
        };
        let ghost s_cw = *self; // [N3]
        let (ack_len, ack_all) = match self.process_update_state( // [port, NT7]
            cx, ip_repr, repr, sent_syn, sent_fin, window_start, segment_start, fin_fits,
        ) {
            Ok(v) => v,
            Err(reply) => {
                let ghost s_e = *self; // [N10-3]
                self.log_early(Ghost(s0), Ghost(s_cw), Ghost(*repr), Ghost(reply), Ghost(t)); // [N3] ⇒ Ignore, or ResetIn (+ Listen) (+ Emit)
                proof { // [N10-3] the records the early path closed
                    let rs = choose|rs: Seq<Rec>| #[trigger] grows_by(s_e.gh.log@@, self.gh.log@@, rs) && consumes_seg(rs, s0.in_seg(*repr))
                        && rec_sends(rs) == self.reply_sends(reply);
                    assert(grows_by(old(self).ghost_log(), self.ghost_log(), rs));
                }
                proof { let s_x = *self; let out = self.reply_io(reply); let inp = s0.seg_io(*ip_repr, *repr); self.gh.sent.borrow_mut().cross(out); self.gh.recvd.borrow_mut().cross(inp); Self::lemma_process_cross(s0, s_x, *self, *ip_repr, *repr, reply); Self::lemma_process_log(s0, *self, *ip_repr, *repr, reply); } // [A24] the two wrappers: the reply crosses as it is handed to the interface, and the segment the call was handed
                return reply;
            },
        };
        let ghost s_us = *self; // [N3]
        proof { s0.lemma_us_timer(s_cw, s_us, *repr, sent_syn, sent_fin, window_start, segment_start, ack_len); } // [N3]
        self.process_update_remote(cx, repr, ack_len, ack_all); // [port, NT7]
        let ghost s_ur = *self; // [N3]
        let r = self.process_payload(cx, ip_repr, repr, payload, payload_offset); // [port, NT7] (the result named, for the log)
        let ghost s_e = *self; // [N10-3]
        self.log_main(Ghost(s0), Ghost(s_cw), Ghost(s_us), Ghost(s_ur), Ghost(*repr), Ghost(sent_syn), Ghost(sent_fin),
            Ghost(window_start), Ghost(segment_start), Ghost(ack_len), Ghost(payload@), Ghost(payload_offset as int), Ghost(r),
            Ghost(t)); // [N3] ⇒ SynIn, AckIn, WndIn, DataIn, FinIn, Finish, Emit (those taken)
        proof { // [N10-3] the records the main path closed
            let rs = choose|rs: Seq<Rec>| #[trigger] grows_by(s_e.gh.log@@, self.gh.log@@, rs) && consumes_seg(rs, s0.in_seg(*repr))
                && rec_sends(rs) == self.reply_sends(r);
            assert(grows_by(old(self).ghost_log(), self.ghost_log(), rs));
        }
        proof { let s_x = *self; let out = self.reply_io(r); let inp = s0.seg_io(*ip_repr, *repr); self.gh.sent.borrow_mut().cross(out); self.gh.recvd.borrow_mut().cross(inp); Self::lemma_process_cross(s0, s_x, *self, *ip_repr, *repr, r); Self::lemma_process_log(s0, *self, *ip_repr, *repr, r); } // [A24] the two wrappers: the reply crosses as it is handed to the interface, and the segment the call was handed
        r
    }

    /// [port, NT7] `process`, part 1: the ACK acceptability check.
    fn process_check_ack(
        &mut self,
        cx: &mut Context,
        ip_repr: &IpRepr,
        repr: &TcpRepr,
    ) -> (r: Result<(bool, bool), Option<(IpRepr, TcpRepr<'static>)>>)
        requires old(self).wf(), ctx_ok(old(cx)), repr_ok(repr), old(self).spec_accepts(ip_repr, repr), // [N2]
        ensures self.wf(), ctx_ok(cx), self.io_kept(*old(self)), // [A24] no I/O here
            r matches Ok((sent_syn, sent_fin)) ==> {
                &&& *self == *old(self) && *cx == *old(cx)
                &&& sent_syn == (self.state == State::SynSent || self.state == State::SynReceived)
                &&& sent_fin == (self.state == State::FinWait1 || self.state == State::LastAck || self.state == State::Closing)
                &&& self.spec_ack_ok(repr, sent_syn, sent_fin)
                // [N3] past LISTEN and SYN-SENT a segment carries an ACK; of the SYN exactly, until it
                // is acknowledged
                &&& self.state != State::Listen && self.state != State::SynSent && repr.control != TcpControl::Rst
                        ==> repr.ack_number is Some
                &&& sent_syn && repr.control != TcpControl::Rst
                        ==> (repr.ack_number matches Some(a) ==> a.0 == wrap32(self.local_seq_no.0 + 1))
                &&& self.state == State::Listen ==> repr.ack_number is None
            },
            r matches Err(reply) ==> self.drop_frame(*old(self), reply), // [N3]
    {
        hide(wrap32); // [N2] the sequence arithmetic goes through the lemmas
        proof { lemma_wrap32_id(0); }
        debug_assert!(self.accepts(cx, ip_repr, repr));

        // Consider how much the sequence number space differs from the transmit buffer space.
        let (sent_syn, sent_fin) = match self.state {
            // In SYN-SENT or SYN-RECEIVED, we've just sent a SYN.
            State::SynSent | State::SynReceived => (true, false),
            // In FIN-WAIT-1, LAST-ACK, or CLOSING, we've just sent a FIN.
            State::FinWait1 | State::LastAck | State::Closing => (false, true),
            // In all other states we've already got acknowledgements for
            // all of the control flags we sent.
            _ => (false, false),
        };
        let control_len = (sent_syn as usize) + (sent_fin as usize);

        // Reject unacceptable acknowledgements.
        match (self.state, repr.control, repr.ack_number) {
            // An RST received in response to initial SYN is acceptable if it acknowledges
            // the initial SYN.
            (State::SynSent, TcpControl::Rst, None) => {
                net_debug!("unacceptable RST (expecting RST|ACK) in response to initial SYN");
                return Err(None); // [port, NT7]
            }
            (State::SynSent, TcpControl::Rst, Some(ack_number)) => {
                if ack_number != self.local_seq_no + 1 {
                    net_debug!("unacceptable RST|ACK in response to initial SYN");
                    return Err(None); // [port, NT7]
                }
            }
            // Any other RST need only have a valid sequence number.
            (_, TcpControl::Rst, _) => (),
            // The initial SYN cannot contain an acknowledgement.
            (State::Listen, _, None) => (),
            // This case is handled in `accepts()`.
            (State::Listen, _, Some(_)) => unreachable!(),
            // SYN|ACK in the SYN-SENT state must have the exact ACK number.
            (State::SynSent, TcpControl::Syn, Some(ack_number)) => {
                if ack_number != self.local_seq_no + 1 {
                    net_debug!("unacceptable SYN|ACK in response to initial SYN");
                    return Err(Some(Self::rst_reply(ip_repr, repr))); // [port, NT7]
                }
            }
            // TCP simultaneous open.
            // This is required by RFC 9293, which states "A TCP implementation MUST support
            // simultaneous open attempts (MUST-10)."
            (State::SynSent, TcpControl::Syn, None) => (),
            // ACKs in the SYN-SENT state are invalid.
            (State::SynSent, TcpControl::None, Some(ack_number)) => {
                // If the sequence number matches, ignore it instead of RSTing.
                // I'm not sure why, I think it may be a workaround for broken TCP
                // servers, or a defense against reordering. Either way, if Linux
                // does it, we do too.
                if ack_number == self.local_seq_no + 1 {
                    net_debug!(
                        "expecting a SYN|ACK, received an ACK with the right ack_number, ignoring."
                    );
                    return Err(None); // [port, NT7]
                }

                net_debug!(
                    "expecting a SYN|ACK, received an ACK with the wrong ack_number, sending RST."
                );
                return Err(Some(Self::rst_reply(ip_repr, repr))); // [port, NT7]
            }
            // Anything else in the SYN-SENT state is invalid.
            (State::SynSent, _, _) => {
                net_debug!("expecting a SYN|ACK");
                return Err(None); // [port, NT7]
            }
            // Every packet after the initial SYN must be an acknowledgement.
            (_, _, None) => {
                net_debug!("expecting an ACK");
                return Err(None); // [port, NT7]
            }
            // ACK in the SYN-RECEIVED state must have the exact ACK number, or we RST it.
            (State::SynReceived, _, Some(ack_number)) => {
                if ack_number != self.local_seq_no + 1 {
                    net_debug!("unacceptable ACK in response to SYN|ACK");
                    return Err(Some(Self::rst_reply(ip_repr, repr))); // [port, NT7]
                }
            }
            // Every acknowledgement must be for transmitted but unacknowledged data.
            (_, _, Some(ack_number)) => {
                let unacknowledged = self.tx_buffer.len() + control_len;

                // Acceptable ACK range (both inclusive)
                let mut ack_min = self.local_seq_no;
                let ack_max = self.local_seq_no + unacknowledged;

                // If we have sent a SYN, it MUST be acknowledged.
                if sent_syn {
                    ack_min += 1;
                }

                if ack_number < ack_min {
                    net_debug!(
                        "duplicate ACK ({} not in {}...{})",
                        ack_number,
                        ack_min,
                        ack_max
                    );
                    return Err(None); // [port, NT7]
                }

                if ack_number > ack_max {
                    net_debug!(
                        "unacceptable ACK ({} not in {}...{})",
                        ack_number,
                        ack_min,
                        ack_max
                    );
                    return Err(self.challenge_ack_reply(cx, ip_repr, repr)); // [port, NT7]
                }
                proof { // [N2] an acceptable ACK acknowledges at most what was sent
                    lemma_wrap32_id(self.local_seq_no.0 as int);
                    lemma_ack_len(self.local_seq_no.0, ack_number.0, (sent_syn as usize) as int, unacknowledged as int);
                }
            }
        }

        // [fix TCP-13] An ACK must not acknowledge data never sent: SEG.ACK =< SND.NXT, where SND.NXT
        // is taken as the highest sequence number sent so far (a retransmission timeout rewinds
        // `remote_last_seq`). RFC 9293 §3.10.7.3 answers it with a reset in SYN-SENT, §3.10.7.4
        // with a reset in SYN-RECEIVED and an ACK afterwards.
        if repr.control != TcpControl::Rst {
            if let Some(ack_number) = repr.ack_number {
                if ack_number > self.remote_max_seq {
                    net_debug!(
                        "unacceptable ACK ({} past the highest sequence number sent, {})",
                        ack_number,
                        self.remote_max_seq
                    );
                    if sent_syn {
                        return Err(Some(Self::rst_reply(ip_repr, repr))); // [port, NT7]
                    }
                    return Err(self.challenge_ack_reply(cx, ip_repr, repr)); // [port, NT7]
                }
            }
        }
        proof { lemma_wrap32_add_sub(self.local_seq_no.0 as int, 1); lemma_wrap32_id(self.local_seq_no.0 as int); } // [N2] ACK = ISS + 1
        Ok((sent_syn, sent_fin)) // [port, NT7]
    }

    /// [port, NT7] `process`, part 2: the segment acceptability test; the text it takes.
    fn process_check_window<'p>(
        &mut self,
        cx: &mut Context,
        ip_repr: &IpRepr,
        repr: &'p TcpRepr<'p>,
    ) -> (r: Result<(&'p [u8], usize, TcpSeqNumber, TcpSeqNumber, bool), Option<(IpRepr, TcpRepr<'static>)>>)
        requires old(self).wf(), ctx_ok(old(cx)), repr_ok(repr), // [N2]; [fix TCP-08] (was `ng_fin_edge`)
            old(self).state != State::Closed, // [N3] (`accepts`)
        ensures self.wf(), ctx_ok(cx), self.io_kept(*old(self)), // [A24] no I/O here
            r matches Ok((payload, payload_offset, window_start, segment_start, fin_fits)) ==> {
                &&& *cx == *old(cx)
                &&& fin_fits == old(self).fin_fits(*repr) // [fix TCP-09]
                &&& *self == (Socket { local_rx_last_seq: self.local_rx_last_seq, ..*old(self) })
                &&& payload@.len() > 0 ==> self.state != State::Listen && self.state != State::SynSent
                        && !self.rx_fin_received // [fix TCP-14]
                        && 0 <= self.rcv_wnd() && payload_offset + payload@.len() <= self.rcv_wnd()
                // [N3] the text taken is the segment's from the overlap's start, at that offset past RCV.NXT
                &&& window_start == TcpSeqNumber(wrap32(old(self).remote_seq_no.0 + old(self).rx_buffer.spec_len()))
                &&& segment_start == repr.seq_number
                // the overlap ends at the window's or the segment's end, whichever comes first
                // ([fix TCP-14] in the states after the peer's FIN no text is taken)
                &&& old(self).state != State::Listen && old(self).state != State::SynSent
                        && !old(self).rx_fin_received ==> {
                    let we = old(self).win_end(); // [fix TCP-06, TCP-08] the window as `process` tests it
                    let se = wrap32(segment_start.0 + repr.payload@.len());
                    let os = if wrap32(window_start.0 - segment_start.0) > 0 { window_start } else { segment_start };
                    let oe = if wrap32(we - se) < 0 { we } else { se };
                    payload@.len() == wrap32(oe - segment_start.0) - wrap32(os.0 - segment_start.0)
                }
                &&& payload@.len() > 0 ==> {
                    let os = if wrap32(window_start.0 - segment_start.0) > 0 { window_start } else { segment_start };
                    &&& payload_offset == wrap32(os.0 - window_start.0)
                    &&& 0 <= wrap32(os.0 - segment_start.0)
                    &&& wrap32(os.0 - segment_start.0) + payload@.len() <= repr.payload@.len()
                    &&& payload@ =~= repr.payload@.subrange(wrap32(os.0 - segment_start.0) as int,
                            wrap32(os.0 - segment_start.0) + payload@.len())
                }
            },
            r matches Err(reply) ==> self.drop_frame(*old(self), reply), // [N3] (TIME-WAIT restarts its timer)
    {
        hide(wrap32); // [N2]
        proof { lemma_wrap32_id(0); }
        let window_start = self.remote_seq_no + self.rx_buffer.len();
        proof { // [N2] a 16-bit window shifted by at most 15 stays below `i32::MAX`
            let (w, sh) = (self.remote_last_win as usize, self.remote_win_shift as usize);
            assert(w << sh <= 2147450880usize) by (bit_vector) requires w <= 65535usize, sh <= 15usize;
        }
        let window_end = if let Some(last_ack) = self.remote_last_ack {
            last_ack + ((self.remote_last_win as usize) << self.remote_win_shift)
        } else {
            window_start
        };
        // [fix TCP-06, TCP-08] a right edge before RCV.NXT (the peer's SYN taken in SYN-SENT before smoltcp's
        // SYN advertised a window, or a FIN taken at the edge of a zero window) is an empty window: without
        // this, a segment 2^31 - 1 past RCV.NXT passes the test below and its text is written past the buffer
        let window_end = if window_end < window_start { window_start } else { window_end };
        let segment_start = repr.seq_number;
        let segment_end = repr.seq_number + repr.payload.len();
        // [fix TCP-09] whether a FIN's text fits: the segment ends within the window, and nothing is buffered
        // past it; `process_update_state` disregards the FIN otherwise (as it does behind a hole)
        let fin_fits = matches!(self.state, State::Listen | State::SynSent)
            || (segment_end <= window_end && self.assembler.is_empty());
        proof { reveal(Socket::fin_fits_at); } // [fix TCP-09]
        proof { // [N2] the window, in octets, is `rcv_wnd`, or 0 when RCV.NXT is past the edge
            let (w, sh) = (self.remote_last_win as usize, self.remote_win_shift as usize);
            assert(w << sh <= 2147450880usize) by (bit_vector) requires w <= 65535usize, sh <= 15usize;
            assert(wrap32(window_end.0 - window_start.0) == (if self.rcv_wnd() < 0 { 0 } else { self.rcv_wnd() }));
        }

        let (payload, payload_offset) = match self.state {
            // In LISTEN and SYN-SENT states, we have not yet synchronized with the remote end.
            State::Listen | State::SynSent => (&[][..], 0),
            _ => {
                // https://www.rfc-editor.org/rfc/rfc9293.html#name-segment-acceptability-tests
                let segment_in_window = match (
                    segment_start == segment_end,
                    window_start == window_end,
                ) {
                    (true, _) if segment_end == window_start - 1 => {
                        net_debug!(
                            "received a keep-alive or window probe packet, will send an ACK"
                        );
                        false
                    }
                    (true, true) => {
                        if window_start == segment_start {
                            true
                        } else {
                            net_debug!(
                                "zero-length segment not inside zero-length window, will send an ACK."
                            );
                            false
                        }
                    }
                    (true, false) => {
                        if window_start <= segment_start && segment_start < window_end {
                            true
                        } else {
                            net_debug!("zero-length segment not inside window, will send an ACK.");
                            false
                        }
                    }
                    (false, true) => {
                        net_debug!(
                            "non-zero-length segment with zero receive window, will only send an ACK"
                        );
                        false
                    }
                    (false, false) => {
                        if (window_start <= segment_start && segment_start < window_end)
                            || (window_start < segment_end && segment_end <= window_end)
                        {
                            true
                        } else {
                            net_debug!(
                                "segment not in receive window ({}..{} not intersecting {}..{}), will send challenge ACK",
                                segment_start,
                                segment_end,
                                window_start,
                                window_end
                            );
                            false
                        }
                    }
                };

                if segment_in_window {
                    let overlap_start = window_start.max(segment_start);
                    let overlap_end = window_end.min(segment_end);
                    proof { // [N2] the overlap lies in the segment and in the window
                        let (ws, we, ss, l) = (window_start.0, window_end.0, segment_start.0, repr.payload@.len() as int);
                        assert(in_window(ws, we, ss, l));
                        if wrap32(we - ws) >= 0 { lemma_overlap(ws, we, ss, l); } else { lemma_overlap_neg(ws, we, ss, l); }
                    }

                    // the checks done above imply this.
                    debug_assert!(overlap_start <= overlap_end);

                    self.local_rx_last_seq = Some(repr.seq_number);

                    // [fix TCP-14] After the peer's FIN, the segment text is ignored (RFC 9293 §3.10.7.4,
                    // seventh check); the segment's other fields are processed as before.
                    if self.rx_fin_received {
                        (&[][..], 0)
                    } else {
                        (
                            &repr.payload[overlap_start - segment_start..overlap_end - segment_start],
                            overlap_start - window_start,
                        )
                    }
                } else {
                    // Out-of-window RSTs are silently dropped, per RFC 9293
                    // (3.10.7.4) and RFC 5961 (3.2): no reply is sent, and the
                    // TIME-WAIT timer below is not refreshed. RST senders don't
                    // need a reply to make progress.
                    if repr.control == TcpControl::Rst {
                        net_debug!("dropping out-of-window RST");
                        return Err(None); // [port, NT7]
                    }

                    // If we're in the TIME-WAIT state, restart the TIME-WAIT timeout, since
                    // the remote end may not have realized we've closed the connection.
                    if self.state == State::TimeWait {
                        self.timer.set_for_close(cx.now());
                    }

                    // Segments carrying data are exempt from challenge ACK rate
                    // limiting: an out-of-window data segment is a retransmission
                    // whose ACK was lost, or a window probe, and per RFC 9293
                    // (3.10.7.4, 3.8.6.1) it should elicit an ACK so the remote
                    // can make progress. Withholding these ACKs strands the
                    // remote in retransmission backoff or persist state. The
                    // rate limit exists to break ACK loops between desynced
                    // peers, and exempting data segments cannot sustain such a
                    // loop: the remote paces them with its retransmission and
                    // persist timers, and the data it may send in response to a
                    // duplicate ACK of ours (fast recovery) is bounded by its
                    // send window, which never advances during a desync.
                    //
                    // The exemption covers FIN (a retransmitted final segment is
                    // the same lost-ACK situation) but not SYN: a SYN in a
                    // synchronized state is a challenge ACK situation (RFC 5961
                    // 4.2), and challenge ACKs should be throttled (RFC 5961 7).
                    // One per second is ample for a restarted peer to complete
                    // the challenge exchange, since it retransmits its SYN on
                    // its own timer.
                    if !repr.payload.is_empty()
                        && matches!(
                            repr.control,
                            TcpControl::None | TcpControl::Psh | TcpControl::Fin
                        )
                    {
                        return Err(Some(self.ack_reply(ip_repr, repr))); // [port, NT7]
                    }

                    return Err(self.challenge_ack_reply(cx, ip_repr, repr)); // [port, NT7]
                }
            }
        };
        Ok((payload, payload_offset, window_start, segment_start, fin_fits)) // [port, NT7]
    }

    /// [port, NT7] `process`, part 3: the acknowledged octets and the state transition.
    #[verifier::rlimit(120)] // [fix TCP-10] passes at 60: the pending close adds a case to every state transition
    fn process_update_state(
        &mut self,
        cx: &mut Context,
        ip_repr: &IpRepr,
        repr: &TcpRepr,
        sent_syn: bool,
        sent_fin: bool,
        window_start: TcpSeqNumber,
        segment_start: TcpSeqNumber,
        fin_fits: bool, // [fix TCP-09]
    ) -> (r: Result<(usize, bool), Option<(IpRepr, TcpRepr<'static>)>>)
        requires old(self).wf(), ctx_ok(old(cx)), repr_ok(repr), // [N2]; [fix TCP-05 to TCP-07] (was `ng_syn_window`)
            old(self).state != State::Closed,
            sent_syn == (old(self).state == State::SynSent || old(self).state == State::SynReceived),
            sent_fin == (old(self).state == State::FinWait1 || old(self).state == State::LastAck || old(self).state == State::Closing),
            old(self).spec_ack_ok(repr, sent_syn, sent_fin),
            old(self).state == State::Listen ==> repr.ack_number.is_none(),
            fin_fits == old(self).fin_fits(*repr), // [fix TCP-09]
        ensures self.wf(), ctx_ok(cx),
            self.io_kept(*old(self)), // [A24] no I/O here
            r matches Ok((ack_len, ack_all)) ==> {
                &&& ack_len <= self.tx_buffer.spec_len()
                &&& match repr.ack_number {
                    Some(ack) => 0 <= wrap32(ack.0 - self.local_seq_no.0) && ack_len <= wrap32(ack.0 - self.local_seq_no.0),
                    None => ack_len == 0,
                }
                &&& self.tx_buffer == old(self).tx_buffer && self.rx_buffer == old(self).rx_buffer
                &&& self.assembler == old(self).assembler
                &&& old(self).state != State::Listen && old(self).state != State::SynSent ==> {
                    &&& self.remote_last_ack == old(self).remote_last_ack
                    &&& self.rcv_wnd() == old(self).rcv_wnd()
                        || (self.rcv_wnd() == old(self).rcv_wnd() - 1 && self.rx_fin_received)
                }
            },
            // [N3] a dropped segment changes no field the coupling reads; an RST resets
            r matches Err(reply) ==> self.drop_frame(*old(self), reply) || self.reset_frame(*old(self), *repr, reply),
            r matches Ok((ack_len, ack_all)) ==> self.us_post(*old(self), *repr, sent_syn, sent_fin, window_start, segment_start, ack_len),
            // [fix TCP-05 to TCP-07] (for `process_payload`) a synchronized state stays synchronized
            r is Ok && old(self).state != State::Listen && old(self).state != State::SynSent
                ==> self.state != State::Listen && self.state != State::SynSent,
    {
        hide(wrap32); // [N2]
        proof { lemma_wrap32_id(0); }
        // Compute the amount of acknowledged octets, removing the SYN and FIN bits
        // from the sequence space.
        let mut ack_len = 0;
        let mut ack_of_fin = false;
        let mut ack_all = false;
        if repr.control != TcpControl::Rst { // [port, T3] let chain (edition 2021): `if a && let p = e` as nested `if`
            if let Some(ack_number) = repr.ack_number {
            // Sequence number corresponding to the first byte in `tx_buffer`.
            // This normally equals `local_seq_no`, but is 1 higher if we have sent a SYN,
            // as the SYN occupies 1 sequence number "before" the data.
            let tx_buffer_start_seq = self.local_seq_no + (sent_syn as usize);

            if ack_number >= tx_buffer_start_seq {
                ack_len = ack_number - tx_buffer_start_seq;

                // We could've sent data before the FIN, so only remove FIN from the sequence
                // space if all of that data is acknowledged.
                if sent_fin && self.tx_buffer.len() + 1 == ack_len {
                    ack_len -= 1;
                    tcp_trace!("received ACK of FIN");
                    ack_of_fin = true;
                }

                ack_all = self.remote_last_seq <= ack_number;
            }
        } } // [port, T3] let chain (edition 2021)

        // Disregard control flags we don't care about or shouldn't act on yet.
        let mut control = repr.control;
        control = control.quash_psh();

        // If a FIN is received at the end of the current segment, but
        // we have a hole in the assembler before the current segment, disregard this FIN.
        // [fix TCP-09] Disregard it also when its text does not fit: the window cuts the segment short, or
        // text past the FIN is buffered (was `window_start < segment_start` alone)
        if control == TcpControl::Fin && (window_start < segment_start || !fin_fits) {
            tcp_trace!(
                "ignoring FIN because we don't have full data yet. window_start={} segment_start={}",
                window_start,
                segment_start
            );
            control = TcpControl::None;
        }

        // Validate and update the state.
        match (self.state, control) {
            // RSTs are not accepted in the LISTEN state.
            (State::Listen, TcpControl::Rst) => return Err(None), // [port, NT7]

            // RSTs in SYN-RECEIVED flip the socket back to the LISTEN state.
            // Here we need to additionally check `listen_endpoint`, because we want to make sure
            // that SYN-RECEIVED was actually converted from the LISTEN state (another possible
            // reason is TCP simultaneous open).
            // [fix TCP-10] (a socket closed in SYN-RECEIVED does not go back to listening)
            (State::SynReceived, TcpControl::Rst) if self.listen_endpoint.port != 0 && !self.close_pending => {
                tcp_trace!("received RST");
                self.tuple = None;
                self.remote_last_ack = None; // [fix TCP-07] the attempt's last ACK and window do not carry over to
                self.remote_last_win = 0; // the next SYN
                self.set_state(State::Listen);
                return Err(None); // [port, NT7]
            }

            // RSTs in any other state close the socket.
            (_, TcpControl::Rst) => {
                tcp_trace!("received RST");
                self.set_state(State::Closed);
                self.tuple = None;
                return Err(None); // [port, NT7]
            }

            // SYN packets in the LISTEN state change it to SYN-RECEIVED.
            (State::Listen, TcpControl::Syn) => {
                tcp_trace!("received SYN");
                if let Some(max_seg_size) = repr.max_seg_size {
                    // Treat a zero MSS as if the option were absent, like Linux does.
                    if max_seg_size != 0 {
                        self.remote_mss = (max_seg_size as usize).max(MIN_REMOTE_MSS);
                        self.congestion_controller
                            .inner_mut()
                            .set_mss(self.remote_mss);
                    }
                }

                self.tuple = Some(Tuple {
                    local: IpEndpoint::new(ip_repr.dst_addr(), repr.dst_port),
                    remote: IpEndpoint::new(ip_repr.src_addr(), repr.src_port),
                });
                self.local_seq_no = Self::random_seq_no(cx);
                self.remote_seq_no = repr.seq_number + 1;
                self.remote_last_seq = self.local_seq_no;
                self.remote_max_seq = self.local_seq_no; // [fix TCP-13]
                self.gh.iss = Ghost(self.local_seq_no.0 as int); // [N3] the ISNs, ghost
                self.gh.irs = Ghost(repr.seq_number.0 as int); // [N3]
                self.remote_has_sack = repr.sack_permitted;
                self.remote_win_scale = repr.window_scale;
                // Remote doesn't support window scaling, don't do it.
                if self.remote_win_scale.is_none() {
                    self.remote_win_shift = 0;
                }
                proof { lemma_shl_win(self.remote_last_win as usize, old(self).remote_win_shift as usize); } // [fix TCP-05]
                // Remote doesn't support timestamping, don't do it.
                if repr.timestamp.is_none() {
                    self.tsval_generator = None;
                }
                self.set_state(State::SynReceived);
                self.timer.set_for_idle(cx.now(), self.keep_alive);
            }

            // ACK packets in the SYN-RECEIVED state change it to ESTABLISHED.
            (State::SynReceived, TcpControl::None) => {
                if self.close_pending {
                    // [fix TCP-10] the SYN is acknowledged: the queued close takes effect
                    self.close_pending = false;
                    self.set_state(State::FinWait1);
                } else {
                    self.set_state(State::Established);
                }
            }

            // FIN packets in the SYN-RECEIVED state change it to CLOSE-WAIT.
            // It's not obvious from RFC 793 that this is permitted, but
            // 7th and 8th steps in the "SEGMENT ARRIVES" event describe this behavior.
            (State::SynReceived, TcpControl::Fin) => {
                self.remote_seq_no += 1;
                proof { self.rx_buffer.lemma_len_bound(); if let Some(a) = self.remote_last_ack { // [N2]
                    lemma_fin_rel(self.rwin_end(a), old(self).remote_seq_no.0, self.rx_buffer.spec_len() as int); } }
                self.rx_fin_received = true;
                if self.close_pending {
                    // [fix TCP-10] our close came first: as from FIN-WAIT-1, the peer's FIN leads to CLOSING
                    self.close_pending = false;
                    self.set_state(State::Closing);
                } else {
                    self.set_state(State::CloseWait);
                }
            }

            // SYN|ACK packets in the SYN-SENT state change it to ESTABLISHED.
            // SYN packets in the SYN-SENT state change it to SYN-RECEIVED.
            (State::SynSent, TcpControl::Syn) => {
                if repr.ack_number.is_some() {
                    tcp_trace!("received SYN|ACK");
                } else {
                    tcp_trace!("received SYN");
                }
                if let Some(max_seg_size) = repr.max_seg_size {
                    // Treat a zero MSS as if the option were absent, like Linux does.
                    if max_seg_size != 0 {
                        self.remote_mss = (max_seg_size as usize).max(MIN_REMOTE_MSS);
                        self.congestion_controller
                            .inner_mut()
                            .set_mss(self.remote_mss);
                    }
                }

                self.remote_seq_no = repr.seq_number + 1;
                self.remote_last_seq = self.local_seq_no + 1;
                self.gh.irs = Ghost(repr.seq_number.0 as int); // [N3] the peer's ISN, ghost
                proof { lemma_wrap32_add_sub(self.local_seq_no.0 as int, 1); } // [N2]
                self.remote_last_ack = Some(repr.seq_number);
                self.remote_has_sack = repr.sack_permitted;
                self.remote_win_scale = repr.window_scale;
                // Remote doesn't support window scaling, don't do it.
                if self.remote_win_scale.is_none() {
                    self.remote_win_shift = 0;
                }
                proof { lemma_shl_win(self.remote_last_win as usize, old(self).remote_win_shift as usize); } // [fix TCP-05]
                // Remote doesn't support timestamping, don't do it.
                if repr.timestamp.is_none() {
                    self.tsval_generator = None;
                }

                proof { // [fix TCP-05, TCP-06] RCV.NXT lies the recorded window minus one before the edge
                    lemma_syn_rel(repr.seq_number.0, ((self.remote_last_win as usize) << self.remote_win_shift) as int);
                }
                if repr.ack_number.is_some() {
                    self.set_state(State::Established);
                } else {
                    self.set_state(State::SynReceived);
                }
            }

            (State::Established, TcpControl::None) => {}

            // FIN packets in ESTABLISHED state indicate the remote side has closed.
            (State::Established, TcpControl::Fin) => {
                self.remote_seq_no += 1;
                proof { self.rx_buffer.lemma_len_bound(); if let Some(a) = self.remote_last_ack { // [N2]
                    lemma_fin_rel(self.rwin_end(a), old(self).remote_seq_no.0, self.rx_buffer.spec_len() as int); } }
                self.rx_fin_received = true;
                self.set_state(State::CloseWait);
            }

            // ACK packets in FIN-WAIT-1 state change it to FIN-WAIT-2, if we've already
            // sent everything in the transmit buffer. If not, they reset the retransmit timer.
            (State::FinWait1, TcpControl::None) => {
                if ack_of_fin {
                    self.set_state(State::FinWait2);
                }
            }

            // FIN packets in FIN-WAIT-1 state change it to CLOSING, or to TIME-WAIT
            // if they also acknowledge our FIN.
            (State::FinWait1, TcpControl::Fin) => {
                self.remote_seq_no += 1;
                proof { self.rx_buffer.lemma_len_bound(); if let Some(a) = self.remote_last_ack { // [N2]
                    lemma_fin_rel(self.rwin_end(a), old(self).remote_seq_no.0, self.rx_buffer.spec_len() as int); } }
                self.rx_fin_received = true;
                if ack_of_fin {
                    self.set_state(State::TimeWait);
                    self.timer.set_for_close(cx.now());
                } else {
                    self.set_state(State::Closing);
                }
            }

            (State::FinWait2, TcpControl::None) => {}

            // FIN packets in FIN-WAIT-2 state change it to TIME-WAIT.
            (State::FinWait2, TcpControl::Fin) => {
                self.remote_seq_no += 1;
                proof { self.rx_buffer.lemma_len_bound(); if let Some(a) = self.remote_last_ack { // [N2]
                    lemma_fin_rel(self.rwin_end(a), old(self).remote_seq_no.0, self.rx_buffer.spec_len() as int); } }
                self.rx_fin_received = true;
                self.set_state(State::TimeWait);
                self.timer.set_for_close(cx.now());
            }

            // ACK packets in CLOSING state change it to TIME-WAIT.
            (State::Closing, TcpControl::None) => {
                if ack_of_fin {
                    self.set_state(State::TimeWait);
                    self.timer.set_for_close(cx.now());
                }
            }

            (State::CloseWait, TcpControl::None) => {}

            // ACK packets in LAST-ACK state change it to CLOSED.
            (State::LastAck, TcpControl::None) => {
                if ack_of_fin {
                    // Clear the remote endpoint, or we'll send an RST there.
                    self.set_state(State::Closed);
                    self.tuple = None;
                } else if ack_len == 0 {
                    // Duplicate ACK; our FIN has not been acknowledged.
                    // Per RFC 9293 (3.10.7.4), send a challenge ACK.
                    return Err(self.challenge_ack_reply(cx, ip_repr, repr)); // [port, NT7]
                }
                // Partial ACK: fall through to advance SND.UNA normally.
            }

            _ => {
                net_debug!("unexpected packet {}", repr);
                return Err(None); // [port, NT7]
            }
        }
        Ok((ack_len, ack_all)) // [port, NT7]
    }

    /// [port, NT7] `process`, part 4: the peer's window, the acknowledgement, the timers.
    #[verifier::rlimit(60)] // [N2] was 30; [fix TCP-05 to TCP-09] passes at 60 in its own solver, not at 30
    #[verifier::spinoff_prover]
    fn process_update_remote(&mut self, cx: &mut Context, repr: &TcpRepr, ack_len: usize, ack_all: bool)
        requires old(self).wf(), ctx_ok(old(cx)), repr_ok(repr), ack_len <= old(self).tx_buffer.spec_len(), // [N2]
            // [N3] TIME-WAIT keeps its timer: everything is acknowledged
            old(self).timer is Close ==> ack_len == old(self).tx_buffer.spec_len()
                && (repr.ack_number matches Some(a) ==> wrap32(a.0 - old(self).remote_last_seq.0) >= 0),
            match repr.ack_number {
                Some(ack) => 0 <= wrap32(ack.0 - old(self).local_seq_no.0) && ack_len <= wrap32(ack.0 - old(self).local_seq_no.0),
                None => ack_len == 0,
            },
        ensures self.wf(), *cx == *old(cx),
            self.state == old(self).state && self.rx_buffer == old(self).rx_buffer && self.assembler == old(self).assembler,
            self.remote_seq_no == old(self).remote_seq_no && self.remote_last_ack == old(self).remote_last_ack,
            self.remote_last_win == old(self).remote_last_win && self.remote_win_shift == old(self).remote_win_shift,
            self.rx_fin_received == old(self).rx_fin_received,
            self.ur_post(*old(self), *repr, ack_len), // [N3]
            self.io_kept(*old(self)), // [A24] no I/O here
    {
        hide(wrap32); // [N2]
        hide(Socket::rwin_ok); // [fix TCP-05 to TCP-08] the receive side is untouched (`lemma_rwin_frame`)
        let ghost s0 = *self;
        proof { lemma_wrap32_id(0); }
        // Update remote state.
        self.remote_last_ts = Some(cx.now());

        // RFC 1323: The window field (SEG.WND) in the header of every incoming segment, with the
        // exception of SYN segments, is left-shifted by Snd.Wind.Scale bits before updating SND.WND.
        let scale = match repr.control {
            TcpControl::Syn => 0,
            _ => self.remote_win_scale.unwrap_or(0),
        };
        let new_remote_win_len = (repr.window_len as usize) << (scale as usize);
        proof { // [N2] a 16-bit window scaled by at most 14
            let (w, sc) = (repr.window_len as usize, scale as usize);
            assert(w << sc <= 0x3FFF_C000usize) by (bit_vector) requires w <= 65535usize, sc <= 14usize;
        }
        let is_window_update = new_remote_win_len != self.remote_win_len;
        self.remote_win_len = new_remote_win_len;

        self.congestion_controller
            .inner_mut()
            .set_remote_window(new_remote_win_len);

        if ack_len > 0 {
            // Dequeue acknowledged octets.
            debug_assert!(self.tx_buffer.len() >= ack_len);
            tcp_trace!(
                "tx buffer: dequeueing {} octets (now {})",
                ack_len,
                self.tx_buffer.len() - ack_len
            );
            self.tx_buffer.dequeue_allocated(ack_len);

            // There's new room available in tx_buffer, wake the waiting task if any.
            #[cfg(feature = "async")]
            self.tx_waker.wake();
        }

        if let Some(ack_number) = repr.ack_number {
            // TODO: When flow control is implemented,
            // refractor the following block within that implementation

            match self.local_rx_last_ack {
                // Duplicate ACK if payload empty and ACK doesn't move send window ->
                // Increment duplicate ACK count, notify congestion controller and
                // set for retransmit if we just received the third duplicate ACK
                Some(last_rx_ack)
                    if repr.payload.is_empty()
                        && last_rx_ack == ack_number
                        && ack_number < self.remote_last_seq
                        && !is_window_update =>
                {
                    // Increment duplicate ACK count
                    self.local_rx_dup_acks = self.local_rx_dup_acks.saturating_add(1);

                    net_debug!(
                        "received duplicate ACK for seq {} (duplicate nr {}{})",
                        ack_number,
                        self.local_rx_dup_acks,
                        if self.local_rx_dup_acks == u8::MAX {
                            "+"
                        } else {
                            ""
                        }
                    );

                    if self.local_rx_dup_acks == 3 {
                        self.timer.set_for_fast_retransmit();
                        net_debug!("started fast retransmit");
                    }

                    // Notify of duplicate ACK
                    let in_flight = self.flight_size();
                    self.congestion_controller.inner_mut().on_dup_ack(
                        cx.now(),
                        self.remote_mss,
                        in_flight,
                    );
                }

                // No duplicate ACK means we reset the duplicate ACK count
                // and notify the congestion controller of the fresh ACK
                _ => {
                    if self.local_rx_dup_acks > 0 {
                        self.local_rx_dup_acks = 0;
                        net_debug!("reset duplicate ACK count");
                    }
                    self.local_rx_last_ack = Some(ack_number);

                    // Notify of fresh ACK
                    self.rtte.on_ack(cx.now(), ack_number);
                    let new_flight_size = self.flight_size().saturating_sub(ack_len);
                    self.congestion_controller.inner_mut().on_ack(
                        cx.now(),
                        ack_len,
                        new_flight_size,
                        &self.rtte,
                    );
                }
            };

            // We've processed everything in the incoming segment, so advance the local
            // sequence number past it.
            self.local_seq_no = ack_number;

            // During retransmission, if an earlier segment got lost but later was
            // successfully received, self.local_seq_no can move past self.remote_last_seq.
            // Do not attempt to retransmit the latter segments; not only this is pointless
            // in theory but also impossible in practice, since they have been already
            // deallocated from the buffer.
            if self.remote_last_seq < self.local_seq_no {
                self.remote_last_seq = self.local_seq_no
            }
            proof { // [N2] the flight shrinks by what was acknowledged
                old(self).tx_buffer.lemma_len_bound();
                if wrap32(old(self).remote_last_seq.0 - ack_number.0) >= 0 {
                    lemma_sub_chain(old(self).remote_last_seq.0, old(self).local_seq_no.0, ack_number.0);
                }
            }
        }

        // update last remote tsval
        if let Some(timestamp) = repr.timestamp {
            self.last_remote_tsval = timestamp.tsval;
        }

        // update timers.
        match self.timer {
            Timer::Retransmit { .. } | Timer::FastRetransmit => {
                if ack_all {
                    // RFC 6298: (5.2) ACK of all outstanding data turn off the retransmit timer.
                    self.timer.set_for_idle(cx.now(), self.keep_alive);
                } else if ack_len > 0 {
                    // (5.3) ACK of new data in ESTABLISHED state restart the retransmit timer.
                    let rto = self.rtte.retransmission_timeout();
                    self.timer.set_for_retransmit(cx.now(), rto);
                }
            }
            Timer::Idle { .. } => {
                // any packet on idle refresh the keepalive timer.
                self.timer.set_for_idle(cx.now(), self.keep_alive);
            }
            _ => {}
        }

        // start/stop the Zero Window Probe timer.
        if self.remote_win_len == 0
            && !self.tx_buffer.is_empty()
            && (self.timer.is_idle() || ack_len > 0)
        {
            let delay = self.rtte.retransmission_timeout();
            tcp_trace!("starting zero-window-probe timer for t+{}", delay);
            self.timer.set_for_zero_window_probe(cx.now(), delay);
        }
        if self.remote_win_len != 0 && self.timer.is_zero_window_probe() {
            tcp_trace!("stopping zero-window-probe timer");
            self.timer.set_for_idle(cx.now(), self.keep_alive);
        }
        proof { assert(self.wf_core()); Socket::lemma_rwin_frame(s0, *self); } // [N2] the invariant's parts, one at a time
    }

    /// [port, NT7] `process`, part 5: the text taken, into the reassembler and the receive buffer;
    /// the delayed ACK.
    #[verifier::rlimit(30)] // [A21] the log is read through its handle
    fn process_payload(
        &mut self,
        cx: &mut Context,
        ip_repr: &IpRepr,
        repr: &TcpRepr,
        payload: &[u8],
        payload_offset: usize,
    ) -> (r: Option<(IpRepr, TcpRepr<'static>)>)
        requires old(self).wf(), ctx_ok(old(cx)), // [N2]
            // [fix TCP-05 to TCP-07] text is taken, and `ack_reply` called, only in the synchronized states
            payload@.len() > 0 ==> old(self).state != State::Listen && old(self).state != State::SynSent,
            // the text fits the window (one more octet when a FIN past the right edge was just taken)
            payload@.len() > 0 ==> {
                &&& old(self).remote_last_ack is Some
                &&& payload_offset + payload@.len() <= old(self).rcv_wnd() + 1
                &&& payload_offset + payload@.len() == old(self).rcv_wnd() + 1 ==> old(self).rx_fin_received
                &&& payload_offset + payload@.len() <= old(self).rx_buffer.spec_capacity() - old(self).rx_buffer.spec_len()
            },
        ensures self.wf(), ctx_ok(cx),
            self.pl_post(*old(self), payload@, payload_offset as int, r), // [N3]
            self.io_kept(*old(self)), // [A24] no I/O here
    {
        hide(wrap32); // [N2]
        proof { lemma_wrap32_id(0); }
        let payload_len = payload.len();
        if payload_len == 0 {
            return None;
        }

        let assembler_was_empty = self.assembler.is_empty();

        // Try adding payload octets to the assembler.
        let Ok(contig_len) = self
            .assembler
            .add_then_remove_front(payload_offset, payload_len)
        else {
            net_debug!(
                "assembler: too many holes to add {} octets at offset {}",
                payload_len,
                payload_offset
            );
            return None;
        };

        // Place payload octets into the buffer.
        tcp_trace!(
            "rx buffer: receiving {} octets at offset {}",
            payload_len,
            payload_offset
        );
        let len_written = self.rx_buffer.write_unallocated(payload_offset, payload);
        debug_assert!(len_written == payload_len);

        if contig_len != 0 {
            // Enqueue the contiguous data octets in front of the buffer.
            tcp_trace!(
                "rx buffer: enqueueing {} octets (now {})",
                contig_len,
                self.rx_buffer.len() + contig_len
            );
            let ghost len0 = self.rx_buffer.spec_len(); // [N2]
            self.rx_buffer.enqueue_unallocated(contig_len);
            proof { if let Some(a) = self.remote_last_ack { // [N2]
                lemma_rcv_advance(self.rwin_end(a), self.remote_seq_no.0, len0 as int, contig_len as int); } }

            // There's new data in rx_buffer, notify waiting task if any.
            #[cfg(feature = "async")]
            self.rx_waker.wake();
        }

        if !self.assembler.is_empty() {
            // Print the ranges recorded in the assembler.
            tcp_trace!("assembler: {}", self.assembler);
        }

        // Handle delayed acks
        if let Some(ack_delay) = self.ack_delay { // [port, T3] let chain (edition 2021): `if a && let p = e` as nested `if`
            if self.ack_to_transmit() {
            self.ack_delay_timer = match self.ack_delay_timer {
                AckDelayTimer::Idle => {
                    tcp_trace!("starting delayed ack timer");
                    AckDelayTimer::Waiting(cx.now() + ack_delay)
                }
                AckDelayTimer::Waiting(_) if self.immediate_ack_to_transmit() => {
                    tcp_trace!("delayed ack timer already started, forcing expiry");
                    AckDelayTimer::Immediate
                }
                timer @ AckDelayTimer::Waiting(_) => {
                    tcp_trace!("waiting until delayed ack timer expires");
                    timer
                }
                AckDelayTimer::Immediate => {
                    tcp_trace!("delayed ack timer already force-expired");
                    AckDelayTimer::Immediate
                }
            };
        } } // [port, T3] let chain (edition 2021)

        // Per RFC 5681, we should send an immediate ACK when either:
        //  1) an out-of-order segment is received, or
        //  2) a segment arrives that fills in all or part of a gap in sequence space.
        if !self.assembler.is_empty() || !assembler_was_empty {
            // Note that we change the transmitter state here.
            // This is fine because smoltcp assumes that it can always transmit zero or one
            // packets for every packet it receives.
            tcp_trace!("ACKing incoming segment");
            Some(self.ack_reply(ip_repr, repr))
        } else {
            None
        }
    }

    fn timed_out(&self, timestamp: Instant) -> bool
        requires self.wf(), now_ok(timestamp), // [N2]
    {
        match (self.remote_last_ts, self.timeout) {
            (Some(remote_last_ts), Some(timeout)) => timestamp >= remote_last_ts + timeout,
            (_, _) => false,
        }
    }

    fn seq_to_transmit(&self, cx: &mut Context) -> bool
        requires self.wf(), ctx_ok(old(cx)), self.tuple.is_some(), // [N2] `dispatch` calls it with a tuple
        ensures *cx == *old(cx),
    {
        // Fast retransmits should always send, even if later congestion checks would disallow
        if self.pending_fast_retransmit && !self.tx_buffer.is_empty() {
            return true;
        }

        let ip_header_len = match self.tuple.unwrap().local.addr {
            IpAddress::Ipv4(_) => crate::ports::smoltcp::wire::IPV4_HEADER_LEN,
            IpAddress::Ipv6(_) => crate::ports::smoltcp::wire::IPV6_HEADER_LEN,
        };

        // The effective max segment size, taking into account the options and the local and remote limits.
        let options_len = if self.tsval_generator.is_some() {
            12
        } else {
            0
        };

        let local_mss = cx.ip_mtu() - ip_header_len - TCP_HEADER_LEN;
        let effective_mss = local_mss.min(self.remote_mss).saturating_sub(options_len);

        // Have we sent data that hasn't been ACKed yet?
        let data_in_flight = self.remote_last_seq != self.local_seq_no;

        // If we want to send a SYN and we haven't done so, do it!
        if matches!(self.state, State::SynSent | State::SynReceived) && !data_in_flight {
            return true;
        }

        // max sequence number we can send.
        let max_send_seq =
            self.local_seq_no + core::cmp::min(self.remote_win_len, self.tx_buffer.len());

        // Max amount of octets we can send.
        let capped_send_seq = if max_send_seq >= self.remote_last_seq {
            max_send_seq - self.remote_last_seq
        } else {
            0
        };

        // compare max bytes allowed by cwnd with max bytes allowed by remote
        let max_send = capped_send_seq.min(self.cwnd_remaining());

        // Can we send at least 1 octet?
        let mut can_send = max_send != 0;
        // Can we send at least 1 full segment?
        let can_send_full = max_send >= effective_mss;

        // Do we have to send a FIN?
        let want_fin = match self.state {
            State::FinWait1 => true,
            State::Closing => true,
            State::LastAck => true,
            _ => false,
        };

        // If we're applying the Nagle algorithm we don't want to send more
        // until one of:
        // * There's no data in flight
        // * We can send a full packet
        // * We have all the data we'll ever send (we're closing send)
        if self.nagle && data_in_flight && !can_send_full && !want_fin {
            can_send = false;
        }

        // Can we actually send the FIN? We can send it if:
        // 1. We have unsent data that fits in the remote window.
        // 2. We have no unsent data.
        // This condition matches only if #2, because #1 is already covered by can_data and we're ORing them.
        let can_fin = want_fin && self.remote_last_seq == self.local_seq_no + self.tx_buffer.len();

        can_send || can_fin
    }

    fn delayed_ack_expired(&self, timestamp: Instant) -> bool
        requires self.wf(), // [N2]
    {
        match self.ack_delay_timer {
            AckDelayTimer::Idle => true,
            AckDelayTimer::Waiting(t) => t <= timestamp,
            AckDelayTimer::Immediate => true,
        }
    }

    fn ack_to_transmit(&self) -> bool
        requires self.wf_core(), // [N2]
    {
        if let Some(remote_last_ack) = self.remote_last_ack {
            remote_last_ack < self.remote_seq_no + self.rx_buffer.len()
        } else {
            false
        }
    }

    /// Return whether to send ACK immediately due to the amount of unacknowledged data.
    ///
    /// RFC 9293 states "An ACK SHOULD be generated for at least every second full-sized segment or
    /// 2*RMSS bytes of new data (where RMSS is the MSS specified by the TCP endpoint receiving the
    /// segments to be acknowledged, or the default value if not specified) (SHLD-19)."
    ///
    /// Note that the RFC above only says "at least 2*RMSS bytes", which is not a hard requirement.
    /// In practice, we follow the Linux kernel's empirical value of sending an ACK for every RMSS
    /// byte of new data. For details, see
    /// <https://elixir.bootlin.com/linux/v6.11.4/source/net/ipv4/tcp_input.c#L5747>.
    fn immediate_ack_to_transmit(&self) -> bool
        requires self.wf_core(), // [N2]
    {
        if let Some(remote_last_ack) = self.remote_last_ack {
            remote_last_ack + self.remote_mss < self.remote_seq_no + self.rx_buffer.len()
        } else {
            false
        }
    }

    /// Return whether we should send ACK immediately due to significant window updates.
    ///
    /// ACKs with significant window updates should be sent immediately to let the sender know that
    /// more data can be sent. According to the Linux kernel implementation, "significant" means
    /// doubling the receive window. The Linux kernel implementation can be found at
    /// <https://elixir.bootlin.com/linux/v6.9.9/source/net/ipv4/tcp.c#L1472>.
    fn window_to_update(&self) -> bool
        requires self.wf(), // [N2]
    {
        match self.state {
            State::SynSent
            | State::SynReceived
            | State::Established
            | State::FinWait1
            | State::FinWait2 => {
                let new_win = self.scaled_window();
                if let Some(last_win) = self.last_scaled_window() {
                    new_win > 0 && new_win / 2 >= last_win
                } else {
                    false
                }
            }
            _ => false,
        }
    }

    // [port, NT7] `dispatch` is split at a top-level statement boundary into two private helpers:
    // `dispatch_decide` (the timers and whether to send) and `dispatch_send` (the segment, `emit`, and
    // what a sent segment updates). No statement changed; an early `return r` in the first is
    // `return Err(r)`. The segment borrows the transmit buffer up to the end, so building and
    // sending stay in one piece (port-audit.md §5.13).
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub(crate) fn dispatch<F, E>(&mut self, cx: &mut Context, emit: F) -> Result<(), E>
    where
        F: FnOnce(&mut Context, PacketMeta, (IpRepr, TcpRepr)) -> Result<(), E>,
        requires old(self).wf(), ctx_ok(old(cx)), // [N2]
            old(self).node_inv(), old(self).log_now() <= old(cx).now.micros, // [N3], NG-clock
            old(self).ng_tw(old(cx).now.micros as int), // [N3] failure-log #9
            // [N2, NG-host] the interface's `emit` takes any packet and keeps its context in range
            forall|c: &mut Context, m: PacketMeta, p: (IpRepr, TcpRepr)| ctx_ok(c) ==> #[trigger] emit.requires((c, m, p)),
            forall|c: &mut Context, m: PacketMeta, p: (IpRepr, TcpRepr), x: Result<(), E>|
                #[trigger] emit.ensures((c, m, p), x) ==> ctx_ok(final(c)),
        ensures final(self).wf(), ctx_ok(final(cx)), final(self).node_inv(), // [N3]
            // [N10-3, A24] IOMatch: the log grows by this call's records, which consume nothing; what `emit` took,
            // if anything, is the packet the send record gains and the segment the records add as a `Send`
            exists|rs: Seq<Rec>| #[trigger] grows_by(old(self).ghost_log(), final(self).ghost_log(), rs) && no_recv(rs)
                && final(self).emitted(old(self).sent_io(), final(self).sent_io(), rec_sends(rs)),
            recvd_same(old(self).recvd_io(), final(self).recvd_io()), // [A24] nothing handed in
    {
        broadcast use Socket::lemma_emitted_parts; // [§8.6] `emitted` in the form the proof works with
        let ghost l0 = self.gh.log@@; // [N10-3]
        let ghost w0 = self.sent_io(); // [N10-3, A24]
        let tuple = match self.dispatch_decide(cx) { // [port, NT7]
            Ok(tuple) => tuple,
            Err(r) => {
                proof { // [N10-3] timer actions only; the wire is untouched
                    let rs1 = choose|rs: Seq<Rec>| #[trigger] grows_by(l0, self.gh.log@@, rs) && no_recv(rs) && rec_sends(rs) == Seq::<Segment>::empty();
                    assert(grows_by(old(self).ghost_log(), self.ghost_log(), rs1) && no_recv(rs1));
                    assert(self.emitted(w0, self.sent_io(), rec_sends(rs1)));
                }
                return r;
            },
        };
        let ghost l1 = self.gh.log@@; // [N10-3]
        let ghost rs1 = choose|rs: Seq<Rec>| #[trigger] grows_by(l0, l1, rs) && no_recv(rs) && rec_sends(rs) == Seq::<Segment>::empty();
        let r = self.dispatch_send(cx, emit, tuple); // [port, NT7] [N10-3, T3] the result named, so that the proof can follow the call
        proof {
            let rs2 = choose|rs: Seq<Rec>| #[trigger] grows_by(l1, self.gh.log@@, rs) && no_recv(rs)
                && self.emitted(w0, self.sent_io(), rec_sends(rs));
            lemma_grows_concat(l0, l1, self.gh.log@@, rs1, rs2);
            assert(rec_sends(rs1) + rec_sends(rs2) =~= rec_sends(rs2));
            assert(grows_by(old(self).ghost_log(), self.ghost_log(), rs1 + rs2) && no_recv(rs1 + rs2));
            assert(self.emitted(w0, self.sent_io(), rec_sends(rs1 + rs2)));
        }
        r
    }

    /// [port, NT7] `dispatch`, part 1: the timers, and the decision whether to send.
    #[verifier::rlimit(60)] // [N3] passes at 30
    // [A24] its own solver: with the records' frame it went over its limit in the whole-crate run (gate of
    // b4717fbe), not in the module's (coupling.md §13.4)
    #[verifier::spinoff_prover]
    fn dispatch_decide<E>(&mut self, cx: &mut Context) -> (r: Result<Tuple, Result<(), E>>)
        requires old(self).wf(), ctx_ok(old(cx)), // [N2]; [fix TCP-05] (was `ng_synack_window`)
            old(self).node_inv(), old(self).log_now() <= old(cx).now.micros, // [N3], NG-clock
            old(self).ng_tw(old(cx).now.micros as int), // [N3] failure-log #9
        ensures self.wf(), ctx_ok(cx),
            r matches Ok(tuple) ==> self.tuple == Some(tuple),
            self.node_inv(), self.log_now() <= cx.now.micros, // [N3]
            // [N10-3] the context is untouched; the records are timer actions: no segment in or out
            *cx == *old(cx), self.gh.sent == old(self).gh.sent, self.gh.recvd == old(self).gh.recvd, // [A24]
            exists|rs: Seq<Rec>| #[trigger] grows_by(old(self).gh.log@@, self.gh.log@@, rs) && no_recv(rs) && rec_sends(rs) == Seq::<Segment>::empty(),
    {
        let ghost l0 = self.gh.log@@; // [N10-3]
        let ghost mut rd = Seq::<Rec>::empty(); // [N10-3] the call's records so far
        proof { lemma_grows_nil(l0); }
        if self.tuple.is_none() {
            return Err(Ok(())); // [port, NT7]
        }

        // NOTE(unwrap): we check tuple is not None above.
        let tuple = self.tuple.unwrap();

        // Check if the interface still has our source IP address.
        // If not (e.g. the interface's IP changed), reset the socket.
        // We use reset() instead of set_state(Closed) to avoid sending
        // an RST packet with the now-invalid source IP.
        if !cx.has_ip_addr(tuple.local.addr) {
            net_debug!("source IP address no longer available, closing socket");
            self.reset();
            proof { lemma_grows_push(l0, self.gh.log@@, rd, old(self).abort_rec()); rd = rd.push(old(self).abort_rec()); } // [N10-3]
            self.log_step(Ghost(old(self).abort_rec())); // [N3] ⇒ Abort (the address is gone)
            return Err(Ok(())); // [port, NT7]
        }

        if self.remote_last_ts.is_none() {
            // We get here in exactly two cases:
            //  1) This socket just transitioned into SYN-SENT.
            //  2) This socket had an empty transmit buffer and some data was added there.
            // Both are similar in that the socket has been quiet for an indefinite
            // period of time, it isn't anymore, and the local endpoint is talking.
            // So, we start counting the timeout not from the last received packet
            // but from the first transmitted one.
            self.remote_last_ts = Some(cx.now());
        }

        self.congestion_controller
            .inner_mut()
            .pre_transmit(cx.now());

        // Check if any state needs to be changed because of a timer.
        if self.timed_out(cx.now()) {
            // If a timeout expires, we should abort the connection.
            net_debug!("timeout exceeded");
            self.set_state(State::Closed);
            proof { lemma_grows_push(l0, self.gh.log@@, rd, self.abort_rec()); rd = rd.push(self.abort_rec()); } // [N10-3]
            self.log_step(Ghost(self.abort_rec())); // [N3] ⇒ Abort (timed out)
        } else if self.timer.should_retransmit(cx.now()) {
            if let Timer::Retransmit { .. } = self.timer {
                // If a retransmit timer expired, we should resend data starting at the last ACK.
                net_debug!("retransmitting after rto");

                // Inform the congestion controller that we're retransmitting and should enter the slow start state
                let in_flight = self.flight_size();
                self.congestion_controller
                    .inner_mut()
                    .on_rto(cx.now(), in_flight);

                // Rewind "last sequence number sent", as if we never
                // had sent them. This will cause all data in the queue
                // to be sent again.
                self.remote_last_seq = self.local_seq_no;

                // Inform RTTE, so that it can can handle RTO backoff
                self.rtte.on_rto();
            } else {
                // If a fast rentrasmit timer expired, we should resend only the earliest unAcked segment
                net_debug!("retransmitting for fast-retransmit");

                // Inform the congestion controller that we're doing a fast retransmit and should enter the fast recovery state
                let in_flight = self.flight_size();
                self.congestion_controller
                    .inner_mut()
                    .on_loss(cx.now(), in_flight);

                self.pending_fast_retransmit = true;
            }

            // Clear the `should_retransmit` state. If we can't retransmit right
            // now for whatever reason (like zero window), this avoids an
            // infinite polling loop where `poll_at` returns `Now` but `dispatch`
            // can't actually do anything.
            self.timer.set_for_idle(cx.now(), self.keep_alive);

            // Inform RTTE, so that it can avoid bogus measurements.
            self.rtte.on_retransmit();
        }

        if matches!(self.state, State::SynReceived) && self.synack_paused {
            return Err(Ok(())); // [port, NT7]
        }

        // Decide whether we're sending a packet.
        if self.seq_to_transmit(cx) {
            // If we have data to transmit and it fits into partner's window, do it.
            tcp_trace!("outgoing segment will send data or flags");
        } else if self.ack_to_transmit() && self.delayed_ack_expired(cx.now()) {
            // If we have data to acknowledge, do it.
            tcp_trace!("outgoing segment will acknowledge");
        } else if self.window_to_update() {
            // If we have window length increase to advertise, do it.
            tcp_trace!("outgoing segment will update window");
        } else if self.state == State::Closed {
            // If we need to abort the connection, do it.
            tcp_trace!("outgoing segment will abort connection");
        } else if self.timer.should_keep_alive(cx.now()) {
            // If we need to transmit a keep-alive packet, do it.
            tcp_trace!("keep-alive timer expired");
        } else if self.timer.should_zero_window_probe(cx.now()) {
            tcp_trace!("sending zero-window probe");
        } else if self.timer.should_close(cx.now()) {
            // If we have spent enough time in the TIME-WAIT state, close the socket.
            tcp_trace!("TIME-WAIT timer expired");
            let ghost pre = *self; // [N3]
            self.reset();
            proof { lemma_grows_push(l0, self.gh.log@@, rd, pre.finish_rec(cx.now.micros as nat)); rd = rd.push(pre.finish_rec(cx.now.micros as nat)); } // [N10-3]
            self.log_step(Ghost(pre.finish_rec(cx.now.micros as nat))); // [N3] ⇒ Finish (TIME-WAIT is over)
            return Err(Ok(())); // [port, NT7]
        } else {
            return Err(Ok(())); // [port, NT7]
        }
        Ok(tuple) // [port, NT7]
    }

    /// [port, SR] The send interface of `dispatch`: the one call of the interface's `emit`. The packet is handed
    /// out only when the socket's log ends with the record of its emission (`r`, after `lb`), whose send is the
    /// packet as this socket reads it. `log_push` recorded it, and `log_push` requires the endpoint's step: the
    /// packet is certified, then recorded, then handed out. [A24] It is the send wrapper of `dispatch`: when the
    /// interface takes the packet (`Ok`), the send record gains it, as it crossed and as the socket reads it; on
    /// `Err` nothing crossed (the caller takes the log's record back). The record is an argument, not `self`: the
    /// packet borrows the transmit buffer across the call, so the call cannot borrow the socket (`s` is its view).
    /// The interface's closure is handed the context only, so it cannot reach the record. The exec body is the
    /// call, its result named (port-audit.md §5.22).
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    fn emit_recorded<F, E>(Tracked(sent): Tracked<&mut IoRec<TcpIo>>, emit: F, cx: &mut Context, meta: PacketMeta,
        pkt: (IpRepr, TcpRepr), Ghost(s): Ghost<Socket<'a>>, Ghost(lb): Ghost<Seq<crate::protocol::Tcp::ghost_log::Entry>>,
        Ghost(r): Ghost<Rec>) -> (x: Result<(), E>)
    where
        F: FnOnce(&mut Context, PacketMeta, (IpRepr, TcpRepr)) -> Result<(), E>,
        requires
            // IOMatch at the send: the log ends with this packet's record
            s.gh.log@@ == lb + rec_entries(r),
            r.sent == Some(s.out_seg_w(wire_of(pkt.0, pkt.1))),
            // the interface's `emit`, as `dispatch` requires it
            ctx_ok(old(cx)),
            forall|c: &mut Context, m: PacketMeta, p: (IpRepr, TcpRepr)| ctx_ok(c) ==> #[trigger] emit.requires((c, m, p)),
            forall|c: &mut Context, m: PacketMeta, p: (IpRepr, TcpRepr), x: Result<(), E>|
                #[trigger] emit.ensures((c, m, p), x) ==> ctx_ok(final(c)),
        ensures
            ctx_ok(final(cx)),
            // [A24] the send wrapper's contract: the record gains exactly the packet the interface took
            x is Ok ==> sent_gains(old(sent)@, final(sent)@,
                seq![TcpIo { wire: wire_of(pkt.0, pkt.1), seg: s.out_seg_w(wire_of(pkt.0, pkt.1)) }]),
            x is Err ==> sent_same(old(sent)@, final(sent)@) && *final(sent) == *old(sent),
    {
        let x = emit(cx, meta, pkt);
        proof {
            if x is Ok { sent.cross(seq![TcpIo { wire: wire_of(pkt.0, pkt.1), seg: s.out_seg_w(wire_of(pkt.0, pkt.1)) }]); } // [A24]
        }
        x
    }

    /// [port, NT7] `dispatch`, part 2: the segment, its emission, and what a sent segment updates.
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    // [N3] was rlimit(120), passing at 60. [fix TCP-05 to TCP-12] rlimit(500): in its own solver it passed at 500
    // and not at 300 (fixes.md §4.2). [2026-12-18] rlimit(200): on Verus 0.2026.12.18 it no longer passed at 500, and
    // a profile showed the work in vstd's sequence lemmas and the two quantifiers of the log's shape predicate
    // (`ghost_log_local::wf`), about 20,000 instantiations each. With that predicate hidden in the body the function
    // passes alone at 100 and not at 60.
    #[verifier::rlimit(200)]
    #[verifier::spinoff_prover]
    fn dispatch_send<F, E>(&mut self, cx: &mut Context, emit: F, tuple: Tuple) -> Result<(), E>
    where
        F: FnOnce(&mut Context, PacketMeta, (IpRepr, TcpRepr)) -> Result<(), E>,
        requires old(self).wf(), ctx_ok(old(cx)), // [N2]; [fix TCP-05] (was `ng_synack_window`)
            old(self).node_inv(), old(self).log_now() <= old(cx).now.micros, // [N3], NG-clock
            // [N2, NG-host] the interface's `emit` takes any packet and keeps its context in range
            forall|c: &mut Context, m: PacketMeta, p: (IpRepr, TcpRepr)| ctx_ok(c) ==> #[trigger] emit.requires((c, m, p)),
            forall|c: &mut Context, m: PacketMeta, p: (IpRepr, TcpRepr), x: Result<(), E>|
                #[trigger] emit.ensures((c, m, p), x) ==> ctx_ok(final(c)),
        ensures final(self).wf(), ctx_ok(final(cx)), final(self).node_inv(), // [N3]
            // [N10-3, A24] IOMatch: what `emit` took, if anything, the send record gained, and it is what the
            // records add as a `Send`
            exists|rs: Seq<Rec>| #[trigger] grows_by(old(self).gh.log@@, final(self).gh.log@@, rs) && no_recv(rs)
                && final(self).emitted(old(self).sent_io(), final(self).sent_io(), rec_sends(rs)),
            final(self).gh.recvd == old(self).gh.recvd, // [A24] nothing handed in
    {
        hide(Socket::node_inv); // [N3] the coupling goes through the lemmas
        hide(wrap32); // [N3]
        hide(Socket::rwin_ok); // [fix TCP-05] the window relation goes through `lemma_rwin_frame` and `lemma_rwin_sent`
        hide(crate::protocol::ghost_log_local::wf); // [2026-12-18] the log's shape goes through the lemmas; its quantifiers fired on every log index
        broadcast use Socket::lemma_emitted_parts; // [§8.6] `emitted` in the form the proof works with
        let ghost l0 = self.gh.log@@; // [N10-3]
        proof { lemma_grows_nil(l0); }
        let ghost s0 = *self; // [N3]
        let ghost mut g_off: int = 0; // [N3] where the text starts in the transmit buffer
        // Construct the lowered IP representation.
        // We might need this to calculate the MSS, so do it early.
        let mut ip_repr = IpRepr::new(
            tuple.local.addr,
            tuple.remote.addr,
            IpProtocol::Tcp,
            0,
            self.hop_limit.unwrap_or(64),
        );

        // Construct the basic TCP representation, an empty ACK packet.
        // We'll adjust this to be more specific as needed.
        let mut repr = TcpRepr {
            src_port: tuple.local.port,
            dst_port: tuple.remote.port,
            control: TcpControl::None,
            seq_number: self.remote_last_seq,
            ack_number: Some(self.remote_seq_no + self.rx_buffer.len()),
            window_len: self.scaled_window(),
            window_scale: None,
            max_seg_size: None,
            sack_permitted: false,
            sack_ranges: [None, None, None],
            timestamp: TcpTimestampRepr::generate_reply_with_tsval(
                self.tsval_generator,
                self.last_remote_tsval,
            ),
            payload: &[],
        };

        let mut is_zero_window_probe = false;

        #[cfg_attr(
            not(feature = "segmentation-offload"),
            expect(
                unused_mut,
                reason = "The default is not mutated if the segmentation offload feature is not enabled."
            )
        )]
        let mut packet_meta = PacketMeta::default();

        match self.state {
            // We transmit an RST in the CLOSED state. If we ended up in the CLOSED state
            // with a specified endpoint, it means that the socket was aborted.
            State::Closed => {
                repr.control = TcpControl::Rst;
            }

            // We never transmit anything in the LISTEN state.
            State::Listen => return Ok(()),

            // We transmit a SYN in the SYN-SENT state.
            // We transmit a SYN|ACK in the SYN-RECEIVED state.
            State::SynSent | State::SynReceived => {
                repr.control = TcpControl::Syn;
                repr.seq_number = self.local_seq_no;
                // window len must NOT be scaled in SYNs.
                repr.window_len = u16::try_from(self.rx_buffer.window()).unwrap_or(u16::MAX);
                if self.state == State::SynSent {
                    repr.ack_number = None;
                    repr.window_scale = Some(self.remote_win_shift);
                    repr.sack_permitted = true;
                } else {
                    repr.sack_permitted = self.remote_has_sack;
                    repr.window_scale = self.remote_win_scale.map(|_| self.remote_win_shift);
                }
            }

            // We transmit data in all states where we may have data in the buffer,
            // or the transmit half of the connection is still open.
            State::Established
            | State::FinWait1
            | State::Closing
            | State::CloseWait
            | State::LastAck => {
                // Extract as much data as the remote side can receive in this packet
                // from the transmit buffer.

                // Maximum size we're allowed to send. This can be limited by 4 factors:
                // 1. remote window
                // 2. MSS the remote is willing to accept, probably determined by their MTU
                // 3. MSS we can send, determined by our MTU.
                // 4. Our congestion window
                let options_len = repr.header_len() - TCP_HEADER_LEN;
                let local_mss = cx.ip_mtu() - ip_repr.header_len() - TCP_HEADER_LEN;
                let effective_mss = local_mss.min(self.remote_mss).saturating_sub(options_len);

                let offset = if self.pending_fast_retransmit {
                    // [fix TCP-11] a fast retransmission resends only what is in flight (RFC 5681 §3.2), never
                    // text not sent before, which could lie past the peer's window (RFC 9293 §3.8.6)
                    let size = effective_mss.min(self.tx_buffer.len()).min(self.flight_size());
                    repr.seq_number = self.local_seq_no;
                    repr.payload = self.tx_buffer.get_allocated(0, size);

                    self.pending_fast_retransmit = false;
                    proof { lemma_wrap32_id(0); } // [N3]

                    0
                } else {
                    // Right edge of window, ie the max sequence number we're allowed to send.
                    let win_right_edge = self.local_seq_no + self.remote_win_len;

                    // Max amount of octets we're allowed to send according to the remote window.
                    let mut win_limit = if win_right_edge >= self.remote_last_seq {
                        win_right_edge - self.remote_last_seq
                    } else {
                        // This can happen if we've sent some data and later the remote side
                        // has shrunk its window so that data is no longer inside the window.
                        // This should be very rare and is strongly discouraged by the RFCs,
                        // but it does happen in practice.
                        // http://www.tcpipguide.com/free/t_TCPWindowManagementIssues.htm
                        0
                    };

                    // To send a zero-window-probe, force the window limit to at least 1 byte.
                    if win_limit == 0 && self.timer.should_zero_window_probe(cx.now()) {
                        win_limit = 1;
                        is_zero_window_probe = true;
                    }

                    // Maximum size we're allowed to send. This can be limited by 4 factors:
                    // 1. remote window
                    // 2. congestion window
                    // 3. MSS the remote is willing to accept, probably determined by their MTU
                    // 4. MSS we can send, determined by our MTU.
                    //
                    // If the device supports its offload, segmentation that is needed
                    // to comply with the latter two will be handled by the device based on the
                    // metadata we provide.

                    #[cfg(not(feature = "segmentation-offload"))]
                    let device_limit = effective_mss;

                    #[cfg(feature = "segmentation-offload")]
                    let device_limit = {
                        let segmentation_caps = cx.segmentation_caps();
                        match ip_repr.version() {
                            crate::ports::smoltcp::wire::IpVersion::Ipv4 => segmentation_caps.tcpv4,
                            crate::ports::smoltcp::wire::IpVersion::Ipv6 => segmentation_caps.tcpv6,
                        }
                        .map(|buf_size| {
                            let pre_ip_header_len = cx.max_transmission_unit() - cx.ip_mtu();
                            buf_size.get()
                                - pre_ip_header_len
                                - ip_repr.header_len()
                                - TCP_HEADER_LEN
                                - options_len
                        })
                        .unwrap_or(effective_mss)
                    };

                    let size = if is_zero_window_probe {
                        // Zero-window probes are exempt from the congestion window: they
                        // are sent precisely when normal transmission is impossible, and
                        // an empty segment elicits no reply, so capping the probe to a
                        // zero length would stall the connection if a window update from
                        // the remote got lost.
                        win_limit.min(device_limit)
                    } else {
                        win_limit.min(device_limit).min(self.cwnd_remaining())
                    };

                    let offset = self.flight_size();
                    repr.payload = self.tx_buffer.get_allocated(offset, size);

                    #[cfg(feature = "segmentation-offload")]
                    if repr.payload.len() > effective_mss {
                        packet_meta.segmentation_offload_size =
                            core::num::NonZeroU16::try_from(u16::try_from(effective_mss).unwrap())
                                .unwrap()
                                .into();
                    }

                    proof { // [N3] the room left in the peer's window
                        self.tx_buffer.lemma_len_bound();
                        lemma_wrap32_edge(self.local_seq_no.0, self.remote_last_seq.0, self.remote_win_len as int);
                    }
                    offset
                };
                proof { g_off = offset as int; } // [N3]

                // If we've sent everything we had in the buffer, follow it with the PSH or FIN
                // flags, depending on whether the transmit half of the connection is open.
                if offset + repr.payload.len() == self.tx_buffer.len() {
                    match self.state {
                        State::FinWait1 | State::LastAck | State::Closing => {
                            repr.control = TcpControl::Fin
                        }
                        // [port, T3] `State::Established | State::CloseWait if ..` (an or-pattern with a
                        // guard, which Verus rejects) as one arm per alternative, the same guard and body
                        State::Established if !repr.payload.is_empty() => {
                            repr.control = TcpControl::Psh
                        }
                        State::CloseWait if !repr.payload.is_empty() => {
                            repr.control = TcpControl::Psh
                        }
                        _ => (),
                    }
                }
            }

            // In FIN-WAIT-2 and TIME-WAIT states we may only transmit ACKs for incoming data or FIN
            State::FinWait2 | State::TimeWait => {}
        }

        // There might be more than one reason to send a packet. E.g. the keep-alive timer
        // has expired, and we also have data in transmit buffer. Since any packet that occupies
        // sequence space will elicit an ACK, we only need to send an explicit packet if we
        // couldn't fill the sequence space with anything.
        let ghost seq_b = repr.seq_number.0; // [N3]
        let ghost pl_b = repr.payload@; // [N3]
        let is_keep_alive;
        if self.timer.should_keep_alive(cx.now()) && repr.is_empty() {
            // [fix TCP-12] SND.UNA − 1 (was `repr.seq_number - 1`, SND.NXT − 1): with text in flight the garbage
            // octet then lies in acknowledged sequence space, not on a byte the peer has not received
            repr.seq_number = self.local_seq_no - 1;
            repr.payload = &[0u8]; // RFC 1122 says we should do this [port, T3] `b"\x00"` as the array literal of the same byte
            is_keep_alive = true;
        } else {
            is_keep_alive = false;
        }

        // Trace a summary of what will be sent.
        if is_keep_alive {
            tcp_trace!("sending a keep-alive");
        } else if !repr.payload.is_empty() {
            tcp_trace!(
                "tx buffer: sending {} octets at offset {}",
                repr.payload.len(),
                self.flight_size()
            );
        }
        if repr.control != TcpControl::None || repr.payload.is_empty() {
            let flags = match (repr.control, repr.ack_number) {
                (TcpControl::Syn, None) => "SYN",
                (TcpControl::Syn, Some(_)) => "SYN|ACK",
                (TcpControl::Fin, Some(_)) => "FIN|ACK",
                (TcpControl::Rst, Some(_)) => "RST|ACK",
                (TcpControl::Psh, Some(_)) => "PSH|ACK",
                (TcpControl::None, Some(_)) => "ACK",
                _ => "<unreachable>",
            };
            tcp_trace!("sending {}", flags);
        }

        if repr.control == TcpControl::Syn {
            // Fill the MSS option. See RFC 6691 for an explanation of this calculation.
            let max_segment_size = cx.ip_mtu() - ip_repr.header_len() - TCP_HEADER_LEN;
            repr.max_seg_size = Some(max_segment_size as u16);
        }

        // Actually send the packet. If this succeeds, it means the packet is in
        // the device buffer, and its transmission is imminent. If not, we might have
        // a number of problems, e.g. we need neighbor discovery.
        //
        // Bailing out if the packet isn't placed in the device buffer allows us
        // to not waste time waiting for the retransmit timer on packets that we know
        // for sure will not be successfully transmitted.
        ip_repr.set_payload_len(repr.buffer_len());
        let ghost seg = self.out_seg(repr); // [N3] the segment, as the spec sees it
        let ghost t = cx.now.micros as nat; // [N3]
        proof {
            Socket::lemma_frame_pfr(s0, *self);
            if is_keep_alive { assert(repr.payload@ == seq![0u8]); assert(repr.seq_number.0 == wrap32(self.local_seq_no.0 - 1)); }
            else { assert(repr.seq_number.0 == seq_b && repr.payload@ == pl_b); }
            if Self::data_state(self.state) {
                assert(repr.ack_number == Some(TcpSeqNumber(wrap32(self.remote_seq_no.0 + self.rx_buffer.spec_len()))));
                assert(wrap32(seq_b - self.local_seq_no.0) == g_off);
                assert(0 <= g_off);
                assert(g_off <= self.tx_buffer.spec_len() ==> g_off + pl_b.len() <= self.tx_buffer.spec_len());
                assert(g_off <= self.tx_buffer.spec_len() ==> pl_b =~= self.tx_buffer.spec_content().subrange(g_off, g_off + pl_b.len()));
                assert(!s0.pending_fast_retransmit && !is_zero_window_probe && pl_b.len() > 0 ==>
                    wrap32(self.remote_last_seq.0 - self.local_seq_no.0) + pl_b.len() <= self.remote_win_len);
                assert(is_zero_window_probe ==> pl_b.len() <= 1);
                assert(repr.control == TcpControl::Fin ==> g_off + pl_b.len() == self.tx_buffer.spec_len());
            }
            if self.state == State::SynSent || self.state == State::SynReceived {
                assert(repr.control == TcpControl::Syn && seq_b == self.local_seq_no.0 && pl_b.len() == 0);
            }
            if self.state == State::FinWait2 || self.state == State::TimeWait {
                assert(repr.control == TcpControl::None && seq_b == self.remote_last_seq.0 && pl_b.len() == 0);
                assert(repr.ack_number == Some(TcpSeqNumber(wrap32(self.remote_seq_no.0 + self.rx_buffer.spec_len()))));
            }
            assert(self.built(repr, g_off, s0.pending_fast_retransmit, is_zero_window_probe, is_keep_alive, seq_b, pl_b));
            Socket::lemma_rwin_frame(s0, *self); // [fix TCP-05]
            self.lemma_emit_ok(repr, g_off, s0.pending_fast_retransmit, is_zero_window_probe, is_keep_alive, seq_b, pl_b);
            self.lemma_emit_step(seg, t);
        }
        let ghost s1 = *self; // [N3]
        let ghost r = self.emit_rec(seg, t); // [N3]
        let ghost w = wire_of(ip_repr, repr); // [N10-3] the packet, as the wire records it
        proof { s1.lemma_out_seg_w(ip_repr, repr); }
        let ghost lb = self.gh.log@@; // [A18-2b] the log before the emission's record
        proof { assert(lb == l0); }
        // [N3, A18-2b] ⇒ Emit, recorded before the packet leaves, so that no point of the run has the packet
        // out without its closed segment (the segment still borrows the transmit buffer)
        let tracked cp = self.gh.log.borrow().checkpoint(); // [A21] the point the Err arm below returns to
        log_push(&mut self.gh, Ghost(r));
        // [SB-2] IOMatch at the send, checked where the packet leaves: the log's last record is this packet's
        // emission (so an execution that emitted and did not return has still sent only what its log records)
        proof {
            assert(self.gh.log@@ == lb + rec_entries(s1.emit_rec(seg, t)));
            assert(seg == s1.out_seg_w(wire_of(ip_repr, repr)));
            self.lemma_wire_view(s1, seg, t, wire_of(ip_repr, repr));   // the socket reads the packet as the recorded segment
        }
        let ghost s_x = *self; // [A24] the socket as `emit_recorded` reads it
        match Self::emit_recorded(Tracked(self.gh.sent.borrow_mut()), emit, cx, packet_meta, (ip_repr, repr), Ghost(s_x), Ghost(lb), Ghost(r)) { // [port, SR] `emit(cx, packet_meta, (ip_repr, repr))`; [port, T3] `?` spelled out: the Err arm takes the record back
            Ok(()) => {}
            Err(e) => {
                proof { self.gh.log.borrow_mut().rollback(cp); } // [A18-2b, A21] nothing left the socket: back to the checkpoint
                proof { assert(*self == s1); }
                return Err(e);
            }
        }
        proof { lemma_grows_push(l0, l0, Seq::<Rec>::empty(), r); } // [N10-3] the call's one record

        // [fix TCP-13] SND.MAX: whatever was sent, a zero-window probe and a keep-alive included
        if repr.segment_len() > 0 {
            self.remote_max_seq = self.remote_max_seq.max(repr.seq_number + repr.segment_len());
        }

        // We've sent something, whether useful data or a keep-alive packet, so rewind
        // the keep-alive timer.
        self.timer.rewind_keep_alive(cx.now(), self.keep_alive);

        // Reset delayed-ack timer
        match self.ack_delay_timer {
            AckDelayTimer::Idle => {}
            AckDelayTimer::Waiting(_) => {
                tcp_trace!("stop delayed ack timer")
            }
            AckDelayTimer::Immediate => {
                tcp_trace!("stop delayed ack timer (was force-expired)")
            }
        }
        self.ack_delay_timer = AckDelayTimer::Idle;

        // Leave the rest of the state intact if sending a zero-window probe.
        if is_zero_window_probe {
            self.timer.rewind_zero_window_probe(cx.now());
            proof { Socket::lemma_rwin_frame(s1, *self); } // [fix TCP-05]
            proof { s1.lemma_send_post(*self, repr, g_off, s0.pending_fast_retransmit, is_zero_window_probe, is_keep_alive, seq_b, pl_b, t); } // [N3]
            proof { self.lemma_wire_view(s1, seg, t, w); } // [N10-3]
            return Ok(());
        }

        // Leave the rest of the state intact if sending a keep-alive packet, since those
        // carry a fake segment.
        if is_keep_alive {
            proof { Socket::lemma_rwin_frame(s1, *self); } // [fix TCP-05]
            proof { s1.lemma_send_post(*self, repr, g_off, s0.pending_fast_retransmit, is_zero_window_probe, is_keep_alive, seq_b, pl_b, t); } // [N3]
            proof { self.lemma_wire_view(s1, seg, t, w); } // [N10-3]
            return Ok(());
        }

        // We've sent a packet successfully, so we can update the internal state now.
        // Use max() so a fast-retransmit segment (whose seq_number is local_seq_no, well
        // behind the current frontier) doesn't rewind the tracked "highest sent" sequence.
        self.remote_last_seq = self
            .remote_last_seq
            .max(repr.seq_number + repr.segment_len());
        self.remote_last_ack = repr.ack_number;
        // [fix TCP-05] a SYN's window is not scaled (RFC 7323 §2.2), but `remote_last_win` is read shifted:
        // for a SYN record the scaled window the next segment advertises (was `repr.window_len`, which
        // read shifted lets the peer's text run past the buffer)
        self.remote_last_win = if repr.control == TcpControl::Syn { self.scaled_window() } else { repr.window_len };

        if repr.segment_len() > 0 {
            self.rtte
                .on_send(cx.now(), repr.seq_number + repr.segment_len());
            self.congestion_controller
                .inner_mut()
                .post_transmit(cx.now(), repr.segment_len());
        }

        if repr.segment_len() > 0 && !self.timer.is_retransmit() {
            // RFC 6298 (5.1) Every time a packet containing data is sent (including a
            // retransmission), if the timer is not running, start it running
            // so that it will expire after RTO seconds.
            let rto = self.rtte.retransmission_timeout();
            self.timer.set_for_retransmit(cx.now(), rto);
        }

        if self.state == State::Closed {
            // When aborting a connection, forget about it after sending a single RST packet.
            self.tuple = None;
            #[cfg(feature = "async")]
            {
                // Wake tx now so that async users can wait for the RST to be sent
                self.tx_waker.wake();
            }
        }

        proof { reveal(wrap32); } // [N3] SND.NXT's bound in `wf` (N2's argument)
        proof { Socket::lemma_rwin_sent(*self); } // [fix TCP-05]
        proof { s1.lemma_send_post(*self, repr, g_off, s0.pending_fast_retransmit, is_zero_window_probe, is_keep_alive, seq_b, pl_b, t); } // [N3]
        proof { self.lemma_wire_view(s1, seg, t, w); } // [N10-3]
        Ok(())
    }

    #[allow(clippy::if_same_then_else)]
    pub(crate) fn poll_at(&self, cx: &mut Context) -> PollAt
        requires self.wf(), ctx_ok(old(cx)), // [N2]
    {
        // The logic here mirrors the beginning of dispatch() closely.
        if self.tuple.is_none() {
            // No one to talk to, nothing to transmit.
            PollAt::Ingress
        } else if self.remote_last_ts.is_none() {
            // Socket stopped being quiet recently, we need to acquire a timestamp.
            PollAt::Now
        } else if self.state == State::Closed {
            // Socket was aborted, we have an RST packet to transmit.
            PollAt::Now
        } else if self.seq_to_transmit(cx) {
            // We have a data or flag packet to transmit.
            PollAt::Now
        } else if self.window_to_update() {
            // The receive window has been raised significantly.
            PollAt::Now
        } else {
            let want_ack = self.ack_to_transmit();

            let delayed_ack_poll_at = match (want_ack, self.ack_delay_timer) {
                (false, _) => PollAt::Ingress,
                (true, AckDelayTimer::Idle) => PollAt::Now,
                (true, AckDelayTimer::Waiting(t)) => PollAt::Time(t),
                (true, AckDelayTimer::Immediate) => PollAt::Now,
            };

            let timeout_poll_at = match (self.remote_last_ts, self.timeout) {
                // If we're transmitting or retransmitting data, we need to poll at the moment
                // when the timeout would expire.
                (Some(remote_last_ts), Some(timeout)) => PollAt::Time(remote_last_ts + timeout),
                // Otherwise we have no timeout.
                (_, _) => PollAt::Ingress,
            };

            // We wait for the earliest of our timers to fire.
            // [port, T3] `*[a, b, c].iter().min().unwrap_or(&PollAt::Ingress)`: the minimum of three
            self.timer.poll_at().min(timeout_poll_at).min(delayed_ack_poll_at)
        }
    }
}

} // verus! [port, T8]

impl<'a> fmt::Write for Socket<'a> {
    fn write_str(&mut self, slice: &str) -> fmt::Result {
        let slice = slice.as_bytes();
        if self.send_slice(slice) == Ok(slice.len()) {
            Ok(())
        } else {
            Err(fmt::Error)
        }
    }
}

verus! { // [port, T8]

// TODO: TCP should work for all features. For now, we only test with the IP feature. We could do
// it for other features as well with rstest, however, this means we have to modify a lot of the
// tests in here, which I didn't had the time for at the moment.

} // verus!

// [N3, T8-like] The ghost part prints nothing (`Socket` derives `Debug`; `Ghost` has no `Debug`).
impl fmt::Debug for SocketGhost {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str("SocketGhost")
    }
}
